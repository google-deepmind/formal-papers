module

public import PaperLib.CategoryTheory.HigherToposAlgebra.BoorsTwoSegal.KanWhitehead
public import PaperLib.CategoryTheory.HigherToposAlgebra.BoorsTwoSegal.MinimalSerre

import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import TauCeti.AlgebraicTopology.Homotopy.SingularSet
import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Ball
import TauCeti.AlgebraicTopology.SimplicialSet.Horn
import TauCeti.Geometry.Convex.ConvexSpace.SimplexHorn
import TauCeti.Topology.Homotopy.Lifting.Relative

/-!
# Serre-to-Kan Fibrations, Connected Components, Edge Transport, and Kan Path Spaces

This module provides the four intermediate pillars used in `RealizationEquiv` to prove the unit
and counit weak-equivalence theorems for `toTop ⊣ TopCat.toSSet`:

1. `SSet.fibration_toSSet_map_of_serreFibrations`: `TopCat.toSSet` carries Serre fibrations to
   Kan fibrations.
2. `SSet.connectedComponent`: connected-component subcomplexes of a Kan complex `K`, which are
   connected Kan subcomplexes inducing bijections on `π (n + 1)` both before and after
   `TopCat.toSSet ∘ toTop`.
3. `SSet.subsingleton_π_of_contr` and `SSet.bijective_π_of_isWeakHomotopyEquivalence`: edge
   transport on `KanComplex.π` and homotopy invariance of simplicial homotopy groups.
4. `SSet.pathSpace`, `SSet.pathProj`, `SSet.pathSpaceContr`, `SSet.singToTopContr`, and
   `SSet.toSSetToTopFiberIso`: Kan path fibrations, simplicial contractions, and singular-fiber
   identification.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  HomotopicalAlgebra Opposite Convexity
open scoped Simplicial

namespace SSet

open modelCategoryQuillen

/-! ### 0. Small local simplicial helpers -/

section Helpers

lemma const_zero_comp_eq {X L : SSet.{u}} {y₀ : L _⦋0⦌} {γ : Δ[1] ⟶ L}
    (hγ₀ : stdSimplex.δ 1 ≫ γ = const y₀) :
    (const (stdSimplex.obj₀Equiv.{u}.symm 0) : X ⟶ Δ[1]) ≫ γ = const y₀ := by
  rw [← comp_const (f := (const (stdSimplex.obj₀Equiv.{u}.symm 0) : X ⟶ Δ[0])),
    ← stdSimplex.δ_one_eq_const, Category.assoc, hγ₀, comp_const]

lemma const_one_comp_eq {X L : SSet.{u}} {y₁ : L _⦋0⦌} {γ : Δ[1] ⟶ L}
    (hγ₁ : stdSimplex.δ 0 ≫ γ = const y₁) :
    (const (stdSimplex.obj₀Equiv.{u}.symm 1) : X ⟶ Δ[1]) ≫ γ = const y₁ := by
  rw [← comp_const (f := (const (stdSimplex.obj₀Equiv.{u}.symm 0) : X ⟶ Δ[0])),
    ← stdSimplex.δ_zero_eq_const, Category.assoc, hγ₁, comp_const]

lemma boundary_one_eq_zero_or_one {m : SimplexCategoryᵒᵖ} (s : (∂Δ[1] : SSet.{u}).obj m) :
    (∀ j, stdSimplex.asOrderHom s.val j = 0) ∨ (∀ j, stdSimplex.asOrderHom s.val j = 1) := by
  have hns : ¬ Function.Surjective (stdSimplex.asOrderHom s.val) := s.property
  simp only [Function.Surjective, not_forall, not_exists] at hns
  obtain ⟨v, hv⟩ := hns
  fin_cases v
  · right; intro j
    have hj := hv j
    match h : stdSimplex.asOrderHom s.val j with
    | ⟨0, _⟩ => exact absurd h hj
    | ⟨1, _⟩ => rfl
  · left; intro j
    have hj := hv j
    match h : stdSimplex.asOrderHom s.val j with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => exact absurd h hj

lemma bijective_π_map_congr_pub {X Y : SSet.{u}} {n : ℕ} (f : X ⟶ Y) {x : X _⦋0⦌}
    {y₁ y₂ : Y _⦋0⦌} (h₁ : f.app (op ⦋0⦌) x = y₁) (h₂ : f.app (op ⦋0⦌) x = y₂)
    (hb : Function.Bijective (KanComplex.π.map (n := n + 1) f h₁)) :
    Function.Bijective (KanComplex.π.map (n := n + 1) f h₂) := by
  subst h₁; subst h₂; exact hb

lemma mem_fiber_self {M B : SSet.{u}} (p : M ⟶ B) (m₀ : M _⦋0⦌) :
    m₀ ∈ (fiber p (p.app (op ⦋0⦌) m₀)).obj (op ⦋0⦌) := by
  rw [mem_fiber_iff]
  simp

end Helpers

/-! ### 1. Singular simplicial set of a Serre fibration is a Kan fibration -/

section SerreToKan

private lemma exists_horn_continuous_map {E : TopCat.{u}} {n : ℕ} (i : Fin (n + 2))
    (f : ∀ j : Fin (n + 2), j ≠ i → (Δ[n] ⟶ TopCat.toSSet.obj E)) (hf : horn.IsCompatible f) :
    ∃ fHorn : C(StdSimplex.horn i, E),
      ∀ (j : Fin (n + 2)) (hj : j ≠ i) (y : StdSimplex ℝ (Fin (n + 1))),
        fHorn ⟨y.map j.succAbove, StdSimplex.mem_horn_iff.2
          ⟨j, hj, StdSimplex.weights_map_succAbove_self _ _⟩⟩ =
          E.toSSetObjEquiv _ (yonedaEquiv (f j hj)) y := by
  let g : ∀ j : Fin (n + 2), j ≠ i → C(StdSimplex ℝ (Fin (n + 1)), E) :=
    fun j hj ↦ E.toSSetObjEquiv _ (yonedaEquiv (f j hj))
  have key : ∀ j hj k hk (y z : StdSimplex ℝ (Fin (n + 1))), j < k →
      y.map j.succAbove = z.map k.succAbove → g j hj y = g k hk z := by
    intro j hj k hk y z hjk h
    obtain _ | n := n
    · have := Fin.lt_def.1 hjk
      have := Fin.val_ne_of_ne hj
      have := Fin.val_ne_of_ne hk
      omega
    obtain ⟨w, rfl, rfl⟩ := StdSimplex.exists_map_succAbove_of_map_succAbove_eq hjk h
    have := congrArg (fun φ ↦ E.toSSetObjEquiv _ (yonedaEquiv φ) w)
      (hf.δ_pred_comp j k hj hk hjk)
    simpa [g, stdSimplex.yonedaEquiv_δ_comp] using this
  have hg : ∀ j hj k hk (y z : StdSimplex ℝ (Fin (n + 1))),
      y.map j.succAbove = z.map k.succAbove → g j hj y = g k hk z := by
    intro j hj k hk y z h
    rcases lt_trichotomy j k with hjk | rfl | hjk
    · exact key j hj k hk y z hjk h
    · rw [StdSimplex.map_injective Fin.succAbove_right_injective h]
    · exact (key k hk j hj z y hjk h.symm).symm
  obtain ⟨F, hF⟩ := StdSimplex.exists_continuousMap_comp_faceInclusion i g hg
  refine ⟨F.comp (ContinuousMap.subtypeVal (StdSimplex.horn i)), fun j hj y ↦ ?_⟩
  simpa [StdSimplex.faceInclusion_apply] using DFunLike.congr_fun (hF j hj) y

/-- The singular simplicial set functor sends every Serre fibration to a Kan fibration. -/
theorem fibration_toSSet_map_of_serreFibrations {E B : TopCat.{u}} (p : E ⟶ B)
    (hp : TauCeti.TopCat.serreFibrations p) :
    Fibration (TopCat.toSSet.map p) := by
  rw [SSet.modelCategoryQuillen.fibration_iff, modelCategoryQuillen.rlp_J_iff]
  intro n i
  rw [SSet.hasLiftingProperty_horn_ι_iff]
  intro f hf b comm
  obtain ⟨fHorn, hfHorn⟩ := exists_horn_continuous_map i f hf
  let gb : C(StdSimplex ℝ (Fin (n + 2)), B) := B.toSSetObjEquiv _ (yonedaEquiv b)
  have hfg : ∀ a : StdSimplex.horn i, p (fHorn a) = gb a := by
    intro a
    obtain ⟨j, hj, hx⟩ := StdSimplex.mem_horn_iff.1 a.property
    obtain ⟨y, hy⟩ := (StdSimplex.mem_range_map_succAbove_iff j a.val).2 hx
    have ha : a = ⟨y.map j.succAbove, StdSimplex.mem_horn_iff.2
        ⟨j, hj, StdSimplex.weights_map_succAbove_self _ _⟩⟩ := Subtype.ext hy.symm
    rw [ha, hfHorn j hj y]
    have hc := congrArg (fun φ ↦ B.toSSetObjEquiv _ (yonedaEquiv φ) y) (comm j hj)
    rw [TauCeti.TopCat.toSSetObjEquiv_yonedaEquiv_δ_comp_apply] at hc
    simpa [gb, yonedaEquiv_comp] using hc
  let eBall : StdSimplex ℝ (Fin (n + 2)) ≃ₜ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    AbstractSimplicialComplex.realizationTopHomeomorphStdSimplex.symm.trans
      (AbstractSimplicialComplex.realizationTopHomeomorphClosedBall (n + 1))
  have hHLP : TauCeti.HasHomotopyLiftingProperty p (StdSimplex ℝ (Fin (n + 2))) :=
    (TauCeti.TopCat.mem_serreFibrations_iff.1 hp (n + 1)).of_homeomorph eBall
  let u : C(StdSimplex ℝ (Fin (n + 2)), unitInterval) :=
    ⟨fun x ↦ ⟨StdSimplex.hornDepth i x, StdSimplex.hornDepth_nonneg i x,
      (StdSimplex.hornDepth_le i x (exists_ne i).choose_spec).trans
        (le_trans (Finset.single_le_sum (fun k _ ↦ x.weights_nonneg k) (Finset.mem_univ _))
          (le_of_eq (StdSimplex.total_of_fintype x)))⟩,
      (StdSimplex.continuous_hornDepth i).subtype_mk _⟩
  have hu : ∀ x, u x = 0 ↔ x ∈ StdSimplex.horn i := fun x ↦
    Subtype.ext_iff.trans StdSimplex.hornDepth_eq_zero_iff
  obtain ⟨ℓ, hℓp, hℓhorn⟩ := hHLP.zeroSetSDR_liftingInclusion u hu
    (StdSimplex.hornRetraction i) ⟨StdSimplex.hornDeformationRetraction i⟩ fHorn gb hfg
  refine ⟨yonedaEquiv.symm ((E.toSSetObjEquiv _).symm ℓ), fun j hj ↦ ?_, ?_⟩
  · apply TauCeti.TopCat.hom_ext_stdSimplex
    intro y
    rw [TauCeti.TopCat.toSSetObjEquiv_yonedaEquiv_δ_comp_apply, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    exact (hℓhorn ⟨y.map j.succAbove, StdSimplex.mem_horn_iff.2
      ⟨j, hj, StdSimplex.weights_map_succAbove_self _ _⟩⟩).trans (hfHorn j hj y)
  · apply TauCeti.TopCat.hom_ext_stdSimplex
    intro z
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply,
      TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app, ContinuousMap.comp_apply,
      Equiv.apply_symm_apply]
    exact congrFun hℓp z

end SerreToKan

/-! ### 2. Connected component reduction -/

section ConnectedComponent

private lemma π₀_mk_vertex_eq {K : SSet.{u}} {m : ℕ} (σ : K _⦋m⦌) (k : Fin (m + 1)) :
    π₀.mk (K.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ k).op σ) =
      π₀.mk (K.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op σ) := by
  let e : ⦋1⦌ ⟶ ⦋m⦌ := SimplexCategory.Hom.mk
    ⟨fun i ↦ if i = 0 then 0 else k, by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp at hab ⊢⟩
  have h1 : SimplexCategory.δ (1 : Fin 2) ≫ e = SimplexCategory.const ⦋0⦌ ⦋m⦌ 0 := by
    ext j; fin_cases j; rfl
  have h0 : SimplexCategory.δ (0 : Fin 2) ≫ e = SimplexCategory.const ⦋0⦌ ⦋m⦌ k := by
    ext j; fin_cases j; rfl
  let edge : K.Edge (K.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op σ)
      (K.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ k).op σ) :=
    Edge.mk (K.map e.op σ)
      (by change K.map (SimplexCategory.δ 1).op (K.map e.op σ) = _
          rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, h1])
      (by change K.map (SimplexCategory.δ 0).op (K.map e.op σ) = _
          rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, h0])
  exact ((π₀.mk_eq_mk_iff _ _).2 (Relation.EqvGen.rel _ _ ⟨edge⟩)).symm

private lemma const_comp_op {m n : SimplexCategory} (f : m ⟶ n) (k : Fin (m.len + 1)) :
    f.op ≫ (SimplexCategory.const ⦋0⦌ m k).op =
      (SimplexCategory.const ⦋0⦌ n (f.toOrderHom k)).op := rfl

/-- The connected component of a vertex `x` in a simplicial set `K`, as a subcomplex. -/
def connectedComponent (K : SSet.{u}) (x : K _⦋0⦌) : K.Subcomplex where
  obj n := { σ | π₀.mk (K.map (SimplexCategory.const ⦋0⦌ n.unop 0).op σ) = π₀.mk x }
  map {m n} f σ hσ := by
    change π₀.mk (K.map (SimplexCategory.const ⦋0⦌ n.unop 0).op (K.map f σ)) = π₀.mk x
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← f.op_unop, const_comp_op]
    exact (π₀_mk_vertex_eq (m := m.unop.len) σ (f.unop.toOrderHom 0)).trans hσ

private lemma mem_connectedComponent_of_vertex {K : SSet.{u}} {x : K _⦋0⦌} {m : ℕ}
    {σ : K _⦋m⦌} (k : Fin (m + 1))
    (hk : π₀.mk (K.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ k).op σ) = π₀.mk x) :
    σ ∈ (connectedComponent K x).obj (op ⦋m⦌) :=
  (π₀_mk_vertex_eq σ k).symm.trans hk

private lemma mem_connectedComponent_zero_iff {K : SSet.{u}} {x y : K _⦋0⦌} :
    y ∈ (connectedComponent K x).obj (op ⦋0⦌) ↔ π₀.mk y = π₀.mk x := by
  change π₀.mk (K.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y) = π₀.mk x ↔ _
  simp

@[simp] lemma mem_connectedComponent_self (K : SSet.{u}) (x : K _⦋0⦌) :
    x ∈ (connectedComponent K x).obj (op ⦋0⦌) :=
  mem_connectedComponent_zero_iff.2 rfl

instance kanComplex_connectedComponent (K : SSet.{u}) [KanComplex K] (x : K _⦋0⦌) :
    KanComplex (connectedComponent K x) := by
  rw [KanComplex.iff]
  intro n i f hf
  let C := connectedComponent K x
  have hfK : horn.IsCompatible (fun j hj ↦ f j hj ≫ C.ι) := by
    obtain _ | n := n
    · simp
    · rw [horn.isCompatible_iff] at hf ⊢
      intro j k hj hk hjk
      rw [← Category.assoc, ← Category.assoc, hf j k hj hk hjk]
  obtain ⟨σ, hσ⟩ := (KanComplex.iff.1 inferInstance) (fun j hj ↦ f j hj ≫ C.ι) hfK
  have hσ_mem : yonedaEquiv σ ∈ C.obj (op ⦋n + 1⦌) := by
    obtain ⟨j, hj⟩ := exists_ne i
    refine mem_connectedComponent_of_vertex (j.succAbove 0) ?_
    have hcomp : SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (j.succAbove 0) =
        SimplexCategory.const ⦋0⦌ ⦋n⦌ 0 ≫ SimplexCategory.δ j := by
      ext t; fin_cases t; rfl
    rw [hcomp, op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
    have hδ : K.map (SimplexCategory.δ j).op (yonedaEquiv σ) =
        yonedaEquiv (stdSimplex.δ j ≫ σ) := (stdSimplex.yonedaEquiv_δ_comp σ j).symm
    rw [hδ, hσ j hj]
    exact (yonedaEquiv (f j hj)).property
  have hrange : Subcomplex.range σ ≤ C := by
    rintro m _ ⟨u, rfl⟩
    have hu : σ.app m u = K.map (stdSimplex.objEquiv u).op (yonedaEquiv σ) := by
      have := yonedaEquiv_symm_app_objEquiv_symm (yonedaEquiv σ) (stdSimplex.objEquiv u)
      simpa using this
    rw [hu]
    exact C.map (stdSimplex.objEquiv u).op hσ_mem
  refine ⟨Subcomplex.lift σ hrange, fun j hj ↦ ?_⟩
  rw [← cancel_mono C.ι, Category.assoc, Subcomplex.lift_ι, hσ j hj]

lemma connectedComponent_π₀_subsingleton (K : SSet.{u}) (x : K _⦋0⦌) :
    Subsingleton (π₀ (connectedComponent K x : SSet.{u})) := by
  let C := connectedComponent K x
  let xC : (C : SSet.{u}) _⦋0⦌ := ⟨x, mem_connectedComponent_self K x⟩
  refine ⟨fun a b ↦ ?_⟩
  have hall : ∀ c : π₀ (C : SSet.{u}), c = π₀.mk xC := by
    intro c
    induction c using π₀.rec with | mk y =>
    have hy : π₀.mk y.val = π₀.mk x := mem_connectedComponent_zero_iff.1 y.property
    have heqv : Relation.EqvGen (π₀Rel (X := K)) y.val x := (π₀.mk_eq_mk_iff y.val x).1 hy
    have hgen : ∀ {u v : K _⦋0⦌} (_huv : Relation.EqvGen (π₀Rel (X := K)) u v)
        (hu : u ∈ C.obj (op ⦋0⦌)) (hv : v ∈ C.obj (op ⦋0⦌)),
        π₀.mk (X := C.toSSet) ⟨u, hu⟩ = π₀.mk (X := C.toSSet) ⟨v, hv⟩ := by
      intro u v huv
      induction huv with
      | rel a b hab =>
        intro ha hb
        obtain ⟨γ⟩ := hab
        have hγ_mem : γ.edge ∈ C.obj (op ⦋1⦌) := by
          have h1 : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ (1 : Fin 2) := by
            ext t; fin_cases t; rfl
          change π₀.mk (K.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op γ.edge) = π₀.mk x
          rw [h1]
          change π₀.mk (K.δ 1 γ.edge) = π₀.mk x
          rw [γ.src_eq]
          exact mem_connectedComponent_zero_iff.1 ha
        let γC : (C : SSet.{u}).Edge (⟨a, ha⟩ : (C : SSet.{u}) _⦋0⦌)
            (⟨b, hb⟩ : (C : SSet.{u}) _⦋0⦌) :=
          Edge.mk ⟨γ.edge, hγ_mem⟩ (Subtype.ext γ.src_eq) (Subtype.ext γ.tgt_eq)
        exact (π₀.mk_eq_mk_iff _ _).2 (Relation.EqvGen.rel _ _ ⟨γC⟩)
      | refl a => intro _ _; rfl
      | symm a b _ ih => intro ha hb; exact (ih hb ha).symm
      | trans a b c hab _ ih₁ ih₂ =>
        intro ha hc
        have hb : b ∈ C.obj (op ⦋0⦌) := by
          rw [mem_connectedComponent_zero_iff] at ha ⊢
          exact ((π₀.mk_eq_mk_iff a b).2 hab).symm.trans ha
        exact (ih₁ ha hb).trans (ih₂ hb hc)
    exact hgen heqv y.property xC.property
  exact (hall a).trans (hall b).symm

private lemma range_le_connectedComponent_of_vertex {K : SSet.{u}} {x : K _⦋0⦌} {m : ℕ}
    (σ : Δ[m] ⟶ K) (k : Fin (m + 1))
    (hk : K.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ k).op (yonedaEquiv σ) = x) :
    Subcomplex.range σ ≤ connectedComponent K x := by
  have hmem : yonedaEquiv σ ∈ (connectedComponent K x).obj (op ⦋m⦌) :=
    mem_connectedComponent_of_vertex k (by rw [hk])
  rintro d _ ⟨u, rfl⟩
  have hu : σ.app d u = K.map (stdSimplex.objEquiv u).op (yonedaEquiv σ) := by
    have := yonedaEquiv_symm_app_objEquiv_symm (yonedaEquiv σ) (stdSimplex.objEquiv u)
    simpa using this
  rw [hu]
  exact (connectedComponent K x).map (stdSimplex.objEquiv u).op hmem

lemma bijective_π_map_connectedComponent_ι (K : SSet.{u}) [KanComplex K] (x : K _⦋0⦌)
    (n : ℕ) :
    Function.Bijective (KanComplex.π.map (n := n + 1) (connectedComponent K x).ι
      (x := (⟨x, mem_connectedComponent_self K x⟩ : (connectedComponent K x : SSet.{u}) _⦋0⦌))
      (y := x) rfl) := by
  let C := connectedComponent K x
  let xC : (C : SSet.{u}) _⦋0⦌ := ⟨x, mem_connectedComponent_self K x⟩
  have hxC : C.ι.app (op ⦋0⦌) xC = x := rfl
  refine bijective_π_map_congr_pub C.ι hxC rfl ?_
  constructor
  · intro a b hab
    induction a with | mk p
    induction b with | mk q
    rw [KanComplex.π.map_mk, KanComplex.π.map_mk, KanComplex.π.mk_eq_mk_iff] at hab
    obtain ⟨h⟩ := hab
    have h0 : K.map (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ 0).op (yonedaEquiv h.map) = x := by
      have hc : SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ 0 =
          SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0 ≫ SimplexCategory.δ (1 : Fin (n + 3)) := by
        ext t; fin_cases t; rfl
      rw [hc, op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
      have hδ : K.map (SimplexCategory.δ 1).op (yonedaEquiv h.map) =
          yonedaEquiv (stdSimplex.δ 1 ≫ h.map) := (stdSimplex.yonedaEquiv_δ_comp h.map 1).symm
      rw [hδ, show (1 : Fin (n + 3)) = (0 : Fin (n + 2)).succ from rfl, h.δ_succ_map]
      have hc2 : SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0 =
          SimplexCategory.const ⦋0⦌ ⦋n⦌ 0 ≫ SimplexCategory.δ (1 : Fin (n + 2)) := by
        ext t; fin_cases t; rfl
      rw [hc2, op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
      change K.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op
        (K.map (SimplexCategory.δ 1).op (yonedaEquiv (q.map ≫ C.ι))) = x
      have hδ2 : K.map (SimplexCategory.δ 1).op (yonedaEquiv (q.map ≫ C.ι)) =
          yonedaEquiv (stdSimplex.δ 1 ≫ q.map ≫ C.ι) :=
        (stdSimplex.yonedaEquiv_δ_comp (q.map ≫ C.ι) 1).symm
      rw [hδ2, ← Category.assoc, q.δ_map 1, const_comp]
      change K.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op
        (K.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op x) = x
      have hid : (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op ≫ (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op =
          𝟙 (op ⦋0⦌) :=
        congrArg Quiver.Hom.op (Subsingleton.elim _ (𝟙 ⦋0⦌))
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, hid, CategoryTheory.Functor.map_id]
      rfl
    let hC_map : Δ[n + 2] ⟶ (C : SSet.{u}) :=
      Subcomplex.lift h.map (range_le_connectedComponent_of_vertex h.map 0 h0)
    have hC_rel : p.RelStruct₀ q :=
      { map := hC_map
        δ_castSucc_map := by
          rw [← cancel_mono C.ι, Category.assoc, Subcomplex.lift_ι]; exact h.δ_castSucc_map
        δ_succ_map := by
          rw [← cancel_mono C.ι, Category.assoc, Subcomplex.lift_ι]; exact h.δ_succ_map
        δ_map_of_lt := fun j hj ↦ absurd hj (Fin.not_lt_zero _)
        δ_map_of_gt := fun j hj ↦ by
          rw [← cancel_mono C.ι, Category.assoc, Subcomplex.lift_ι, const_comp]
          exact h.δ_map_of_gt j hj }
    exact KanComplex.π.mk_eq_mk_iff.2 ⟨hC_rel⟩
  · intro b
    induction b with | mk p
    have h0 : K.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op (yonedaEquiv p.map) = x := by
      have hc : SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0 =
          SimplexCategory.const ⦋0⦌ ⦋n⦌ 0 ≫ SimplexCategory.δ (1 : Fin (n + 2)) := by
        ext t; fin_cases t; rfl
      rw [hc, op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
      have hδ : K.map (SimplexCategory.δ 1).op (yonedaEquiv p.map) =
          yonedaEquiv (stdSimplex.δ 1 ≫ p.map) := (stdSimplex.yonedaEquiv_δ_comp p.map 1).symm
      rw [hδ, p.δ_map 1]
      change K.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op
        (K.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op x) = x
      have hid : (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op ≫ (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op =
          𝟙 (op ⦋0⦌) :=
        congrArg Quiver.Hom.op (Subsingleton.elim _ (𝟙 ⦋0⦌))
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, hid, CategoryTheory.Functor.map_id]
      rfl
    let pC : (C : SSet.{u}).PtSimplex (n + 1) xC :=
      { map := Subcomplex.lift p.map (range_le_connectedComponent_of_vertex p.map 0 h0)
        comm := by
          ext i : 1
          rw [← cancel_mono C.ι, Category.assoc, Category.assoc, Subcomplex.lift_ι,
            boundary.ι_ι_assoc, p.δ_map i, const_comp, comp_const]
          rfl }
    refine ⟨KanComplex.π.mk pC, ?_⟩
    rw [KanComplex.π.map_mk]
    apply congrArg KanComplex.π.mk
    ext1
    exact Subcomplex.lift_ι p.map (range_le_connectedComponent_of_vertex p.map 0 h0)

private lemma isOpen_range_toTop_connectedComponent (K : SSet.{u}) (x : K _⦋0⦌) :
    IsOpen (Set.range (toTop.map (connectedComponent K x).ι)) := by
  let C := connectedComponent K x
  let C' : K.Subcomplex :=
    { obj := fun n ↦
        { σ | π₀.mk (K.map (SimplexCategory.const ⦋0⦌ n.unop 0).op σ) ≠ π₀.mk x }
      map := fun {m n} f σ hσ ↦ by
        change π₀.mk (K.map (SimplexCategory.const ⦋0⦌ n.unop 0).op (K.map f σ)) ≠ π₀.mk x
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← f.op_unop, const_comp_op]
        intro h
        exact hσ ((π₀_mk_vertex_eq (m := m.unop.len) σ (f.unop.toOrderHom 0)).symm.trans h) }
  have hcompl : Set.range (toTop.map C.ι) = (Set.range (toTop.map C'.ι))ᶜ := by
    ext z
    rw [Set.mem_compl_iff, mem_range_toTop_subcomplex_iff, mem_range_toTop_subcomplex_iff]
    simp only [C, C', connectedComponent, Set.mem_ofPred_eq, not_not]
  rw [hcompl]
  exact (isClosedEmbedding_toTop_subcomplex C').isClosed_range.isOpen_compl

lemma bijective_π_map_toSSet_toTop_connectedComponent_ι (K : SSet.{u}) (x : K _⦋0⦌)
    (n : ℕ) :
    Function.Bijective (KanComplex.π.map (n := n + 1)
      (TopCat.toSSet.map (toTop.map (connectedComponent K x).ι))
      (x := TopCat.toSSetObj₀Equiv.symm (toTopPoint (⟨x, mem_connectedComponent_self K x⟩ :
        (connectedComponent K x : SSet.{u}) _⦋0⦌)))
      (y := TopCat.toSSetObj₀Equiv.symm (toTopPoint x))
      (by simp [toTop_map_toTopPoint])) := by
  let C := connectedComponent K x
  let xC : (C : SSet.{u}) _⦋0⦌ := ⟨x, mem_connectedComponent_self K x⟩
  have hclopen : IsClopen (Set.range (toTop.map C.ι)) :=
    ⟨(isClosedEmbedding_toTop_subcomplex C).isClosed_range,
      isOpen_range_toTop_connectedComponent K x⟩
  have hlift : ∀ {k : ℕ} (φ : C(StdSimplex ℝ (Fin (k + 1)), |K|))
      (h0 : φ (StdSimplex.single 0) = toTopPoint x),
      ∃ ψ : C(StdSimplex ℝ (Fin (k + 1)), |C|),
        (toTop.map C.ι).hom.comp ψ = φ := by
    intro k φ h0
    have hrange : ∀ z, φ z ∈ Set.range (toTop.map C.ι) := by
      have hconn : IsPreconnected (Set.range φ) :=
        Set.image_univ ▸ isPreconnected_univ.image φ φ.continuous.continuousOn
      have hmem0 : (Set.range φ ∩ Set.range (toTop.map C.ι)).Nonempty :=
        ⟨toTopPoint x, ⟨StdSimplex.single 0, h0⟩, ⟨toTopPoint xC, toTop_map_toTopPoint C.ι xC⟩⟩
      intro z
      by_contra hz
      have hmem1 : (Set.range φ ∩ (Set.range (toTop.map C.ι))ᶜ).Nonempty :=
        ⟨φ z, ⟨z, rfl⟩, hz⟩
      obtain ⟨_, -, h1, h2⟩ := hconn (Set.range (toTop.map C.ι)) (Set.range (toTop.map C.ι))ᶜ
        hclopen.2 hclopen.1.isOpen_compl (fun _ _ ↦ em _) hmem0 hmem1
      exact h2 h1
    let res := liftIntoSubcomplex C φ φ.continuous hrange
    exact ⟨res.val, ContinuousMap.ext res.property⟩
  have hpt : ∀ (p : (TopCat.toSSet.obj |K|).PtSimplex (n + 1)
      (TopCat.toSSetObj₀Equiv.symm (toTopPoint x))),
      ∃ pC : (TopCat.toSSet.obj |C|).PtSimplex (n + 1)
        (TopCat.toSSetObj₀Equiv.symm (toTopPoint xC)),
        pC.map ≫ TopCat.toSSet.map (toTop.map C.ι) = p.map := by
    intro p
    let φ := TopCat.ptSimplexEquiv |K| (toTopPoint x) n p
    have h0 : φ.val (StdSimplex.single 0) = toTopPoint x := by
      have h1 := φ.property 1 (StdSimplex.single 0)
      simpa [StdSimplex.map_single] using h1
    obtain ⟨ψ, hψ⟩ := hlift φ.val h0
    have hψ_bd : ∀ (i : Fin (n + 2)) (z : StdSimplex ℝ (Fin (n + 1))),
        ψ (z.map i.succAbove) = toTopPoint xC := fun i z ↦
      toTop_map_ι_injective C (by
        have h1 : toTop.map C.ι (ψ (z.map i.succAbove)) = φ.val (z.map i.succAbove) :=
          DFunLike.congr_fun hψ _
        exact h1.trans ((φ.property i z).trans (toTop_map_toTopPoint C.ι xC).symm))
    refine ⟨(TopCat.ptSimplexEquiv |C| (toTopPoint xC) n).symm ⟨ψ, hψ_bd⟩, ?_⟩
    apply TauCeti.TopCat.hom_ext_stdSimplex
    intro z
    rw [yonedaEquiv_comp, TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app,
      TopCat.ptSimplexEquiv_symm_apply_map, Equiv.apply_symm_apply, ContinuousMap.comp_apply,
      Equiv.apply_symm_apply]
    exact (DFunLike.congr_fun hψ z).trans (congrArg (fun f : C(_, _) ↦ f z)
      (TopCat.coe_ptSimplexEquiv_apply p))
  have hpt_comp : ∀ (q : (TopCat.toSSet.obj |C|).PtSimplex (n + 1)
      (TopCat.toSSetObj₀Equiv.symm (toTopPoint xC))) (z : StdSimplex ℝ (Fin (n + 2))),
      (TopCat.ptSimplexEquiv |K| (toTopPoint x) n
        (q.comp (.ofSimplex₀ (TopCat.toSSet.map (toTop.map C.ι))
          (TopCat.toSSetObj₀Equiv.symm (toTopPoint xC))
          (TopCat.toSSetObj₀Equiv.symm (toTopPoint x))
          (by simp [toTop_map_toTopPoint]; rfl)) (by simp))).val z =
      toTop.map C.ι ((TopCat.ptSimplexEquiv |C| (toTopPoint xC) n q).val z) := fun q z ↦ by
    rw [TopCat.coe_ptSimplexEquiv_apply, TopCat.coe_ptSimplexEquiv_apply]
    change (|K| : TopCat.{u}).toSSetObjEquiv _
      (yonedaEquiv (q.map ≫ TopCat.toSSet.map (toTop.map C.ι))) z = _
    rw [yonedaEquiv_comp, TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app, ContinuousMap.comp_apply]
  constructor
  · intro a b hab
    induction a with | mk p
    induction b with | mk q
    rw [KanComplex.π.map_mk, KanComplex.π.map_mk, KanComplex.π.mk_eq_mk_iff] at hab
    rw [TopCat.nonempty_relStruct₀_iff] at hab
    obtain ⟨τ, hτ0, hτ1, hτgt⟩ := hab
    have h0 : τ (StdSimplex.single 0) = toTopPoint x := by
      have hs : (StdSimplex.single (0 : Fin (n + 3)) : StdSimplex ℝ (Fin (n + 3))) =
          (StdSimplex.single (0 : Fin (n + 2)) : StdSimplex ℝ (Fin (n + 2))).map
            (1 : Fin (n + 3)).succAbove := by
        simp [StdSimplex.map_single]
      have hs2 : (StdSimplex.single (0 : Fin (n + 2)) : StdSimplex ℝ (Fin (n + 2))) =
          (StdSimplex.single (0 : Fin (n + 1)) : StdSimplex ℝ (Fin (n + 1))).map
            (1 : Fin (n + 2)).succAbove := by
        simp [StdSimplex.map_single]
      rw [hs, hτ1, hpt_comp q, hs2,
        (TopCat.ptSimplexEquiv |C| (toTopPoint xC) n q).property (1 : Fin (n + 2))]
      exact toTop_map_toTopPoint C.ι xC
    obtain ⟨τC, hτC⟩ := hlift τ h0
    rw [KanComplex.π.mk_eq_mk_iff, TopCat.nonempty_relStruct₀_iff]
    refine ⟨τC, fun z ↦ toTop_map_ι_injective C ?_, fun z ↦ toTop_map_ι_injective C ?_,
      fun j hj z ↦ toTop_map_ι_injective C ?_⟩
    · exact (DFunLike.congr_fun hτC _).trans ((hτ0 z).trans (hpt_comp p z))
    · exact (DFunLike.congr_fun hτC _).trans ((hτ1 z).trans (hpt_comp q z))
    · exact (DFunLike.congr_fun hτC _).trans
        ((hτgt j hj z).trans (toTop_map_toTopPoint C.ι xC).symm)
  · intro b
    induction b with | mk p
    obtain ⟨pC, hpC⟩ := hpt p
    refine ⟨KanComplex.π.mk pC, ?_⟩
    rw [KanComplex.π.map_mk]
    congr 1; ext1
    exact hpC

end ConnectedComponent

/-! ### 3. Edge transport and homotopy invariance of `KanComplex.π` -/

section EdgeTransport

private def EdgeRel {L : SSet.{u}} {n : ℕ} {y₀ y₁ : L _⦋0⦌} (γ : Δ[1] ⟶ L)
    (p : L.PtSimplex (n + 1) y₀) (q : L.PtSimplex (n + 1) y₁) : Prop :=
  ∃ K : Δ[n + 1] ⊗ Δ[1] ⟶ L,
    ι₀ ≫ K = p.map ∧ ι₁ ≫ K = q.map ∧
    ∂Δ[n + 1].ι ▷ Δ[1] ≫ K = snd (∂Δ[n + 1] : SSet.{u}) Δ[1] ≫ γ

private lemma edgeRel_exists_right {L : SSet.{u}} [KanComplex L] {n : ℕ} {y₀ y₁ : L _⦋0⦌}
    (γ : Δ[1] ⟶ L) (hγ₀ : stdSimplex.δ 1 ≫ γ = const y₀)
    (hγ₁ : stdSimplex.δ 0 ≫ γ = const y₁) (p : L.PtSimplex (n + 1) y₀) :
    ∃ q : L.PtSimplex (n + 1) y₁, EdgeRel γ p q := by
  have hcompat : ι₀ ≫ snd (∂Δ[n + 1] : SSet.{u}) Δ[1] ≫ γ = ∂Δ[n + 1].ι ≫ p.map := by
    rw [ι₀_snd_assoc, const_zero_comp_eq hγ₀, p.comm, const_comp]; rfl
  obtain ⟨K, hK0, hKbd, -⟩ := exists_lift_unionProd_hornOne (terminal.from L) ∂Δ[n + 1] 0
    p.map (snd _ Δ[1] ≫ γ) (by simpa using hcompat) (terminal.from _)
    (terminal.hom_ext _ _) (terminal.hom_ext _ _)
  simp only [↓reduceIte] at hK0
  let q : L.PtSimplex (n + 1) y₁ :=
    { map := ι₁ ≫ K
      comm := by
        rw [← Category.assoc, ← ι₁_comp, Category.assoc, hKbd, ι₁_snd_assoc,
          const_one_comp_eq hγ₁, const_comp]; rfl }
  exact ⟨q, K, hK0, rfl, hKbd⟩

private lemma edgeRel_exists_left {L : SSet.{u}} [KanComplex L] {n : ℕ} {y₀ y₁ : L _⦋0⦌}
    (γ : Δ[1] ⟶ L) (hγ₀ : stdSimplex.δ 1 ≫ γ = const y₀)
    (hγ₁ : stdSimplex.δ 0 ≫ γ = const y₁) (q : L.PtSimplex (n + 1) y₁) :
    ∃ p : L.PtSimplex (n + 1) y₀, EdgeRel γ p q := by
  have hcompat : ι₁ ≫ snd (∂Δ[n + 1] : SSet.{u}) Δ[1] ≫ γ = ∂Δ[n + 1].ι ≫ q.map := by
    rw [ι₁_snd_assoc, const_one_comp_eq hγ₁, q.comm, const_comp]; rfl
  obtain ⟨K, hK1, hKbd, -⟩ := exists_lift_unionProd_hornOne (terminal.from L) ∂Δ[n + 1] 1
    q.map (snd _ Δ[1] ≫ γ) (by simpa using hcompat) (terminal.from _)
    (terminal.hom_ext _ _) (terminal.hom_ext _ _)
  simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte] at hK1
  let p : L.PtSimplex (n + 1) y₀ :=
    { map := ι₀ ≫ K
      comm := by
        rw [← Category.assoc, ← ι₀_comp, Category.assoc, hKbd, ι₀_snd_assoc,
          const_zero_comp_eq hγ₀, const_comp]; rfl }
  exact ⟨p, K, rfl, hK1, hKbd⟩

private lemma edgeRel_unique_right {L : SSet.{u}} [KanComplex L] {n : ℕ} {y₀ y₁ : L _⦋0⦌}
    {γ : Δ[1] ⟶ L} (hγ₁ : stdSimplex.δ 0 ≫ γ = const y₁)
    {p : L.PtSimplex (n + 1) y₀} {q₁ q₂ : L.PtSimplex (n + 1) y₁}
    (h₁ : EdgeRel γ p q₁) (h₂ : EdgeRel γ p q₂) :
    KanComplex.π.mk q₁ = KanComplex.π.mk q₂ := by
  obtain ⟨K₁, hK₁0, hK₁1, hK₁bd⟩ := h₁
  obtain ⟨K₂, hK₂0, hK₂1, hK₂bd⟩ := h₂
  obtain ⟨M, hM0, hM1, hMbd, -⟩ := exists_cube_join (terminal.from L) ∂Δ[n + 1] 0 K₁ K₂
    (terminal.from _) (terminal.hom_ext _ _) (terminal.hom_ext _ _)
    (by simp [hK₁0, hK₂0]) (by rw [hK₁bd, hK₂bd])
  simp only [↓reduceIte] at hM0 hM1 hMbd
  rw [hK₁1] at hM0
  rw [hK₂1] at hM1
  have hMrel : ∂Δ[n + 1].ι ▷ Δ[1] ≫ M = const y₁ := by
    rw [hMbd, hK₁bd, ι₁_snd_assoc, const_one_comp_eq hγ₁, comp_const]
  exact KanComplex.π.mk_eq_mk_of_homotopy
    { h := M, h₀ := hM0, h₁ := hM1, rel := by rw [hMrel, const_comp, comp_const]; rfl }

private lemma edgeRel_unique_left {L : SSet.{u}} [KanComplex L] {n : ℕ} {y₀ y₁ : L _⦋0⦌}
    {γ : Δ[1] ⟶ L} (hγ₀ : stdSimplex.δ 1 ≫ γ = const y₀)
    {p₁ p₂ : L.PtSimplex (n + 1) y₀} {q : L.PtSimplex (n + 1) y₁}
    (h₁ : EdgeRel γ p₁ q) (h₂ : EdgeRel γ p₂ q) :
    KanComplex.π.mk p₁ = KanComplex.π.mk p₂ := by
  obtain ⟨K₁, hK₁0, hK₁1, hK₁bd⟩ := h₁
  obtain ⟨K₂, hK₂0, hK₂1, hK₂bd⟩ := h₂
  obtain ⟨M, hM0, hM1, hMbd, -⟩ := exists_cube_join (terminal.from L) ∂Δ[n + 1] 1 K₁ K₂
    (terminal.from _) (terminal.hom_ext _ _) (terminal.hom_ext _ _)
    (by simp [hK₁1, hK₂1]) (by rw [hK₁bd, hK₂bd])
  simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte] at hM0 hM1 hMbd
  rw [hK₁0] at hM0
  rw [hK₂0] at hM1
  have hMrel : ∂Δ[n + 1].ι ▷ Δ[1] ≫ M = const y₀ := by
    rw [hMbd, hK₁bd, ι₀_snd_assoc, const_zero_comp_eq hγ₀, comp_const]
  exact KanComplex.π.mk_eq_mk_of_homotopy
    { h := M, h₀ := hM0, h₁ := hM1, rel := by rw [hMrel, const_comp, comp_const]; rfl }

private lemma edgeRel_of_homotopies {L : SSet.{u}} [KanComplex L] {n : ℕ} {y₀ y₁ : L _⦋0⦌}
    {γ : Δ[1] ⟶ L} (hγ₀ : stdSimplex.δ 1 ≫ γ = const y₀)
    (hγ₁ : stdSimplex.δ 0 ≫ γ = const y₁)
    {p₁ p₂ : L.PtSimplex (n + 1) y₀} {q₁ q₂ : L.PtSimplex (n + 1) y₁}
    (hp : p₁.Homotopy p₂) (hq : q₁.Homotopy q₂) (h₁ : EdgeRel γ p₁ q₁) :
    EdgeRel γ p₂ q₂ := by
  obtain ⟨K₁, hK₁0, hK₁1, hK₁bd⟩ := h₁
  let A : (Δ[n + 1] ⊗ Δ[1] : SSet.{u}).Subcomplex := Subcomplex.unionProd ∂Δ[n + 1] ∂Δ[1]
  have hpush := Subcomplex.unionProd.isPushout (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex)
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  let g₁ : (Δ[n + 1] ⊗ (∂Δ[1] : SSet.{u})) ⊗ Δ[1] ⟶ L :=
    { app := fun m ↦ TypeCat.ofHom fun ⟨⟨u, s⟩, t⟩ ↦
        if stdSimplex.asOrderHom s.val 0 = 0 then hp.h.app m (u, t) else hq.h.app m (u, t)
      naturality := fun m k φ ↦ by
        ext ⟨⟨u, s⟩, t⟩
        change (if stdSimplex.asOrderHom ((Δ[1] : SSet.{u}).map φ s.val) 0 = 0 then
            hp.h.app k ((Δ[n + 1] : SSet.{u}).map φ u, (Δ[1] : SSet.{u}).map φ t)
          else hq.h.app k ((Δ[n + 1] : SSet.{u}).map φ u, (Δ[1] : SSet.{u}).map φ t)) =
          L.map φ (if stdSimplex.asOrderHom s.val 0 = 0 then hp.h.app m (u, t)
            else hq.h.app m (u, t))
        rcases boundary_one_eq_zero_or_one s with h0 | h1
        · have h0' : stdSimplex.asOrderHom ((Δ[1] : SSet.{u}).map φ s.val) 0 = 0 := h0 _
          refine (minimal_ite_true_of h0').trans ?_
          refine Eq.trans ?_ (congrArg (L.map φ) (minimal_ite_true_of (h0 0))).symm
          exact congrArg (fun f ↦ f (u, t)) (hp.h.naturality φ)
        · have h1' : stdSimplex.asOrderHom ((Δ[1] : SSet.{u}).map φ s.val) 0 = 1 := h1 _
          have hne' : stdSimplex.asOrderHom ((Δ[1] : SSet.{u}).map φ s.val) 0 ≠ 0 := by
            rw [h1']; decide
          have hne : stdSimplex.asOrderHom s.val 0 ≠ 0 := by rw [h1 0]; decide
          refine (minimal_ite_false_of hne').trans ?_
          refine Eq.trans ?_ (congrArg (L.map φ) (minimal_ite_false_of hne)).symm
          exact congrArg (fun f ↦ f (u, t)) (hq.h.naturality φ) }
  let g₂ : ((∂Δ[n + 1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ L :=
    fst _ Δ[1] ≫ snd _ Δ[1] ≫ γ
  have hagree : ((∂Δ[n + 1].ι ▷ (∂Δ[1] : SSet.{u})) ▷ Δ[1]) ≫ g₁ =
      (((∂Δ[n + 1] : SSet.{u}) ◁ ∂Δ[1].ι) ▷ Δ[1]) ≫ g₂ := by
    ext m ⟨⟨a, s⟩, t⟩
    change (if stdSimplex.asOrderHom s.val 0 = 0 then hp.h.app m (a.val, t)
      else hq.h.app m (a.val, t)) = γ.app m s.val
    rcases boundary_one_eq_zero_or_one s with h0 | h1
    · refine (minimal_ite_true_of (h0 0)).trans ?_
      have hs : s.val = (const (stdSimplex.obj₀Equiv.{u}.symm 0)).app m a :=
        minimal_stdSimplex_ext_asOrderHom h0
      have hrel := minimal_hom_app_eq hp.rel (a, t)
      have hγs : γ.app m s.val = (const y₀).app m a := by
        rw [hs]
        exact minimal_hom_app_eq (const_zero_comp_eq (X := (∂Δ[n + 1] : SSet.{u})) hγ₀) a
      exact hrel.trans hγs.symm
    · have hne : stdSimplex.asOrderHom s.val 0 ≠ 0 := by rw [h1 0]; decide
      refine (minimal_ite_false_of hne).trans ?_
      have hs : s.val = (const (stdSimplex.obj₀Equiv.{u}.symm 1)).app m a :=
        minimal_stdSimplex_ext_asOrderHom h1
      have hrel := minimal_hom_app_eq hq.rel (a, t)
      have hγs : γ.app m s.val = (const y₁).app m a := by
        rw [hs]
        exact minimal_hom_app_eq (const_one_comp_eq (X := (∂Δ[n + 1] : SSet.{u})) hγ₁) a
      exact hrel.trans hγs.symm
  have hpushT : IsPushout ((∂Δ[n + 1].ι ▷ (∂Δ[1] : SSet.{u})) ▷ Δ[1])
      (((∂Δ[n + 1] : SSet.{u}) ◁ ∂Δ[1].ι) ▷ Δ[1])
      (Subcomplex.unionProd.ι₁ ∂Δ[n + 1] ∂Δ[1] ▷ Δ[1])
      (Subcomplex.unionProd.ι₂ ∂Δ[n + 1] ∂Δ[1] ▷ Δ[1]) :=
    hpush.map (tensorRight Δ[1])
  let g : (A : SSet.{u}) ⊗ Δ[1] ⟶ L := hpushT.desc g₁ g₂ hagree
  have hcompat : ι₀ ≫ g = A.ι ≫ K₁ := by
    refine hpush.hom_ext ?_ ?_
    · rw [← Category.assoc, ← ι₀_comp, Category.assoc, hpushT.inl_desc,
        Subcomplex.unionProd.ι₁_ι_assoc]
      ext m ⟨u, s⟩
      change (if stdSimplex.asOrderHom s.val 0 = 0 then
          hp.h.app m (u, (const (stdSimplex.obj₀Equiv.{u}.symm 0)).app m u)
        else hq.h.app m (u, (const (stdSimplex.obj₀Equiv.{u}.symm 0)).app m u)) =
        K₁.app m (u, s.val)
      rcases boundary_one_eq_zero_or_one s with h0 | h1
      · refine (minimal_ite_true_of (h0 0)).trans ?_
        have hs : s.val = (const (stdSimplex.obj₀Equiv.{u}.symm 0)).app m u :=
          minimal_stdSimplex_ext_asOrderHom h0
        exact (minimal_hom_app_eq hp.h₀ u).trans
          ((minimal_hom_app_eq hK₁0 u).symm.trans (congrArg (fun z ↦ K₁.app m (u, z)) hs.symm))
      · have hne : stdSimplex.asOrderHom s.val 0 ≠ 0 := by rw [h1 0]; decide
        refine (minimal_ite_false_of hne).trans ?_
        have hs : s.val = (const (stdSimplex.obj₀Equiv.{u}.symm 1)).app m u :=
          minimal_stdSimplex_ext_asOrderHom h1
        exact (minimal_hom_app_eq hq.h₀ u).trans
          ((minimal_hom_app_eq hK₁1 u).symm.trans (congrArg (fun z ↦ K₁.app m (u, z)) hs.symm))
    · rw [← Category.assoc, ← ι₀_comp, Category.assoc, hpushT.inr_desc,
        Subcomplex.unionProd.ι₂_ι_assoc]
      ext m ⟨a, s⟩
      exact (minimal_hom_app_eq hK₁bd (a, s)).symm
  obtain ⟨C, -, hC_A, -⟩ := exists_lift_unionProd_hornOne (terminal.from L) A 0 K₁ g
    (by simpa using hcompat) (terminal.from _) (terminal.hom_ext _ _) (terminal.hom_ext _ _)
  refine ⟨ι₁ ≫ C, ?_, ?_, ?_⟩
  · ext m u
    let s0 : (∂Δ[1] : SSet.{u}).obj m :=
      ⟨(const (stdSimplex.obj₀Equiv.{u}.symm 0)).app m u, by
        change ¬ Function.Surjective _
        intro hsurj; obtain ⟨t, ht⟩ := hsurj 1; exact Fin.zero_ne_one ht⟩
    have hmem : (u, s0.val) ∈ A.obj m :=
      (Subcomplex.mem_unionProd_iff ∂Δ[n + 1] ∂Δ[1] (u, s0.val)).2 (Or.inl s0.property)
    have h1 := minimal_hom_app_eq hC_A (⟨(u, s0.val), hmem⟩,
      (const (stdSimplex.obj₀Equiv.{u}.symm 1)).app m u)
    have h2 := minimal_hom_app_eq (hpushT.inl_desc g₁ g₂ hagree)
      ((u, s0), (const (stdSimplex.obj₀Equiv.{u}.symm 1)).app m u)
    have h3 : g₁.app m ((u, s0), (const (stdSimplex.obj₀Equiv.{u}.symm 1)).app m u) =
        hp.h.app m (u, (const (stdSimplex.obj₀Equiv.{u}.symm 1)).app m u) := by
      change (if (0 : Fin 2) = 0 then
          hp.h.app m (u, (const (stdSimplex.obj₀Equiv.{u}.symm 1)).app m u)
        else hq.h.app m (u, (const (stdSimplex.obj₀Equiv.{u}.symm 1)).app m u)) = _
      rfl
    exact h1.trans (h2.trans (h3.trans (minimal_hom_app_eq hp.h₁ u)))
  · ext m u
    let s1 : (∂Δ[1] : SSet.{u}).obj m :=
      ⟨(const (stdSimplex.obj₀Equiv.{u}.symm 1)).app m u, by
        change ¬ Function.Surjective _
        intro hsurj; obtain ⟨t, ht⟩ := hsurj 0; exact Fin.zero_ne_one ht.symm⟩
    have hmem : (u, s1.val) ∈ A.obj m :=
      (Subcomplex.mem_unionProd_iff ∂Δ[n + 1] ∂Δ[1] (u, s1.val)).2 (Or.inl s1.property)
    have h1 := minimal_hom_app_eq hC_A (⟨(u, s1.val), hmem⟩,
      (const (stdSimplex.obj₀Equiv.{u}.symm 1)).app m u)
    have h2 := minimal_hom_app_eq (hpushT.inl_desc g₁ g₂ hagree)
      ((u, s1), (const (stdSimplex.obj₀Equiv.{u}.symm 1)).app m u)
    have h3 : g₁.app m ((u, s1), (const (stdSimplex.obj₀Equiv.{u}.symm 1)).app m u) =
        hq.h.app m (u, (const (stdSimplex.obj₀Equiv.{u}.symm 1)).app m u) := by
      change (if (1 : Fin 2) = 0 then
          hp.h.app m (u, (const (stdSimplex.obj₀Equiv.{u}.symm 1)).app m u)
        else hq.h.app m (u, (const (stdSimplex.obj₀Equiv.{u}.symm 1)).app m u)) = _
      rfl
    exact h1.trans (h2.trans (h3.trans (minimal_hom_app_eq hq.h₁ u)))
  · ext m ⟨a, s⟩
    have hmem : (a.val, s) ∈ A.obj m :=
      (Subcomplex.mem_unionProd_iff ∂Δ[n + 1] ∂Δ[1] (a.val, s)).2 (Or.inr a.property)
    let p_as : ((∂Δ[n + 1] : SSet.{u}) ⊗ Δ[1]).obj m := (a, s)
    let t1 : Δ[1].obj m := (const (stdSimplex.obj₀Equiv.{u}.symm 1)).app m p_as
    have h1 := minimal_hom_app_eq hC_A (⟨(a.val, s), hmem⟩, t1)
    have h2 := minimal_hom_app_eq (hpushT.inr_desc g₁ g₂ hagree) (p_as, t1)
    exact h1.trans h2

/-- Transport along an edge `γ : Δ[1] ⟶ L` from `y₀` to `y₁` induces a bijection on homotopy
groups `π (n + 1) L y₀ ≃ π (n + 1) L y₁`. -/
private noncomputable def edgeTransport {L : SSet.{u}} [KanComplex L] {n : ℕ} {y₀ y₁ : L _⦋0⦌}
    (γ : Δ[1] ⟶ L) (hγ₀ : stdSimplex.δ 1 ≫ γ = const y₀)
    (hγ₁ : stdSimplex.δ 0 ≫ γ = const y₁) :
    KanComplex.π (n + 1) L y₀ ≃ KanComplex.π (n + 1) L y₁ := by
  let f : KanComplex.π (n + 1) L y₀ → KanComplex.π (n + 1) L y₁ :=
    KanComplex.π.lift (fun p ↦ KanComplex.π.mk (edgeRel_exists_right γ hγ₀ hγ₁ p).choose)
      (fun p₁ p₂ hp ↦ by
        have h1 := (edgeRel_exists_right γ hγ₀ hγ₁ p₁).choose_spec
        have h2 := (edgeRel_exists_right γ hγ₀ hγ₁ p₂).choose_spec
        exact edgeRel_unique_right hγ₁ (edgeRel_of_homotopies hγ₀ hγ₁ hp (.refl _) h1) h2)
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b hab
    induction a with | mk p₁
    induction b with | mk p₂
    simp only [f, KanComplex.π.lift_mk] at hab
    have h1 := (edgeRel_exists_right γ hγ₀ hγ₁ p₁).choose_spec
    have h2 := (edgeRel_exists_right γ hγ₀ hγ₁ p₂).choose_spec
    obtain ⟨hq⟩ := KanComplex.π.mk_eq_mk_iff_nonempty_homotopy.1 hab
    have h12 : EdgeRel γ p₁ (edgeRel_exists_right γ hγ₀ hγ₁ p₂).choose :=
      edgeRel_of_homotopies hγ₀ hγ₁ (.refl _) hq h1
    exact edgeRel_unique_left hγ₀ h12 h2
  · intro b
    induction b with | mk q
    obtain ⟨p, hp⟩ := edgeRel_exists_left γ hγ₀ hγ₁ q
    refine ⟨KanComplex.π.mk p, ?_⟩
    simp only [f, KanComplex.π.lift_mk]
    exact edgeRel_unique_right hγ₁ (edgeRel_exists_right γ hγ₀ hγ₁ p).choose_spec hp

private lemma edgeTransport_mk_of_edgeRel {L : SSet.{u}} [KanComplex L] {n : ℕ} {y₀ y₁ : L _⦋0⦌}
    {γ : Δ[1] ⟶ L} (hγ₀ : stdSimplex.δ 1 ≫ γ = const y₀)
    (hγ₁ : stdSimplex.δ 0 ≫ γ = const y₁)
    {p : L.PtSimplex (n + 1) y₀} {q : L.PtSimplex (n + 1) y₁} (h : EdgeRel γ p q) :
    edgeTransport γ hγ₀ hγ₁ (KanComplex.π.mk p) = KanComplex.π.mk q := by
  change KanComplex.π.lift
    (fun p' ↦ KanComplex.π.mk (edgeRel_exists_right γ hγ₀ hγ₁ p').choose) _
    (KanComplex.π.mk p) = KanComplex.π.mk q
  rw [KanComplex.π.lift_mk]
  exact edgeRel_unique_right hγ₁ (edgeRel_exists_right γ hγ₀ hγ₁ p).choose_spec h

private lemma edgeTransport_π_map_of_homotopy {K L : SSet.{u}} [KanComplex L] {n : ℕ}
    {f₀ f₁ : K ⟶ L} (H : SSet.Homotopy f₀ f₁) (x : K _⦋0⦌) :
    let γ : Δ[1] ⟶ L := lift (const x) (𝟙 Δ[1]) ≫ H.h
    have hγ₀ : stdSimplex.δ 1 ≫ γ = const (f₀.app _ x) := by
      have h1 : stdSimplex.δ 1 ≫ lift (const x) (𝟙 Δ[1]) = const x ≫ ι₀ := by
        ext : 1
        · rw [Category.assoc, lift_fst, comp_const, Category.assoc, ι₀_fst, Category.comp_id]
        · rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc, ι₀_snd, comp_const,
            stdSimplex.δ_one_eq_const]
      rw [← Category.assoc, h1, Category.assoc, H.h₀, const_comp]
    have hγ₁ : stdSimplex.δ 0 ≫ γ = const (f₁.app _ x) := by
      have h0 : stdSimplex.δ 0 ≫ lift (const x) (𝟙 Δ[1]) = const x ≫ ι₁ := by
        ext : 1
        · rw [Category.assoc, lift_fst, comp_const, Category.assoc, ι₁_fst, Category.comp_id]
        · rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc, ι₁_snd, comp_const,
            stdSimplex.δ_zero_eq_const]
      rw [← Category.assoc, h0, Category.assoc, H.h₁, const_comp]
    ∀ a : KanComplex.π (n + 1) K x,
      edgeTransport γ hγ₀ hγ₁ (KanComplex.π.map f₀ rfl a) = KanComplex.π.map f₁ rfl a := by
  intro γ hγ₀ hγ₁ a
  induction a with | mk p
  rw [KanComplex.π.map_mk, KanComplex.π.map_mk]
  refine edgeTransport_mk_of_edgeRel hγ₀ hγ₁ ⟨p.map ▷ Δ[1] ≫ H.h, ?_, ?_, ?_⟩
  · rw [ι₀_comp_assoc, H.h₀]; rfl
  · rw [ι₁_comp_assoc, H.h₁]; rfl
  · rw [← Category.assoc, ← comp_whiskerRight, p.comm, const_comp]
    have hconst_eq : (const ((Subcomplex.ofSimplex x).ι.app (op ⦋0⦌)
        ⟨x, Subcomplex.mem_ofSimplex_obj x⟩) : (∂Δ[n + 1] : SSet.{u}) ⟶ K) ▷ Δ[1] =
        snd _ Δ[1] ≫ lift (const x) (𝟙 Δ[1]) := by
      ext : 1
      · rw [whiskerRight_fst, Category.assoc, lift_fst, comp_const, comp_const]; rfl
      · rw [whiskerRight_snd, Category.assoc, lift_snd, Category.comp_id]
    rw [hconst_eq, Category.assoc]

private lemma edgeTransport_natural {K L : SSet.{u}} [KanComplex K] [KanComplex L] {n : ℕ}
    (u : K ⟶ L) {x₀ x₁ : K _⦋0⦌} {γ : Δ[1] ⟶ K}
    (hγ₀ : stdSimplex.δ 1 ≫ γ = const x₀) (hγ₁ : stdSimplex.δ 0 ≫ γ = const x₁)
    (a : KanComplex.π (n + 1) K x₀) :
    KanComplex.π.map u rfl (edgeTransport γ hγ₀ hγ₁ a) =
      edgeTransport (γ ≫ u)
        (by rw [← Category.assoc, hγ₀, const_comp])
        (by rw [← Category.assoc, hγ₁, const_comp])
        (KanComplex.π.map u rfl a) := by
  induction a with | mk p
  let q := (edgeRel_exists_right γ hγ₀ hγ₁ p).choose
  obtain ⟨Kcyl, hK0, hK1, hKbd⟩ := (edgeRel_exists_right γ hγ₀ hγ₁ p).choose_spec
  have h1 : edgeTransport γ hγ₀ hγ₁ (KanComplex.π.mk p) = KanComplex.π.mk q :=
    edgeTransport_mk_of_edgeRel hγ₀ hγ₁ ⟨Kcyl, hK0, hK1, hKbd⟩
  rw [h1, KanComplex.π.map_mk, KanComplex.π.map_mk]
  refine (edgeTransport_mk_of_edgeRel _ _ ⟨Kcyl ≫ u, ?_, ?_, ?_⟩).symm
  · rw [← Category.assoc, hK0]; rfl
  · rw [← Category.assoc, hK1]; rfl
  · rw [← Category.assoc, hKbd, Category.assoc]

private lemma mapπ₀_eq_of_homotopy {K L : SSet.{u}} {f₀ f₁ : K ⟶ L} (H : SSet.Homotopy f₀ f₁) :
    mapπ₀ f₀ = mapπ₀ f₁ := by
  funext c
  induction c using π₀.rec with | mk x
  rw [mapπ₀_mk, mapπ₀_mk]
  let γ : Δ[1] ⟶ L := lift (const x) (𝟙 Δ[1]) ≫ H.h
  have hγ₀ : stdSimplex.δ 1 ≫ γ = const (f₀.app _ x) := by
    have h1 : stdSimplex.δ 1 ≫ lift (const x) (𝟙 Δ[1]) = const x ≫ ι₀ := by
      ext : 1
      · rw [Category.assoc, lift_fst, comp_const, Category.assoc, ι₀_fst, Category.comp_id]
      · rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc, ι₀_snd, comp_const,
          stdSimplex.δ_one_eq_const]
    rw [← Category.assoc, h1, Category.assoc, H.h₀, const_comp]
  have hγ₁ : stdSimplex.δ 0 ≫ γ = const (f₁.app _ x) := by
    have h0 : stdSimplex.δ 0 ≫ lift (const x) (𝟙 Δ[1]) = const x ≫ ι₁ := by
      ext : 1
      · rw [Category.assoc, lift_fst, comp_const, Category.assoc, ι₁_fst, Category.comp_id]
      · rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc, ι₁_snd, comp_const,
          stdSimplex.δ_zero_eq_const]
    rw [← Category.assoc, h0, Category.assoc, H.h₁, const_comp]
  have hconst0 : ∀ (y : L _⦋0⦌), yonedaEquiv (const y : Δ[0] ⟶ L) = y := fun y ↦ by
    change L.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y
    simp
  let e : L.Edge (f₀.app _ x) (f₁.app _ x) :=
    Edge.mk (yonedaEquiv γ)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hγ₀, hconst0])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hγ₁, hconst0])
  exact (π₀.mk_eq_mk_iff _ _).2 (Relation.EqvGen.rel _ _ ⟨e⟩)

lemma subsingleton_π_of_contr {E : SSet.{u}} [KanComplex E] {e₀ : E _⦋0⦌}
    (C : E ⊗ Δ[1] ⟶ E) (hC₀ : ι₀ ≫ C = const e₀) (hC₁ : ι₁ ≫ C = 𝟙 E) :
    Subsingleton (π₀ E) ∧ ∀ n : ℕ, Subsingleton (KanComplex.π (n + 1) E e₀) := by
  let H : SSet.Homotopy (const e₀ : E ⟶ E) (𝟙 E) :=
    { h := C, h₀ := hC₀, h₁ := hC₁, rel := by ext _ ⟨⟨_, ⟨⟩⟩, _⟩ }
  constructor
  · refine ⟨fun a b ↦ ?_⟩
    have hmap := mapπ₀_eq_of_homotopy H
    have hall : ∀ c : π₀ E, c = π₀.mk e₀ := fun c ↦ by
      have hc := congrFun hmap c
      rw [mapπ₀_id_apply] at hc
      induction c using π₀.rec with | mk x
      rw [← hc, mapπ₀_mk]
      change π₀.mk (E.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op e₀) = π₀.mk e₀
      simp
    exact (hall a).trans (hall b).symm
  · intro n
    refine ⟨fun a b ↦ ?_⟩
    have h1 := edgeTransport_π_map_of_homotopy (n := n) H e₀ a
    have h2 := edgeTransport_π_map_of_homotopy (n := n) H e₀ b
    rw [KanComplex.π.map_id] at h1 h2
    have hconst : ∀ c : KanComplex.π (n + 1) E e₀,
        KanComplex.π.map (const e₀ : E ⟶ E) rfl c = 1 := fun c ↦ by
      induction c with | mk p
      rw [KanComplex.π.map_mk, KanComplex.π.one_def]
      congr 1; ext1; simp
    rw [hconst a] at h1
    rw [hconst b] at h2
    exact h1.symm.trans h2

lemma bijective_π_of_isWeakHomotopyEquivalence {K L : SSet.{u}} [KanComplex K]
    [KanComplex L] (f : K ⟶ L) [IsWeakHomotopyEquivalence f] :
    Function.Bijective (mapπ₀ f) ∧
      ∀ (n : ℕ) (x : K _⦋0⦌),
        Function.Bijective (KanComplex.π.map (n := n + 1) f (y := f.app _ x) rfl) := by
  obtain ⟨g, ⟨H₁⟩, ⟨H₂⟩⟩ := (isWeakHomotopyEquivalence_iff_exists_homotopy_inverse f).1 ‹_›
  have hπ₀ : Function.Bijective (mapπ₀ f) := by
    refine Function.bijective_iff_has_inverse.2 ⟨mapπ₀ g, fun a ↦ ?_, fun b ↦ ?_⟩
    · rw [← mapπ₀_comp_apply, mapπ₀_eq_of_homotopy H₁, mapπ₀_id_apply]
    · rw [← mapπ₀_comp_apply, mapπ₀_eq_of_homotopy H₂, mapπ₀_id_apply]
  refine ⟨hπ₀, fun n x ↦ ?_⟩
  have h1 := edgeTransport_π_map_of_homotopy (n := n) H₁ x
  have hinj : Function.Injective (KanComplex.π.map (n := n + 1) f (y := f.app _ x) rfl) := by
    intro a b hab
    have ha := h1 a
    have hb := h1 b
    rw [KanComplex.π.map_id] at ha hb
    rw [← ha, ← hb]
    congr 1
    rw [← KanComplex.π.map_map (f := f) (g := g) (hy := rfl) (hz := rfl),
      ← KanComplex.π.map_map (f := f) (g := g) (hy := rfl) (hz := rfl), hab]
  have hsurj_gf : Function.Surjective
      (KanComplex.π.map (n := n + 1) f (x := g.app _ (f.app _ x))
        (y := f.app _ (g.app _ (f.app _ x))) rfl) := by
    let h2 := edgeTransport_π_map_of_homotopy (n := n) H₂ (f.app _ x)
    intro b
    let γ₂ : Δ[1] ⟶ L := lift (const (f.app _ x)) (𝟙 Δ[1]) ≫ H₂.h
    have hγ₂0 : stdSimplex.δ 1 ≫ γ₂ = const ((g ≫ f).app _ (f.app _ x)) := by
      have h1' : stdSimplex.δ 1 ≫ lift (const (f.app _ x)) (𝟙 Δ[1]) = const (f.app _ x) ≫ ι₀ := by
        ext : 1
        · rw [Category.assoc, lift_fst, comp_const, Category.assoc, ι₀_fst, Category.comp_id]
        · rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc, ι₀_snd, comp_const,
            stdSimplex.δ_one_eq_const]
      rw [← Category.assoc, h1', Category.assoc, H₂.h₀, const_comp]
    have hγ₂1 : stdSimplex.δ 0 ≫ γ₂ = const (f.app _ x) := by
      have h0' : stdSimplex.δ 0 ≫ lift (const (f.app _ x)) (𝟙 Δ[1]) = const (f.app _ x) ≫ ι₁ := by
        ext : 1
        · rw [Category.assoc, lift_fst, comp_const, Category.assoc, ι₁_fst, Category.comp_id]
        · rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc, ι₁_snd, comp_const,
            stdSimplex.δ_zero_eq_const]
      rw [← Category.assoc, h0', Category.assoc, H₂.h₁, const_comp]; rfl
    refine ⟨KanComplex.π.map g rfl (edgeTransport γ₂ hγ₂0 hγ₂1 b), ?_⟩
    apply (edgeTransport γ₂ hγ₂0 hγ₂1).injective
    have heq := h2 (edgeTransport γ₂ hγ₂0 hγ₂1 b)
    rw [KanComplex.π.map_id] at heq
    rw [← KanComplex.π.map_map (f := g) (g := f) (hy := rfl) (hz := rfl)] at heq
    exact heq
  let γ₁ : Δ[1] ⟶ K := lift (const x) (𝟙 Δ[1]) ≫ H₁.h
  have hγ₁0 : stdSimplex.δ 1 ≫ γ₁ = const ((f ≫ g).app _ x) := by
    have h1' : stdSimplex.δ 1 ≫ lift (const x) (𝟙 Δ[1]) = const x ≫ ι₀ := by
      ext : 1
      · rw [Category.assoc, lift_fst, comp_const, Category.assoc, ι₀_fst, Category.comp_id]
      · rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc, ι₀_snd, comp_const,
          stdSimplex.δ_one_eq_const]
    rw [← Category.assoc, h1', Category.assoc, H₁.h₀, const_comp]
  have hγ₁1 : stdSimplex.δ 0 ≫ γ₁ = const x := by
    have h0' : stdSimplex.δ 0 ≫ lift (const x) (𝟙 Δ[1]) = const x ≫ ι₁ := by
      ext : 1
      · rw [Category.assoc, lift_fst, comp_const, Category.assoc, ι₁_fst, Category.comp_id]
      · rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc, ι₁_snd, comp_const,
          stdSimplex.δ_zero_eq_const]
    rw [← Category.assoc, h0', Category.assoc, H₁.h₁, const_comp]; rfl
  refine ⟨hinj, fun b ↦ ?_⟩
  let eL := edgeTransport (n := n) (γ₁ ≫ f) (by rw [← Category.assoc, hγ₁0, const_comp])
    (by rw [← Category.assoc, hγ₁1, const_comp])
  obtain ⟨a₀, ha₀⟩ := hsurj_gf (eL.symm b)
  refine ⟨edgeTransport γ₁ hγ₁0 hγ₁1 a₀, ?_⟩
  rw [edgeTransport_natural f hγ₁0 hγ₁1 a₀]
  change eL (KanComplex.π.map f rfl a₀) = b
  rw [ha₀, eL.apply_symm_apply]

end EdgeTransport

/-! ### 4. Kan path fibration and singular fiber identification -/

section PathFibration

private lemma evalAt_pre_app {A C B : SSet.{u}} (f : A ⟶ C) (a : A _⦋0⦌) :
    (MonoidalClosed.pre f).app B ≫ evalAt a B = evalAt (f.app _ a) B := by
  rw [evalAt_eq, evalAt_eq, ← Category.assoc]
  have h1 : (MonoidalClosed.pre f).app B ≫ lift (const a) (𝟙 _) =
      lift (const a) (𝟙 _) ≫ A ◁ (MonoidalClosed.pre f).app B := by
    ext : 1 <;> simp
  rw [h1, Category.assoc, MonoidalClosed.id_tensor_pre_app_comp_ev f B, ← Category.assoc]
  congr 1
  ext : 1
  · simp [const_comp]
  · simp

private lemma fibration_lift_evalAt_zero_one (B : SSet.{u}) [KanComplex B] :
    Fibration (lift (evalAt (K := Δ[1]) (stdSimplex.obj₀Equiv.{u}.symm 0) B)
      (evalAt (K := Δ[1]) (stdSimplex.obj₀Equiv.{u}.symm 1) B) :
      (ihom Δ[1]).obj B ⟶ B ⊗ B) := by
  let w₀ : (∂Δ[1] : SSet.{u}) _⦋0⦌ :=
    ⟨stdSimplex.obj₀Equiv.{u}.symm 0, by
      change ¬ Function.Surjective _
      intro h; obtain ⟨t, ht⟩ := h 1; exact Fin.zero_ne_one ht⟩
  let w₁ : (∂Δ[1] : SSet.{u}) _⦋0⦌ :=
    ⟨stdSimplex.obj₀Equiv.{u}.symm 1, by
      change ¬ Function.Surjective _
      intro h; obtain ⟨t, ht⟩ := h 0; exact Fin.zero_ne_one ht.symm⟩
  let ψ : (ihom (∂Δ[1] : SSet.{u})).obj B ⟶ B ⊗ B := lift (evalAt w₀ B) (evalAt w₁ B)
  let φ : (∂Δ[1] : SSet.{u}) ⊗ (B ⊗ B) ⟶ B :=
    { app := fun m ↦ TypeCat.ofHom fun ⟨s, ⟨x, y⟩⟩ ↦
        if stdSimplex.asOrderHom s.val 0 = 0 then x else y
      naturality := fun m k θ ↦ by
        ext ⟨s, ⟨x, y⟩⟩
        change (if stdSimplex.asOrderHom ((Δ[1] : SSet.{u}).map θ s.val) 0 = 0 then
            B.map θ x else B.map θ y) =
          B.map θ (if stdSimplex.asOrderHom s.val 0 = 0 then x else y)
        rcases boundary_one_eq_zero_or_one s with h0 | h1
        · have h0' : stdSimplex.asOrderHom ((Δ[1] : SSet.{u}).map θ s.val) 0 = 0 := h0 _
          rw [minimal_ite_true_of h0', minimal_ite_true_of (h0 0)]
        · have h1' : stdSimplex.asOrderHom ((Δ[1] : SSet.{u}).map θ s.val) 0 = 1 := h1 _
          have hne' : stdSimplex.asOrderHom ((Δ[1] : SSet.{u}).map θ s.val) 0 ≠ 0 := by
            rw [h1']; decide
          have hne : stdSimplex.asOrderHom s.val 0 ≠ 0 := by rw [h1 0]; decide
          rw [minimal_ite_false_of hne', minimal_ite_false_of hne] }
  let ψInv : B ⊗ B ⟶ (ihom (∂Δ[1] : SSet.{u})).obj B := curry φ
  have hψ_right : ψInv ≫ ψ = 𝟙 (B ⊗ B) := by
    ext : 1
    · rw [Category.assoc, lift_fst, Category.id_comp, curry_evalAt]
      ext m ⟨x, y⟩; rfl
    · rw [Category.assoc, lift_snd, Category.id_comp, curry_evalAt]
      ext m ⟨x, y⟩; rfl
  have hψ_left : ψ ≫ ψInv = 𝟙 ((ihom (∂Δ[1] : SSet.{u})).obj B) := by
    rw [← curry_uncurry (ψ ≫ ψInv), ← curry_uncurry (𝟙 _)]
    congr 1
    rw [uncurry_natural_left, uncurry_curry, uncurry_id_eq_ev]
    ext m ⟨s, f⟩
    rcases boundary_one_eq_zero_or_one s with h0 | h1
    · have hs : s = (const w₀).app m f := Subtype.ext (minimal_stdSimplex_ext_asOrderHom h0)
      change (if stdSimplex.asOrderHom s.val 0 = 0 then
          (evalAt w₀ B).app m f else (evalAt w₁ B).app m f) =
        ((ihom.ev (∂Δ[1] : SSet.{u})).app B).app m (s, f)
      rw [minimal_ite_true_of (h0 0), hs, evalAt_eq]; rfl
    · have hs : s = (const w₁).app m f := Subtype.ext (minimal_stdSimplex_ext_asOrderHom h1)
      have hne : stdSimplex.asOrderHom s.val 0 ≠ 0 := by rw [h1 0]; decide
      change (if stdSimplex.asOrderHom s.val 0 = 0 then
          (evalAt w₀ B).app m f else (evalAt w₁ B).app m f) =
        ((ihom.ev (∂Δ[1] : SSet.{u})).app B).app m (s, f)
      rw [minimal_ite_false_of hne, hs, evalAt_eq]; rfl
  have : IsIso ψ := ⟨ψInv, hψ_left, hψ_right⟩
  have hfac : (MonoidalClosed.pre ∂Δ[1].ι).app B ≫ ψ =
      lift (evalAt (K := Δ[1]) (stdSimplex.obj₀Equiv.{u}.symm 0) B)
        (evalAt (K := Δ[1]) (stdSimplex.obj₀Equiv.{u}.symm 1) B) := by
    ext : 1
    · rw [Category.assoc, lift_fst, lift_fst, evalAt_pre_app]; rfl
    · rw [Category.assoc, lift_snd, lift_snd, evalAt_pre_app]; rfl
  rw [← hfac]
  exact ⟨MorphismProperty.comp_mem (fibrations SSet.{u}) _ _ (mem_fibrations _)
    (MorphismProperty.of_isIso (fibrations SSet.{u}) ψ)⟩

/-- The simplicial path space of `B` starting at `b₀`: the fiber of evaluation at `0` on
`(ihom Δ[1]).obj B`. -/
noncomputable def pathSpace (B : SSet.{u}) (b₀ : B _⦋0⦌) : SSet.{u} :=
  (fiber (evalAt (K := Δ[1]) (stdSimplex.obj₀Equiv.{u}.symm 0) B) b₀ : SSet.{u})

/-- Endpoint projection `pathSpace B b₀ ⟶ B` evaluating a path at `1`. -/
noncomputable def pathProj (B : SSet.{u}) (b₀ : B _⦋0⦌) : pathSpace B b₀ ⟶ B :=
  (fiber (evalAt (K := Δ[1]) (stdSimplex.obj₀Equiv.{u}.symm 0) B) b₀).ι ≫
    evalAt (K := Δ[1]) (stdSimplex.obj₀Equiv.{u}.symm 1) B

lemma fibration_pathProj (B : SSet.{u}) [KanComplex B] (b₀ : B _⦋0⦌) :
    Fibration (pathProj B b₀) := by
  dsimp only [pathSpace, pathProj]
  let ev₀ := evalAt (K := Δ[1]) (stdSimplex.obj₀Equiv.{u}.symm 0) B
  let ev₁ := evalAt (K := Δ[1]) (stdSimplex.obj₀Equiv.{u}.symm 1) B
  have hsq : IsPullback (fiber ev₀ b₀).ι ((fiber ev₀ b₀).ι ≫ ev₁) (lift ev₀ ev₁)
      (lift (const b₀) (𝟙 B)) := by
    refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk ?_
      (fun s ↦ Subcomplex.lift s.fst ((range_le_fiber_iff s.fst ev₀ b₀).2 (by
        have h := congrArg (· ≫ fst B B) s.condition
        simpa [Category.assoc] using h)))
      (fun s ↦ Subcomplex.lift_ι _ _)
      (fun s ↦ by
        rw [← Category.assoc, Subcomplex.lift_ι]
        have h := congrArg (· ≫ snd B B) s.condition
        simpa [Category.assoc] using h)
      (fun s m hm _ ↦ by
        rw [← cancel_mono (fiber ev₀ b₀).ι, Subcomplex.lift_ι, hm]))
    ext : 1
    · rw [Category.assoc, lift_fst, Category.assoc, Category.assoc, lift_fst, comp_const]
      exact (range_le_fiber_iff _ ev₀ b₀).1 (Subfunctor.range_ι _).le
    · rw [Category.assoc, lift_snd, Category.assoc, Category.assoc, lift_snd, Category.comp_id]
  have hf := fibration_lift_evalAt_zero_one B
  rw [SSet.modelCategoryQuillen.fibration_iff] at hf ⊢
  intro X Y i hi
  constructor
  intro t b sq
  have hsq' : CommSq (t ≫ (fiber ev₀ b₀).ι) i (lift ev₀ ev₁) (b ≫ lift (const b₀) (𝟙 B)) :=
    ⟨by rw [Category.assoc, hsq.w, ← Category.assoc, sq.w, Category.assoc]⟩
  have hlp := hf i hi
  have hl : hsq'.HasLift := hlp.sq_hasLift hsq'
  refine ⟨⟨⟨hsq.lift hl.exists_lift.some.l b
      (by simpa [Category.assoc] using hl.exists_lift.some.fac_right), ?_, ?_⟩⟩⟩
  · apply hsq.hom_ext
    · rw [Category.assoc, hsq.lift_fst, hl.exists_lift.some.fac_left]
    · rw [Category.assoc, hsq.lift_snd, sq.w]
  · exact hsq.lift_snd _ _ _

/-- Constant-path basepoint in `pathSpace B b₀` over `b₀`. -/
noncomputable def pathSpaceBase (B : SSet.{u}) (b₀ : B _⦋0⦌) :
    (pathSpace B b₀) _⦋0⦌ :=
  Subtype.mk ((constMaps Δ[1] B).app (op ⦋0⦌) b₀) (by
    rw [mem_fiber_iff]
    have h := minimal_hom_app_eq (constMaps_evalAt Δ[1] (stdSimplex.obj₀Equiv.{u}.symm 0) B) b₀
    have h' : (evalAt (K := Δ[1]) (stdSimplex.obj₀Equiv.{u}.symm 0) B).app (op ⦋0⦌)
        ((constMaps Δ[1] B).app (op ⦋0⦌) b₀) = b₀ := h
    rw [h']
    simp)

lemma pathProj_base (B : SSet.{u}) (b₀ : B _⦋0⦌) :
    (pathProj B b₀).app (op ⦋0⦌) (pathSpaceBase B b₀) = b₀ :=
  minimal_hom_app_eq (constMaps_evalAt Δ[1] (stdSimplex.obj₀Equiv.{u}.symm 1) B) b₀

/-- Canonical contracting homotopy of `pathSpace B b₀` onto `pathSpaceBase B b₀`. -/
noncomputable def pathSpaceContr (B : SSet.{u}) (b₀ : B _⦋0⦌) :
    { C : pathSpace B b₀ ⊗ Δ[1] ⟶ pathSpace B b₀ //
      ι₀ ≫ C = const (pathSpaceBase B b₀) ∧ ι₁ ≫ C = 𝟙 (pathSpace B b₀) } := by
  dsimp only [pathSpace]
  let minMap : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] :=
    { app := fun m ↦ TypeCat.ofHom fun ⟨a, b⟩ ↦
        stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
          ⟨fun j ↦ min (stdSimplex.asOrderHom a j) (stdSimplex.asOrderHom b j),
            fun i j hij ↦ min_le_min ((stdSimplex.asOrderHom a).monotone hij)
              ((stdSimplex.asOrderHom b).monotone hij)⟩)
      naturality := fun _ _ _ ↦ by
        ext ⟨a, b⟩
        exact minimal_stdSimplex_ext_asOrderHom fun _ ↦ rfl }
  let ev₀ := evalAt (K := Δ[1]) (stdSimplex.obj₀Equiv.{u}.symm 0) B
  let uncur : Δ[1] ⊗ ((ihom Δ[1]).obj B ⊗ Δ[1]) ⟶ B :=
    lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ minMap) (snd _ _ ≫ fst _ _) ≫ (ihom.ev Δ[1]).app B
  let cB : (ihom Δ[1]).obj B ⊗ Δ[1] ⟶ (ihom Δ[1]).obj B := curry uncur
  have hcB_ev₀ : cB ≫ ev₀ = fst _ _ ≫ ev₀ := by
    dsimp only [cB, ev₀]
    rw [curry_evalAt, evalAt_eq]
    dsimp only [uncur]
    rw [← Category.assoc, ← Category.assoc]
    congr 1
  have hrange : Subcomplex.range ((fiber ev₀ b₀).ι ▷ Δ[1] ≫ cB) ≤ fiber ev₀ b₀ := by
    rw [range_le_fiber_iff, Category.assoc, hcB_ev₀, whiskerRight_fst_assoc]
    have h0 : (fiber ev₀ b₀).ι ≫ ev₀ = const b₀ :=
      (range_le_fiber_iff _ ev₀ b₀).1 (Subfunctor.range_ι _).le
    rw [h0, comp_const]
  let C : (fiber ev₀ b₀ : SSet.{u}) ⊗ Δ[1] ⟶ (fiber ev₀ b₀ : SSet.{u}) :=
    Subcomplex.lift ((fiber ev₀ b₀).ι ▷ Δ[1] ≫ cB) hrange
  refine ⟨C, ?_, ?_⟩
  · rw [← cancel_mono (fiber ev₀ b₀).ι, Category.assoc, Subcomplex.lift_ι]
    change ι₀ ≫ (fiber ev₀ b₀).ι ▷ Δ[1] ≫ cB =
      (const (⟨(constMaps Δ[1] B).app (op ⦋0⦌) b₀, (pathSpaceBase B b₀).property⟩ :
        (fiber ev₀ b₀ : SSet.{u}) _⦋0⦌)) ≫ (fiber ev₀ b₀).ι
    rw [const_comp]
    suffices MonoidalClosed.uncurry (ι₀ ≫ (fiber ev₀ b₀).ι ▷ Δ[1] ≫ cB) =
        MonoidalClosed.uncurry (const ((constMaps Δ[1] B).app (op ⦋0⦌) b₀) :
          (fiber ev₀ b₀ : SSet.{u}) ⟶ (ihom Δ[1]).obj B) by
      simpa using congrArg MonoidalClosed.curry this
    rw [← Category.assoc, ι₀_comp, Category.assoc, uncurry_natural_left, uncurry_natural_left,
      uncurry_curry]
    have heq : Δ[1] ◁ (fiber ev₀ b₀).ι ≫ Δ[1] ◁ ι₀ ≫ uncur =
        snd Δ[1] (fiber ev₀ b₀ : SSet.{u}) ≫ const b₀ := by
      dsimp only [uncur]
      have hmin : (Δ[1] ◁ (fiber ev₀ b₀).ι ≫ Δ[1] ◁ ι₀) ≫
          lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ minMap) (snd _ _ ≫ fst _ _) =
          snd Δ[1] (fiber ev₀ b₀ : SSet.{u}) ≫ (fiber ev₀ b₀).ι ≫
            lift (const (stdSimplex.obj₀Equiv.{u}.symm 0)) (𝟙 _) := by
        ext : 1
        · ext m ⟨s, p⟩
          exact minimal_stdSimplex_ext_asOrderHom fun j ↦ by
            change min (stdSimplex.asOrderHom s j) (0 : Fin 2) = 0
            exact min_eq_right (Fin.zero_le _)
        · simp
      rw [← Category.assoc, ← Category.assoc, hmin, Category.assoc, Category.assoc, ← evalAt_eq]
      have h0 : (fiber ev₀ b₀).ι ≫ ev₀ = const b₀ :=
        (range_le_fiber_iff _ ev₀ b₀).1 (Subfunctor.range_ι _).le
      rw [h0]
    rw [heq]
    have hconst_r : MonoidalClosed.uncurry (const ((constMaps Δ[1] B).app _ b₀) :
        (fiber ev₀ b₀ : SSet.{u}) ⟶ (ihom Δ[1]).obj B) =
        snd Δ[1] (fiber ev₀ b₀ : SSet.{u}) ≫ const b₀ := by
      have h0 : (fiber ev₀ b₀).ι ≫ ev₀ = const b₀ :=
        (range_le_fiber_iff _ ev₀ b₀).1 (Subfunctor.range_ι _).le
      have hfac : (const ((constMaps Δ[1] B).app _ b₀) :
          (fiber ev₀ b₀ : SSet.{u}) ⟶ (ihom Δ[1]).obj B) =
          (fiber ev₀ b₀).ι ≫ ev₀ ≫ constMaps Δ[1] B := by
        rw [← Category.assoc, h0, const_comp]
      rw [hfac, evalAt_constMaps, uncurry_natural_left, uncurry_curry, whiskerLeft_snd_assoc, h0]
    exact hconst_r.symm
  · rw [← cancel_mono (fiber ev₀ b₀).ι, Category.assoc, Subcomplex.lift_ι, Category.id_comp]
    suffices MonoidalClosed.uncurry (ι₁ ≫ (fiber ev₀ b₀).ι ▷ Δ[1] ≫ cB) =
        MonoidalClosed.uncurry (fiber ev₀ b₀).ι by
      simpa using congrArg MonoidalClosed.curry this
    rw [← Category.assoc, ι₁_comp, Category.assoc, uncurry_natural_left, uncurry_natural_left,
      uncurry_curry]
    dsimp only [uncur]
    have hmin : (Δ[1] ◁ (fiber ev₀ b₀).ι ≫ Δ[1] ◁ ι₁) ≫
        lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ minMap) (snd _ _ ≫ fst _ _) =
        Δ[1] ◁ (fiber ev₀ b₀).ι := by
      ext : 1
      · ext m ⟨s, p⟩
        exact minimal_stdSimplex_ext_asOrderHom fun j ↦ by
          change min (stdSimplex.asOrderHom s j) (1 : Fin 2) = stdSimplex.asOrderHom s j
          exact min_eq_left (Fin.le_last _)
      · simp
    rw [← Category.assoc, ← Category.assoc, hmin, ← uncurry_id_eq_ev, ← uncurry_natural_left,
      Category.comp_id]

/-- Given a simplicial contraction `C : M ⊗ Δ[1] ⟶ M` onto `m₀`, the singular simplicial set
`TopCat.toSSet.obj |M|` is also simplicially contractible onto `η m₀`. -/
noncomputable def singToTopContr {M : SSet.{u}} {m₀ : M _⦋0⦌}
    (C : M ⊗ Δ[1] ⟶ M) (hC₀ : ι₀ ≫ C = const m₀) (hC₁ : ι₁ ≫ C = 𝟙 M) :
    { CS : TopCat.toSSet.obj |M| ⊗ Δ[1] ⟶ TopCat.toSSet.obj |M| //
      ι₀ ≫ CS = const (TopCat.toSSetObj₀Equiv.symm (toTopPoint m₀)) ∧
      ι₁ ≫ CS = 𝟙 (TopCat.toSSet.obj |M|) } := by
  let Htop : C(|M| × StdSimplex ℝ (Fin 2), |M|) :=
    (toTop.map C).hom.comp
      ⟨(toTopProdStdSimplexHomeo M 1).symm, (toTopProdStdSimplexHomeo M 1).symm.continuous⟩
  have h1pt : ∀ j : Fin 2,
      ⦋1⦌.toTopHomeo (toTopPoint (stdSimplex.obj₀Equiv.{u}.symm j)) = StdSimplex.single j := by
    intro j
    rw [← toTopObjMk_zero _ (StdSimplex.single 0)]
    have hmap : stdSimplex.obj₀Equiv.{u}.symm j =
        (Δ[1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op
          (stdSimplex.objEquiv.{u}.symm (𝟙 ⦋1⦌)) := by
      apply stdSimplex.objEquiv.injective; ext t; fin_cases t; rfl
    have hid1 : yonedaEquiv.symm (stdSimplex.objEquiv.{u}.symm (𝟙 ⦋1⦌)) =
        𝟙 (Δ[1] : SSet.{u}) := by
      apply yonedaEquiv.injective; rw [Equiv.apply_symm_apply]; rfl
    have htop := toTop_map_yonedaEquiv_symm_toTopHomeo_symm
      (stdSimplex.objEquiv.{u}.symm (𝟙 ⦋1⦌)) (StdSimplex.single j)
    rw [hid1, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply] at htop
    rw [hmap, toTopObjMk_map, StdSimplex.map_single]
    change ⦋1⦌.toTopHomeo (toTopObjMk _ (StdSimplex.single j)) = _
    rw [← htop, Homeomorph.apply_symm_apply]
  have hH0 : ∀ z : |M|, Htop (z, StdSimplex.single 0) = toTopPoint m₀ := by
    intro z
    have hpair : (toTopProdStdSimplexHomeo M 1).symm (z, StdSimplex.single 0) =
        toTop.map ι₀ z := by
      apply (toTopProdStdSimplexHomeo M 1).injective
      rw [Homeomorph.apply_symm_apply]
      ext1
      · symm
        rw [toTopProdStdSimplexHomeo_fst, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
          ι₀_fst, CategoryTheory.Functor.map_id]; rfl
      · symm
        rw [toTopProdStdSimplexHomeo_snd, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
          ι₀_snd, toTop_map_const, TopCat.const_apply, h1pt 0]
    change toTop.map C ((toTopProdStdSimplexHomeo M 1).symm (z, StdSimplex.single 0)) =
      toTopPoint m₀
    rw [hpair, ← ConcreteCategory.comp_apply, ← Functor.map_comp, hC₀, toTop_map_const,
      TopCat.const_apply]
  have hH1 : ∀ z : |M|, Htop (z, StdSimplex.single 1) = z := by
    intro z
    have hpair : (toTopProdStdSimplexHomeo M 1).symm (z, StdSimplex.single 1) =
        toTop.map ι₁ z := by
      apply (toTopProdStdSimplexHomeo M 1).injective
      rw [Homeomorph.apply_symm_apply]
      ext1
      · symm
        rw [toTopProdStdSimplexHomeo_fst, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
          ι₁_fst, CategoryTheory.Functor.map_id]; rfl
      · symm
        rw [toTopProdStdSimplexHomeo_snd, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
          ι₁_snd, toTop_map_const, TopCat.const_apply, h1pt 1]
    change toTop.map C ((toTopProdStdSimplexHomeo M 1).symm (z, StdSimplex.single 1)) = z
    rw [hpair, ← ConcreteCategory.comp_apply, ← Functor.map_comp, hC₁,
      CategoryTheory.Functor.map_id]; rfl
  let CS : TopCat.toSSet.obj |M| ⊗ Δ[1] ⟶ TopCat.toSSet.obj |M| :=
    { app := fun m ↦ TypeCat.ofHom fun ⟨σ, u⟩ ↦
        ((|M| : TopCat.{u}).toSSetObjEquiv m).symm
          (Htop.comp (((|M| : TopCat.{u}).toSSetObjEquiv m σ).prodMk
            ⟨StdSimplex.map (stdSimplex.asOrderHom u), StdSimplex.continuous_map ℝ _⟩))
      naturality := fun m k θ ↦ by
        ext ⟨σ, u⟩
        apply ((|M| : TopCat.{u}).toSSetObjEquiv k).injective
        ext w
        change Htop ((|M| : TopCat.{u}).toSSetObjEquiv k
            ((TopCat.toSSet.obj |M|).map θ σ) w,
          StdSimplex.map (stdSimplex.asOrderHom ((Δ[1] : SSet.{u}).map θ u)) w) =
          Htop ((|M| : TopCat.{u}).toSSetObjEquiv m σ (StdSimplex.map θ.unop.toOrderHom w),
            StdSimplex.map (stdSimplex.asOrderHom u) (StdSimplex.map θ.unop.toOrderHom w))
        congr 1
        rw [StdSimplex.map_map]; rfl }
  refine ⟨CS, ?_, ?_⟩
  · ext m σ
    apply ((|M| : TopCat.{u}).toSSetObjEquiv m).injective
    ext w
    change Htop ((|M| : TopCat.{u}).toSSetObjEquiv m σ w,
      StdSimplex.map (stdSimplex.asOrderHom ((const (stdSimplex.obj₀Equiv.{u}.symm 0)).app m σ))
        w) = toTopPoint m₀
    have hmap : StdSimplex.map (stdSimplex.asOrderHom
        ((const (stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 2)) :
          TopCat.toSSet.obj |M| ⟶ Δ[1]).app m σ)) w = StdSimplex.single 0 := by
      have hfn : ⇑(stdSimplex.asOrderHom ((const (stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 2)) :
          TopCat.toSSet.obj |M| ⟶ Δ[1]).app m σ)) = fun _ ↦ (0 : Fin 2) := rfl
      rw [hfn]
      ext i
      rw [StdSimplex.weights_map_apply, StdSimplex.weights_single]
      fin_cases i
      · simp [StdSimplex.total_of_fintype]
      · simp
    rw [hmap, hH0]
  · ext m σ
    apply ((|M| : TopCat.{u}).toSSetObjEquiv m).injective
    ext w
    change Htop ((|M| : TopCat.{u}).toSSetObjEquiv m σ w,
      StdSimplex.map (stdSimplex.asOrderHom ((const (stdSimplex.obj₀Equiv.{u}.symm 1)).app m σ))
        w) = (|M| : TopCat.{u}).toSSetObjEquiv m σ w
    have hmap : StdSimplex.map (stdSimplex.asOrderHom
        ((const (stdSimplex.obj₀Equiv.{u}.symm (1 : Fin 2)) :
          TopCat.toSSet.obj |M| ⟶ Δ[1]).app m σ)) w = StdSimplex.single 1 := by
      have hfn : ⇑(stdSimplex.asOrderHom ((const (stdSimplex.obj₀Equiv.{u}.symm (1 : Fin 2)) :
          TopCat.toSSet.obj |M| ⟶ Δ[1]).app m σ)) = fun _ ↦ (1 : Fin 2) := rfl
      rw [hfn]
      ext i
      rw [StdSimplex.weights_map_apply, StdSimplex.weights_single]
      fin_cases i
      · simp
      · simp [StdSimplex.total_of_fintype]
    rw [hmap, hH1]

/-- For any morphism `p : M ⟶ B` and vertex `b₀ : B _⦋0⦌`, the singular simplicial set of
`|fiber p b₀|` is naturally isomorphic to the simplicial fiber of `TopCat.toSSet.map (toTop.map p)`
over `η b₀`. -/
noncomputable def toSSetToTopFiberIso {M B : SSet.{u}} (p : M ⟶ B) (b₀ : B _⦋0⦌) :
    TopCat.toSSet.obj |(fiber p b₀ : SSet.{u})| ≅
      (fiber (TopCat.toSSet.map (toTop.map p))
        (TopCat.toSSetObj₀Equiv.symm (toTopPoint b₀)) : SSet.{u}) := by
  let F := (fiber p b₀ : SSet.{u})
  let b₀S := TopCat.toSSetObj₀Equiv.symm (toTopPoint b₀)
  let FS := (fiber (TopCat.toSSet.map (toTop.map p)) b₀S : SSet.{u})
  have hpi : ∀ y : |F|, toTop.map p (toTop.map (fiber p b₀).ι y) = toTopPoint b₀ := by
    intro y
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    have hconst : (fiber p b₀).ι ≫ p = const b₀ :=
      (range_le_fiber_iff _ p b₀).1 (Subfunctor.range_ι _).le
    rw [hconst, toTop_map_const, TopCat.const_apply]
  have hhom_range : Subcomplex.range (TopCat.toSSet.map (toTop.map (fiber p b₀).ι)) ≤
      fiber (TopCat.toSSet.map (toTop.map p)) b₀S := by
    rw [range_le_fiber_iff]
    ext m σ
    apply ((|B| : TopCat.{u}).toSSetObjEquiv m).injective
    ext w
    exact hpi ((|F| : TopCat.{u}).toSSetObjEquiv m σ w)
  let toF : TopCat.toSSet.obj |F| ⟶ FS := Subcomplex.lift _ hhom_range
  let homeo := toTopFiberHomeo p b₀
  have hfib_mem : ∀ (m : SimplexCategoryᵒᵖ) (σ : FS.obj m)
      (w : StdSimplex ℝ (Fin (m.unop.len + 1))),
      toTop.map p ((|M| : TopCat.{u}).toSSetObjEquiv m σ.val w) = toTopPoint b₀ := fun m σ w ↦ by
    have hmem : (TopCat.toSSet.map (toTop.map p)).app m σ.val =
        (TopCat.toSSet.obj |B|).map (SimplexCategory.const m.unop ⦋0⦌ 0).op b₀S :=
      (mem_fiber_iff _ _ _).1 σ.property
    have hval := congrArg (fun τ ↦ (|B| : TopCat.{u}).toSSetObjEquiv m τ w) hmem
    have hmap := congrArg (fun f : C(_, _) ↦ f w)
      (TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app (toTop.map p) σ.val)
    have hrhs : (|B| : TopCat.{u}).toSSetObjEquiv m
        ((TopCat.toSSet.obj |B|).map (SimplexCategory.const m.unop ⦋0⦌ 0).op b₀S) w =
        toTopPoint b₀ := rfl
    exact hmap.symm.trans (hval.trans hrhs)
  let invF : FS ⟶ TopCat.toSSet.obj |F| :=
    { app := fun m ↦ TypeCat.ofHom fun σ ↦
        ((|F| : TopCat.{u}).toSSetObjEquiv m).symm
          ((⟨homeo.symm, homeo.symm.continuous⟩ : C(_, _)).comp
            ⟨fun w ↦ ⟨(|M| : TopCat.{u}).toSSetObjEquiv m σ.val w, hfib_mem m σ w⟩,
            Continuous.subtype_mk (((|M| : TopCat.{u}).toSSetObjEquiv m σ.val).continuous) _⟩)
      naturality := fun m k θ ↦ by
        ext σ
        apply ((|F| : TopCat.{u}).toSSetObjEquiv k).injective
        ext w
        rfl }
  refine { hom := toF, inv := invF, hom_inv_id := ?_, inv_hom_id := ?_ }
  · ext m σ
    apply ((|F| : TopCat.{u}).toSSetObjEquiv m).injective
    ext w
    apply toTop_map_ι_injective (fiber p b₀)
    have h1 := toTopFiberHomeo_apply_coe p b₀
      (homeo.symm ⟨toTop.map (fiber p b₀).ι ((|F| : TopCat.{u}).toSSetObjEquiv m σ w),
        hpi _⟩)
    rw [Homeomorph.apply_symm_apply] at h1
    exact h1.symm
  · rw [← cancel_mono (fiber (TopCat.toSSet.map (toTop.map p)) b₀S).ι, Category.assoc,
      Subcomplex.lift_ι, Category.id_comp]
    ext m σ
    apply ((|M| : TopCat.{u}).toSSetObjEquiv m).injective
    ext w
    change (|M| : TopCat.{u}).toSSetObjEquiv m
      ((TopCat.toSSet.map (toTop.map (fiber p b₀).ι)).app m (invF.app m σ)) w =
      (|M| : TopCat.{u}).toSSetObjEquiv m σ.val w
    rw [TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app, ContinuousMap.comp_apply]
    change toTop.map (fiber p b₀).ι
        (homeo.symm ⟨(|M| : TopCat.{u}).toSSetObjEquiv m σ.val w, hfib_mem m σ w⟩) =
      (|M| : TopCat.{u}).toSSetObjEquiv m σ.val w
    rw [← toTopFiberHomeo_apply_coe p b₀, Homeomorph.apply_symm_apply]

lemma toSSetToTopFiberIso_hom_ι {M B : SSet.{u}} (p : M ⟶ B) (b₀ : B _⦋0⦌) :
    (toSSetToTopFiberIso p b₀).hom ≫
        (fiber (TopCat.toSSet.map (toTop.map p))
          (TopCat.toSSetObj₀Equiv.symm (toTopPoint b₀))).ι =
      TopCat.toSSet.map (toTop.map (fiber p b₀).ι) := by
  dsimp only [toSSetToTopFiberIso]
  exact Subcomplex.lift_ι _ _

end PathFibration

end SSet
