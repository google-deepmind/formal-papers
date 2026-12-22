module

public import PaperLib.CategoryTheory.HigherToposAlgebra.BoorsTwoSegal.RealizationConn

import TauCeti.AlgebraicTopology.Homotopy.SingularSet
import TauCeti.AlgebraicTopology.SimplicialSet.Horn
import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence

/-!
# Geometric Realization / Singular Set Adjunction Weak Equivalences

This module establishes the two fundamental unit and counit weak-equivalence theorems for the
Kan–Quillen adjunction `toTop ⊣ TopCat.toSSet`:

1. `SSet.isWeakHomotopyEquivalence_sSetTopAdj_unit`: for every Kan complex `K : SSet.{u}`, the
   unit `sSetTopAdj.unit.app K : K ⟶ TopCat.toSSet.obj |K|` is a simplicial weak homotopy
   equivalence.
2. `SSet.isWeakHomotopyEquivalence_of_toSSet_map`: if `TopCat.toSSet.map f` is a simplicial weak
   homotopy equivalence, then `f` is a topological weak homotopy equivalence.
3. `SSet.isWeakHomotopyEquivalence_sSetTopAdj_counit`: for every topological space
   `Y : TopCat.{u}`, the counit `(sSetTopAdj.counit.app Y).hom : |TopCat.toSSet.obj Y| → Y` is a
   topological weak homotopy equivalence.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  HomotopicalAlgebra Opposite Convexity
open scoped Simplicial

namespace SSet

open modelCategoryQuillen

/-! ### 1. Natural simplicial connecting bijections -/

section ConnectingBijections

private lemma yonedaEquiv_const_zero {X : SSet.{u}} (x : X _⦋0⦌) :
    yonedaEquiv (const x : Δ[0] ⟶ X) = x := by
  change X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x
  rw [show (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌) from
    congrArg Quiver.Hom.op (Subsingleton.elim _ (𝟙 ⦋0⦌))]
  simp

private lemma fin_val_zero {m : ℕ} [NeZero m] : (0 : Fin m).val = 0 := Nat.zero_mod m
private lemma fin_val_one_of_lt {m : ℕ} [NeZero m] (h : 1 < m) : (1 : Fin m).val = 1 :=
  Nat.mod_eq_of_lt h
private lemma fin_val_two_of_lt {m : ℕ} [NeZero m] (h : 2 < m) : (2 : Fin m).val = 2 :=
  Nat.mod_eq_of_lt h
private lemma fin_val_castPred {m : ℕ} (i : Fin (m + 1)) (h : i ≠ Fin.last m) :
    (i.castPred h).val = i.val := rfl
private lemma fin_ne_of_val {m : ℕ} {a b : Fin m} (h : a.val ≠ b.val) : a ≠ b :=
  fun hab ↦ h (congrArg Fin.val hab)
private lemma fin_zero_ne_one {m : ℕ} [NeZero m] (h : 1 < m) : (0 : Fin m) ≠ 1 :=
  fin_ne_of_val (by rw [fin_val_zero, fin_val_one_of_lt h]; omega)
private lemma fin_one_ne_zero {m : ℕ} [NeZero m] (h : 1 < m) : (1 : Fin m) ≠ 0 :=
  (fin_zero_ne_one h).symm
private lemma fin_zero_ne_two {m : ℕ} [NeZero m] (h : 2 < m) : (0 : Fin m) ≠ 2 :=
  fin_ne_of_val (by rw [fin_val_zero, fin_val_two_of_lt h]; omega)
private lemma fin_two_ne_zero {m : ℕ} [NeZero m] (h : 2 < m) : (2 : Fin m) ≠ 0 :=
  (fin_zero_ne_two h).symm
private lemma fin_two_ne_one {m : ℕ} [NeZero m] (h : 2 < m) : (2 : Fin m) ≠ 1 :=
  fin_ne_of_val (by rw [fin_val_two_of_lt h, fin_val_one_of_lt (by omega)]; omega)
private lemma fin_one_ne_two {m : ℕ} [NeZero m] (h : 2 < m) : (1 : Fin m) ≠ 2 :=
  (fin_two_ne_one h).symm
private lemma fin_val_ne_one {m : ℕ} [NeZero m] {j : Fin m} (h : 1 < m) (hj : j ≠ 1) :
    j.val ≠ 1 := fun hv ↦ hj (Fin.ext (hv.trans (fin_val_one_of_lt h).symm))
private lemma fin_val_ne_two {m : ℕ} [NeZero m] {j : Fin m} (h : 2 < m) (hj : j ≠ 2) :
    j.val ≠ 2 := fun hv ↦ hj (Fin.ext (hv.trans (fin_val_two_of_lt h).symm))
private lemma fin_ne_one_of_val {m : ℕ} [NeZero m] {j : Fin m} (h : 1 < m) (hv : j.val ≠ 1) :
    j ≠ 1 := fun hj ↦ hv ((congrArg Fin.val hj).trans (fin_val_one_of_lt h))
private lemma fin_ne_two_of_val {m : ℕ} [NeZero m] {j : Fin m} (h : 2 < m) (hv : j.val ≠ 2) :
    j ≠ 2 := fun hj ↦ hv ((congrArg Fin.val hj).trans (fin_val_two_of_lt h))

private lemma fin_val_succAbove {m : ℕ} (p : Fin (m + 1)) (i : Fin m) :
    (p.succAbove i).val = if i.val < p.val then i.val else i.val + 1 := by
  by_cases h : i.val < p.val
  · simp only [h, ↓reduceIte, Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.2 h), Fin.val_castSucc]
  · simp only [h, ↓reduceIte,
      Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.2 (Nat.le_of_not_lt h)), Fin.val_succ]

private lemma stdSimplex_δ_comp_δ_le {m : ℕ} (i j : Fin (m + 2)) (hij : i ≤ j) :
    stdSimplex.δ i ≫ stdSimplex.δ j.succ = stdSimplex.δ j ≫ stdSimplex.δ i.castSucc := by
  change SSet.stdSimplex.map (SimplexCategory.δ i) ≫
      SSet.stdSimplex.map (SimplexCategory.δ j.succ) =
    SSet.stdSimplex.map (SimplexCategory.δ j) ≫
      SSet.stdSimplex.map (SimplexCategory.δ i.castSucc)
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg SSet.stdSimplex.map (SimplexCategory.δ_comp_δ hij)

private lemma kanComplex_nonempty_edge_of_π₀_eq {K : SSet.{u}} [KanComplex K] {x y : K _⦋0⦌}
    (h : π₀.mk x = π₀.mk y) : Nonempty (K.Edge x y) := by
  have heqv : Relation.EqvGen (π₀Rel (X := K)) x y := (π₀.mk_eq_mk_iff x y).1 h
  clear h
  induction heqv with
  | rel a b hab => exact hab
  | refl a => exact ⟨Edge.id a⟩
  | symm a b _ ih =>
    obtain ⟨e⟩ := ih
    let f : ∀ (j : Fin 3), j ≠ 0 → (Δ[1] ⟶ K) := fun j _ ↦
      if j = 1 then const a else yonedaEquiv.symm e.edge
    have hf : horn.IsCompatible f := by
      rw [horn.isCompatible_iff]
      intro j k hj hk hjk
      fin_cases j <;> fin_cases k <;>
        (try exact absurd rfl hj) <;> (try exact absurd rfl hk) <;>
        (try exact absurd hjk (by decide))
      change stdSimplex.δ 1 ≫ f 1 (by decide) = stdSimplex.δ 1 ≫ f 2 (by decide)
      simp only [f, ↓reduceIte, Fin.reduceEq]
      rw [comp_const, stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq, yonedaEquiv_symm_zero]
    obtain ⟨σ, hσ⟩ := (KanComplex.iff.1 inferInstance) f hf
    refine ⟨Edge.mk (yonedaEquiv (stdSimplex.δ 0 ≫ σ)) ?_ ?_⟩
    · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
        show stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
          stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) from
            (stdSimplex_δ_comp_δ_le (0 : Fin 2) 1 (by decide)).symm,
        Category.assoc, hσ 2 (by decide)]
      simp only [f, Fin.reduceEq, ↓reduceIte, stdSimplex.yonedaEquiv_δ_comp,
        Equiv.apply_symm_apply, e.tgt_eq]
    · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
        show stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
          stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) from
            (stdSimplex_δ_comp_δ_le (0 : Fin 2) 0 le_rfl).symm,
        Category.assoc, hσ 1 (by decide)]
      simp only [f, ↓reduceIte, comp_const, yonedaEquiv_const_zero]
  | trans a b c _ _ ih₁ ih₂ =>
    obtain ⟨e₁⟩ := ih₁
    obtain ⟨e₂⟩ := ih₂
    let f : ∀ (j : Fin 3), j ≠ 1 → (Δ[1] ⟶ K) := fun j _ ↦
      if j = 2 then yonedaEquiv.symm e₁.edge else yonedaEquiv.symm e₂.edge
    have hf : horn.IsCompatible f := by
      rw [horn.isCompatible_iff]
      intro j k hj hk hjk
      fin_cases j <;> fin_cases k <;>
        (try exact absurd rfl hj) <;> (try exact absurd rfl hk) <;>
        (try exact absurd hjk (by decide))
      change stdSimplex.δ 1 ≫ f 0 (by decide) = stdSimplex.δ 0 ≫ f 2 (by decide)
      simp only [f, Fin.reduceEq, ↓reduceIte]
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm,
        e₁.tgt_eq, e₂.src_eq]
    obtain ⟨σ, hσ⟩ := (KanComplex.iff.1 inferInstance) f hf
    refine ⟨Edge.mk (yonedaEquiv (stdSimplex.δ 1 ≫ σ)) ?_ ?_⟩
    · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
        show stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
          stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) from
            (stdSimplex_δ_comp_δ_le (1 : Fin 2) 1 le_rfl).symm,
        Category.assoc, hσ 2 (by decide)]
      simp only [f, ↓reduceIte, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, e₁.src_eq]
    · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
        show stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
          stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) from
            stdSimplex_δ_comp_δ_le (0 : Fin 2) 0 le_rfl,
        Category.assoc, hσ 0 (by decide)]
      simp only [f, Fin.reduceEq, ↓reduceIte, stdSimplex.yonedaEquiv_δ_comp,
        Equiv.apply_symm_apply, e₂.tgt_eq]

private lemma exists_lift_ptSimplex_zero {E B : SSet.{u}} (q : E ⟶ B) [Fibration q]
    (e₀ : E _⦋0⦌) (α : B.PtSimplex 1 (q.app (op ⦋0⦌) e₀)) :
    ∃ σ : Δ[1] ⟶ E, stdSimplex.δ 1 ≫ σ = const e₀ ∧ σ ≫ q = α.map := by
  have hlift := (SSet.hasLiftingProperty_horn_ι_iff q (0 : Fin 2)).1
    ((modelCategoryQuillen.rlp_J_iff q).1
      ((SSet.modelCategoryQuillen.fibration_iff q).1 inferInstance) 0 0)
  obtain ⟨σ, hσ1, hσq⟩ := hlift (fun _ _ ↦ const e₀) (by simp) α.map (fun j hj ↦ by
    fin_cases j
    · exact absurd rfl hj
    · change const e₀ ≫ q = stdSimplex.δ 1 ≫ α.map
      rw [α.δ_map 1, const_comp])
  exact ⟨σ, hσ1 1 (by decide), hσq⟩

private lemma conn0_wellDefined {E B : SSet.{u}} (q : E ⟶ B) [Fibration q]
    (e₀ : E _⦋0⦌) {α α' : B.PtSimplex 1 (q.app (op ⦋0⦌) e₀)} (hrel : α.RelStruct₀ α')
    {σ σ' : Δ[1] ⟶ E} (hσ1 : stdSimplex.δ 1 ≫ σ = const e₀) (hσq : σ ≫ q = α.map)
    (hσ'1 : stdSimplex.δ 1 ≫ σ' = const e₀) (hσ'q : σ' ≫ q = α'.map) :
    π₀.mk (X := (fiber q (q.app (op ⦋0⦌) e₀) : SSet.{u})) (⟨E.δ 0 (yonedaEquiv σ), by
      rw [mem_fiber_iff, ← stdSimplex.yonedaEquiv_δ_comp, ← yonedaEquiv_comp, Category.assoc,
        hσq, α.δ_map 0, yonedaEquiv_const_zero]
      simp⟩ : (fiber q (q.app (op ⦋0⦌) e₀) : SSet.{u}) _⦋0⦌) =
    π₀.mk (X := (fiber q (q.app (op ⦋0⦌) e₀) : SSet.{u})) (⟨E.δ 0 (yonedaEquiv σ'), by
      rw [mem_fiber_iff, ← stdSimplex.yonedaEquiv_δ_comp, ← yonedaEquiv_comp, Category.assoc,
        hσ'q, α'.δ_map 0, yonedaEquiv_const_zero]
      simp⟩ : (fiber q (q.app (op ⦋0⦌) e₀) : SSet.{u}) _⦋0⦌) := by
  let b₀ := q.app (op ⦋0⦌) e₀
  let F := (fiber q b₀ : SSet.{u})
  have hlift2 := (SSet.hasLiftingProperty_horn_ι_iff q (0 : Fin 3)).1
    ((modelCategoryQuillen.rlp_J_iff q).1
      ((SSet.modelCategoryQuillen.fibration_iff q).1 inferInstance) 1 0)
  let f₁ : ∀ (j : Fin 3), j ≠ 0 → (Δ[1] ⟶ E) := fun j _ ↦ if j = 1 then σ' else const e₀
  have hf₁ : horn.IsCompatible f₁ := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    fin_cases j <;> fin_cases k <;>
      (try exact absurd rfl hj) <;> (try exact absurd rfl hk) <;>
      (try exact absurd hjk (by decide))
    change stdSimplex.δ 1 ≫ f₁ 1 (by decide) = stdSimplex.δ 1 ≫ f₁ 2 (by decide)
    simp only [f₁, ↓reduceIte, Fin.reduceEq, comp_const, hσ'1]
  obtain ⟨Φ, hΦ_face, hΦ_q⟩ := hlift2 f₁ hf₁ hrel.map (fun j hj ↦ by
    fin_cases j
    · exact absurd rfl hj
    · change f₁ 1 (by decide) ≫ q = stdSimplex.δ 1 ≫ hrel.map
      simp only [f₁, ↓reduceIte, hσ'q]; exact hrel.δ_succ_map.symm
    · change f₁ 2 (by decide) ≫ q = stdSimplex.δ 2 ≫ hrel.map
      simp only [f₁, Fin.reduceEq, ↓reduceIte, const_comp]
      exact (hrel.δ_map_of_gt 2 (by decide)).symm)
  let σ'' : Δ[1] ⟶ E := stdSimplex.δ 0 ≫ Φ
  have hσ''q : σ'' ≫ q = α.map := by
    rw [Category.assoc, hΦ_q]; exact hrel.δ_castSucc_map
  have hσ''1 : stdSimplex.δ 1 ≫ σ'' = const e₀ := by
    rw [← Category.assoc,
      show stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) from
          (stdSimplex_δ_comp_δ_le (0 : Fin 2) 1 (by decide)).symm,
      Category.assoc, hΦ_face 2 (by decide)]
    simp [f₁]
  have hσ''0 : stdSimplex.δ 0 ≫ σ'' = stdSimplex.δ 0 ≫ σ' := by
    rw [← Category.assoc,
      show stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) from
          (stdSimplex_δ_comp_δ_le (0 : Fin 2) 0 le_rfl).symm,
      Category.assoc, hΦ_face 1 (by decide)]
    simp [f₁]
  let f₂ : ∀ (j : Fin 3), j ≠ 0 → (Δ[1] ⟶ E) := fun j _ ↦ if j = 1 then σ'' else σ
  have hf₂ : horn.IsCompatible f₂ := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    fin_cases j <;> fin_cases k <;>
      (try exact absurd rfl hj) <;> (try exact absurd rfl hk) <;>
      (try exact absurd hjk (by decide))
    change stdSimplex.δ 1 ≫ f₂ 1 (by decide) = stdSimplex.δ 1 ≫ f₂ 2 (by decide)
    simp only [f₂, ↓reduceIte, Fin.reduceEq, hσ1, hσ''1]
  have hδ1σ1 : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
    apply yonedaEquiv.injective; ext t; fin_cases t <;> rfl
  have hδ2σ1 : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
    apply yonedaEquiv.injective; ext t; fin_cases t <;> rfl
  have hδ0σ1 : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
      const (stdSimplex.obj₀Equiv.{u}.symm 1) := by
    apply yonedaEquiv.injective; ext t; fin_cases t <;> rfl
  have hδ0_c1 : (const (stdSimplex.obj₀Equiv.{u}.symm 1) : Δ[1] ⟶ Δ[1]) =
      (const (stdSimplex.obj₀Equiv.{u}.symm 0) : Δ[1] ⟶ Δ[0]) ≫ stdSimplex.δ 0 := by
    apply yonedaEquiv.injective; ext t; fin_cases t <;> rfl
  obtain ⟨Ψ, hΨ_face, hΨ_q⟩ := hlift2 f₂ hf₂ (stdSimplex.σ 1 ≫ α.map) (fun j hj ↦ by
    fin_cases j
    · exact absurd rfl hj
    · change f₂ 1 (by decide) ≫ q = stdSimplex.δ 1 ≫ stdSimplex.σ 1 ≫ α.map
      simp only [f₂, ↓reduceIte, hσ''q, ← Category.assoc, hδ1σ1, Category.id_comp]
    · change f₂ 2 (by decide) ≫ q = stdSimplex.δ 2 ≫ stdSimplex.σ 1 ≫ α.map
      simp only [f₂, Fin.reduceEq, ↓reduceIte, hσq, ← Category.assoc, hδ2σ1, Category.id_comp])
  have he_fib : (stdSimplex.δ 0 ≫ Ψ) ≫ q = const b₀ := by
    rw [Category.assoc, hΨ_q, ← Category.assoc, hδ0σ1, hδ0_c1, Category.assoc, α.δ_map 0,
      comp_const]
  let eF : Δ[1] ⟶ F := Subcomplex.lift (stdSimplex.δ 0 ≫ Ψ) ((range_le_fiber_iff _ q b₀).2 he_fib)
  have he_src : E.δ 1 (yonedaEquiv (stdSimplex.δ 0 ≫ Ψ)) = E.δ 0 (yonedaEquiv σ) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
      show stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) from
          (stdSimplex_δ_comp_δ_le (0 : Fin 2) 1 (by decide)).symm,
      Category.assoc, hΨ_face 2 (by decide)]
    simp [f₂, stdSimplex.yonedaEquiv_δ_comp]
  have he_tgt : E.δ 0 (yonedaEquiv (stdSimplex.δ 0 ≫ Ψ)) = E.δ 0 (yonedaEquiv σ') := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
      show stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) from
          (stdSimplex_δ_comp_δ_le (0 : Fin 2) 0 le_rfl).symm,
      Category.assoc, hΨ_face 1 (by decide)]
    simp only [f₂, ↓reduceIte]
    rw [hσ''0, stdSimplex.yonedaEquiv_δ_comp]
  refine (π₀.mk_eq_mk_iff _ _).2 (Relation.EqvGen.rel _ _ ⟨Edge.mk (yonedaEquiv eF) ?_ ?_⟩)
  · exact Subtype.ext (by
      change E.δ 1 (yonedaEquiv (eF ≫ (fiber q b₀).ι)) = _
      rw [Subcomplex.lift_ι]; exact he_src)
  · exact Subtype.ext (by
      change E.δ 0 (yonedaEquiv (eF ≫ (fiber q b₀).ι)) = _
      rw [Subcomplex.lift_ι]; exact he_tgt)

/-- Natural simplicial connecting bijection `π 1 B b₀ ≃ π₀ (fiber q b₀)` for a Kan fibration
`q : E ⟶ B` with weakly contractible total space. -/
private noncomputable def connectingBijZero {E B : SSet.{u}} [KanComplex B]
    (q : E ⟶ B) [Fibration q] (e₀ : E _⦋0⦌)
    (hE₀ : Subsingleton (π₀ E)) (hE₁ : Subsingleton (KanComplex.π 1 E e₀)) :
    KanComplex.π 1 B (q.app (op ⦋0⦌) e₀) ≃ π₀ (fiber q (q.app (op ⦋0⦌) e₀) : SSet.{u}) := by
  let b₀ := q.app (op ⦋0⦌) e₀
  let F := (fiber q b₀ : SSet.{u})
  have : KanComplex E := isFibrant_of_fibration q
  let toFun : KanComplex.π 1 B b₀ → π₀ F :=
    KanComplex.π.lift (fun α ↦
      let h := exists_lift_ptSimplex_zero q e₀ α
      π₀.mk (X := F) (⟨E.δ 0 (yonedaEquiv h.choose), by
        rw [mem_fiber_iff, ← stdSimplex.yonedaEquiv_δ_comp, ← yonedaEquiv_comp, Category.assoc,
          h.choose_spec.2, α.δ_map 0, yonedaEquiv_const_zero]
        simp⟩ : F _⦋0⦌))
      (fun α α' h ↦ conn0_wellDefined q e₀ (PtSimplex.Homotopy.relStruct₀ h)
        (exists_lift_ptSimplex_zero q e₀ α).choose_spec.1
        (exists_lift_ptSimplex_zero q e₀ α).choose_spec.2
        (exists_lift_ptSimplex_zero q e₀ α').choose_spec.1
        (exists_lift_ptSimplex_zero q e₀ α').choose_spec.2)
  refine Equiv.ofBijective toFun ⟨?_, ?_⟩
  · intro a b hab
    induction a with | mk α
    induction b with | mk α'
    simp only [toFun, KanComplex.π.lift_mk] at hab
    let σ := (exists_lift_ptSimplex_zero q e₀ α).choose
    have hσ1 : stdSimplex.δ 1 ≫ σ = const e₀ :=
      (exists_lift_ptSimplex_zero q e₀ α).choose_spec.1
    have hσq : σ ≫ q = α.map := (exists_lift_ptSimplex_zero q e₀ α).choose_spec.2
    let σ' := (exists_lift_ptSimplex_zero q e₀ α').choose
    have hσ'1 : stdSimplex.δ 1 ≫ σ' = const e₀ :=
      (exists_lift_ptSimplex_zero q e₀ α').choose_spec.1
    have hσ'q : σ' ≫ q = α'.map := (exists_lift_ptSimplex_zero q e₀ α').choose_spec.2
    obtain ⟨eF⟩ := kanComplex_nonempty_edge_of_π₀_eq hab
    let f₁ : ∀ (j : Fin 3), j ≠ 1 → (Δ[1] ⟶ E) := fun j _ ↦
      if j = 2 then σ else yonedaEquiv.symm eF.edge ≫ (fiber q b₀).ι
    have hf₁ : horn.IsCompatible f₁ := by
      rw [horn.isCompatible_iff]
      intro j k hj hk hjk
      fin_cases j <;> fin_cases k <;>
        (try exact absurd rfl hj) <;> (try exact absurd rfl hk) <;>
        (try exact absurd hjk (by decide))
      change stdSimplex.δ 1 ≫ f₁ 0 (by decide) = stdSimplex.δ 0 ≫ f₁ 2 (by decide)
      simp only [f₁, Fin.reduceEq, ↓reduceIte]
      rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm]
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact (congrArg Subtype.val eF.src_eq).trans (stdSimplex.yonedaEquiv_δ_comp σ 0).symm
    obtain ⟨Φ, hΦ⟩ := (KanComplex.iff.1 inferInstance) f₁ hf₁
    let σ₁ : Δ[1] ⟶ E := stdSimplex.δ 1 ≫ Φ
    have hσ₁1 : stdSimplex.δ 1 ≫ σ₁ = const e₀ := by
      rw [← Category.assoc,
        show stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
          stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) from
            (stdSimplex_δ_comp_δ_le (1 : Fin 2) 1 le_rfl).symm,
        Category.assoc, hΦ 2 (by decide)]
      simpa [f₁] using hσ1
    have hσ₁0 : stdSimplex.δ 0 ≫ σ₁ = stdSimplex.δ 0 ≫ σ' := by
      rw [← Category.assoc,
        show stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
          stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) from
            stdSimplex_δ_comp_δ_le (0 : Fin 2) 0 le_rfl,
        Category.assoc, hΦ 0 (by decide)]
      simp only [f₁, Fin.reduceEq, ↓reduceIte]
      rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm]
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact (congrArg Subtype.val eF.tgt_eq).trans (stdSimplex.yonedaEquiv_δ_comp σ' 0).symm
    let α₁ : B.PtSimplex 1 b₀ :=
      { map := σ₁ ≫ q
        comm := by
          ext i : 1
          rw [boundary.ι_ι_assoc, ← Category.assoc]
          fin_cases i
          · change (stdSimplex.δ 0 ≫ σ₁) ≫ q = stdSimplex.δ 0 ≫ const b₀
            rw [hσ₁0, Category.assoc, hσ'q, α'.δ_map 0, comp_const]
          · change (stdSimplex.δ 1 ≫ σ₁) ≫ q = stdSimplex.δ 1 ≫ const b₀
            rw [hσ₁1, const_comp, comp_const] }
    have hmul₁ : PtSimplex.MulStruct α .const α₁ (0 : Fin 1) :=
      { map := Φ ≫ q
        δ_castSucc_castSucc_map := by
          change (stdSimplex.δ 0 ≫ Φ) ≫ q = _
          rw [hΦ 0 (by decide)]
          simp only [f₁, Fin.reduceEq, ↓reduceIte, Category.assoc]
          have h0 : (fiber q b₀).ι ≫ q = const b₀ :=
            (range_le_fiber_iff _ q b₀).1 (Subfunctor.range_ι _).le
          rw [h0, comp_const]; rfl
        δ_succ_castSucc_map := by rw [← Category.assoc]; rfl
        δ_succ_succ_map := by
          change (stdSimplex.δ 2 ≫ Φ) ≫ q = α.map
          rw [hΦ 2 (by decide)]
          simpa [f₁] using hσq
        δ_map_of_lt := fun j hj ↦ absurd hj (Fin.not_lt_zero _)
        δ_map_of_gt := fun j hj ↦ by fin_cases j <;> exact absurd hj (by decide) }
    have hα_eq_α₁ : KanComplex.π.mk α = KanComplex.π.mk α₁ :=
      (KanComplex.π.mk_eq_mk_iff.2
        ⟨(PtSimplex.relStructSuccEquivMulStruct.symm hmul₁).relStruct₀⟩).symm
    let f₂ : ∀ (j : Fin 3), j ≠ 2 → (Δ[1] ⟶ E) := fun j _ ↦ if j = 0 then σ' else σ₁
    have hf₂ : horn.IsCompatible f₂ := by
      rw [horn.isCompatible_iff]
      intro j k hj hk hjk
      fin_cases j <;> fin_cases k <;>
        (try exact absurd rfl hj) <;> (try exact absurd rfl hk) <;>
        (try exact absurd hjk (by decide))
      change stdSimplex.δ 0 ≫ f₂ 0 (by decide) = stdSimplex.δ 0 ≫ f₂ 1 (by decide)
      simp only [f₂, ↓reduceIte, Fin.reduceEq]
      exact hσ₁0.symm
    obtain ⟨Ψ, hΨ⟩ := (KanComplex.iff.1 inferInstance) f₂ hf₂
    let ℓ : E.PtSimplex 1 e₀ :=
      { map := stdSimplex.δ 2 ≫ Ψ
        comm := by
          ext i : 1
          rw [boundary.ι_ι_assoc, ← Category.assoc]
          fin_cases i
          · change stdSimplex.δ 0 ≫ stdSimplex.δ 2 ≫ Ψ = stdSimplex.δ 0 ≫ const e₀
            rw [← Category.assoc,
              show stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
                stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) from
                  stdSimplex_δ_comp_δ_le (0 : Fin 2) 1 (by decide),
              Category.assoc, hΨ 0 (by decide)]
            simpa [f₂, comp_const] using hσ'1
          · change stdSimplex.δ 1 ≫ stdSimplex.δ 2 ≫ Ψ = stdSimplex.δ 1 ≫ const e₀
            rw [← Category.assoc,
              show stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
                stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) from
                  stdSimplex_δ_comp_δ_le (1 : Fin 2) 1 le_rfl,
              Category.assoc, hΨ 1 (by decide)]
            simpa [f₂, comp_const] using hσ₁1 }
    let ℓB : B.PtSimplex 1 b₀ := ℓ.comp (.ofSimplex₀ q e₀ b₀ rfl) (by simp)
    have hmul₂ : PtSimplex.MulStruct ℓB α' α₁ (0 : Fin 1) :=
      { map := Ψ ≫ q
        δ_castSucc_castSucc_map := by
          change (stdSimplex.δ 0 ≫ Ψ) ≫ q = α'.map
          rw [hΨ 0 (by decide)]
          simpa [f₂] using hσ'q
        δ_succ_castSucc_map := by
          change (stdSimplex.δ 1 ≫ Ψ) ≫ q = α₁.map
          rw [hΨ 1 (by decide)]
          simp [f₂, α₁]
        δ_succ_succ_map := by rw [← Category.assoc]; rfl
        δ_map_of_lt := fun j hj ↦ absurd hj (Fin.not_lt_zero _)
        δ_map_of_gt := fun j hj ↦ by fin_cases j <;> exact absurd hj (by decide) }
    have hℓ_one : KanComplex.π.mk ℓB = 1 := by
      have h1 : KanComplex.π.mk ℓ = 1 := hE₁.elim _ _
      calc KanComplex.π.mk ℓB = KanComplex.π.map q rfl (KanComplex.π.mk ℓ) :=
            (KanComplex.π.map_mk q rfl ℓ).symm
        _ = KanComplex.π.map q rfl 1 := by rw [h1]
        _ = 1 := KanComplex.π.map_one q rfl
    obtain ⟨hℓ_rel⟩ := (KanComplex.π.mk_eq_one_iff ℓB).1 hℓ_one
    have hα₁_eq_α' : KanComplex.π.mk α₁ = KanComplex.π.mk α' :=
      KanComplex.π.mk_eq_mk_iff.2
        ⟨hmul₂.unique (PtSimplex.MulStruct.oneMul α' (0 : Fin 1)) hℓ_rel (.refl _ _)⟩
    exact hα_eq_α₁.trans hα₁_eq_α'
  · intro c
    induction c using π₀.rec with | mk f
    obtain ⟨e⟩ := kanComplex_nonempty_edge_of_π₀_eq (hE₀.elim (π₀.mk e₀) (π₀.mk f.val))
    let σ : Δ[1] ⟶ E := yonedaEquiv.symm e.edge
    have hσ1 : stdSimplex.δ 1 ≫ σ = const e₀ := by
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq, yonedaEquiv_symm_zero]
    have hσ0 : stdSimplex.δ 0 ≫ σ = const f.val := by
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq, yonedaEquiv_symm_zero]
    let α : B.PtSimplex 1 b₀ :=
      { map := σ ≫ q
        comm := by
          ext i : 1
          rw [boundary.ι_ι_assoc, ← Category.assoc]
          fin_cases i
          · change (stdSimplex.δ 0 ≫ σ) ≫ q = stdSimplex.δ 0 ≫ const b₀
            rw [hσ0, const_comp, comp_const]
            have hf0 : q.app (op ⦋0⦌) f.val = b₀ := by
                simpa using (mem_fiber_iff q b₀ f.val).1 f.property
            rw [hf0]
          · change (stdSimplex.δ 1 ≫ σ) ≫ q = stdSimplex.δ 1 ≫ const b₀
            rw [hσ1, const_comp, comp_const] }
    refine ⟨KanComplex.π.mk α, ?_⟩
    simp only [toFun, KanComplex.π.lift_mk]
    have hwd := conn0_wellDefined q e₀ (PtSimplex.RelStruct.refl α 0)
      (exists_lift_ptSimplex_zero q e₀ α).choose_spec.1
      (exists_lift_ptSimplex_zero q e₀ α).choose_spec.2 hσ1 rfl
    refine hwd.trans ?_
    congr 1; apply Subtype.ext
    simp [σ]

private lemma connectingBijZero_natural {E₁ B₁ E₂ B₂ : SSet.{u}} [KanComplex B₁] [KanComplex B₂]
    (q₁ : E₁ ⟶ B₁) [Fibration q₁] (q₂ : E₂ ⟶ B₂) [Fibration q₂]
    (gE : E₁ ⟶ E₂) (gB : B₁ ⟶ B₂) (hsq : q₁ ≫ gB = gE ≫ q₂)
    (e₁ : E₁ _⦋0⦌)
    (hE₁₀ : Subsingleton (π₀ E₁)) (hE₁₁ : Subsingleton (KanComplex.π 1 E₁ e₁))
    (hE₂₀ : Subsingleton (π₀ E₂)) (hE₂₁ : Subsingleton (KanComplex.π 1 E₂ (gE.app _ e₁)))
    (a : KanComplex.π 1 B₁ (q₁.app (op ⦋0⦌) e₁)) :
    let e₂ := gE.app (op ⦋0⦌) e₁
    have hb : gB.app (op ⦋0⦌) (q₁.app (op ⦋0⦌) e₁) = q₂.app (op ⦋0⦌) e₂ :=
      minimal_hom_app_eq hsq e₁
    let gF : (fiber q₁ (q₁.app (op ⦋0⦌) e₁) : SSet.{u}) ⟶
        (fiber q₂ (q₂.app (op ⦋0⦌) e₂) : SSet.{u}) :=
      Subcomplex.lift ((fiber q₁ _).ι ≫ gE) ((range_le_fiber_iff _ q₂ _).2 (by
        rw [Category.assoc, ← hsq, ← Category.assoc]
        have h0 : (fiber q₁ (q₁.app (op ⦋0⦌) e₁)).ι ≫ q₁ = const (q₁.app (op ⦋0⦌) e₁) :=
          (range_le_fiber_iff _ q₁ _).1 (Subfunctor.range_ι _).le
        rw [h0, const_comp, hb]))
    connectingBijZero q₂ e₂ hE₂₀ hE₂₁ (KanComplex.π.map gB hb a) =
      mapπ₀ gF (connectingBijZero q₁ e₁ hE₁₀ hE₁₁ a) := by
  intro e₂ hb gF
  induction a with | mk α
  rw [KanComplex.π.map_mk]
  let σ₁ := (exists_lift_ptSimplex_zero q₁ e₁ α).choose
  have hσ₁1 : stdSimplex.δ 1 ≫ σ₁ = const e₁ :=
    (exists_lift_ptSimplex_zero q₁ e₁ α).choose_spec.1
  have hσ₁q : σ₁ ≫ q₁ = α.map := (exists_lift_ptSimplex_zero q₁ e₁ α).choose_spec.2
  let α₂ : B₂.PtSimplex 1 (q₂.app (op ⦋0⦌) e₂) := α.comp (.ofSimplex₀ gB _ _ hb) (by simp)
  have hσ₂1 : stdSimplex.δ 1 ≫ (σ₁ ≫ gE) = const e₂ := by
    rw [← Category.assoc, hσ₁1, const_comp]
  have hσ₂q : (σ₁ ≫ gE) ≫ q₂ = α₂.map := by
    rw [Category.assoc, ← hsq, ← Category.assoc, hσ₁q]; rfl
  have hwd := conn0_wellDefined q₂ e₂ (PtSimplex.RelStruct.refl α₂ 0)
    (exists_lift_ptSimplex_zero q₂ e₂ α₂).choose_spec.1
    (exists_lift_ptSimplex_zero q₂ e₂ α₂).choose_spec.2 hσ₂1 hσ₂q
  rw [show connectingBijZero q₂ e₂ hE₂₀ hE₂₁ (KanComplex.π.mk α₂) = _ from
      KanComplex.π.lift_mk _ _ α₂,
    show connectingBijZero q₁ e₁ hE₁₀ hE₁₁ (KanComplex.π.mk α) = _ from
      KanComplex.π.lift_mk _ _ α]
  refine hwd.trans ?_
  rw [mapπ₀_mk]
  congr 1; apply Subtype.ext
  change E₂.δ 0 (yonedaEquiv (σ₁ ≫ gE)) = gE.app _ (E₁.δ 0 (yonedaEquiv σ₁))
  rw [yonedaEquiv_comp]
  exact (NatTrans.naturality_apply gE (SimplexCategory.δ 0).op (yonedaEquiv σ₁)).symm

private lemma exists_lift_ptSimplex_succ {E B : SSet.{u}} (q : E ⟶ B) [Fibration q]
    (e₀ : E _⦋0⦌) {n : ℕ} (α : B.PtSimplex (n + 2) (q.app (op ⦋0⦌) e₀)) :
    ∃ σ : Δ[n + 2] ⟶ E,
      (∀ (j : Fin (n + 3)), j ≠ 0 → stdSimplex.δ j ≫ σ = const e₀) ∧ σ ≫ q = α.map := by
  have hlift := (SSet.hasLiftingProperty_horn_ι_iff q (0 : Fin (n + 3))).1
    ((modelCategoryQuillen.rlp_J_iff q).1
      ((SSet.modelCategoryQuillen.fibration_iff q).1 inferInstance) (n + 1) 0)
  refine hlift (fun _ _ ↦ const e₀) ?_ α.map (fun j _ ↦ by rw [α.δ_map j, const_comp])
  rw [horn.isCompatible_iff]
  intro _ _ _ _ _; simp [comp_const]

private noncomputable def ptSimplex_of_lift_succ {E B : SSet.{u}} (q : E ⟶ B) (e₀ : E _⦋0⦌)
    {n : ℕ} {α : B.PtSimplex (n + 2) (q.app (op ⦋0⦌) e₀)} {σ : Δ[n + 2] ⟶ E}
    (hσ_face : ∀ j : Fin (n + 3), j ≠ 0 → stdSimplex.δ j ≫ σ = const e₀) (hσ_q : σ ≫ q = α.map) :
    (fiber q (q.app (op ⦋0⦌) e₀) : SSet.{u}).PtSimplex (n + 1)
      (⟨e₀, mem_fiber_self q e₀⟩ : (fiber q (q.app (op ⦋0⦌) e₀) : SSet.{u}) _⦋0⦌) :=
  let b₀ := q.app (op ⦋0⦌) e₀
  { map := Subcomplex.lift (stdSimplex.δ 0 ≫ σ)
      ((range_le_fiber_iff _ q b₀).2 (by rw [Category.assoc, hσ_q, α.δ_map 0]))
    comm := by
      ext k : 1
      rw [← cancel_mono (fiber q b₀).ι, Category.assoc, Category.assoc, Subcomplex.lift_ι,
        boundary.ι_ι_assoc, ← Category.assoc,
        show stdSimplex.δ k ≫ stdSimplex.δ (0 : Fin (n + 3)) =
          stdSimplex.δ (0 : Fin (n + 2)) ≫ stdSimplex.δ k.succ from
            (stdSimplex_δ_comp_δ_le (0 : Fin (n + 2)) k (Fin.zero_le _)).symm,
        Category.assoc, hσ_face k.succ (Fin.succ_ne_zero k), comp_const,
        Category.assoc, const_comp, const_comp, comp_const]
      rfl }

private lemma connSucc_wellDefined {E B : SSet.{u}} (q : E ⟶ B) [Fibration q]
    (e₀ : E _⦋0⦌) {n : ℕ} {α α' : B.PtSimplex (n + 2) (q.app (op ⦋0⦌) e₀)}
    (hrel : α.RelStruct₀ α') {σ σ' : Δ[n + 2] ⟶ E}
    (hσ_f : ∀ j : Fin (n + 3), j ≠ 0 → stdSimplex.δ j ≫ σ = const e₀) (hσ_q : σ ≫ q = α.map)
    (hσ'_f : ∀ j : Fin (n + 3), j ≠ 0 → stdSimplex.δ j ≫ σ' = const e₀) (hσ'_q : σ' ≫ q = α'.map) :
    KanComplex.π.mk (ptSimplex_of_lift_succ q e₀ hσ_f hσ_q) =
      KanComplex.π.mk (ptSimplex_of_lift_succ q e₀ hσ'_f hσ'_q) := by
  let b₀ := q.app (op ⦋0⦌) e₀
  let F := (fiber q b₀ : SSet.{u})
  let f₀ : F _⦋0⦌ := ⟨e₀, mem_fiber_self q e₀⟩
  have hlift := (SSet.hasLiftingProperty_horn_ι_iff q (0 : Fin (n + 4))).1
    ((modelCategoryQuillen.rlp_J_iff q).1
      ((SSet.modelCategoryQuillen.fibration_iff q).1 inferInstance) (n + 2) 0)
  let f₁ : ∀ (j : Fin (n + 4)), j ≠ 0 → (Δ[n + 2] ⟶ E) :=
    fun j _ ↦ if j = 1 then σ' else const e₀
  have hf₁ : horn.IsCompatible f₁ := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    have hjk_v : j.val < k.val := Fin.lt_def.1 hjk
    by_cases hj1 : j = 1
    · subst hj1
      have h1k : 1 < k.val := by rwa [fin_val_one_of_lt (by omega)] at hjk_v
      have hk1 : k ≠ 1 := ne_of_gt hjk
      have hkp : k.pred (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hjk)) ≠ 0 :=
        fin_ne_of_val (by simp; omega)
      simp only [f₁, ↓reduceIte, hk1, comp_const]
      exact hσ'_f _ hkp
    · have hk1 : k ≠ 1 := by
        intro hk1; subst hk1
        have hj1v : j.val < 1 := by rwa [fin_val_one_of_lt (by omega)] at hjk_v
        exact hj (Fin.ext (by rw [fin_val_zero]; omega))
      simp only [f₁, hj1, hk1, ↓reduceIte, comp_const]
  obtain ⟨Φ, hΦ_face, hΦ_q⟩ := hlift f₁ hf₁ hrel.map (fun j hj ↦ by
    by_cases hj1 : j = 1
    · subst hj1; simp only [f₁, ↓reduceIte, hσ'_q]; exact hrel.δ_succ_map.symm
    · have hj0_v : j.val ≠ 0 := Fin.val_ne_of_ne hj
      have hj1_v : j.val ≠ 1 := fin_val_ne_one (by omega) hj1
      have hjgt : (0 : Fin (n + 3)).succ < j := Fin.lt_def.2 (by simp; omega)
      simp only [f₁, hj1, ↓reduceIte, const_comp]
      exact (hrel.δ_map_of_gt j hjgt).symm)
  let σ'' : Δ[n + 2] ⟶ E := stdSimplex.δ 0 ≫ Φ
  have hσ''_q : σ'' ≫ q = α.map := by rw [Category.assoc, hΦ_q]; exact hrel.δ_castSucc_map
  have hσ''_f : ∀ j : Fin (n + 3), j ≠ 0 → stdSimplex.δ j ≫ σ'' = const e₀ := by
    intro j hj
    rw [← Category.assoc,
      show stdSimplex.δ j ≫ stdSimplex.δ (0 : Fin (n + 4)) =
        stdSimplex.δ (0 : Fin (n + 3)) ≫ stdSimplex.δ j.succ from
          (stdSimplex_δ_comp_δ_le (0 : Fin (n + 3)) j (Fin.zero_le _)).symm,
      Category.assoc, hΦ_face j.succ (Fin.succ_ne_zero j)]
    have hjs1 : j.succ ≠ 1 := fun h ↦ hj (Fin.succ_injective _ h)
    simp only [f₁, hjs1, ↓reduceIte, comp_const]
  have hσ''_0 : stdSimplex.δ 0 ≫ σ'' = stdSimplex.δ 0 ≫ σ' := by
    rw [← Category.assoc,
      show stdSimplex.δ (0 : Fin (n + 3)) ≫ stdSimplex.δ (0 : Fin (n + 4)) =
        stdSimplex.δ (0 : Fin (n + 3)) ≫ stdSimplex.δ (1 : Fin (n + 4)) from
          (stdSimplex_δ_comp_δ_le (0 : Fin (n + 3)) 0 le_rfl).symm,
      Category.assoc, hΦ_face 1 (fin_one_ne_zero (by omega))]
    simp only [f₁, ↓reduceIte]
  let f₂ : ∀ (j : Fin (n + 4)), j ≠ 0 → (Δ[n + 2] ⟶ E) :=
    fun j _ ↦ if j = 1 then σ'' else if j = 2 then σ else const e₀
  have hf₂ : horn.IsCompatible f₂ := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    have hjk_v : j.val < k.val := Fin.lt_def.1 hjk
    by_cases hj1 : j = 1
    · subst hj1
      have h1k : 1 < k.val := by rwa [fin_val_one_of_lt (by omega)] at hjk_v
      by_cases hk2 : k = 2
      · subst hk2
        have h21 : (2 : Fin (n + 4)) ≠ 1 := fin_two_ne_one (by omega)
        have h2p : (2 : Fin (n + 4)).pred (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hjk)) = 1 :=
          Fin.ext (by rw [Fin.val_pred, fin_val_two_of_lt (by omega), fin_val_one_of_lt (by omega)])
        have h1c : (1 : Fin (n + 4)).castPred (ne_of_lt (lt_of_lt_of_le hjk (Fin.le_last _))) = 1 :=
          Fin.ext (by rw [fin_val_castPred, fin_val_one_of_lt (by omega),
            fin_val_one_of_lt (by omega)])
        simp only [f₂, ↓reduceIte, h21, h2p, h1c]
        rw [hσ_f 1 (fin_one_ne_zero (by omega)), hσ''_f 1 (fin_one_ne_zero (by omega))]
      · have hk1 : k ≠ 1 := ne_of_gt hjk
        have hkp : k.pred (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hjk)) ≠ 0 :=
          fin_ne_of_val (by simp; omega)
        simp only [f₂, ↓reduceIte, hk1, hk2, comp_const]
        exact hσ''_f _ hkp
    · by_cases hj2 : j = 2
      · subst hj2
        have hgt : 2 < k.val := by rwa [fin_val_two_of_lt (by omega)] at hjk_v
        have hk1 : k ≠ 1 := fin_ne_one_of_val (by omega) (by omega)
        have hk2 : k ≠ 2 := ne_of_gt hjk
        have hkp : k.pred (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hjk)) ≠ 0 :=
          fin_ne_of_val (by simp; omega)
        simp only [f₂, hj1, ↓reduceIte, hk1, hk2, comp_const]
        exact hσ_f _ hkp
      · have hj0_v : j.val ≠ 0 := Fin.val_ne_of_ne hj
        have hj1_v : j.val ≠ 1 := fin_val_ne_one (by omega) hj1
        have hj2_v : j.val ≠ 2 := fin_val_ne_two (by omega) hj2
        have hk1 : k ≠ 1 := fin_ne_one_of_val (by omega) (by omega)
        have hk2 : k ≠ 2 := fin_ne_two_of_val (by omega) (by omega)
        simp only [f₂, hj1, hj2, hk1, hk2, ↓reduceIte, comp_const]
  have hδ1σ1 : stdSimplex.δ (1 : Fin (n + 4)) ≫ stdSimplex.σ (1 : Fin (n + 3)) = 𝟙 _ := by
    rw [show (1 : Fin (n + 4)) = (1 : Fin (n + 3)).castSucc from
      Fin.ext (by rw [Fin.val_castSucc, fin_val_one_of_lt (by omega),
        fin_val_one_of_lt (by omega)])]
    change SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin (n + 3)).castSucc) ≫
        SSet.stdSimplex.map (SimplexCategory.σ (1 : Fin (n + 3))) = _
    rw [← Functor.map_comp, SimplexCategory.δ_comp_σ_self]
    exact CategoryTheory.Functor.map_id SSet.stdSimplex ⦋n + 2⦌
  have hδ2σ1 : stdSimplex.δ (2 : Fin (n + 4)) ≫ stdSimplex.σ (1 : Fin (n + 3)) = 𝟙 _ := by
    rw [show (2 : Fin (n + 4)) = (1 : Fin (n + 3)).succ from
      Fin.ext (by rw [Fin.val_succ, fin_val_two_of_lt (by omega), fin_val_one_of_lt (by omega)])]
    change SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin (n + 3)).succ) ≫
        SSet.stdSimplex.map (SimplexCategory.σ (1 : Fin (n + 3))) = _
    rw [← Functor.map_comp, SimplexCategory.δ_comp_σ_succ]
    exact CategoryTheory.Functor.map_id SSet.stdSimplex ⦋n + 2⦌
  have hδ_σ1_const : ∀ j : Fin (n + 4), j ≠ 1 → j ≠ 2 →
      stdSimplex.δ j ≫ stdSimplex.σ (1 : Fin (n + 3)) ≫ α.map = const b₀ := by
    intro j hj1 hj2
    have hpred1 : ∀ (m : ℕ) (x : Fin (m + 3)),
        ((1 : Fin (m + 2)).predAbove x).val = if x.val ≤ 1 then x.val else x.val - 1 := fun m x ↦ by
      by_cases h : x.val ≤ 1
      · have hle : x ≤ (1 : Fin (m + 2)).castSucc :=
          Fin.le_def.2 (by rw [Fin.val_castSucc, fin_val_one_of_lt (by omega)]; exact h)
        simp only [h, ↓reduceIte, Fin.predAbove_of_le_castSucc _ _ hle, fin_val_castPred]
      · have hlt : (1 : Fin (m + 2)).castSucc < x :=
          Fin.lt_def.2 (by rw [Fin.val_castSucc, fin_val_one_of_lt (by omega)]; omega)
        simp only [h, ↓reduceIte, Fin.predAbove_of_castSucc_lt _ _ hlt, Fin.val_pred]
    have hfac : ∃ (k : Fin (n + 3)) (θ : ⦋n + 2⦌ ⟶ ⦋n + 1⦌),
        SimplexCategory.δ j ≫ SimplexCategory.σ (1 : Fin (n + 3)) = θ ≫ SimplexCategory.δ k := by
      by_cases hj0 : j = 0
      · subst hj0
        refine ⟨0, SimplexCategory.σ (0 : Fin (n + 2)), ?_⟩
        ext t
        change ((1 : Fin (n + 3)).predAbove ((0 : Fin (n + 4)).succAbove t)).val =
          ((0 : Fin (n + 3)).succAbove ((0 : Fin (n + 2)).predAbove t)).val
        have hpred0 : ∀ x : Fin (n + 3),
            ((0 : Fin (n + 2)).predAbove x).val = if x.val = 0 then 0 else x.val - 1 := fun x ↦ by
          by_cases h : x.val = 0
          · have hle : x ≤ (0 : Fin (n + 2)).castSucc :=
              Fin.le_def.2 (by rw [Fin.val_castSucc, fin_val_zero]; exact le_of_eq h)
            simp only [h, ↓reduceIte, Fin.predAbove_of_le_castSucc _ _ hle, fin_val_castPred]
          · have hlt : (0 : Fin (n + 2)).castSucc < x :=
              Fin.lt_def.2 (by rw [Fin.val_castSucc, fin_val_zero]; omega)
            simp only [h, ↓reduceIte, Fin.predAbove_of_castSucc_lt _ _ hlt, Fin.val_pred]
        rw [hpred1 (n + 1), fin_val_succAbove, fin_val_succAbove, hpred0]
        simp only [fin_val_zero]
        split_ifs <;> omega
      · have hj0_v : j.val ≠ 0 := Fin.val_ne_of_ne hj0
        have hj1_v : j.val ≠ 1 := fin_val_ne_one (by omega) hj1
        have hj2_v : j.val ≠ 2 := fin_val_ne_two (by omega) hj2
        have hjge : 3 ≤ j.val := by omega
        let k : Fin (n + 3) := ⟨j.val - 1, by omega⟩
        refine ⟨k, SimplexCategory.σ (1 : Fin (n + 2)), ?_⟩
        ext t
        change ((1 : Fin (n + 3)).predAbove (j.succAbove t)).val =
          (k.succAbove ((1 : Fin (n + 2)).predAbove t)).val
        rw [hpred1 (n + 1), fin_val_succAbove, fin_val_succAbove, hpred1 n]
        dsimp [k]
        split_ifs <;> omega
    obtain ⟨k, θ, hθ⟩ := hfac
    have hmap : stdSimplex.δ j ≫ stdSimplex.σ (1 : Fin (n + 3)) =
        SSet.stdSimplex.map θ ≫ stdSimplex.δ k := by
      change SSet.stdSimplex.map (SimplexCategory.δ j) ≫
          SSet.stdSimplex.map (SimplexCategory.σ 1) =
        SSet.stdSimplex.map θ ≫ SSet.stdSimplex.map (SimplexCategory.δ k)
      rw [← Functor.map_comp, ← Functor.map_comp, hθ]
    rw [← Category.assoc, hmap, Category.assoc, α.δ_map k, comp_const]
  obtain ⟨Ψ, hΨ_face, hΨ_q⟩ := hlift f₂ hf₂ (stdSimplex.σ 1 ≫ α.map) (fun j hj ↦ by
    by_cases hj1 : j = 1
    · subst hj1
      simp only [f₂, ↓reduceIte, hσ''_q]
      rw [← Category.assoc, hδ1σ1, Category.id_comp]
    · by_cases hj2 : j = 2
      · subst hj2
        simp only [f₂, hj1, ↓reduceIte, hσ_q]
        rw [← Category.assoc, hδ2σ1, Category.id_comp]
      · simp only [f₂, hj1, hj2, ↓reduceIte, const_comp]
        exact (hδ_σ1_const j hj1 hj2).symm)
  have hR_fib : (stdSimplex.δ 0 ≫ Ψ) ≫ q = const b₀ := by
    rw [Category.assoc, hΨ_q]
    exact hδ_σ1_const 0 (fin_zero_ne_one (by omega)) (fin_zero_ne_two (by omega))
  let RF : Δ[n + 2] ⟶ F :=
    Subcomplex.lift (stdSimplex.δ 0 ≫ Ψ) ((range_le_fiber_iff _ q b₀).2 hR_fib)
  have hrelF : (ptSimplex_of_lift_succ q e₀ hσ'_f hσ'_q).RelStruct₀
      (ptSimplex_of_lift_succ q e₀ hσ_f hσ_q) :=
    { map := RF
      δ_castSucc_map := by
        dsimp only [ptSimplex_of_lift_succ]
        change stdSimplex.δ 0 ≫ RF = _
        rw [← cancel_mono (fiber q b₀).ι, Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι,
          ← Category.assoc,
          show stdSimplex.δ (0 : Fin (n + 3)) ≫ stdSimplex.δ (0 : Fin (n + 4)) =
            stdSimplex.δ (0 : Fin (n + 3)) ≫ stdSimplex.δ (1 : Fin (n + 4)) from
              (stdSimplex_δ_comp_δ_le (0 : Fin (n + 3)) 0 le_rfl).symm,
          Category.assoc, hΨ_face 1 (fin_one_ne_zero (by omega))]
        simpa [f₂] using hσ''_0
      δ_succ_map := by
        dsimp only [ptSimplex_of_lift_succ]
        change stdSimplex.δ 1 ≫ RF = _
        rw [← cancel_mono (fiber q b₀).ι, Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι,
          ← Category.assoc,
          show stdSimplex.δ (1 : Fin (n + 3)) ≫ stdSimplex.δ (0 : Fin (n + 4)) =
            stdSimplex.δ (0 : Fin (n + 3)) ≫ stdSimplex.δ (2 : Fin (n + 4)) from
              (stdSimplex_δ_comp_δ_le (0 : Fin (n + 3)) 1 (Fin.zero_le _)).symm,
          Category.assoc, hΨ_face 2 (fin_two_ne_zero (by omega))]
        have h21 : (2 : Fin (n + 4)) ≠ 1 := fin_two_ne_one (by omega)
        simp [f₂, h21]
      δ_map_of_lt := fun j hj ↦ absurd hj (Fin.not_lt_zero _)
      δ_map_of_gt := fun j hj ↦ by
        rw [← cancel_mono (fiber q b₀).ι, Category.assoc, Subcomplex.lift_ι, const_comp,
          ← Category.assoc,
          show stdSimplex.δ j ≫ stdSimplex.δ (0 : Fin (n + 4)) =
            stdSimplex.δ (0 : Fin (n + 3)) ≫ stdSimplex.δ j.succ from
              (stdSimplex_δ_comp_δ_le (0 : Fin (n + 3)) j (Fin.zero_le _)).symm,
          Category.assoc, hΨ_face j.succ (Fin.succ_ne_zero j)]
        have hjv : 1 < j.val := by
          have hlt := Fin.lt_def.1 hj; rw [Fin.val_succ, fin_val_zero] at hlt; exact hlt
        have hjs1 : j.succ ≠ 1 := fin_ne_one_of_val (by omega) (by rw [Fin.val_succ]; omega)
        have hjs2 : j.succ ≠ 2 := fin_ne_two_of_val (by omega) (by rw [Fin.val_succ]; omega)
        simp [f₂, hjs1, hjs2, comp_const] }
  exact (KanComplex.π.mk_eq_mk_iff.2 ⟨hrelF⟩).symm

/-- Natural simplicial connecting bijection `π (n + 2) B b₀ ≃ π (n + 1) (fiber q b₀) f₀` for a
Kan fibration `q : E ⟶ B` with weakly contractible total space. -/
private noncomputable def connectingBijSucc {E B : SSet.{u}} [KanComplex B]
    (q : E ⟶ B) [Fibration q] (e₀ : E _⦋0⦌) (n : ℕ)
    (hE₁ : Subsingleton (KanComplex.π (n + 1) E e₀))
    (hE₂ : Subsingleton (KanComplex.π (n + 2) E e₀)) :
    KanComplex.π (n + 2) B (q.app (op ⦋0⦌) e₀) ≃
      KanComplex.π (n + 1) (fiber q (q.app (op ⦋0⦌) e₀) : SSet.{u})
        (⟨e₀, mem_fiber_self q e₀⟩ : (fiber q (q.app (op ⦋0⦌) e₀) : SSet.{u}) _⦋0⦌) := by
  let b₀ := q.app (op ⦋0⦌) e₀
  let F := (fiber q b₀ : SSet.{u})
  let f₀ : F _⦋0⦌ := ⟨e₀, mem_fiber_self q e₀⟩
  have : KanComplex E := isFibrant_of_fibration q
  let toFun : KanComplex.π (n + 2) B b₀ → KanComplex.π (n + 1) F f₀ :=
    KanComplex.π.lift (fun α ↦
      let h := exists_lift_ptSimplex_succ q e₀ α
      KanComplex.π.mk (ptSimplex_of_lift_succ q e₀ h.choose_spec.1 h.choose_spec.2))
      (fun α α' h ↦ connSucc_wellDefined q e₀ (PtSimplex.Homotopy.relStruct₀ h)
        (exists_lift_ptSimplex_succ q e₀ α).choose_spec.1
        (exists_lift_ptSimplex_succ q e₀ α).choose_spec.2
        (exists_lift_ptSimplex_succ q e₀ α').choose_spec.1
        (exists_lift_ptSimplex_succ q e₀ α').choose_spec.2)
  refine Equiv.ofBijective toFun ⟨?_, ?_⟩
  · intro a b hab
    induction a with | mk α
    induction b with | mk α'
    simp only [toFun, KanComplex.π.lift_mk] at hab
    let σ := (exists_lift_ptSimplex_succ q e₀ α).choose
    have hσ_f := (exists_lift_ptSimplex_succ q e₀ α).choose_spec.1
    have hσ_q := (exists_lift_ptSimplex_succ q e₀ α).choose_spec.2
    let σ' := (exists_lift_ptSimplex_succ q e₀ α').choose
    have hσ'_f := (exists_lift_ptSimplex_succ q e₀ α').choose_spec.1
    have hσ'_q := (exists_lift_ptSimplex_succ q e₀ α').choose_spec.2
    obtain ⟨hF⟩ := KanComplex.π.mk_eq_mk_iff.1 hab.symm
    let f₁ : ∀ (j : Fin (n + 4)), j ≠ 1 → (Δ[n + 2] ⟶ E) :=
      fun j _ ↦ if j = 0 then hF.map ≫ (fiber q b₀).ι else if j = 2 then σ else const e₀
    have hf₁ : horn.IsCompatible f₁ := by
      rw [horn.isCompatible_iff]
      intro j k hj hk hjk
      have hjk_v : j.val < k.val := Fin.lt_def.1 hjk
      by_cases hj0 : j = 0
      · subst hj0
        by_cases hk2 : k = 2
        · subst hk2
          have h20 : (2 : Fin (n + 4)) ≠ 0 := fin_two_ne_zero (by omega)
          have h2p : (2 : Fin (n + 4)).pred (ne_of_gt hjk) = (0 : Fin (n + 2)).succ :=
            Fin.ext (by rw [Fin.val_pred, fin_val_two_of_lt (by omega)]; rfl)
          have h0c : (0 : Fin (n + 4)).castPred (ne_of_lt (lt_of_lt_of_le hjk (Fin.le_last _))) =
              0 := Fin.ext (by simp)
          simp only [f₁, ↓reduceIte, h20, h2p, h0c]
          rw [← Category.assoc, hF.δ_succ_map]
          dsimp only [ptSimplex_of_lift_succ]; exact Subcomplex.lift_ι _ _
        · have hk0 : k ≠ 0 := ne_of_gt hjk
          have hk0_v : k.val ≠ 0 := Fin.val_ne_of_ne hk0
          have hk1_v : k.val ≠ 1 := fin_val_ne_one (by omega) hk
          have hk2_v : k.val ≠ 2 := fin_val_ne_two (by omega) hk2
          have hkp : (0 : Fin (n + 2)).succ < k.pred hk0 :=
            Fin.lt_def.2 (by simp; omega)
          simp only [f₁, ↓reduceIte, hk0, hk2, comp_const]
          rw [← Category.assoc, hF.δ_map_of_gt _ hkp, const_comp]; rfl
      · by_cases hj2 : j = 2
        · subst hj2
          have h2k : 2 < k.val := by rwa [fin_val_two_of_lt (by omega)] at hjk_v
          have hk0 : k ≠ 0 := fin_ne_of_val (by rw [fin_val_zero]; omega)
          have hk2 : k ≠ 2 := ne_of_gt hjk
          have hkp : k.pred (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hjk)) ≠ 0 :=
            fin_ne_of_val (by simp; omega)
          simp only [f₁, hj0, ↓reduceIte, hk0, hk2, comp_const]
          exact hσ_f _ hkp
        · have hj0_v : j.val ≠ 0 := Fin.val_ne_of_ne hj0
          have hj1_v : j.val ≠ 1 := fin_val_ne_one (by omega) hj
          have hj2_v : j.val ≠ 2 := fin_val_ne_two (by omega) hj2
          have hk0 : k ≠ 0 := fin_ne_of_val (by rw [fin_val_zero]; omega)
          have hk2 : k ≠ 2 := fin_ne_two_of_val (by omega) (by omega)
          simp only [f₁, hj0, hj2, hk0, hk2, ↓reduceIte, comp_const]
    obtain ⟨Φ, hΦ⟩ := (KanComplex.iff.1 inferInstance) f₁ hf₁
    let σ₁ : Δ[n + 2] ⟶ E := stdSimplex.δ 1 ≫ Φ
    have hσ₁_0 : stdSimplex.δ 0 ≫ σ₁ = stdSimplex.δ 0 ≫ σ' := by
      rw [← Category.assoc,
        show stdSimplex.δ (0 : Fin (n + 3)) ≫ stdSimplex.δ (1 : Fin (n + 4)) =
          stdSimplex.δ (0 : Fin (n + 3)) ≫ stdSimplex.δ (0 : Fin (n + 4)) from
            stdSimplex_δ_comp_δ_le (0 : Fin (n + 3)) 0 le_rfl,
        Category.assoc, hΦ 0 (fin_zero_ne_one (by omega))]
      simp only [f₁, ↓reduceIte, ← Category.assoc]
      change (stdSimplex.δ (0 : Fin (n + 2)).castSucc ≫ hF.map) ≫ (fiber q b₀).ι = _
      rw [hF.δ_castSucc_map]
      dsimp only [ptSimplex_of_lift_succ]; exact Subcomplex.lift_ι _ _
    have hσ₁_f : ∀ k : Fin (n + 3), k ≠ 0 → stdSimplex.δ k ≫ σ₁ = const e₀ := by
      intro k hk
      have hk_v : k.val ≠ 0 := Fin.val_ne_of_ne hk
      have h1k : (1 : Fin (n + 3)) ≤ k :=
        Fin.le_def.2 (by rw [fin_val_one_of_lt (by omega)]; omega)
      have hδ : stdSimplex.δ k ≫ stdSimplex.δ (1 : Fin (n + 4)) =
          stdSimplex.δ (1 : Fin (n + 3)) ≫ stdSimplex.δ k.succ :=
        (stdSimplex_δ_comp_δ_le (1 : Fin (n + 3)) k h1k).symm
      rw [← Category.assoc, hδ, Category.assoc,
        hΦ k.succ (fin_ne_one_of_val (by omega) (by simp; omega))]
      by_cases hk1 : k = 1
      · subst hk1
        have h1s : (1 : Fin (n + 3)).succ = 2 :=
          Fin.ext (by rw [Fin.val_succ, fin_val_one_of_lt (by omega), fin_val_two_of_lt (by omega)])
        have h20 : (2 : Fin (n + 4)) ≠ 0 := fin_two_ne_zero (by omega)
        simp only [f₁, h1s, h20, ↓reduceIte]
        exact hσ_f 1 (fin_one_ne_zero (by omega))
      · have hk1_v : k.val ≠ 1 := fin_val_ne_one (by omega) hk1
        have hks0 : k.succ ≠ 0 := Fin.succ_ne_zero k
        have hks2 : k.succ ≠ 2 := fin_ne_two_of_val (by omega) (by simp; omega)
        simp only [f₁, hks0, hks2, ↓reduceIte, comp_const]
    let α₁ : B.PtSimplex (n + 2) b₀ :=
      { map := σ₁ ≫ q
        comm := by
          ext k : 1
          rw [boundary.ι_ι_assoc, ← Category.assoc]
          by_cases hk0 : k = 0
          · subst hk0
            rw [hσ₁_0, Category.assoc, hσ'_q, α'.δ_map 0, const_comp, comp_const]; rfl
          · rw [hσ₁_f k hk0, const_comp, const_comp, comp_const]; rfl }
    have hrel₁ : PtSimplex.RelStruct α₁ α 1 :=
      { map := Φ ≫ q
        δ_castSucc_map := by rw [← Category.assoc]; rfl
        δ_succ_map := by
          change (stdSimplex.δ 2 ≫ Φ) ≫ q = α.map
          rw [hΦ 2 (fin_two_ne_one (by omega))]
          have h20 : (2 : Fin (n + 4)) ≠ 0 := fin_two_ne_zero (by omega)
          simpa [f₁, h20] using hσ_q
        δ_map_of_lt := fun j hj ↦ by
          have hjv : j.val < 1 := by
            have := Fin.lt_def.1 hj
            rwa [Fin.val_castSucc, fin_val_one_of_lt (by omega)] at this
          have hj0 : j = 0 := Fin.ext (by rw [fin_val_zero]; omega)
          subst hj0
          rw [← Category.assoc, hΦ 0 (fin_zero_ne_one (by omega))]
          simp only [f₁, ↓reduceIte, Category.assoc]
          have h0 : (fiber q b₀).ι ≫ q = const b₀ :=
            (range_le_fiber_iff _ q b₀).1 (Subfunctor.range_ι _).le
          rw [h0, comp_const]
        δ_map_of_gt := fun j hj ↦ by
          have hjv : 2 < j.val := by
            have := Fin.lt_def.1 hj
            rwa [Fin.val_succ, fin_val_one_of_lt (by omega)] at this
          have hj0 : j ≠ 0 := fin_ne_of_val (by rw [fin_val_zero]; omega)
          have hj1 : j ≠ 1 := fin_ne_one_of_val (by omega) (by omega)
          have hj2 : j ≠ 2 := fin_ne_two_of_val (by omega) (by omega)
          rw [← Category.assoc, hΦ j hj1]
          simp only [f₁, hj0, hj2, ↓reduceIte, const_comp]; rfl }
    have hα_eq_α₁ : KanComplex.π.mk α = KanComplex.π.mk α₁ :=
      (KanComplex.π.mk_eq_mk_iff.2 ⟨hrel₁.relStruct₀⟩).symm
    let f₂ : ∀ (j : Fin (n + 4)), j ≠ 2 → (Δ[n + 2] ⟶ E) :=
      fun j _ ↦ if j = 0 then σ' else if j = 1 then σ₁ else const e₀
    have hf₂ : horn.IsCompatible f₂ := by
      rw [horn.isCompatible_iff]
      intro j k hj hk hjk
      have hjk_v : j.val < k.val := Fin.lt_def.1 hjk
      by_cases hj0 : j = 0
      · subst hj0
        by_cases hk1 : k = 1
        · subst hk1
          have h10 : (1 : Fin (n + 4)) ≠ 0 := fin_one_ne_zero (by omega)
          have h1p : (1 : Fin (n + 4)).pred (ne_of_gt hjk) = 0 :=
            Fin.ext (by rw [Fin.val_pred, fin_val_one_of_lt (by omega)]; rfl)
          have h0c : (0 : Fin (n + 4)).castPred (ne_of_lt (lt_of_lt_of_le hjk (Fin.le_last _))) =
              0 := Fin.ext (by simp)
          simp only [f₂, ↓reduceIte, h10, h1p, h0c]
          exact hσ₁_0.symm
        · have hk0 : k ≠ 0 := ne_of_gt hjk
          have hk0_v : k.val ≠ 0 := Fin.val_ne_of_ne hk0
          have hk1_v : k.val ≠ 1 := fin_val_ne_one (by omega) hk1
          have hkp : k.pred hk0 ≠ 0 := fin_ne_of_val (by simp; omega)
          simp only [f₂, ↓reduceIte, hk0, hk1, comp_const]
          exact hσ'_f _ hkp
      · by_cases hj1 : j = 1
        · subst hj1
          have h1k : 1 < k.val := by rwa [fin_val_one_of_lt (by omega)] at hjk_v
          have hk0 : k ≠ 0 := fin_ne_of_val (by rw [fin_val_zero]; omega)
          have hk1 : k ≠ 1 := ne_of_gt hjk
          have hkp : k.pred (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hjk)) ≠ 0 :=
            fin_ne_of_val (by simp; omega)
          simp only [f₂, hj0, ↓reduceIte, hk0, hk1, comp_const]
          exact hσ₁_f _ hkp
        · have hj0_v : j.val ≠ 0 := Fin.val_ne_of_ne hj0
          have hj1_v : j.val ≠ 1 := fin_val_ne_one (by omega) hj1
          have hk0 : k ≠ 0 := fin_ne_of_val (by rw [fin_val_zero]; omega)
          have hk1 : k ≠ 1 := fin_ne_one_of_val (by omega) (by omega)
          simp only [f₂, hj0, hj1, hk0, hk1, ↓reduceIte, comp_const]
    obtain ⟨Ψ, hΨ⟩ := (KanComplex.iff.1 inferInstance) f₂ hf₂
    let ℓ : E.PtSimplex (n + 2) e₀ :=
      { map := stdSimplex.δ 2 ≫ Ψ
        comm := by
          ext k : 1
          rw [boundary.ι_ι_assoc, ← Category.assoc]
          by_cases hk0 : k = 0
          · subst hk0
            rw [show stdSimplex.δ (0 : Fin (n + 3)) ≫ stdSimplex.δ (2 : Fin (n + 4)) =
                stdSimplex.δ (1 : Fin (n + 3)) ≫ stdSimplex.δ (0 : Fin (n + 4)) from
                  stdSimplex_δ_comp_δ_le (0 : Fin (n + 3)) 1 (Fin.zero_le _),
              Category.assoc, hΨ 0 (fin_zero_ne_two (by omega))]
            simpa [f₂, const_comp, comp_const] using hσ'_f 1 (fin_one_ne_zero (by omega))
          · by_cases hk1 : k = 1
            · subst hk1
              rw [show stdSimplex.δ (1 : Fin (n + 3)) ≫ stdSimplex.δ (2 : Fin (n + 4)) =
                  stdSimplex.δ (1 : Fin (n + 3)) ≫ stdSimplex.δ (1 : Fin (n + 4)) from
                    stdSimplex_δ_comp_δ_le (1 : Fin (n + 3)) 1 le_rfl,
                Category.assoc, hΨ 1 (fin_one_ne_two (by omega))]
              have h10 : (1 : Fin (n + 4)) ≠ 0 := fin_one_ne_zero (by omega)
              simpa [f₂, h10, const_comp, comp_const] using hσ₁_f 1 (fin_one_ne_zero (by omega))
            · have hk0_v : k.val ≠ 0 := Fin.val_ne_of_ne hk0
              have hk1_v : k.val ≠ 1 := fin_val_ne_one (by omega) hk1
              have h2k : (2 : Fin (n + 3)) ≤ k :=
                Fin.le_def.2 (by rw [fin_val_two_of_lt (by omega)]; omega)
              rw [show stdSimplex.δ k ≫ stdSimplex.δ (2 : Fin (n + 4)) =
                  stdSimplex.δ (2 : Fin (n + 3)) ≫ stdSimplex.δ k.succ from
                    (stdSimplex_δ_comp_δ_le (2 : Fin (n + 3)) k h2k).symm,
                Category.assoc, hΨ k.succ (fin_ne_two_of_val (by omega) (by simp; omega))]
              have hks0 : k.succ ≠ 0 := Fin.succ_ne_zero k
              have hks1 : k.succ ≠ 1 := fin_ne_one_of_val (by omega) (by simp; omega)
              simp [f₂, hks0, hks1, comp_const] }
    let ℓB : B.PtSimplex (n + 2) b₀ := ℓ.comp (.ofSimplex₀ q e₀ b₀ rfl) (by simp)
    have hmul : PtSimplex.MulStruct ℓB α' α₁ (0 : Fin (n + 2)) :=
      { map := Ψ ≫ q
        δ_castSucc_castSucc_map := by
          change (stdSimplex.δ 0 ≫ Ψ) ≫ q = α'.map
          rw [hΨ 0 (fin_zero_ne_two (by omega))]
          simpa [f₂] using hσ'_q
        δ_succ_castSucc_map := by
          change (stdSimplex.δ 1 ≫ Ψ) ≫ q = α₁.map
          rw [hΨ 1 (fin_one_ne_two (by omega))]
          have h10 : (1 : Fin (n + 4)) ≠ 0 := fin_one_ne_zero (by omega)
          simp [f₂, h10, α₁]
        δ_succ_succ_map := by rw [← Category.assoc]; rfl
        δ_map_of_lt := fun j hj ↦ absurd hj (Fin.not_lt_zero _)
        δ_map_of_gt := fun j hj ↦ by
          have hjv : 2 < j.val := by
            have hlt := Fin.lt_def.1 hj
            rw [Fin.val_succ, Fin.val_succ, fin_val_zero] at hlt; exact hlt
          have hj0 : j ≠ 0 := fin_ne_of_val (by rw [fin_val_zero]; omega)
          have hj1 : j ≠ 1 := fin_ne_one_of_val (by omega) (by omega)
          have hj2 : j ≠ 2 := fin_ne_two_of_val (by omega) (by omega)
          rw [← Category.assoc, hΨ j hj2]
          simp [f₂, hj0, hj1, const_comp]; rfl }
    have hℓ_one : KanComplex.π.mk ℓB = 1 := by
      have h1 : KanComplex.π.mk ℓ = 1 := hE₂.elim _ _
      calc KanComplex.π.mk ℓB = KanComplex.π.map q rfl (KanComplex.π.mk ℓ) :=
            (KanComplex.π.map_mk q rfl ℓ).symm
        _ = KanComplex.π.map q rfl 1 := by rw [h1]
        _ = 1 := KanComplex.π.map_one q rfl
    obtain ⟨hℓ_rel⟩ := (KanComplex.π.mk_eq_one_iff ℓB).1 hℓ_one
    have hα₁_eq_α' : KanComplex.π.mk α₁ = KanComplex.π.mk α' :=
      KanComplex.π.mk_eq_mk_iff.2
        ⟨hmul.unique (PtSimplex.MulStruct.oneMul α' (0 : Fin (n + 2))) hℓ_rel (.refl _ _)⟩
    exact hα_eq_α₁.trans hα₁_eq_α'
  · intro c
    induction c with | mk τF
    let τE : E.PtSimplex (n + 1) e₀ :=
      τF.comp (.ofSimplex₀ (fiber q b₀).ι f₀ e₀ rfl) (by simp)
    obtain ⟨hrel⟩ := (KanComplex.π.mk_eq_one_iff τE).1 (hE₁.elim _ _)
    let σ : Δ[n + 2] ⟶ E := hrel.map
    have hσ_f : ∀ j : Fin (n + 3), j ≠ 0 → stdSimplex.δ j ≫ σ = const e₀ := by
      intro j hj
      by_cases hj1 : j = 1
      · subst hj1; exact hrel.δ_succ_map
      · exact hrel.δ_map_of_gt j (by
          change (1 : Fin (n + 3)) < j
          exact lt_of_le_of_ne (Nat.one_le_iff_ne_zero.2 (Fin.val_ne_of_ne hj)) (Ne.symm hj1))
    let α : B.PtSimplex (n + 2) b₀ :=
      { map := σ ≫ q
        comm := by
          ext j : 1
          rw [boundary.ι_ι_assoc, ← Category.assoc]
          by_cases hj0 : j = 0
          · subst hj0
            rw [show stdSimplex.δ 0 ≫ σ = τF.map ≫ (fiber q b₀).ι from hrel.δ_castSucc_map,
              Category.assoc]
            have h0 : (fiber q b₀).ι ≫ q = const b₀ :=
              (range_le_fiber_iff _ q b₀).1 (Subfunctor.range_ι _).le
            rw [h0, comp_const, const_comp, comp_const]; rfl
          · rw [hσ_f j hj0, const_comp, const_comp, comp_const]; rfl }
    refine ⟨KanComplex.π.mk α, ?_⟩
    simp only [toFun, KanComplex.π.lift_mk]
    have hwd := connSucc_wellDefined q e₀ (PtSimplex.RelStruct.refl α 0)
      (exists_lift_ptSimplex_succ q e₀ α).choose_spec.1
      (exists_lift_ptSimplex_succ q e₀ α).choose_spec.2 hσ_f rfl
    refine hwd.trans ?_
    congr 1; ext1
    dsimp only [ptSimplex_of_lift_succ]
    rw [← cancel_mono (fiber q b₀).ι, Subcomplex.lift_ι]
    exact hrel.δ_castSucc_map

private lemma connectingBijSucc_natural {E₁ B₁ E₂ B₂ : SSet.{u}} [KanComplex B₁] [KanComplex B₂]
    (q₁ : E₁ ⟶ B₁) [Fibration q₁] (q₂ : E₂ ⟶ B₂) [Fibration q₂]
    (gE : E₁ ⟶ E₂) (gB : B₁ ⟶ B₂) (hsq : q₁ ≫ gB = gE ≫ q₂)
    (e₁ : E₁ _⦋0⦌) (n : ℕ)
    (hE₁₁ : Subsingleton (KanComplex.π (n + 1) E₁ e₁))
    (hE₁₂ : Subsingleton (KanComplex.π (n + 2) E₁ e₁))
    (hE₂₁ : Subsingleton (KanComplex.π (n + 1) E₂ (gE.app _ e₁)))
    (hE₂₂ : Subsingleton (KanComplex.π (n + 2) E₂ (gE.app _ e₁)))
    (a : KanComplex.π (n + 2) B₁ (q₁.app (op ⦋0⦌) e₁)) :
    let e₂ := gE.app (op ⦋0⦌) e₁
    have hb : gB.app (op ⦋0⦌) (q₁.app (op ⦋0⦌) e₁) = q₂.app (op ⦋0⦌) e₂ :=
      minimal_hom_app_eq hsq e₁
    let gF : (fiber q₁ (q₁.app (op ⦋0⦌) e₁) : SSet.{u}) ⟶
        (fiber q₂ (q₂.app (op ⦋0⦌) e₂) : SSet.{u}) :=
      Subcomplex.lift ((fiber q₁ _).ι ≫ gE) ((range_le_fiber_iff _ q₂ _).2 (by
        rw [Category.assoc, ← hsq, ← Category.assoc]
        have h0 : (fiber q₁ (q₁.app (op ⦋0⦌) e₁)).ι ≫ q₁ = const (q₁.app (op ⦋0⦌) e₁) :=
          (range_le_fiber_iff _ q₁ _).1 (Subfunctor.range_ι _).le
        rw [h0, const_comp, hb]))
    connectingBijSucc q₂ e₂ n hE₂₁ hE₂₂ (KanComplex.π.map gB hb a) =
      KanComplex.π.map gF (Subtype.ext rfl) (connectingBijSucc q₁ e₁ n hE₁₁ hE₁₂ a) := by
  intro e₂ hb gF
  induction a with | mk α
  rw [KanComplex.π.map_mk]
  let σ₁ := (exists_lift_ptSimplex_succ q₁ e₁ α).choose
  have hσ₁_f := (exists_lift_ptSimplex_succ q₁ e₁ α).choose_spec.1
  have hσ₁_q := (exists_lift_ptSimplex_succ q₁ e₁ α).choose_spec.2
  let α₂ : B₂.PtSimplex (n + 2) (q₂.app (op ⦋0⦌) e₂) := α.comp (.ofSimplex₀ gB _ _ hb) (by simp)
  have hσ₂_f : ∀ j : Fin (n + 3), j ≠ 0 → stdSimplex.δ j ≫ (σ₁ ≫ gE) = const e₂ := fun j hj ↦ by
    rw [← Category.assoc, hσ₁_f j hj, const_comp]
  have hσ₂_q : (σ₁ ≫ gE) ≫ q₂ = α₂.map := by
    rw [Category.assoc, ← hsq, ← Category.assoc, hσ₁_q]; rfl
  have hwd := connSucc_wellDefined q₂ e₂ (PtSimplex.RelStruct.refl α₂ 0)
    (exists_lift_ptSimplex_succ q₂ e₂ α₂).choose_spec.1
    (exists_lift_ptSimplex_succ q₂ e₂ α₂).choose_spec.2 hσ₂_f hσ₂_q
  rw [show connectingBijSucc q₂ e₂ n hE₂₁ hE₂₂ (KanComplex.π.mk α₂) = _ from
      KanComplex.π.lift_mk _ _ α₂,
    show connectingBijSucc q₁ e₁ n hE₁₁ hE₁₂ (KanComplex.π.mk α) = _ from
      KanComplex.π.lift_mk _ _ α]
  refine hwd.trans ?_
  rw [KanComplex.π.map_mk]
  congr 1

end ConnectingBijections

/-! ### 2. Main unit and counit weak-equivalence theorems -/

section MainTheorems

private lemma sSetTopAdj_unit_app_zero (X : SSet.{u}) (x : X _⦋0⦌) :
    (sSetTopAdj.unit.app X).app (op ⦋0⦌) x = TopCat.toSSetObj₀Equiv.symm (toTopPoint x) := by
  apply TopCat.toSSetObj₀Equiv.injective
  rw [Equiv.apply_symm_apply]
  let v₀ : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)
  have h0 : TopCat.toSSetObj₀Equiv ((sSetTopAdj.unit.app (Δ[0] : SSet.{u})).app (op ⦋0⦌) v₀) =
      toTopPoint v₀ :=
    ⦋0⦌.toTopHomeo.injective (Subsingleton.elim _ _)
  let f : (Δ[0] : SSet.{u}) ⟶ X := yonedaEquiv.symm x
  have hfx : f.app (op ⦋0⦌) v₀ = x := by
    have : f.app (op ⦋0⦌) v₀ = yonedaEquiv f := rfl
    rw [this, Equiv.apply_symm_apply]
  have hnat := minimal_hom_app_eq (sSetTopAdj.unit.naturality f) v₀
  rw [← hfx, ← toTop_map_toTopPoint f v₀, ← h0]
  have h1 : (sSetTopAdj.unit.app X).app (op ⦋0⦌) (f.app (op ⦋0⦌) v₀) =
      (TopCat.toSSet.map (toTop.map f)).app (op ⦋0⦌)
        ((sSetTopAdj.unit.app (Δ[0] : SSet.{u})).app (op ⦋0⦌) v₀) := hnat
  rw [h1, TauCeti.TopCat.toSSetObj₀Equiv_toSSet_map_app]

private lemma bijective_π_map_eq_base {X Y : SSet.{u}} {n : ℕ}
    (f : X ⟶ Y) {x₁ x₂ : X _⦋0⦌} {y₁ y₂ : Y _⦋0⦌}
    (hx : x₁ = x₂) (hy : y₁ = y₂) {h₁ : f.app (op ⦋0⦌) x₁ = y₁} {h₂ : f.app (op ⦋0⦌) x₂ = y₂}
    (hbij : Function.Bijective (KanComplex.π.map (n := n + 1) f h₁)) :
    Function.Bijective (KanComplex.π.map (n := n + 1) f h₂) := by
  subst hx; subst hy; exact hbij

private lemma bijective_π_unit_connected :
    ∀ (n : ℕ) (B : SSet.{u}) [KanComplex B] (_ : Subsingleton (π₀ B)) (b₀ : B _⦋0⦌),
      Function.Bijective (KanComplex.π.map (n := n + 1) (sSetTopAdj.unit.app B)
        (y := (sSetTopAdj.unit.app B).app (op ⦋0⦌) b₀) rfl) := by
  intro n
  induction n with
  | zero =>
    intro B _ hBconn b₀
    have : Fibration (pathProj B b₀) := fibration_pathProj B b₀
    obtain ⟨M, r, H, hM_min, hMr, hMrp, -, -, -, -⟩ := exists_minimalSubfibration (pathProj B b₀)
    let pM : (M : SSet.{u}) ⟶ B := M.ι ≫ pathProj B b₀
    let m₀ : (M : SSet.{u}) _⦋0⦌ := r.app (op ⦋0⦌) (pathSpaceBase B b₀)
    have hpm₀ : pM.app (op ⦋0⦌) m₀ = b₀ :=
      (minimal_hom_app_eq hMrp (pathSpaceBase B b₀)).trans (pathProj_base B b₀)
    let cP := pathSpaceContr B b₀
    let contrM : (M : SSet.{u}) ⊗ Δ[1] ⟶ (M : SSet.{u}) := M.ι ▷ Δ[1] ≫ cP.val ≫ r
    have hcontrM₀ : ι₀ ≫ contrM = const m₀ := by
      rw [← Category.assoc, ι₀_comp, Category.assoc, ← Category.assoc ι₀, cP.property.1,
        const_comp, comp_const]
    have hcontrM₁ : ι₁ ≫ contrM = 𝟙 (M : SSet.{u}) := by
      rw [← Category.assoc, ι₁_comp, Category.assoc, ← Category.assoc ι₁, cP.property.2,
        Category.id_comp, hMr]
    have : Fibration pM := hM_min.toFibration
    have : KanComplex (M : SSet.{u}) := isFibrant_of_fibration pM
    have hM_contr := subsingleton_π_of_contr contrM hcontrM₀ hcontrM₁
    let cSM := singToTopContr contrM hcontrM₀ hcontrM₁
    have hSM_contr := subsingleton_π_of_contr cSM.val cSM.property.1 cSM.property.2
    let F := (fiber pM b₀ : SSet.{u})
    have hfib : ∀ b : B _⦋0⦌, Nonempty (F ≅ (fiber pM b : SSet.{u})) := fun b ↦
      nonempty_fiber_iso_of_π₀_eq pM (hBconn.elim (π₀.mk b₀) (π₀.mk b))
    have hserre : TauCeti.TopCat.serreFibrations (toTop.map pM) :=
      serreFibrations_toTop_map_of_isMinimalFibration pM hfib
    have : Fibration (TopCat.toSSet.map (toTop.map pM)) :=
      fibration_toSSet_map_of_serreFibrations (toTop.map pM) hserre
    have hnat : pM ≫ sSetTopAdj.unit.app B =
        sSetTopAdj.unit.app (M : SSet.{u}) ≫ TopCat.toSSet.map (toTop.map pM) :=
      sSetTopAdj.unit.naturality pM
    have hη_m₀ : (sSetTopAdj.unit.app (M : SSet.{u})).app (op ⦋0⦌) m₀ =
        TopCat.toSSetObj₀Equiv.symm (toTopPoint m₀) := sSetTopAdj_unit_app_zero _ _
    have hSM_π1 : Subsingleton (KanComplex.π 1 (TopCat.toSSet.obj |M|)
        ((sSetTopAdj.unit.app (M : SSet.{u})).app (op ⦋0⦌) m₀)) := by
      rw [hη_m₀]; exact hSM_contr.2 0
    have hconn := fun a ↦ connectingBijZero_natural pM (TopCat.toSSet.map (toTop.map pM))
      (sSetTopAdj.unit.app (M : SSet.{u})) (sSetTopAdj.unit.app B) hnat m₀
      hM_contr.1 (hM_contr.2 0) hSM_contr.1 hSM_π1 a
    let eB := TopCat.toSSetObj₀Equiv.symm (toTopPoint (pM.app (op ⦋0⦌) m₀))
    let gF : (fiber pM (pM.app (op ⦋0⦌) m₀) : SSet.{u}) ⟶
        (fiber (TopCat.toSSet.map (toTop.map pM))
          ((TopCat.toSSet.map (toTop.map pM)).app (op ⦋0⦌)
            ((sSetTopAdj.unit.app (M : SSet.{u})).app (op ⦋0⦌) m₀)) : SSet.{u}) :=
      Subcomplex.lift ((fiber pM _).ι ≫ sSetTopAdj.unit.app (M : SSet.{u}))
        ((range_le_fiber_iff _ _ _).2 (by
          rw [Category.assoc, ← hnat, ← Category.assoc]
          have h0 : (fiber pM (pM.app (op ⦋0⦌) m₀)).ι ≫ pM = const (pM.app (op ⦋0⦌) m₀) :=
            (range_le_fiber_iff _ pM _).1 (Subfunctor.range_ι _).le
          rw [h0, const_comp]
          exact congrArg const (minimal_hom_app_eq hnat m₀)))
    have hη_b₀ : (TopCat.toSSet.map (toTop.map pM)).app (op ⦋0⦌)
        ((sSetTopAdj.unit.app (M : SSet.{u})).app (op ⦋0⦌) m₀) = eB := by
      rw [hη_m₀]; simp [eB, toTop_map_toTopPoint]
    let eFib : (fiber (TopCat.toSSet.map (toTop.map pM))
        ((TopCat.toSSet.map (toTop.map pM)).app (op ⦋0⦌)
          ((sSetTopAdj.unit.app (M : SSet.{u})).app (op ⦋0⦌) m₀)) : SSet.{u}) ≅
        TopCat.toSSet.obj |(fiber pM (pM.app (op ⦋0⦌) m₀) : SSet.{u})| :=
      (Subcomplex.eqToIso (by rw [hη_b₀])) ≪≫ (toSSetToTopFiberIso pM (pM.app (op ⦋0⦌) m₀)).symm
    have hgF_eq : gF ≫ eFib.hom =
        sSetTopAdj.unit.app (fiber pM (pM.app (op ⦋0⦌) m₀) : SSet.{u}) := by
      rw [← cancel_mono eFib.inv, Category.assoc, Iso.hom_inv_id, Category.comp_id,
        ← cancel_mono (fiber _ _).ι, Category.assoc]
      have hfac : gF ≫ (fiber _ _).ι = (fiber pM _).ι ≫ sSetTopAdj.unit.app (M : SSet.{u}) :=
        Subcomplex.lift_ι _ _
      rw [hfac]
      have hfib_ι : eFib.inv ≫ (fiber _ _).ι =
          TopCat.toSSet.map (toTop.map (fiber pM (pM.app (op ⦋0⦌) m₀)).ι) := by
        change ((toSSetToTopFiberIso pM (pM.app (op ⦋0⦌) m₀)).hom ≫
            Subcomplex.homOfLE (by rw [hη_b₀])) ≫ (fiber _ _).ι = _
        rw [Category.assoc, Subcomplex.homOfLE_ι, toSSetToTopFiberIso_hom_ι]
      rw [hfib_ι]
      exact sSetTopAdj.unit.naturality (fiber pM (pM.app (op ⦋0⦌) m₀)).ι
    have hgF_bij : Function.Bijective (mapπ₀ gF) := by
      have hcomp : mapπ₀ eFib.hom ∘ mapπ₀ gF =
          mapπ₀ (sSetTopAdj.unit.app (fiber pM (pM.app (op ⦋0⦌) m₀) : SSet.{u})) := by
        funext c; rw [Function.comp_apply, ← mapπ₀_comp_apply, hgF_eq]
      have heFib_bij : Function.Bijective (mapπ₀ eFib.hom) :=
        Function.bijective_iff_has_inverse.2 ⟨mapπ₀ eFib.inv,
          fun c ↦ by rw [← mapπ₀_comp_apply, Iso.hom_inv_id, mapπ₀_id_apply],
          fun c ↦ by rw [← mapπ₀_comp_apply, Iso.inv_hom_id, mapπ₀_id_apply]⟩
      exact (Function.Bijective.of_comp_iff' heFib_bij _).1
        (hcomp.symm ▸ bijective_mapπ₀_unit _)
    have hbij_at_pm₀ : Function.Bijective (KanComplex.π.map (n := 1) (sSetTopAdj.unit.app B)
        (x := pM.app (op ⦋0⦌) m₀) (y := (TopCat.toSSet.map (toTop.map pM)).app (op ⦋0⦌)
          ((sSetTopAdj.unit.app (M : SSet.{u})).app (op ⦋0⦌) m₀))
        (minimal_hom_app_eq hnat m₀)) := by
      have hfun : connectingBijZero (TopCat.toSSet.map (toTop.map pM)) _ hSM_contr.1 hSM_π1 ∘
          KanComplex.π.map (n := 1) (sSetTopAdj.unit.app B) (minimal_hom_app_eq hnat m₀) =
          mapπ₀ gF ∘ connectingBijZero pM m₀ hM_contr.1 (hM_contr.2 0) :=
        funext hconn
      exact (Function.Bijective.of_comp_iff' (connectingBijZero _ _ _ _).bijective _).1
        (hfun.symm ▸ hgF_bij.comp (connectingBijZero pM m₀ hM_contr.1 (hM_contr.2 0)).bijective)
    exact bijective_π_map_eq_base (sSetTopAdj.unit.app B) hpm₀
      ((minimal_hom_app_eq hnat m₀).symm.trans
        (congrArg ((sSetTopAdj.unit.app B).app (op ⦋0⦌)) hpm₀))
      hbij_at_pm₀
  | succ n ih =>
    intro B _ hBconn b₀
    have : Fibration (pathProj B b₀) := fibration_pathProj B b₀
    obtain ⟨M, r, H, hM_min, hMr, hMrp, -, -, -, -⟩ := exists_minimalSubfibration (pathProj B b₀)
    let pM : (M : SSet.{u}) ⟶ B := M.ι ≫ pathProj B b₀
    let m₀ : (M : SSet.{u}) _⦋0⦌ := r.app (op ⦋0⦌) (pathSpaceBase B b₀)
    have hpm₀ : pM.app (op ⦋0⦌) m₀ = b₀ :=
      (minimal_hom_app_eq hMrp (pathSpaceBase B b₀)).trans (pathProj_base B b₀)
    let cP := pathSpaceContr B b₀
    let contrM : (M : SSet.{u}) ⊗ Δ[1] ⟶ (M : SSet.{u}) := M.ι ▷ Δ[1] ≫ cP.val ≫ r
    have hcontrM₀ : ι₀ ≫ contrM = const m₀ := by
      rw [← Category.assoc, ι₀_comp, Category.assoc, ← Category.assoc ι₀, cP.property.1,
        const_comp, comp_const]
    have hcontrM₁ : ι₁ ≫ contrM = 𝟙 (M : SSet.{u}) := by
      rw [← Category.assoc, ι₁_comp, Category.assoc, ← Category.assoc ι₁, cP.property.2,
        Category.id_comp, hMr]
    have : Fibration pM := hM_min.toFibration
    have : KanComplex (M : SSet.{u}) := isFibrant_of_fibration pM
    have hM_contr := subsingleton_π_of_contr contrM hcontrM₀ hcontrM₁
    let cSM := singToTopContr contrM hcontrM₀ hcontrM₁
    have hSM_contr := subsingleton_π_of_contr cSM.val cSM.property.1 cSM.property.2
    let F := (fiber pM b₀ : SSet.{u})
    have hfib : ∀ b : B _⦋0⦌, Nonempty (F ≅ (fiber pM b : SSet.{u})) := fun b ↦
      nonempty_fiber_iso_of_π₀_eq pM (hBconn.elim (π₀.mk b₀) (π₀.mk b))
    have hserre : TauCeti.TopCat.serreFibrations (toTop.map pM) :=
      serreFibrations_toTop_map_of_isMinimalFibration pM hfib
    have : Fibration (TopCat.toSSet.map (toTop.map pM)) :=
      fibration_toSSet_map_of_serreFibrations (toTop.map pM) hserre
    have hnat : pM ≫ sSetTopAdj.unit.app B =
        sSetTopAdj.unit.app (M : SSet.{u}) ≫ TopCat.toSSet.map (toTop.map pM) :=
      sSetTopAdj.unit.naturality pM
    have hη_m₀ : (sSetTopAdj.unit.app (M : SSet.{u})).app (op ⦋0⦌) m₀ =
        TopCat.toSSetObj₀Equiv.symm (toTopPoint m₀) := sSetTopAdj_unit_app_zero _ _
    have hSM_π1 : Subsingleton (KanComplex.π (n + 1) (TopCat.toSSet.obj |M|)
        ((sSetTopAdj.unit.app (M : SSet.{u})).app (op ⦋0⦌) m₀)) := by
      rw [hη_m₀]; exact hSM_contr.2 n
    have hSM_π2 : Subsingleton (KanComplex.π (n + 2) (TopCat.toSSet.obj |M|)
        ((sSetTopAdj.unit.app (M : SSet.{u})).app (op ⦋0⦌) m₀)) := by
      rw [hη_m₀]; exact hSM_contr.2 (n + 1)
    have hconn := fun a ↦ connectingBijSucc_natural pM (TopCat.toSSet.map (toTop.map pM))
      (sSetTopAdj.unit.app (M : SSet.{u})) (sSetTopAdj.unit.app B) hnat m₀ n
      (hM_contr.2 n) (hM_contr.2 (n + 1)) hSM_π1 hSM_π2 a
    let F₀ := (fiber pM (pM.app (op ⦋0⦌) m₀) : SSet.{u})
    let f₀ : F₀ _⦋0⦌ := ⟨m₀, mem_fiber_self pM m₀⟩
    let eB := TopCat.toSSetObj₀Equiv.symm (toTopPoint (pM.app (op ⦋0⦌) m₀))
    let FS := (fiber (TopCat.toSSet.map (toTop.map pM))
        ((TopCat.toSSet.map (toTop.map pM)).app (op ⦋0⦌)
          ((sSetTopAdj.unit.app (M : SSet.{u})).app (op ⦋0⦌) m₀)) : SSet.{u})
    let gF : F₀ ⟶ FS :=
      Subcomplex.lift ((fiber pM _).ι ≫ sSetTopAdj.unit.app (M : SSet.{u}))
        ((range_le_fiber_iff _ _ _).2 (by
          rw [Category.assoc, ← hnat, ← Category.assoc]
          have h0 : (fiber pM (pM.app (op ⦋0⦌) m₀)).ι ≫ pM = const (pM.app (op ⦋0⦌) m₀) :=
            (range_le_fiber_iff _ pM _).1 (Subfunctor.range_ι _).le
          rw [h0, const_comp]
          exact congrArg const (minimal_hom_app_eq hnat m₀)))
    have hη_b₀ : (TopCat.toSSet.map (toTop.map pM)).app (op ⦋0⦌)
        ((sSetTopAdj.unit.app (M : SSet.{u})).app (op ⦋0⦌) m₀) = eB := by
      rw [hη_m₀]; simp [eB, toTop_map_toTopPoint]
    let eFib : FS ≅ TopCat.toSSet.obj |F₀| :=
      (Subcomplex.eqToIso (by rw [hη_b₀])) ≪≫ (toSSetToTopFiberIso pM (pM.app (op ⦋0⦌) m₀)).symm
    have hgF_eq : gF ≫ eFib.hom = sSetTopAdj.unit.app F₀ := by
      rw [← cancel_mono eFib.inv, Category.assoc, Iso.hom_inv_id, Category.comp_id,
        ← cancel_mono (fiber _ _).ι, Category.assoc]
      have hfac : gF ≫ (fiber _ _).ι = (fiber pM _).ι ≫ sSetTopAdj.unit.app (M : SSet.{u}) :=
        Subcomplex.lift_ι _ _
      rw [hfac]
      have hfib_ι : eFib.inv ≫ (fiber _ _).ι =
          TopCat.toSSet.map (toTop.map (fiber pM (pM.app (op ⦋0⦌) m₀)).ι) := by
        change ((toSSetToTopFiberIso pM (pM.app (op ⦋0⦌) m₀)).hom ≫
            Subcomplex.homOfLE (by rw [hη_b₀])) ≫ (fiber _ _).ι = _
        rw [Category.assoc, Subcomplex.homOfLE_ι, toSSetToTopFiberIso_hom_ι]
      rw [hfib_ι]
      exact sSetTopAdj.unit.naturality (fiber pM (pM.app (op ⦋0⦌) m₀)).ι
    let C := connectedComponent F₀ f₀
    let f₀C : (C : SSet.{u}) _⦋0⦌ := ⟨f₀, mem_connectedComponent_self F₀ f₀⟩
    have hunitC : Function.Bijective (KanComplex.π.map (n := n + 1)
        (sSetTopAdj.unit.app (C : SSet.{u})) (x := f₀C) (y := (sSetTopAdj.unit.app _).app _ f₀C)
        rfl) := ih C (connectedComponent_π₀_subsingleton F₀ f₀) f₀C
    have hunitF₀ : Function.Bijective (KanComplex.π.map (n := n + 1) (sSetTopAdj.unit.app F₀)
        (x := f₀) (y := (sSetTopAdj.unit.app F₀).app (op ⦋0⦌) f₀) rfl) := by
      have hnatC : C.ι ≫ sSetTopAdj.unit.app F₀ =
          sSetTopAdj.unit.app (C : SSet.{u}) ≫ TopCat.toSSet.map (toTop.map C.ι) :=
        sSetTopAdj.unit.naturality C.ι
      have hnatC_pt : (TopCat.toSSet.map (toTop.map C.ι)).app (op ⦋0⦌)
            ((sSetTopAdj.unit.app (C : SSet.{u})).app (op ⦋0⦌) f₀C) =
          (sSetTopAdj.unit.app F₀).app (op ⦋0⦌) f₀ :=
        (minimal_hom_app_eq hnatC f₀C).symm
      have hf₀C : C.ι.app (op ⦋0⦌) f₀C = f₀ := rfl
      have hsqC : KanComplex.π.map (n := n + 1) (sSetTopAdj.unit.app F₀) rfl ∘
          KanComplex.π.map (n := n + 1) C.ι hf₀C =
          KanComplex.π.map (n := n + 1) (TopCat.toSSet.map (toTop.map C.ι)) hnatC_pt ∘
          KanComplex.π.map (n := n + 1) (sSetTopAdj.unit.app (C : SSet.{u})) rfl := by
        funext a
        rw [Function.comp_apply, Function.comp_apply]
        induction a with | mk p
        rw [KanComplex.π.map_mk, KanComplex.π.map_mk, KanComplex.π.map_mk, KanComplex.π.map_mk]
        congr 1; ext1
        change (p.map ≫ C.ι) ≫ sSetTopAdj.unit.app F₀ =
          (p.map ≫ sSetTopAdj.unit.app (C : SSet.{u})) ≫ TopCat.toSSet.map (toTop.map C.ι)
        rw [Category.assoc, Category.assoc, hnatC]
      have hbij_top := bijective_π_map_toSSet_toTop_connectedComponent_ι F₀ f₀ n
      have hη_f₀C : (sSetTopAdj.unit.app (C : SSet.{u})).app (op ⦋0⦌) f₀C =
          TopCat.toSSetObj₀Equiv.symm (toTopPoint f₀C) := sSetTopAdj_unit_app_zero _ _
      have hη_f₀ : (sSetTopAdj.unit.app F₀).app (op ⦋0⦌) f₀ =
          TopCat.toSSetObj₀Equiv.symm (toTopPoint f₀) := sSetTopAdj_unit_app_zero _ _
      have hbij_top' : Function.Bijective (KanComplex.π.map (n := n + 1)
          (TopCat.toSSet.map (toTop.map C.ι)) hnatC_pt) :=
        bijective_π_map_eq_base (TopCat.toSSet.map (toTop.map C.ι))
          hη_f₀C.symm hη_f₀.symm hbij_top
      have hbij_comp : Function.Bijective
          (KanComplex.π.map (n := n + 1) (sSetTopAdj.unit.app F₀) rfl ∘
            KanComplex.π.map (n := n + 1) C.ι hf₀C) := by
        rw [hsqC]; exact hbij_top'.comp hunitC
      exact (Function.Bijective.of_comp_iff _ (bijective_π_map_connectedComponent_ι F₀ f₀ n)).1
        hbij_comp
    let f₀S : FS _⦋0⦌ := ⟨(sSetTopAdj.unit.app (M : SSet.{u})).app (op ⦋0⦌) m₀,
      mem_fiber_self (TopCat.toSSet.map (toTop.map pM)) _⟩
    have hgF_bij : Function.Bijective (KanComplex.π.map (n := n + 1) gF
        (x := f₀) (y := f₀S) (Subtype.ext rfl)) := by
      have heFib_pt : eFib.hom.app (op ⦋0⦌) f₀S = (sSetTopAdj.unit.app F₀).app (op ⦋0⦌) f₀ := by
        rw [show f₀S = gF.app (op ⦋0⦌) f₀ from Subtype.ext rfl]
        exact minimal_hom_app_eq hgF_eq f₀
      have hcomp : KanComplex.π.map (n := n + 1) eFib.hom heFib_pt ∘
          KanComplex.π.map (n := n + 1) gF (Subtype.ext rfl) =
          KanComplex.π.map (n := n + 1) (sSetTopAdj.unit.app F₀) rfl := by
        funext a
        rw [Function.comp_apply, KanComplex.π.map_map]
        induction a with | mk p
        rw [KanComplex.π.map_mk, KanComplex.π.map_mk]
        congr 1; ext1
        change p.map ≫ gF ≫ eFib.hom = p.map ≫ sSetTopAdj.unit.app F₀
        rw [hgF_eq]
      have heFib_bij : Function.Bijective (KanComplex.π.map (n := n + 1) eFib.hom heFib_pt) := by
        have hinv : eFib.inv.app (op ⦋0⦌) ((sSetTopAdj.unit.app F₀).app (op ⦋0⦌) f₀) = f₀S := by
          rw [← heFib_pt]; exact minimal_hom_app_eq eFib.hom_inv_id f₀S
        refine Function.bijective_iff_has_inverse.2 ⟨KanComplex.π.map (n := n + 1) eFib.inv hinv,
          fun a ↦ ?_, fun b ↦ ?_⟩
        · induction a with | mk p
          rw [KanComplex.π.map_mk, KanComplex.π.map_mk]; congr 1; ext1
          change (p.map ≫ eFib.hom) ≫ eFib.inv = p.map
          rw [Category.assoc, eFib.hom_inv_id, Category.comp_id]
        · induction b with | mk p
          rw [KanComplex.π.map_mk, KanComplex.π.map_mk]; congr 1; ext1
          change (p.map ≫ eFib.inv) ≫ eFib.hom = p.map
          rw [Category.assoc, eFib.inv_hom_id, Category.comp_id]
      exact (Function.Bijective.of_comp_iff' heFib_bij _).1 (hcomp.symm ▸ hunitF₀)
    have hbij_at_pm₀ : Function.Bijective (KanComplex.π.map (n := n + 2) (sSetTopAdj.unit.app B)
        (x := pM.app (op ⦋0⦌) m₀) (y := (TopCat.toSSet.map (toTop.map pM)).app (op ⦋0⦌)
          ((sSetTopAdj.unit.app (M : SSet.{u})).app (op ⦋0⦌) m₀))
        (minimal_hom_app_eq hnat m₀)) := by
      have hfun : connectingBijSucc (TopCat.toSSet.map (toTop.map pM)) _ n hSM_π1 hSM_π2 ∘
          KanComplex.π.map (n := n + 2) (sSetTopAdj.unit.app B) (minimal_hom_app_eq hnat m₀) =
          KanComplex.π.map (n := n + 1) gF (Subtype.ext rfl) ∘
          connectingBijSucc pM m₀ n (hM_contr.2 n) (hM_contr.2 (n + 1)) :=
        funext hconn
      exact (Function.Bijective.of_comp_iff' (connectingBijSucc _ _ n _ _).bijective _).1
        (hfun.symm ▸ hgF_bij.comp
          (connectingBijSucc pM m₀ n (hM_contr.2 n) (hM_contr.2 (n + 1))).bijective)
    exact bijective_π_map_eq_base (sSetTopAdj.unit.app B) hpm₀
      ((minimal_hom_app_eq hnat m₀).symm.trans
        (congrArg ((sSetTopAdj.unit.app B).app (op ⦋0⦌)) hpm₀))
      hbij_at_pm₀

/-- **Unit Weak Equivalence Theorem**: for every Kan complex `K : SSet.{u}`, the adjunction unit
`sSetTopAdj.unit.app K : K ⟶ TopCat.toSSet.obj |K|` is a simplicial weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_sSetTopAdj_unit (K : SSet.{u}) [KanComplex K] :
    IsWeakHomotopyEquivalence (sSetTopAdj.unit.app K) := by
  let u : K ⟶ TopCat.toSSet.obj |K| := sSetTopAdj.unit.app K
  change IsWeakHomotopyEquivalence u
  refine isWeakHomotopyEquivalence_of_bijective_π (f := u) (bijective_mapπ₀_unit K) fun n x ↦ ?_
  let C := connectedComponent K x
  let xC : (C : SSet.{u}) _⦋0⦌ := ⟨x, mem_connectedComponent_self K x⟩
  have hunitC := bijective_π_unit_connected n C (connectedComponent_π₀_subsingleton K x) xC
  have hnatC : C.ι ≫ sSetTopAdj.unit.app K =
      sSetTopAdj.unit.app (C : SSet.{u}) ≫ TopCat.toSSet.map (toTop.map C.ι) :=
    sSetTopAdj.unit.naturality C.ι
  have hnatC_pt : (TopCat.toSSet.map (toTop.map C.ι)).app (op ⦋0⦌)
        ((sSetTopAdj.unit.app (C : SSet.{u})).app (op ⦋0⦌) xC) =
      (sSetTopAdj.unit.app K).app (op ⦋0⦌) x :=
    (minimal_hom_app_eq hnatC xC).symm
  have hxC : C.ι.app (op ⦋0⦌) xC = x := rfl
  have hsqC : KanComplex.π.map (n := n + 1) u rfl ∘
      KanComplex.π.map (n := n + 1) C.ι hxC =
      KanComplex.π.map (n := n + 1) (TopCat.toSSet.map (toTop.map C.ι)) hnatC_pt ∘
      KanComplex.π.map (n := n + 1) (sSetTopAdj.unit.app (C : SSet.{u})) rfl := by
    funext a
    rw [Function.comp_apply, Function.comp_apply]
    induction a with | mk p
    rw [KanComplex.π.map_mk, KanComplex.π.map_mk, KanComplex.π.map_mk, KanComplex.π.map_mk]
    congr 1; ext1
    change (p.map ≫ C.ι) ≫ sSetTopAdj.unit.app K =
      (p.map ≫ sSetTopAdj.unit.app (C : SSet.{u})) ≫ TopCat.toSSet.map (toTop.map C.ι)
    rw [Category.assoc, Category.assoc, hnatC]
  have hbij_top := bijective_π_map_toSSet_toTop_connectedComponent_ι K x n
  have hη_xC : (sSetTopAdj.unit.app (C : SSet.{u})).app (op ⦋0⦌) xC =
      TopCat.toSSetObj₀Equiv.symm (toTopPoint xC) := sSetTopAdj_unit_app_zero _ _
  have hη_x : (sSetTopAdj.unit.app K).app (op ⦋0⦌) x =
      TopCat.toSSetObj₀Equiv.symm (toTopPoint x) := sSetTopAdj_unit_app_zero _ _
  have hbij_top' : Function.Bijective (KanComplex.π.map (n := n + 1)
      (TopCat.toSSet.map (toTop.map C.ι)) hnatC_pt) :=
    bijective_π_map_eq_base (TopCat.toSSet.map (toTop.map C.ι)) hη_xC.symm hη_x.symm hbij_top
  have hbij_comp : Function.Bijective (KanComplex.π.map (n := n + 1) u rfl ∘
      KanComplex.π.map (n := n + 1) C.ι hxC) := by
    rw [hsqC]; exact hbij_top'.comp hunitC
  exact (Function.Bijective.of_comp_iff _ (bijective_π_map_connectedComponent_ι K x n)).1 hbij_comp

/-- If `TopCat.toSSet.map f` is a simplicial weak homotopy equivalence, then `f` is a topological
weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_of_toSSet_map {X Y : TopCat.{u}} (f : X ⟶ Y)
    [IsWeakHomotopyEquivalence (TopCat.toSSet.map f)] :
    f.hom.IsWeakHomotopyEquivalence := by
  obtain ⟨hπ₀, hπ⟩ := bijective_π_of_isWeakHomotopyEquivalence (TopCat.toSSet.map f)
  rw [ContinuousMap.isWeakHomotopyEquivalence_iff_joined]
  refine ⟨fun y ↦ ?_, fun a b hab ↦ ?_, fun n x ↦ ?_⟩
  · obtain ⟨c, hc⟩ := hπ₀.2 (π₀.mk (TopCat.toSSetObj₀Equiv.symm y))
    induction c using π₀.rec with | mk p
    refine ⟨TopCat.toSSetObj₀Equiv p, ?_⟩
    rw [mapπ₀_mk, TauCeti.TopCat.π₀_mk_eq_zerothHomotopyEquiv_mk,
      TauCeti.TopCat.π₀_mk_eq_zerothHomotopyEquiv_mk,
      TauCeti.TopCat.toSSetObj₀Equiv_toSSet_map_app, Equiv.apply_symm_apply] at hc
    exact Quotient.exact (TopCat.zerothHomotopyEquiv.injective hc)
  · have heq : mapπ₀ (TopCat.toSSet.map f) (π₀.mk (TopCat.toSSetObj₀Equiv.symm a)) =
        mapπ₀ (TopCat.toSSet.map f) (π₀.mk (TopCat.toSSetObj₀Equiv.symm b)) := by
      rw [mapπ₀_mk, mapπ₀_mk, TauCeti.TopCat.π₀_mk_eq_zerothHomotopyEquiv_mk,
        TauCeti.TopCat.π₀_mk_eq_zerothHomotopyEquiv_mk,
        TauCeti.TopCat.toSSetObj₀Equiv_toSSet_map_app,
        TauCeti.TopCat.toSSetObj₀Equiv_toSSet_map_app,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact congrArg _ (ZerothHomotopy.sound hab.somePath)
    have h1 := hπ₀.1 heq
    rw [TauCeti.TopCat.π₀_mk_eq_zerothHomotopyEquiv_mk,
      TauCeti.TopCat.π₀_mk_eq_zerothHomotopyEquiv_mk,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1
    exact Quotient.exact (TopCat.zerothHomotopyEquiv.injective h1)
  · have hfx : (TopCat.toSSet.map f).app (op ⦋0⦌) (TopCat.toSSetObj₀Equiv.symm x) =
        TopCat.toSSetObj₀Equiv.symm (f x) :=
      TauCeti.TopCat.toSSet_map_app_toSSetObj₀Equiv_symm f x
    have hsq : TopCat.toSSetPiEquivHomotopyGroup Y (f x) n ∘
        KanComplex.π.map (n := n + 1) (TopCat.toSSet.map f) hfx =
        HomotopyGroup.map f.hom rfl ∘ TopCat.toSSetPiEquivHomotopyGroup X x n :=
      funext fun a ↦ TopCat.toSSetPiEquivHomotopyGroup_map f a
    have hbij_sing := bijective_π_map_congr_pub (TopCat.toSSet.map f) rfl hfx
      (hπ n (TopCat.toSSetObj₀Equiv.symm x))
    have hcomp : Function.Bijective (HomotopyGroup.map f.hom rfl ∘
        TopCat.toSSetPiEquivHomotopyGroup X x n) :=
      hsq ▸ (TopCat.toSSetPiEquivHomotopyGroup Y (f x) n).bijective.comp hbij_sing
    exact (Function.Bijective.of_comp_iff _ (TopCat.toSSetPiEquivHomotopyGroup X x n).bijective).1
      hcomp

/-- **Counit Weak Equivalence Theorem**: for every topological space `Y : TopCat.{u}`, the
adjunction counit `(sSetTopAdj.counit.app Y).hom : |TopCat.toSSet.obj Y| → Y` is a topological
weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_sSetTopAdj_counit (Y : TopCat.{u}) :
    (sSetTopAdj.counit.app Y).hom.IsWeakHomotopyEquivalence := by
  have htri : sSetTopAdj.unit.app (TopCat.toSSet.obj Y) ≫
      TopCat.toSSet.map (sSetTopAdj.counit.app Y) = 𝟙 (TopCat.toSSet.obj Y) :=
    sSetTopAdj.right_triangle_components Y
  have : IsWeakHomotopyEquivalence (sSetTopAdj.unit.app (TopCat.toSSet.obj Y)) :=
    isWeakHomotopyEquivalence_sSetTopAdj_unit (TopCat.toSSet.obj Y)
  have : IsWeakHomotopyEquivalence
      (sSetTopAdj.unit.app (TopCat.toSSet.obj Y) ≫
        TopCat.toSSet.map (sSetTopAdj.counit.app Y)) := by
    rw [htri]; exact IsWeakHomotopyEquivalence.of_isIso (𝟙 (TopCat.toSSet.obj Y))
  have : IsWeakHomotopyEquivalence (TopCat.toSSet.map (sSetTopAdj.counit.app Y)) :=
    IsWeakHomotopyEquivalence.of_precomp (sSetTopAdj.unit.app (TopCat.toSSet.obj Y))
      (TopCat.toSSet.map (sSetTopAdj.counit.app Y))
  exact isWeakHomotopyEquivalence_of_toSSet_map (sSetTopAdj.counit.app Y)

end MainTheorems

end SSet
