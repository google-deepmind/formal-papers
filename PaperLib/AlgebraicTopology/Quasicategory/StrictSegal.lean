module

public import PaperLib.AlgebraicTopology.Quasicategory.CategoricalFibration
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction

import TauCeti.AlgebraicTopology.Quasicategory.HomotopyCategory

/-!
# Spines and the Grothendieck–Joyal Nerve Theorem

Spine subcomplexes `sp[n] ⊆ Δ[n]`, Joyal's inner-anodyne spine theorem, and the six-way
Grothendieck–Joyal characterization of strict Segal simplicial sets and nerves of small categories.

## Main declarations
* `SSet.stdSimplex.spineSubcomplex`, `SSet.stdSimplex.spineSubcomplexHomEquiv`,
  `SSet.stdSimplex.spine_yonedaEquiv_eq_spineSubcomplexHomEquiv`: `sp[n] ⊆ Δ[n]` and path bijection.
* `SSet.stdSimplex.innerAnodyneExtensions_spineSubcomplex_ι`,
  `SSet.stdSimplex.hasLiftingProperty_spineSubcomplex_ι`: Joyal's spine theorem.
* `SSet.isStrictSegal_tfae`: 6-way Grothendieck–Joyal nerve `TFAE`, pairwise `iff`s, and witnesses.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite SimplexCategory Simplicial
  SimplicialObject.Truncated SimplexCategory.Truncated

universe u

namespace SSet.stdSimplex

/-! ### Spine subcomplexes and simplicial paths -/

/-- The spine subcomplex `sp[n] ⊆ Δ[n]`: `⊤` (`Δ[0]`) for `n = 0`, and for `n = m + 1` the union
of the ranges of `stdSimplex.map (mkOfSucc i) : Δ[1] ⟶ Δ[m + 1]`. -/
@[expose]
def spineSubcomplex (n : ℕ) : (Δ[n] : SSet.{u}).Subcomplex :=
  match n with
  | 0 => ⊤
  | m + 1 => ⨆ i : Fin (m + 1), Subcomplex.range (stdSimplex.map (mkOfSucc i))

/-- Definitional unfolding of `SSet.stdSimplex.spineSubcomplex`. -/
theorem spineSubcomplex_def (n : ℕ) :
    spineSubcomplex.{u} n = match n with
      | 0 => ⊤
      | m + 1 => ⨆ i : Fin (m + 1), Subcomplex.range (stdSimplex.map (mkOfSucc i)) := rfl

/-- The `0`-th spine subcomplex is `⊤` (`Δ[0]`). -/
@[simp, grind =] theorem spineSubcomplex_zero : spineSubcomplex.{u} 0 = ⊤ := rfl

/-- For `n = m + 1 ≥ 1`, `spineSubcomplex (m + 1)` is the union of the principal-edge ranges. -/
theorem spineSubcomplex_succ (m : ℕ) :
    spineSubcomplex.{u} (m + 1) =
      ⨆ i : Fin (m + 1), Subcomplex.range (stdSimplex.map (mkOfSucc i)) := rfl

/-- The `1`-st spine subcomplex is `⊤` (`Δ[1]`). -/
@[simp, grind =]
theorem spineSubcomplex_one : spineSubcomplex.{u} 1 = ⊤ := by
  rw [spineSubcomplex_succ, top_le_iff.mp (le_trans _ (le_iSup _ (0 : Fin 1)))]
  have hmk : mkOfSucc (0 : Fin 1) = 𝟙 ⦋1⦌ := by ext j; fin_cases j <;> rfl
  rw [hmk, CategoryTheory.Functor.map_id, Subcomplex.range_eq_top]

/-- The `2`-nd spine subcomplex coincides with the inner `2`-horn `Λ[2, 1]`. -/
@[simp, grind =]
theorem spineSubcomplex_two : spineSubcomplex.{u} 2 = Λ[2, 1] := by
  apply le_antisymm
  · rw [spineSubcomplex_succ, iSup_le_iff]; intro i; fin_cases i
    · dsimp; rw [mkOfSucc_zero_eq_δ]; exact (range_δ 2).le.trans (face_le_horn 2 1 (by decide))
    · dsimp; rw [mkOfSucc_one_eq_δ]; exact (range_δ 0).le.trans (face_le_horn 0 1 (by decide))
  · rw [horn_eq_iSup, iSup_le_iff]; rintro ⟨j, hj⟩; fin_cases j
    · dsimp; rw [← range_δ, show stdSimplex.δ (0 : Fin 3) = stdSimplex.map (SimplexCategory.δ 0)
        from rfl, ← mkOfSucc_one_eq_δ]
      exact le_iSup (fun i : Fin 2 ↦ Subcomplex.range (stdSimplex.map (mkOfSucc i))) 1
    · exact absurd rfl hj
    · dsimp; rw [← range_δ, show stdSimplex.δ (2 : Fin 3) = stdSimplex.map (SimplexCategory.δ 2)
        from rfl, ← mkOfSucc_zero_eq_δ]
      exact le_iSup (fun i : Fin 2 ↦ Subcomplex.range (stdSimplex.map (mkOfSucc i))) 0

/-- Every principal edge `stdSimplex.map (mkOfSucc i)` factors through `spineSubcomplex (m + 1)`. -/
theorem range_map_mkOfSucc_le_spineSubcomplex {m : ℕ} (i : Fin (m + 1)) :
    Subcomplex.range (stdSimplex.{u}.map (mkOfSucc i)) ≤ spineSubcomplex.{u} (m + 1) :=
  le_iSup (fun j : Fin (m + 1) ↦ Subcomplex.range (stdSimplex.{u}.map (mkOfSucc j))) i

/-- The `i`-th principal edge morphism `Δ[1] ⟶ spineSubcomplex (m + 1)`. -/
@[expose]
def spineEdge {m : ℕ} (i : Fin (m + 1)) : Δ[1] ⟶ (spineSubcomplex.{u} (m + 1) : SSet.{u}) :=
  Subcomplex.lift (stdSimplex.{u}.map (mkOfSucc i)) (range_map_mkOfSucc_le_spineSubcomplex i)

/-- Propositional unfolding of `SSet.stdSimplex.spineEdge`. -/
theorem spineEdge_def {m : ℕ} (i : Fin (m + 1)) : spineEdge.{u} i =
    Subcomplex.lift (stdSimplex.{u}.map (mkOfSucc i)) (range_map_mkOfSucc_le_spineSubcomplex i) :=
  rfl

/-- Composing `spineEdge i` with the spine inclusion recovers the `i`-th principal edge of
`Δ[m + 1]`. -/
@[reassoc (attr := simp)]
theorem spineEdge_ι {m : ℕ} (i : Fin (m + 1)) :
    spineEdge.{u} i ≫ (spineSubcomplex.{u} (m + 1)).ι = stdSimplex.{u}.map (mkOfSucc i) := rfl

/-- Every `0`-simplex of `Δ[n]` belongs to `spineSubcomplex n`. -/
@[simp, grind =]
theorem spineSubcomplex_obj_zero (n : ℕ) :
    (spineSubcomplex.{u} n).obj (op ⦋0⦌) = Set.univ := by
  ext x; simp only [Set.mem_univ, iff_true]; obtain _ | m := n
  · trivial
  · rw [spineSubcomplex_succ, Subfunctor.iSup_obj, Set.mem_iUnion]
    obtain ⟨v, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
    rcases Fin.eq_castSucc_or_eq_last v with ⟨i, rfl⟩ | rfl
    · exact ⟨i, stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.injective (Fin.ext rfl)⟩
    · exact ⟨Fin.last m, stdSimplex.obj₀Equiv.symm 1,
        stdSimplex.obj₀Equiv.injective (Fin.ext (congrArg Fin.val (Fin.succ_last m)))⟩

/-- The `i`-th vertex of `spineSubcomplex n` as a `0`-simplex. -/
@[expose]
def spineVertex (n : ℕ) (i : Fin (n + 1)) : (spineSubcomplex.{u} n : SSet.{u}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm i, by rw [spineSubcomplex_obj_zero]; trivial⟩

/-- Propositional unfolding of `SSet.stdSimplex.spineVertex`. -/
theorem spineVertex_def (n : ℕ) (i : Fin (n + 1)) : spineVertex.{u} n i =
    ⟨stdSimplex.obj₀Equiv.symm i, by rw [spineSubcomplex_obj_zero]; trivial⟩ := rfl

/-- Underlying `0`-simplex in `Δ[n]` of `spineVertex n i`. -/
@[simp, grind =]
theorem spineVertex_coe (n : ℕ) (i : Fin (n + 1)) :
    (spineVertex.{u} n i).val = stdSimplex.obj₀Equiv.symm i := rfl

/-- The `i`-th principal edge of `spineSubcomplex (m + 1)` as a `1`-simplex. -/
@[expose]
def spineArrow {m : ℕ} (i : Fin (m + 1)) : (spineSubcomplex.{u} (m + 1) : SSet.{u}) _⦋1⦌ :=
  SSet.yonedaEquiv (spineEdge i)

/-- Propositional unfolding of `SSet.stdSimplex.spineArrow`. -/
theorem spineArrow_def {m : ℕ} (i : Fin (m + 1)) :
    spineArrow.{u} i = SSet.yonedaEquiv (spineEdge i) := rfl

/-- Underlying `1`-simplex in `Δ[m + 1]` of `spineArrow i`. -/
@[simp, grind =]
theorem spineArrow_coe {m : ℕ} (i : Fin (m + 1)) :
    (spineArrow.{u} i).val = SSet.yonedaEquiv (stdSimplex.{u}.map (mkOfSucc i)) := by
  rw [spineArrow, Subcomplex.yonedaEquiv_coe, spineEdge_ι]

/-- The tautological simplicial path of length `n` in `spineSubcomplex n`. -/
@[expose]
def spineId' (n : ℕ) : (spineSubcomplex.{u} n : SSet.{u}).Path n :=
  match n with
  | 0 =>
    { vertex := spineVertex 0, arrow := fun i ↦ Fin.elim0 i
      arrow_src := fun i ↦ Fin.elim0 i, arrow_tgt := fun i ↦ Fin.elim0 i }
  | m + 1 =>
    { vertex := spineVertex (m + 1), arrow := spineArrow
      arrow_src := fun i ↦ Subtype.ext <| by
        change Δ[m + 1].δ 1 (spineArrow i).val = (spineVertex (m + 1) i.castSucc).val
        rw [spineArrow_coe, spineVertex_coe, ← stdSimplex.yonedaEquiv_δ_comp,
          show stdSimplex.δ (1 : Fin 2) = stdSimplex.map (SimplexCategory.δ 1) from rfl,
          ← stdSimplex.map_comp, δ_one_mkOfSucc]
        exact obj₀Equiv.injective (Fin.ext rfl)
      arrow_tgt := fun i ↦ Subtype.ext <| by
        change Δ[m + 1].δ 0 (spineArrow i).val = (spineVertex (m + 1) i.succ).val
        rw [spineArrow_coe, spineVertex_coe, ← stdSimplex.yonedaEquiv_δ_comp,
          show stdSimplex.δ (0 : Fin 2) = stdSimplex.map (SimplexCategory.δ 0) from rfl,
          ← stdSimplex.map_comp, δ_zero_mkOfSucc]
        exact obj₀Equiv.injective (Fin.ext rfl) }

/-- The `i`-th vertex of the tautological spine path `spineId' n` is `spineVertex n i`. -/
@[simp, grind =]
theorem spineId'_vertex (n : ℕ) (i : Fin (n + 1)) :
    (spineId'.{u} n).vertex i = spineVertex n i := by cases n <;> rfl

/-- The `i`-th arrow of the tautological spine path `spineId' (m + 1)` is `spineArrow i`. -/
@[simp, grind =]
theorem spineId'_arrow {m : ℕ} (i : Fin (m + 1)) :
    (spineId'.{u} (m + 1)).arrow i = spineArrow i := rfl

section SpineColimitHelpers
private theorem facePairIso_hom_ι {m : ℕ} (i : Fin (m + 1)) :
    (facePairIso.{u} i.castSucc i.succ i.castSucc_lt_succ).hom ≫
      (face {i.castSucc, i.succ}).ι = stdSimplex.{u}.map (mkOfSucc i) := by
  apply SSet.yonedaEquiv.injective; ext a; rw [SSet.yonedaEquiv_comp]; fin_cases a <;> rfl

private theorem range_map_mkOfSucc_eq_face {m : ℕ} (i : Fin (m + 1)) :
    Subcomplex.range (stdSimplex.{u}.map (mkOfSucc i)) = face.{u} {i.castSucc, i.succ} := by
  rw [← facePairIso_hom_ι.{u} i, Subcomplex.range_comp,
    Subcomplex.range_eq_top (facePairIso _ _ _).hom, Subcomplex.image_top]
  exact Subfunctor.range_ι _

private theorem spineSubcomplex_multicoequalizerDiagram (m : ℕ) :
    Subcomplex.MulticoequalizerDiagram (spineSubcomplex.{u} (m + 1)) (ι := Fin (m + 1))
      (fun i ↦ face.{u} {i.castSucc, i.succ})
      (fun i j ↦ face.{u} ({i.castSucc, i.succ} ∩ {j.castSucc, j.succ})) where
  iSup_eq := by
    rw [spineSubcomplex_succ]; exact iSup_congr fun i ↦ (range_map_mkOfSucc_eq_face i).symm
  eq_inf i j := (face_inter_face _ _).symm

private theorem topIso_inv_app_zero_id :
    (Subcomplex.topIso (Δ[0] : SSet.{u})).inv.app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 Δ[0])) =
      spineVertex.{u} 0 0 := Subtype.ext (stdSimplex.obj₀Equiv.injective (Fin.ext (by simp)))

private theorem facePairIso_hom_homOfLE_eq_spineEdge {m : ℕ} (i : Fin (m + 1)) :
    (facePairIso.{u} i.castSucc i.succ i.castSucc_lt_succ).hom ≫
      Subcomplex.homOfLE (by
        rw [← range_map_mkOfSucc_eq_face]
        exact range_map_mkOfSucc_le_spineSubcomplex i) = spineEdge.{u} i := by
  rw [← cancel_mono (spineSubcomplex (m + 1)).ι]; simp [spineEdge, facePairIso_hom_ι]

/-- Morphisms out of `spineSubcomplex n` are determined by their induced paths. -/
@[ext]
theorem spineSubcomplex_hom_ext {n : ℕ} {X : SSet.{u}}
    {f g : (spineSubcomplex.{u} n : SSet.{u}) ⟶ X}
    (h : (spineId' n).map f = (spineId' n).map g) : f = g := by
  obtain _ | m := n
  · refine (cancel_epi (Subcomplex.topIso Δ[0]).inv).mp (SSet.yonedaEquiv.injective ?_)
    change f.app (op ⦋0⦌) ((Subcomplex.topIso Δ[0]).inv.app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 Δ[0]))) =
      g.app (op ⦋0⦌) ((Subcomplex.topIso Δ[0]).inv.app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 Δ[0])))
    rw [topIso_inv_app_zero_id]; exact congrArg (fun p ↦ p.vertex 0) h
  · refine Multicofork.IsColimit.hom_ext
      (spineSubcomplex_multicoequalizerDiagram.{u} m).isColimit' fun i ↦ ?_
    let k : Fin (m + 1) := i
    apply (cancel_epi (facePairIso k.castSucc k.succ k.castSucc_lt_succ).hom).mp
    have hkle : face.{u} {k.castSucc, k.succ} ≤ spineSubcomplex.{u} (m + 1) := by
      rw [← range_map_mkOfSucc_eq_face]; exact range_map_mkOfSucc_le_spineSubcomplex k
    change (facePairIso k.castSucc k.succ k.castSucc_lt_succ).hom ≫ Subcomplex.homOfLE hkle ≫ f =
      (facePairIso k.castSucc k.succ k.castSucc_lt_succ).hom ≫ Subcomplex.homOfLE hkle ≫ g
    rw [← Category.assoc, ← Category.assoc, facePairIso_hom_homOfLE_eq_spineEdge k]
    exact SSet.yonedaEquiv.injective
      (by simpa [SSet.yonedaEquiv_comp, spineArrow] using congrArg (fun p ↦ p.arrow k) h)

private theorem homOfLE_facePairIso_inv_eq {m : ℕ} {S : Finset (Fin (m + 2))} (k : Fin (m + 1))
    (v : Fin (m + 2)) (d : Fin 2) (hd : (SimplexCategory.δ d ≫ mkOfSucc k).toOrderHom 0 = v)
    (hle : face.{u} S ≤ face.{u} {k.castSucc, k.succ}) (hle' : face.{u} S ≤ face.{u} {v}) :
    Subcomplex.homOfLE hle ≫ (facePairIso k.castSucc k.succ k.castSucc_lt_succ).inv =
      Subcomplex.homOfLE hle' ≫ (faceSingletonIso v).inv ≫ stdSimplex.δ d := by
  apply (cancel_mono (facePairIso k.castSucc k.succ k.castSucc_lt_succ).hom).mp
  apply (cancel_mono (face _).ι).mp
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, Subcomplex.homOfLE_ι,
    Category.assoc, Category.assoc, Category.assoc, facePairIso_hom_ι]
  have hsing : (faceSingletonIso.{u} v).inv ≫ stdSimplex.δ d ≫
      stdSimplex.map (mkOfSucc k) = (face {v}).ι := by
    apply (cancel_epi (faceSingletonIso.{u} v).hom).mp; rw [Iso.hom_inv_id_assoc]
    apply SSet.yonedaEquiv.injective; ext z; fin_cases z; exact congrArg Fin.val hd
  rw [hsing, Subcomplex.homOfLE_ι]

private noncomputable def spineMulticofork {X : SSet.{u}} {m : ℕ} (p : X.Path (m + 1)) :
    Multicofork ((spineSubcomplex_multicoequalizerDiagram.{u} m).multispanIndex.toLinearOrder.map
      Subcomplex.toSSetFunctor) :=
  let π : ∀ i : Fin (m + 1), (face.{u} {i.castSucc, i.succ} : SSet.{u}) ⟶ X :=
    fun i ↦ (facePairIso i.castSucc i.succ i.castSucc_lt_succ).inv ≫
      SSet.yonedaEquiv.symm (p.arrow i)
  Multicofork.ofπ _ X π fun ⟨⟨i, j⟩, hij⟩ ↦ by
    dsimp at hij; let S : Finset (Fin (m + 2)) := {i.castSucc, i.succ} ∩ {j.castSucc, j.succ}
    have hle₁ : face.{u} S ≤ face.{u} {i.castSucc, i.succ} := by simp [S, face_le_face_iff]
    have hle₂ : face.{u} S ≤ face.{u} {j.castSucc, j.succ} := by simp [S, face_le_face_iff]
    change Subcomplex.homOfLE hle₁ ≫ π i = Subcomplex.homOfLE hle₂ ≫ π j
    by_cases hS : S = ∅
    · ext ⟨⟨d⟩⟩ ⟨x, hx⟩; have hmem : x 0 ∈ S := (mem_face_iff _ _).mp hx 0; simp [hS] at hmem
    · obtain ⟨v, hv⟩ := Finset.ne_empty_iff_nonempty.mp hS
      have hvi : v = i.castSucc ∨ v = i.succ := by simpa [S] using (Finset.mem_inter.mp hv).1
      have hvj : v = j.castSucc ∨ v = j.succ := by simpa [S] using (Finset.mem_inter.mp hv).2
      have hij_val : i.val < j.val := hij
      have hvij : i.succ = j.castSucc := by
        rcases hvi with rfl | rfl <;> rcases hvj with h | h <;>
          simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h ⊢ <;> omega
      have hle_eq : face.{u} S ≤ face.{u} {i.succ} := (face_le_face_iff _ _).mpr fun w hw ↦ by
        simp only [S, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
          Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at hw ⊢
        have := congrArg Fin.val hvij; omega
      dsimp only [π]
      rw [← Category.assoc (Subcomplex.homOfLE hle₁),
        homOfLE_facePairIso_inv_eq i i.succ 0 rfl hle₁ hle_eq,
        ← Category.assoc (Subcomplex.homOfLE hle₂),
        homOfLE_facePairIso_inv_eq j i.succ 1 hvij.symm hle₂ hle_eq]
      simp only [Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm]
      rw [(p.arrow_tgt i).trans (hvij ▸ (p.arrow_src j).symm)]

private noncomputable def spineDescOfPath {X : SSet.{u}} {n : ℕ} (p : X.Path n) :
    (spineSubcomplex.{u} n : SSet.{u}) ⟶ X :=
  match n, p with
  | 0, p => (Subcomplex.topIso Δ[0]).hom ≫ SSet.yonedaEquiv.symm (p.vertex 0)
  | m + 1, p =>
    (spineSubcomplex_multicoequalizerDiagram.{u} m).isColimit'.desc (spineMulticofork p)

private theorem spineEdge_spineDescOfPath {X : SSet.{u}} {m : ℕ}
    (p : X.Path (m + 1)) (i : Fin (m + 1)) :
    spineEdge i ≫ spineDescOfPath p = SSet.yonedaEquiv.symm (p.arrow i) := by
  have hfac := (spineSubcomplex_multicoequalizerDiagram.{u} m).isColimit'.fac
    (spineMulticofork p) (.right i)
  rw [← facePairIso_hom_homOfLE_eq_spineEdge i, Category.assoc]
  exact (congrArg ((facePairIso i.castSucc i.succ i.castSucc_lt_succ).hom ≫ ·) hfac).trans
    (Iso.hom_inv_id_assoc _ _)

private theorem topIso_hom_yonedaEquiv_symm_app_zero {X : SSet.{u}} (v : X _⦋0⦌) :
    ((Subcomplex.topIso Δ[0]).hom ≫ SSet.yonedaEquiv.symm v).app (op ⦋0⦌) (spineVertex 0 0) =
      v := by
  rw [← topIso_inv_app_zero_id, NatTrans.comp_app_apply,
    ← NatTrans.comp_app_apply (Subcomplex.topIso Δ[0]).inv, Iso.inv_hom_id, NatTrans.id_app,
    ConcreteCategory.id_apply, ← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
end SpineColimitHelpers

private theorem spineId'_map_spineDescOfPath {X : SSet.{u}} {n : ℕ} (p : X.Path n) :
    (spineId' n).map (spineDescOfPath p) = p := by
  obtain _ | m := n
  · refine Truncated.Path.ext (funext fun i ↦ ?_) (funext fun i ↦ Fin.elim0 i)
    fin_cases i; exact topIso_hom_yonedaEquiv_symm_app_zero _
  · refine Truncated.Path.ext' fun i ↦ ?_
    change (spineDescOfPath p).app (op ⦋1⦌) (SSet.yonedaEquiv (spineEdge i)) = p.arrow i
    rw [← SSet.yonedaEquiv_comp, spineEdge_spineDescOfPath, Equiv.apply_symm_apply]

/-- Natural bijection between morphisms `(spineSubcomplex n : SSet.{u}) ⟶ X` and simplicial paths
of length `n` in `X`. -/
noncomputable def spineSubcomplexHomEquiv (n : ℕ) (X : SSet.{u}) :
    ((spineSubcomplex.{u} n : SSet.{u}) ⟶ X) ≃ X.Path n where
  toFun f := (spineId' n).map f
  invFun := spineDescOfPath
  left_inv _ := spineSubcomplex_hom_ext (spineId'_map_spineDescOfPath _)
  right_inv := spineId'_map_spineDescOfPath

/-- Propositional unfolding of `SSet.stdSimplex.spineSubcomplexHomEquiv`. -/
theorem spineSubcomplexHomEquiv_def (n : ℕ) (X : SSet.{u})
    (f : (spineSubcomplex.{u} n : SSet.{u}) ⟶ X) :
    spineSubcomplexHomEquiv n X f = (spineId' n).map f := by rfl

/-- The `i`-th vertex of `spineSubcomplexHomEquiv n X f` is the image of `spineVertex n i` under
`f`. -/
@[simp, grind =]
theorem spineSubcomplexHomEquiv_apply_vertex {n : ℕ} {X : SSet.{u}}
    (f : (spineSubcomplex.{u} n : SSet.{u}) ⟶ X) (i : Fin (n + 1)) :
    (spineSubcomplexHomEquiv n X f).vertex i = f.app (op ⦋0⦌) (spineVertex n i) := by
  cases n <;> rfl

/-- The `i`-th arrow of `spineSubcomplexHomEquiv (m + 1) X f` is `SSet.yonedaEquiv` of
`spineEdge i ≫ f`. -/
@[simp, grind =]
theorem spineSubcomplexHomEquiv_apply_arrow {m : ℕ} {X : SSet.{u}}
    (f : (spineSubcomplex.{u} (m + 1) : SSet.{u}) ⟶ X) (i : Fin (m + 1)) :
    (spineSubcomplexHomEquiv (m + 1) X f).arrow i = SSet.yonedaEquiv (spineEdge i ≫ f) := by
  change f.app (op ⦋1⦌) (spineArrow i) = SSet.yonedaEquiv (spineEdge i ≫ f)
  rw [SSet.yonedaEquiv_comp]; rfl

/-- Restricting `(spineSubcomplexHomEquiv (m + 1) X).symm p` along `spineEdge i` recovers the
`i`-th arrow of `p`. -/
@[reassoc (attr := simp)]
theorem spineEdge_spineSubcomplexHomEquiv_symm {m : ℕ} {X : SSet.{u}}
    (p : X.Path (m + 1)) (i : Fin (m + 1)) :
    spineEdge i ≫ (spineSubcomplexHomEquiv (m + 1) X).symm p = SSet.yonedaEquiv.symm (p.arrow i) :=
  spineEdge_spineDescOfPath p i

/-- Naturality of `spineSubcomplexHomEquiv` with respect to postcomposition `φ : X ⟶ Y`. -/
@[simp]
theorem spineSubcomplexHomEquiv_comp {n : ℕ} {X Y : SSet.{u}}
    (f : (spineSubcomplex.{u} n : SSet.{u}) ⟶ X) (φ : X ⟶ Y) :
    spineSubcomplexHomEquiv n Y (f ≫ φ) = (spineSubcomplexHomEquiv n X f).map φ := by
  ext i; exacts [rfl, by obtain _ | m := n; exacts [Fin.elim0 i, rfl]]

/-- Under `yonedaEquiv` and `spineSubcomplexHomEquiv`, `X.spine n : X _⦋n⦌ → X.Path n` corresponds
to precomposition with `(spineSubcomplex n).ι : sp[n] ⟶ Δ[n]`. -/
theorem spine_yonedaEquiv_eq_spineSubcomplexHomEquiv {n : ℕ} {X : SSet.{u}} (g : Δ[n] ⟶ X) :
    X.spine n (SSet.yonedaEquiv g) = spineSubcomplexHomEquiv n X ((spineSubcomplex n).ι ≫ g) := by
  obtain _ | m := n
  · refine Truncated.Path.ext (funext fun i ↦ ?_) (funext fun i ↦ Fin.elim0 i); fin_cases i
    change (X.spine 0 (SSet.yonedaEquiv g)).vertex 0 =
      ((spineSubcomplex 0).ι ≫ g).app (op ⦋0⦌) (spineVertex 0 0)
    rw [SSet.spine_vertex, show SimplexCategory.const ⦋0⦌ ⦋0⦌ (0 : Fin 1) = 𝟙 ⦋0⦌ by
      ext j; fin_cases j; rfl, SSet.yonedaEquiv_naturality, CategoryTheory.Functor.map_id,
      Category.id_comp, NatTrans.comp_app_apply]
    exact congrArg (g.app (op ⦋0⦌)) (obj₀Equiv.injective (Fin.ext (by simp)))
  · refine Truncated.Path.ext' fun i ↦ ?_
    change (X.spine (m + 1) (SSet.yonedaEquiv g)).arrow i =
      (spineSubcomplexHomEquiv (m + 1) X ((spineSubcomplex (m + 1)).ι ≫ g)).arrow i
    rw [SSet.spine_arrow, SSet.yonedaEquiv_naturality, spineSubcomplexHomEquiv_apply_arrow,
      ← Category.assoc, spineEdge_ι]

/-! ### Joyal's Spine Theorem -/

section SpinePairingHelpers
private abbrev spineStepFacet (m : ℕ) : (Δ[m + 2] : SSet.{u}).Subcomplex :=
  face {(Fin.last (m + 2))}ᶜ

private abbrev spineStepFinalEdge (m : ℕ) : (Δ[m + 2] : SSet.{u}).Subcomplex :=
  face {(Fin.last (m + 1)).castSucc, Fin.last (m + 2)}

private abbrev spineStepUnion (m : ℕ) : (Δ[m + 2] : SSet.{u}).Subcomplex :=
  spineStepFacet m ⊔ spineStepFinalEdge m

private structure SpineStepIndex (m : ℕ) where
  verts : Finset (Fin (m + 3))
  pivot_notMem : (Fin.last (m + 1)).castSucc ∉ verts
  last_mem : Fin.last (m + 2) ∈ verts
  exists_lt_pivot : ∃ a ∈ verts, a < (Fin.last (m + 1)).castSucc

namespace SpineStepIndex
variable {m : ℕ}
@[ext] private theorem ext {s t : SpineStepIndex m} (h : s.verts = t.verts) : s = t := by
  cases s; cases t; simp_all

private def verts₁ (s : SpineStepIndex m) : Finset (Fin (m + 3)) :=
  insert (Fin.last (m + 1)).castSucc s.verts

private theorem two_le_card (s : SpineStepIndex m) : 2 ≤ s.verts.card := by
  obtain ⟨a, ha, halt⟩ := s.exists_lt_pivot
  exact Finset.one_lt_card.mpr
    ⟨a, ha, Fin.last (m + 2), s.last_mem, (halt.trans (Fin.castSucc_lt_last _)).ne⟩

private def dim (s : SpineStepIndex m) : ℕ := s.verts.card - 1

private theorem card_verts (s : SpineStepIndex m) : s.verts.card = s.dim + 1 := by
  have := s.two_le_card; dsimp [dim]; omega

private theorem card_verts₁ (s : SpineStepIndex m) : s.verts₁.card = s.dim + 2 := by
  rw [verts₁, Finset.card_insert_of_notMem s.pivot_notMem, s.card_verts]

private noncomputable def simplex₁ (s : SpineStepIndex m) : (Δ[m + 2] : SSet.{u}) _⦋s.dim + 1⦌ :=
  objMk (m := op ⦋s.dim + 1⦌) (s.verts₁.orderEmbOfFin s.card_verts₁).toOrderHom

private noncomputable def simplex₂ (s : SpineStepIndex m) : (Δ[m + 2] : SSet.{u}) _⦋s.dim⦌ :=
  objMk (m := op ⦋s.dim⦌) (s.verts.orderEmbOfFin s.card_verts).toOrderHom

private theorem pivot_mem_verts₁ (s : SpineStepIndex m) :
    (Fin.last (m + 1)).castSucc ∈ s.verts₁ := Finset.mem_insert_self _ _

private noncomputable def index (s : SpineStepIndex m) : Fin (s.dim + 2) :=
  (s.verts₁.orderIsoOfFin s.card_verts₁).symm ⟨(Fin.last (m + 1)).castSucc, s.pivot_mem_verts₁⟩

private theorem orderEmbOfFin_index (s : SpineStepIndex m) :
    s.verts₁.orderEmbOfFin s.card_verts₁ s.index = (Fin.last (m + 1)).castSucc := by
  change ((s.verts₁.orderIsoOfFin s.card_verts₁)
    ((s.verts₁.orderIsoOfFin s.card_verts₁).symm _)).val = _
  rw [OrderIso.apply_symm_apply]

private theorem δ_index_simplex₁ (s : SpineStepIndex m) :
    (Δ[m + 2] : SSet.{u}).δ s.index s.simplex₁ = s.simplex₂ := by
  rw [simplex₁, δ_objMk_orderEmbOfFin s.verts₁ s.card_verts₁ s.index]
  have herase : s.verts₁.erase (s.verts₁.orderEmbOfFin s.card_verts₁ s.index) = s.verts := by
    rw [s.orderEmbOfFin_index, verts₁, Finset.erase_insert s.pivot_notMem]
  let E := s.verts₁.erase (s.verts₁.orderEmbOfFin s.card_verts₁ s.index)
  have hcardE : E.card = s.dim + 1 := by dsimp [E]; rw [herase]; exact s.card_verts
  refine stdSimplex.ext _ _ fun k ↦ ?_; rw [objMk_apply, simplex₂, objMk_apply]
  exact congrFun (Finset.orderEmbOfFin_unique s.card_verts
    (fun j ↦ herase ▸ E.orderEmbOfFin_mem hcardE j) (E.orderEmbOfFin hcardE).strictMono) k

private theorem nonDegenerate₁ (s : SpineStepIndex m) :
    s.simplex₁.{u} ∈ Δ[m + 2].nonDegenerate (s.dim + 1) := by
  rw [mem_nonDegenerate_iff_mono, SimplexCategory.mono_iff_injective]
  exact (s.verts₁.orderEmbOfFin s.card_verts₁).injective

private theorem nonDegenerate₂ (s : SpineStepIndex m) :
    s.simplex₂.{u} ∈ Δ[m + 2].nonDegenerate s.dim := by
  rw [mem_nonDegenerate_iff_mono, SimplexCategory.mono_iff_injective]
  exact (s.verts.orderEmbOfFin s.card_verts).injective

private theorem image_objMk_orderEmbOfFin {k : ℕ} (w : Finset (Fin (m + 3))) (hw : w.card = k + 1) :
    Finset.univ.image (objMk (m := op ⦋k⦌) (w.orderEmbOfFin hw).toOrderHom :
      (Δ[m + 2] : SSet.{u}) _⦋k⦌) = w := by
  ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and, objMk_apply]
  exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ w.orderEmbOfFin_mem hw j,
    fun hv ↦ ⟨(w.orderIsoOfFin hw).symm ⟨v, hv⟩,
      congrArg Subtype.val ((w.orderIsoOfFin hw).apply_symm_apply ⟨v, hv⟩)⟩⟩

private theorem image_simplex₁ (s : SpineStepIndex m) :
    Finset.univ.image s.simplex₁.{u} = s.verts₁ :=
  image_objMk_orderEmbOfFin.{u} s.verts₁ s.card_verts₁

private theorem image_simplex₂ (s : SpineStepIndex m) :
    Finset.univ.image s.simplex₂.{u} = s.verts :=
  image_objMk_orderEmbOfFin.{u} s.verts s.card_verts

private theorem notMem_union_of_image {d : ℕ} {x : (Δ[m + 2] : SSet.{u}) _⦋d⦌}
    (hlast : Fin.last (m + 2) ∈ Finset.univ.image x)
    (hlt : ∃ a ∈ Finset.univ.image x, a < (Fin.last (m + 1)).castSucc) :
    x ∉ (spineStepUnion.{u} m).obj (op ⦋d⦌) := by
  rintro (hF | hE)
  · rw [mem_face_iff] at hF; obtain ⟨k, hk⟩ := Finset.mem_image.mp hlast
    exact absurd (hF k) (by simp [hk.2])
  · rw [mem_face_iff] at hE; obtain ⟨a, ha, halt⟩ := hlt
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha
    rcases Finset.mem_insert.mp (hE k) with hk | hk
    · exact halt.ne hk
    · exact (halt.trans (Fin.castSucc_lt_last _)).ne (Finset.mem_singleton.mp hk)

private theorem notMem₁ (s : SpineStepIndex m) :
    s.simplex₁.{u} ∉ (spineStepUnion.{u} m).obj (op ⦋s.dim + 1⦌) := by
  refine notMem_union_of_image (by rw [s.image_simplex₁]; exact Finset.mem_insert_of_mem s.last_mem)
    ?_
  rw [s.image_simplex₁]; obtain ⟨a, ha, halt⟩ := s.exists_lt_pivot
  exact ⟨a, Finset.mem_insert_of_mem ha, halt⟩

private theorem notMem₂ (s : SpineStepIndex m) :
    s.simplex₂.{u} ∉ (spineStepUnion.{u} m).obj (op ⦋s.dim⦌) :=
  notMem_union_of_image (by rw [s.image_simplex₂]; exact s.last_mem)
    (by rw [s.image_simplex₂]; exact s.exists_lt_pivot)

private theorem index_ne_zero (s : SpineStepIndex m) : s.index ≠ 0 := fun h0 ↦ by
  obtain ⟨a, ha, halt⟩ := s.exists_lt_pivot
  have hmem : a ∈ s.verts₁ := Finset.mem_insert_of_mem ha
  let k : Fin (s.dim + 2) := (s.verts₁.orderIsoOfFin s.card_verts₁).symm ⟨a, hmem⟩
  have hk : s.verts₁.orderEmbOfFin s.card_verts₁ k = a :=
    congrArg Subtype.val ((s.verts₁.orderIsoOfFin s.card_verts₁).apply_symm_apply ⟨a, hmem⟩)
  have hle := (s.verts₁.orderEmbOfFin s.card_verts₁).monotone (Fin.zero_le k)
  rw [← h0, s.orderEmbOfFin_index, hk] at hle; exact not_lt_of_ge hle halt

private theorem index_ne_last (s : SpineStepIndex m) : s.index ≠ Fin.last (s.dim + 1) := fun hl ↦ by
  have hmem : Fin.last (m + 2) ∈ s.verts₁ := Finset.mem_insert_of_mem s.last_mem
  let k : Fin (s.dim + 2) := (s.verts₁.orderIsoOfFin s.card_verts₁).symm ⟨_, hmem⟩
  have hk : s.verts₁.orderEmbOfFin s.card_verts₁ k = Fin.last (m + 2) :=
    congrArg Subtype.val ((s.verts₁.orderIsoOfFin s.card_verts₁).apply_symm_apply ⟨_, hmem⟩)
  have hle := (s.verts₁.orderEmbOfFin s.card_verts₁).monotone (Fin.le_last k)
  rw [← hl, s.orderEmbOfFin_index, hk] at hle; exact not_lt_of_ge hle (Fin.castSucc_lt_last _)
end SpineStepIndex

private theorem image_le_of_subcomplex_ofSimplex_le {n d₁ d₂ : ℕ}
    {x : (Δ[n] : SSet.{u}) _⦋d₁⦌} {y : (Δ[n] : SSet.{u}) _⦋d₂⦌}
    (h : Subcomplex.ofSimplex x ≤ Subcomplex.ofSimplex y) :
    Finset.univ.image x ⊆ Finset.univ.image y := by
  intro v hv; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv
  have h0 : obj₀Equiv.symm (x k) ∈ (Subcomplex.ofSimplex x).obj (op ⦋0⦌) := by
    rw [Subcomplex.mem_ofSimplex_obj_iff]
    exact ⟨SimplexCategory.const ⦋0⦌ ⦋d₁⦌ k, obj₀Equiv.injective (Fin.ext rfl)⟩
  obtain ⟨φ, hφ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).mp (h _ h0)
  exact Finset.mem_image.mpr ⟨φ.toOrderHom 0, Finset.mem_univ _, congrArg obj₀Equiv hφ⟩

private theorem image_eq_of_subcomplex_ofSimplex_eq {n d₁ d₂ : ℕ}
    {x : (Δ[n] : SSet.{u}) _⦋d₁⦌} {y : (Δ[n] : SSet.{u}) _⦋d₂⦌}
    (h : Subcomplex.ofSimplex x = Subcomplex.ofSimplex y) :
    Finset.univ.image x = Finset.univ.image y :=
  Finset.Subset.antisymm (image_le_of_subcomplex_ofSimplex_le h.le)
    (image_le_of_subcomplex_ofSimplex_le h.ge)

private theorem s_mk_eq_objMk_orderEmbOfFin {n d₁ d₂ : ℕ} {x : (Δ[n] : SSet.{u}) _⦋d₁⦌}
    {U V : Finset (Fin (n + 1))} (hxU : U = Finset.univ.image x) (hUV : V = U) (hd : d₁ = d₂)
    (hU : U.card = d₁ + 1) (hV : V.card = d₂ + 1) :
    S.mk x = S.mk (objMk (m := op ⦋d₂⦌) (V.orderEmbOfFin hV).toOrderHom :
      (Δ[n] : SSet.{u}) _⦋d₂⦌) := by
  subst hd hUV hxU; rw [S.ext_iff']
  exact ⟨rfl, (objMk_orderEmbOfFin_image x hU).symm⟩

private noncomputable def spineStepPairingCore (m : ℕ) : (spineStepUnion.{u} m).PairingCore where
  ι := SpineStepIndex m
  dim s := s.dim
  simplex s := s.simplex₁
  index s := s.index
  nonDegenerate₁ s := s.nonDegenerate₁
  nonDegenerate₂ s := by rw [s.δ_index_simplex₁]; exact s.nonDegenerate₂
  notMem₁ s := s.notMem₁
  notMem₂ s := by rw [s.δ_index_simplex₁]; exact s.notMem₂
  injective_type₁' {s t} h := by
    have hsim : s.verts₁ = t.verts₁ := s.image_simplex₁.{u} ▸ t.image_simplex₁.{u} ▸
      image_eq_of_subcomplex_ofSimplex_eq (congrArg S.subcomplex h)
    ext v; by_cases hv : v = (Fin.last (m + 1)).castSucc
    · subst hv; simp [s.pivot_notMem, t.pivot_notMem]
    · simpa [SpineStepIndex.verts₁, hv] using Finset.ext_iff.mp hsim v
  injective_type₂' {s t} h := SpineStepIndex.ext <| by
    rw [s.δ_index_simplex₁, t.δ_index_simplex₁] at h
    rw [← s.image_simplex₂.{u}, ← t.image_simplex₂.{u}]
    exact image_eq_of_subcomplex_ofSimplex_eq (congrArg S.subcomplex h)
  type₁_ne_type₂' s t h := t.pivot_notMem <| by
    rw [t.δ_index_simplex₁] at h; rw [← t.image_simplex₂.{u},
      ← image_eq_of_subcomplex_ofSimplex_eq (congrArg S.subcomplex h), s.image_simplex₁]
    exact s.pivot_mem_verts₁
  surjective' x := by
    obtain ⟨d, σ, hnd, hnot, rfl⟩ := Subcomplex.N.mk_surjective x
    have hinj : Function.Injective σ := by
      rwa [mem_nonDegenerate_iff_mono, SimplexCategory.mono_iff_injective] at hnd
    let V : Finset (Fin (m + 3)) := Finset.univ.image σ
    have hcardV : V.card = d + 1 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hlast : Fin.last (m + 2) ∈ V := by
      by_contra hnl; exact hnot (Or.inl ((mem_face_iff _ _).mpr fun k ↦
        Finset.mem_compl.mpr (Finset.notMem_singleton.mpr fun hk ↦
          hnl (hk ▸ Finset.mem_image_of_mem σ (Finset.mem_univ k)))))
    have hlt : ∃ a ∈ V, a < (Fin.last (m + 1)).castSucc := by
      by_contra! hall; refine hnot (Or.inr ((mem_face_iff _ _).mpr fun k ↦ ?_))
      have hge := hall (σ k) (Finset.mem_image_of_mem σ (Finset.mem_univ k))
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.le_def,
        Fin.val_castSucc, Fin.val_last] at hge ⊢
      have := (σ k).isLt; omega
    by_cases hpiv : (Fin.last (m + 1)).castSucc ∈ V
    · let s : SpineStepIndex m :=
        { verts := V.erase (Fin.last (m + 1)).castSucc, pivot_notMem := Finset.notMem_erase _ _
          last_mem := Finset.mem_erase.mpr ⟨(Fin.castSucc_lt_last _).ne.symm, hlast⟩
          exists_lt_pivot := let ⟨a, ha, halt⟩ := hlt
            ⟨a, Finset.mem_erase.mpr ⟨halt.ne, ha⟩, halt⟩ }
      have hsV : s.verts₁ = V := Finset.insert_erase hpiv
      have hdim : d = s.dim + 1 := by have := s.card_verts₁; rw [hsV, hcardV] at this; omega
      exact ⟨s, Or.inl (s_mk_eq_objMk_orderEmbOfFin rfl hsV hdim hcardV s.card_verts₁)⟩
    · let s : SpineStepIndex m :=
        { verts := V, pivot_notMem := hpiv, last_mem := hlast, exists_lt_pivot := hlt }
      have hdim : d = s.dim := by have hcv : V.card = s.dim + 1 := s.card_verts; omega
      refine ⟨s, Or.inr ?_⟩; rw [s.δ_index_simplex₁]
      exact s_mk_eq_objMk_orderEmbOfFin rfl rfl hdim hcardV s.card_verts

private local instance (m : ℕ) : (spineStepPairingCore.{u} m).IsInner where
  ne_zero s := s.index_ne_zero
  ne_last s := s.index_ne_last

private noncomputable def spineStepWeakRankFunction (m : ℕ) :
    (spineStepPairingCore.{u} m).WeakRankFunction ℕ where
  rank _ := 0
  lt {s t} hst hdim := False.elim <| by
    rcases hst with ⟨hne, hlt⟩; rw [Subcomplex.N.lt_iff, SSet.N.lt_iff] at hlt
    have hsub : s.verts ⊆ t.verts₁ := by
      rw [← s.image_simplex₂.{u}, ← t.image_simplex₁.{u}, ← s.δ_index_simplex₁]
      exact image_le_of_subcomplex_ofSimplex_le hlt.le
    have hsub' : s.verts ⊆ t.verts := fun v hv ↦ by
      have hvt : v ∈ insert (Fin.last (m + 1)).castSucc t.verts := hsub hv
      exact (Finset.mem_insert.mp hvt).resolve_left fun h ↦ s.pivot_notMem (h ▸ hv)
    change s.dim = t.dim at hdim
    exact hne (SpineStepIndex.ext (Finset.eq_of_subset_of_card_le hsub'
      (by rw [s.card_verts, t.card_verts, hdim])))

private local instance (m : ℕ) : (spineStepPairingCore.{u} m).IsRegular :=
  (spineStepWeakRankFunction.{u} m).isRegular

private theorem innerAnodyneExtensions_spineStepUnion_ι (m : ℕ) :
    innerAnodyneExtensions (spineStepUnion.{u} m).ι :=
  (spineStepPairingCore.{u} m).pairing.innerAnodyneExtensions

private theorem mkOfSucc_comp_δ_last {m : ℕ} (j : Fin (m + 1)) :
    mkOfSucc j ≫ SimplexCategory.δ (Fin.last (m + 2)) = mkOfSucc j.castSucc := by
  ext a; fin_cases a
  · exact congrArg Fin.val (Fin.succAbove_of_castSucc_lt (Fin.last (m + 2)) j.castSucc
      (Fin.castSucc_lt_last j.castSucc))
  · exact congrArg Fin.val (Fin.succAbove_of_castSucc_lt (Fin.last (m + 2)) j.succ
      (Fin.castSucc_lt_last j.succ))

private theorem range_mkOfSucc_castSucc_eq_image {m : ℕ} (j : Fin (m + 1)) :
    Subcomplex.range (stdSimplex.{u}.map (mkOfSucc j.castSucc)) =
      (Subcomplex.range (stdSimplex.{u}.map (mkOfSucc j))).image
        (stdSimplex.δ (Fin.last (m + 2))) := by
  rw [← Subcomplex.range_comp,
    show stdSimplex.δ (Fin.last (m + 2)) = stdSimplex.map (SimplexCategory.δ _) from rfl,
    ← stdSimplex.map_comp, mkOfSucc_comp_δ_last j]

private theorem spineSubcomplex_bicartSq (m : ℕ) :
    Subcomplex.BicartSq
      ((spineSubcomplex.{u} (m + 1)).image (stdSimplex.δ (Fin.last (m + 2))))
      (spineSubcomplex.{u} (m + 2)) (spineStepFacet.{u} m) (spineStepUnion.{u} m) where
  sup_eq := by
    apply le_antisymm
    · rw [sup_le_iff]; refine ⟨?_, le_sup_left⟩; rw [spineSubcomplex_succ, iSup_le_iff]; intro i
      cases i using Fin.lastCases with
      | last => rw [range_map_mkOfSucc_eq_face]; exact le_sup_right
      | cast j =>
        refine le_trans ?_ le_sup_left; change _ ≤ face {(Fin.last (m + 2))}ᶜ
        rw [← stdSimplex.range_δ, range_mkOfSucc_castSucc_eq_image j]
        exact Subcomplex.image_le_range _ _
    · rw [sup_le_iff]; refine ⟨le_sup_right, le_trans ?_ le_sup_left⟩; rw [spineSubcomplex_succ]
      rw [show spineStepFinalEdge.{u} m =
          Subcomplex.range (stdSimplex.{u}.map (mkOfSucc (Fin.last (m + 1)))) by
        rw [range_map_mkOfSucc_eq_face, Fin.succ_last]]
      exact le_iSup (fun i : Fin (m + 2) ↦ Subcomplex.range (stdSimplex.map (mkOfSucc i)))
        (Fin.last (m + 1))
  inf_eq := by
    apply le_antisymm ?_ (le_inf
      (by
        rw [Subcomplex.image_le_iff, spineSubcomplex_succ, iSup_le_iff]; intro j
        rw [← Subcomplex.image_le_iff, ← range_mkOfSucc_castSucc_eq_image j]
        exact range_map_mkOfSucc_le_spineSubcomplex j.castSucc)
      (by change _ ≤ face {(Fin.last (m + 2))}ᶜ; rw [← stdSimplex.range_δ]
          exact Subcomplex.image_le_range _ _))
    intro ⟨⟨d⟩⟩ x ⟨hxS, hxF⟩; obtain _ | m' := m
    · rw [spineSubcomplex_one, Subcomplex.image_top, stdSimplex.range_δ]; exact hxF
    · rw [spineSubcomplex_succ, Subfunctor.iSup_obj, Set.mem_iUnion] at hxS
      obtain ⟨i, hx_i⟩ := hxS
      cases i using Fin.lastCases with
      | cast j =>
        have hle : Subcomplex.range (stdSimplex.{u}.map (mkOfSucc j.castSucc)) ≤
            (spineSubcomplex.{u} (m' + 2)).image (stdSimplex.δ (Fin.last (m' + 3))) := by
          rw [range_mkOfSucc_castSucc_eq_image j]
          exact Subcomplex.image_monotone _ (range_map_mkOfSucc_le_spineSubcomplex j)
        exact hle _ hx_i
      | last =>
        rw [range_map_mkOfSucc_eq_face, mem_face_iff] at hx_i; rw [mem_face_iff] at hxF
        refine ⟨const (m' + 2) (Fin.last (m' + 2)) (op ⦋d⦌), ?_, stdSimplex.ext _ _ fun k ↦ ?_⟩
        · have h0 : const (m' + 2) (Fin.last (m' + 2)) (op ⦋0⦌) ∈
              (spineSubcomplex.{u} (m' + 2)).obj (op ⦋0⦌) := by
            rw [spineSubcomplex_obj_zero]; trivial
          exact (spineSubcomplex.{u} (m' + 2)).map (SimplexCategory.const ⦋d⦌ ⦋0⦌ 0).op h0
        · have h1 := hx_i k; have h2 := hxF k
          simp only [Finset.mem_compl, Finset.mem_singleton] at h2
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1
          rw [h1.resolve_right h2]; exact Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_last _)
end SpinePairingHelpers

/-- **Joyal's Spine Theorem**: for every `n : ℕ`, the spine inclusion
`(spineSubcomplex n).ι : (spineSubcomplex n : SSet.{u}) ⟶ Δ[n]` is an inner anodyne extension. -/
theorem innerAnodyneExtensions_spineSubcomplex_ι (n : ℕ) :
    innerAnodyneExtensions (spineSubcomplex.{u} n).ι := by
  induction n with
  | zero => rw [spineSubcomplex_zero]; exact innerAnodyneExtensions.of_isIso _
  | succ n ih =>
    obtain _ | m := n
    · rw [spineSubcomplex_one]; exact innerAnodyneExtensions.of_isIso _
    · let f₁ := (spineSubcomplex.{u} (m + 1)).toImage (stdSimplex.δ (Fin.last (m + 2)))
      have : Mono f₁ := mono_of_mono_fac
        ((spineSubcomplex.{u} (m + 1)).toImage_ι (stdSimplex.δ (Fin.last (m + 2))))
      have : IsIso f₁ := isIso_of_mono_of_epi f₁
      have hiso : Arrow.mk (spineSubcomplex.{u} (m + 1)).ι ≅
          Arrow.mk (Subcomplex.homOfLE (spineSubcomplex_bicartSq.{u} m).le₁₃) :=
        Arrow.isoMk (asIso f₁) (faceSingletonComplIso (Fin.last (m + 2))) <|
          (cancel_mono (spineStepFacet m).ι).mp <| by
            simp only [Arrow.mk_hom, asIso_hom, Category.assoc, Subcomplex.homOfLE_ι,
              Subcomplex.toImage_ι, faceSingletonComplIso_hom_ι, f₁]
      rw [← Subcomplex.homOfLE_ι (spineSubcomplex_bicartSq.{u} m).le₂₄]
      exact innerAnodyneExtensions.comp_mem _ _
        (MorphismProperty.of_isPushout (spineSubcomplex_bicartSq.{u} m).isPushout
          ((innerAnodyneExtensions.arrow_mk_iso_iff hiso).mp ih))
        (innerAnodyneExtensions_spineStepUnion_ι m)

/-- Every inner fibration has the right lifting property with respect to all spine inclusions
`(spineSubcomplex n).ι`. -/
instance hasLiftingProperty_spineSubcomplex_ι (n : ℕ) {E B : SSet.{u}} (p : E ⟶ B)
    [InnerFibration p] : HasLiftingProperty (spineSubcomplex.{u} n).ι p :=
  innerAnodyneExtensions_spineSubcomplex_ι n p (mem_innerFibrations p)

end SSet.stdSimplex

namespace SSet

/-! ### Grothendieck–Joyal Characterization of Nerves and Strict Segal Simplicial Sets -/

section NerveTheoremHelpers
private lemma truncation_two_map_nerveAdjunction_unit (X : SSet.{u}) :
    ((truncation 2).map (nerveAdjunction.unit.app X) :
      (truncation 2).obj X ⟶ (truncation 2).obj (nerve X.HomotopyCategory)) =
      Truncated.HomotopyCategory.homToNerveMk (𝟭 X.HomotopyCategory) := by
  let Y : SSet.{u} := nerve X.HomotopyCategory
  let e : Y ≅ (Truncated.cosk 2).obj ((truncation 2).obj Y) :=
    SimplicialObject.isoCoskOfIsCoskeletal Y 2
  let u₂ : (truncation 2).obj X ⟶ (truncation 2).obj Y :=
    Truncated.nerve₂Adj.unit.app ((truncation 2).obj X)
  let c : (truncation 2).obj ((Truncated.cosk 2).obj ((truncation 2).obj Y)) ⟶
      (truncation 2).obj Y := (coskAdj 2).counit.app ((truncation 2).obj Y)
  have hec : (truncation 2).map e.hom ≫ c = 𝟙 _ := (coskAdj 2).left_triangle_components Y
  have hinv_eq : (truncation 2).map e.inv = c := (cancel_epi ((truncation 2).map e.hom)).mp
    (by rw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, hec])
  refine (show (truncation 2).map (nerveAdjunction.unit.app X) =
      (truncation 2).map ((coskAdj 2).unit.app X) ≫
        (truncation 2).map ((Truncated.cosk 2).map u₂) ≫ (truncation 2).map e.inv by
      ext d x; rfl).trans ?_
  have hnat : (truncation 2).map ((Truncated.cosk 2).map u₂) ≫ c =
      (coskAdj 2).counit.app ((truncation 2).obj X) ≫ u₂ := (coskAdj 2).counit.naturality u₂
  have htri : (truncation 2).map ((coskAdj 2).unit.app X) ≫
      (coskAdj 2).counit.app ((truncation 2).obj X) = 𝟙 _ := (coskAdj 2).left_triangle_components X
  rw [hinv_eq, hnat, ← Category.assoc, htri, Category.id_comp]; rfl

private lemma bijective_nerveAdjunction_unit_zero (X : SSet.{u}) :
    Function.Bijective ((nerveAdjunction.unit.app X).app (op ⦋0⦌)) := by
  have h0 : ∀ x : X _⦋0⦌, (nerveAdjunction.unit.app X).app (op ⦋0⦌) x =
      nerveEquiv.symm (HomotopyCategory.mk x) := fun x ↦
    ConcreteCategory.congr_hom
      (congr_app (truncation_two_map_nerveAdjunction_unit X) (op ⦋0⦌₂)) x
  rw [show ⇑((nerveAdjunction.unit.app X).app (op ⦋0⦌)) =
      nerveEquiv.symm ∘ HomotopyCategory.objEquiv.symm from funext h0]
  exact nerveEquiv.symm.bijective.comp HomotopyCategory.objEquiv.symm.bijective

private lemma bijective_nerveAdjunction_unit_one_of_unique_horn₂₁ (X : SSet.{u}) [Quasicategory X]
    (h₂₁ : ∀ σ₀ : (Λ[2, 1] : SSet.{u}) ⟶ X, ∃! σ : Δ[2] ⟶ X, Λ[2, 1].ι ≫ σ = σ₀) :
    Function.Bijective ((nerveAdjunction.unit.app X).app (op ⦋1⦌)) := by
  have hedge : ∀ {x y : X _⦋0⦌} (e : X.Edge x y),
      (nerveAdjunction.unit.app X).app (op ⦋1⦌) e.edge =
        ComposableArrows.mk₁ (HomotopyCategory.homMk e) := fun e ↦
    (ConcreteCategory.congr_hom
      (congr_app (truncation_two_map_nerveAdjunction_unit X) (op ⦋1⦌₂)) e.edge).trans
      (Truncated.HomotopyCategory.homToNerveMk_app_edge (𝟭 X.HomotopyCategory) e.toTruncated)
  have hhom_inj : ∀ {x y : X _⦋0⦌} {e₁ e₂ : X.Edge x y},
      HomotopyCategory.homMk e₁ = HomotopyCategory.homMk e₂ → e₁ = e₂ := by
    intro x y e₁ e₂ heq
    let G := Truncated.HomotopyCategory.toHomotopyCategory₂ ((truncation 2).obj X)
    have hG : G.map (Truncated.HomotopyCategory.homMk e₁.toTruncated) =
        G.map (Truncated.HomotopyCategory.homMk e₂.toTruncated) := congrArg G.map heq
    rw [Truncated.HomotopyCategory.toHomotopyCategory₂_map_homMk,
      Truncated.HomotopyCategory.toHomotopyCategory₂_map_homMk] at hG
    obtain ⟨hL⟩ := Truncated.HomotopyCategory₂.homMk_eq_iff_homotopicL.mp
      ((cancel_mono _).mp ((cancel_epi _).mp hG))
    let hcomp : Edge.CompStruct e₁ (Edge.id y) e₂ := Edge.CompStruct.ofTruncated hL
    let hrefl : Edge.CompStruct e₁ (Edge.id y) e₁ := Edge.CompStruct.compId e₁
    have hhorn : Λ[2, 1].ι ≫ SSet.yonedaEquiv.symm hcomp.simplex =
        Λ[2, 1].ι ≫ SSet.yonedaEquiv.symm hrefl.simplex := horn.hom_ext' fun j hj ↦ by
      rw [horn.ι_ι_assoc, horn.ι_ι_assoc]; apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      fin_cases j
      exacts [hcomp.d₀.trans hrefl.d₀.symm, absurd rfl hj, hcomp.d₂.trans hrefl.d₂.symm]
    have hs := SSet.yonedaEquiv.symm.injective ((h₂₁ _).unique rfl hhorn.symm)
    exact Edge.ext (hcomp.d₁.symm.trans ((congrArg (X.δ 1) hs).trans hrefl.d₁)).symm
  constructor
  · intro s₁ s₂ hs
    have hface (i : Fin 2) : X.δ i s₁ = X.δ i s₂ := (bijective_nerveAdjunction_unit_zero X).1
      ((δ_naturality_apply (nerveAdjunction.unit.app X) i s₁).trans
        ((congrArg _ hs).trans (δ_naturality_apply (nerveAdjunction.unit.app X) i s₂).symm))
    let e₁ : X.Edge (X.δ 1 s₁) (X.δ 0 s₁) := Edge.mk' s₁
    let e₂ : X.Edge (X.δ 1 s₁) (X.δ 0 s₁) := Edge.mk s₂ (hface 1).symm (hface 0).symm
    have he₁₂ : ComposableArrows.mk₁ (HomotopyCategory.homMk e₁) =
        ComposableArrows.mk₁ (HomotopyCategory.homMk e₂) := by rw [← hedge e₁, ← hedge e₂]; exact hs
    have harr := ((Arrow.mk_eq_mk_iff _ _).mp (congrArg ComposableArrows.arrowEquiv he₁₂)).2.2
    exact congrArg Edge.edge (hhom_inj (by simpa using harr))
  · intro y; obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective y
    induction a using HomotopyCategory.rec with | mk x₀ =>
    induction b using HomotopyCategory.rec with | mk x₁ =>
    let X₂ := (truncation 2).obj X
    let G := Truncated.HomotopyCategory.toHomotopyCategory₂ X₂
    obtain ⟨e, he⟩ := Truncated.HomotopyCategory₂.homMk_surjective
      (eqToHom (Truncated.HomotopyCategory.toHomotopyCategory₂_obj_mk X₂ x₀).symm ≫
        G.map f ≫ eqToHom (Truncated.HomotopyCategory.toHomotopyCategory₂_obj_mk X₂ x₁))
    have hfaith : G.Faithful := by
      have hinv := (Truncated.HomotopyCategory₂.equivalence X₂).fullyFaithfulInverse.faithful
      rwa [Truncated.HomotopyCategory₂.equivalence_inverse] at hinv
    have hf_eq : HomotopyCategory.homMk (Edge.ofTruncated e) = f := hfaith.map_injective (by
      change G.map (Truncated.HomotopyCategory.homMk e) = G.map f
      rw [Truncated.HomotopyCategory.toHomotopyCategory₂_map_homMk, he]; simp [G, X₂])
    exact ⟨(Edge.ofTruncated e).edge, (hedge (Edge.ofTruncated e)).trans (by rw [hf_eq])⟩

private lemma bijective_nerveAdjunction_unit_step {X : SSet.{u}} {m : ℕ}
    (hX : ∀ σ₀ : (Λ[m + 2, 1] : SSet.{u}) ⟶ X, ∃! σ : Δ[m + 2] ⟶ X, Λ[m + 2, 1].ι ≫ σ = σ₀)
    (hm1 : Function.Bijective ((nerveAdjunction.unit.app X).app (op ⦋m + 1⦌)))
    (hm0 : Function.Bijective ((nerveAdjunction.unit.app X).app (op ⦋m⦌))) :
    Function.Bijective ((nerveAdjunction.unit.app X).app (op ⦋m + 2⦌)) := by
  let Y : SSet.{u} := nerveFunctor.obj (hoFunctor.obj X)
  let η : X ⟶ Y := nerveAdjunction.unit.app X
  have hYS : Y.IsStrictSegal := inferInstanceAs (nerve X.HomotopyCategory).IsStrictSegal
  have hY (σ₀ : (Λ[m + 2, 1] : SSet.{u}) ⟶ Y) : ∃! σ : Δ[m + 2] ⟶ Y, Λ[m + 2, 1].ι ≫ σ = σ₀ :=
    let ⟨g, hg⟩ := Quasicategory.hornFilling (S := Y) (Fin.lt_def.mpr (by simp))
      (Fin.lt_def.mpr (by simp)) σ₀
    ⟨g, hg.symm, fun _ hτ ↦ IsStrictSegal.hom_ext_of_innerHorn (X := Y)
      (Fin.lt_def.mpr (by simp)) (Fin.lt_def.mpr (by simp)) (hτ.trans hg)⟩
  constructor
  · intro s₁ s₂ hs
    have hhorn : Λ[m + 2, 1].ι ≫ SSet.yonedaEquiv.symm s₁ =
        Λ[m + 2, 1].ι ≫ SSet.yonedaEquiv.symm s₂ := horn.hom_ext' fun j hj ↦
      SSet.yonedaEquiv.injective (hm1.1 <| by
        have hη : SSet.yonedaEquiv.symm s₁ ≫ η = SSet.yonedaEquiv.symm s₂ ≫ η :=
          SSet.yonedaEquiv.injective (by
            rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]; exact hs)
        have hjη := congrArg SSet.yonedaEquiv ((horn.ι 1 j hj ≫ Λ[m + 2, 1].ι) ≫= hη)
        rwa [Category.assoc, Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp] at hjη)
    exact SSet.yonedaEquiv.symm.injective ((hX _).unique rfl hhorn.symm)
  · intro y; let τ : Δ[m + 2] ⟶ Y := SSet.yonedaEquiv.symm y
    choose xj hxj using fun (j : Fin (m + 3)) (hj : j ≠ 1) ↦
      hm1.2 (SSet.yonedaEquiv (horn.ι 1 j hj ≫ Λ[m + 2, 1].ι ≫ τ))
    let f : ∀ (j : Fin (m + 3)) (_ : j ≠ 1), Δ[m + 1] ⟶ X :=
      fun j hj ↦ SSet.yonedaEquiv.symm (xj j hj)
    have hfj (j : Fin (m + 3)) (hj : j ≠ 1) :
        f j hj ≫ η = horn.ι 1 j hj ≫ Λ[m + 2, 1].ι ≫ τ := by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_symm_comp, hxj]; rfl
    have hf : horn.IsCompatible f := by
      rw [horn.isCompatible_iff]; intro j k hj hk hjk
      apply SSet.yonedaEquiv.injective; apply hm0.1
      have hcomp := (horn.IsCompatible.of_hom (Λ[m + 2, 1].ι ≫ τ)).δ_pred_comp j k hj hk hjk
      have h1 := congrArg SSet.yonedaEquiv
        (stdSimplex.δ (k.pred (Fin.ne_zero_of_lt hjk)) ≫= hfj j hj)
      have h2 := congrArg SSet.yonedaEquiv
        (stdSimplex.δ (j.castPred (Fin.ne_last_of_lt hjk)) ≫= hfj k hk)
      simp only [← Category.assoc, SSet.yonedaEquiv_comp] at h1 h2
      exact h1.trans ((congrArg SSet.yonedaEquiv hcomp).trans h2.symm)
    obtain ⟨σ, hσ, -⟩ := hX hf.desc; refine ⟨SSet.yonedaEquiv σ, ?_⟩
    have hhorn_eq : Λ[m + 2, 1].ι ≫ (σ ≫ η) = Λ[m + 2, 1].ι ≫ τ := by
      rw [← Category.assoc, hσ]; exact horn.hom_ext' fun j hj ↦ by
        rw [← Category.assoc, hf.ι_desc, hfj]
    have hy := congrArg SSet.yonedaEquiv ((hY _).unique hhorn_eq rfl)
    rwa [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at hy

/-- `X` is strict Segal iff every morphism out of `stdSimplex.spineSubcomplex n` extends uniquely
to `Δ[n]`. -/
theorem isStrictSegal_iff_existsUnique_spineSubcomplex (X : SSet.{u}) :
    X.IsStrictSegal ↔ ∀ (n : ℕ) (f : (stdSimplex.spineSubcomplex n : SSet.{u}) ⟶ X),
      ∃! g : Δ[n] ⟶ X, (stdSimplex.spineSubcomplex n).ι ≫ g = f := by
  constructor
  · intro hSS n f
    let sx := StrictSegal.ofIsStrictSegal X
    let p := stdSimplex.spineSubcomplexHomEquiv n X f
    refine ⟨SSet.yonedaEquiv.symm (sx.spineToSimplex p), ?_, fun g hg ↦ ?_⟩
    · apply (stdSimplex.spineSubcomplexHomEquiv n X).injective
      rw [← stdSimplex.spine_yonedaEquiv_eq_spineSubcomplexHomEquiv, Equiv.apply_symm_apply,
        sx.spine_spineToSimplex_apply]
    · apply SSet.yonedaEquiv.injective; apply sx.spineInjective
      dsimp only [StrictSegal.spineEquiv, Equiv.coe_fn_mk]
      rw [Equiv.apply_symm_apply, sx.spine_spineToSimplex_apply,
        stdSimplex.spine_yonedaEquiv_eq_spineSubcomplexHomEquiv, hg]
  · intro hsp; refine ⟨fun n ↦ ⟨fun x y hxy ↦ ?_, fun p ↦ ?_⟩⟩
    · have hsp_eq : (stdSimplex.spineSubcomplex n).ι ≫ SSet.yonedaEquiv.symm x =
          (stdSimplex.spineSubcomplex n).ι ≫ SSet.yonedaEquiv.symm y := by
        apply (stdSimplex.spineSubcomplexHomEquiv n X).injective
        rw [← stdSimplex.spine_yonedaEquiv_eq_spineSubcomplexHomEquiv,
          ← stdSimplex.spine_yonedaEquiv_eq_spineSubcomplexHomEquiv,
          Equiv.apply_symm_apply, Equiv.apply_symm_apply, hxy]
      exact SSet.yonedaEquiv.symm.injective ((hsp n _).unique rfl hsp_eq.symm)
    · obtain ⟨g, hg, -⟩ := hsp n ((stdSimplex.spineSubcomplexHomEquiv n X).symm p)
      exact ⟨SSet.yonedaEquiv g, by
        rw [stdSimplex.spine_yonedaEquiv_eq_spineSubcomplexHomEquiv, hg, Equiv.apply_symm_apply]⟩

private lemma isStrictSegal_imp_existsUnique_innerHorn {X : SSet.{u}} (hX : X.IsStrictSegal) :
    ∀ ⦃n : ℕ⦄ (i : Fin (n + 1)), 0 < i → i < Fin.last n →
      ∀ σ₀ : (Λ[n, i] : SSet.{u}) ⟶ X, ∃! σ : Δ[n] ⟶ X, Λ[n, i].ι ≫ σ = σ₀ := by
  intro n i h0 hl σ₀; obtain _ | _ | m := n
  · exact absurd h0 (not_lt_of_ge (Fin.le_last i))
  · fin_cases i; exacts [absurd h0 (lt_irrefl _), absurd hl (lt_irrefl _)]
  · obtain ⟨g, hg⟩ := Quasicategory.hornFilling h0 hl σ₀
    exact ⟨g, hg.symm, fun τ hτ ↦ IsStrictSegal.hom_ext_of_innerHorn h0 hl (hτ.trans hg)⟩

private lemma existsUnique_innerHorn_imp_isIso_nerveAdjunction_unit {X : SSet.{u}}
    (h : ∀ ⦃n : ℕ⦄ (i : Fin (n + 1)), 0 < i → i < Fin.last n →
      ∀ σ₀ : (Λ[n, i] : SSet.{u}) ⟶ X, ∃! σ : Δ[n] ⟶ X, Λ[n, i].ι ≫ σ = σ₀) :
    IsIso (nerveAdjunction.unit.app X) := by
  have : Quasicategory X := ⟨fun _ i σ₀ h0 hl ↦ let ⟨g, hg, _⟩ := h i h0 hl σ₀; ⟨g, hg.symm⟩⟩
  rw [NatTrans.isIso_iff_isIso_app]; rintro ⟨d⟩; induction d using SimplexCategory.rec with | _ r =>
  refine (isIso_iff_bijective _).mpr (Nat.strong_induction_on r fun k ih ↦ ?_)
  obtain _ | _ | m := k
  · exact bijective_nerveAdjunction_unit_zero X
  · exact bijective_nerveAdjunction_unit_one_of_unique_horn₂₁ X (h 1 (by decide) (by decide))
  · exact bijective_nerveAdjunction_unit_step
      (h 1 (Fin.lt_def.mpr (by simp)) (Fin.lt_def.mpr (by simp)))
      (ih (m + 1) (Nat.lt_succ_self _)) (ih m (by omega))
end NerveTheoremHelpers

/-- **Grothendieck–Joyal Nerve Theorem** (6-way `List.TFAE`): for any simplicial set `X`, `X` is
strict Segal iff `nerveAdjunction.unit.app X` is an isomorphism, iff `X ≅ nerve C` for a small
category `C`, iff all inner horns extend uniquely, iff all spines extend uniquely, iff `X` is a
`2`-coskeletal quasicategory with unique `Λ[2, 1]` fillers. -/
theorem isStrictSegal_tfae (X : SSet.{u}) :
    [X.IsStrictSegal, IsIso (nerveAdjunction.unit.app X),
      ∃ (C : Type u) (_ : SmallCategory C), Nonempty (X ≅ nerve C),
      ∀ ⦃n : ℕ⦄ (i : Fin (n + 1)), 0 < i → i < Fin.last n →
        ∀ σ₀ : (Λ[n, i] : SSet.{u}) ⟶ X, ∃! σ : Δ[n] ⟶ X, Λ[n, i].ι ≫ σ = σ₀,
      ∀ (n : ℕ) (f : (stdSimplex.spineSubcomplex n : SSet.{u}) ⟶ X),
        ∃! g : Δ[n] ⟶ X, (stdSimplex.spineSubcomplex n).ι ≫ g = f,
      Quasicategory X ∧ SimplicialObject.IsCoskeletal X 2 ∧
        ∀ σ₀ : (Λ[2, 1] : SSet.{u}) ⟶ X, ∃! σ : Δ[2] ⟶ X, Λ[2, 1].ι ≫ σ = σ₀].TFAE := by
  tfae_have 1 ↔ 5 := isStrictSegal_iff_existsUnique_spineSubcomplex X
  tfae_have 1 → 4 := isStrictSegal_imp_existsUnique_innerHorn
  tfae_have 4 → 2 := existsUnique_innerHorn_imp_isIso_nerveAdjunction_unit
  tfae_have 2 → 3 := fun hIso ↦
    ⟨X.HomotopyCategory, inferInstance, ⟨@asIso _ _ _ _ (nerveAdjunction.unit.app X) hIso⟩⟩
  tfae_have 3 → 1 := fun ⟨C, _, ⟨e⟩⟩ ↦ @IsStrictSegal.of_iso (nerve C) inferInstance X e.symm
  tfae_have 1 → 6 := fun _ ↦ ⟨inferInstance, inferInstance,
    isStrictSegal_imp_existsUnique_innerHorn ‹_› (1 : Fin 3) (by decide) (by decide)⟩
  tfae_have 6 → 2 := by
    rintro ⟨hqc, hcosk, h₂₁⟩
    let Y : SSet.{u} := nerveFunctor.obj (hoFunctor.obj X)
    have hcoskY : SimplicialObject.IsCoskeletal Y 2 :=
      inferInstanceAs (SimplicialObject.IsCoskeletal (nerve X.HomotopyCategory) 2)
    let η : X ⟶ Y := nerveAdjunction.unit.app X
    have hb1 := bijective_nerveAdjunction_unit_one_of_unique_horn₂₁ X h₂₁
    have hiso₂ : IsIso ((truncation 2).map η) := by
      rw [NatTrans.isIso_iff_isIso_app]; rintro ⟨⟨d, hd⟩⟩
      induction d using SimplexCategory.rec with | _ r =>
      rw [isIso_iff_bijective]; change r ≤ 2 at hd; rcases r with _ | _ | _ | r
      exacts [bijective_nerveAdjunction_unit_zero X, hb1,
        bijective_nerveAdjunction_unit_step h₂₁ hb1 (bijective_nerveAdjunction_unit_zero X),
        by omega]
    have hIsoX : IsIso ((coskAdj 2).unit.app X) :=
      (SimplicialObject.isCoskeletal_iff_isIso X 2).mp hcosk
    have hIsoY : IsIso ((coskAdj 2).unit.app Y) :=
      (SimplicialObject.isCoskeletal_iff_isIso Y 2).mp hcoskY
    have hsq : η ≫ (coskAdj 2).unit.app Y =
        (coskAdj 2).unit.app X ≫ (Truncated.cosk 2).map ((truncation 2).map η) :=
      (coskAdj 2).unit.naturality η
    have : IsIso (η ≫ (coskAdj 2).unit.app Y) := by rw [hsq]; infer_instance
    exact IsIso.of_isIso_comp_right η ((coskAdj 2).unit.app Y)
  tfae_finish

/-- `X` is strict Segal iff `nerveAdjunction.unit.app X` is an isomorphism. -/
theorem isStrictSegal_iff_isIso_nerveAdjunction_unit (X : SSet.{u}) :
    X.IsStrictSegal ↔ IsIso (nerveAdjunction.unit.app X) := (isStrictSegal_tfae X).out 1 2

/-- `X` is strict Segal iff `X` is isomorphic to the nerve of a small category. -/
theorem isStrictSegal_iff_exists_iso_nerve (X : SSet.{u}) : X.IsStrictSegal ↔
    ∃ (C : Type u) (_ : SmallCategory C), Nonempty (X ≅ nerve C) := (isStrictSegal_tfae X).out 1 3

/-- `X` is strict Segal iff every inner horn `Λ[n, i] ⟶ X` (`0 < i < Fin.last n`) extends
uniquely to `Δ[n] ⟶ X`. -/
theorem isStrictSegal_iff_existsUnique_innerHorn (X : SSet.{u}) : X.IsStrictSegal ↔
    ∀ ⦃n : ℕ⦄ (i : Fin (n + 1)), 0 < i → i < Fin.last n → ∀ σ₀ : (Λ[n, i] : SSet.{u}) ⟶ X,
    ∃! σ : Δ[n] ⟶ X, Λ[n, i].ι ≫ σ = σ₀ := (isStrictSegal_tfae X).out 1 4

/-- `X` is strict Segal iff `X` is a `2`-coskeletal quasicategory with unique `Λ[2, 1]` fillers. -/
theorem isStrictSegal_iff_quasicategory_and_isCoskeletal_two (X : SSet.{u}) : X.IsStrictSegal ↔
    Quasicategory X ∧ SimplicialObject.IsCoskeletal X 2 ∧ ∀ σ₀ : (Λ[2, 1] : SSet.{u}) ⟶ X,
    ∃! σ : Δ[2] ⟶ X, Λ[2, 1].ι ≫ σ = σ₀ := (isStrictSegal_tfae X).out 1 6

/-- Pairwise equivalence `(2) ↔ (3)` of `isStrictSegal_tfae`. -/
theorem isIso_nerveAdjunction_unit_iff_exists_iso_nerve (X : SSet.{u}) :
    IsIso (nerveAdjunction.unit.app X) ↔
      ∃ (C : Type u) (_ : SmallCategory C), Nonempty (X ≅ nerve C) := (isStrictSegal_tfae X).out 2 3

/-- Pairwise equivalence `(2) ↔ (4)` of `isStrictSegal_tfae`. -/
theorem isIso_nerveAdjunction_unit_iff_existsUnique_innerHorn (X : SSet.{u}) :
    IsIso (nerveAdjunction.unit.app X) ↔ ∀ ⦃n : ℕ⦄ (i : Fin (n + 1)), 0 < i → i < Fin.last n →
      ∀ σ₀ : (Λ[n, i] : SSet.{u}) ⟶ X, ∃! σ : Δ[n] ⟶ X, Λ[n, i].ι ≫ σ = σ₀ :=
  (isStrictSegal_tfae X).out 2 4

/-- Pairwise equivalence `(2) ↔ (5)` of `isStrictSegal_tfae`. -/
theorem isIso_nerveAdjunction_unit_iff_existsUnique_spineSubcomplex (X : SSet.{u}) :
    IsIso (nerveAdjunction.unit.app X) ↔
      ∀ (n : ℕ) (f : (stdSimplex.spineSubcomplex n : SSet.{u}) ⟶ X),
        ∃! g : Δ[n] ⟶ X, (stdSimplex.spineSubcomplex n).ι ≫ g = f := (isStrictSegal_tfae X).out 2 5

/-- Pairwise equivalence `(2) ↔ (6)` of `isStrictSegal_tfae`. -/
theorem isIso_nerveAdjunction_unit_iff_quasicategory_and_isCoskeletal_two (X : SSet.{u}) :
    IsIso (nerveAdjunction.unit.app X) ↔ Quasicategory X ∧ SimplicialObject.IsCoskeletal X 2 ∧
      ∀ σ₀ : (Λ[2, 1] : SSet.{u}) ⟶ X,
      ∃! σ : Δ[2] ⟶ X, Λ[2, 1].ι ≫ σ = σ₀ := (isStrictSegal_tfae X).out 2 6

/-- Pairwise equivalence `(3) ↔ (4)` of `isStrictSegal_tfae`. -/
theorem exists_iso_nerve_iff_existsUnique_innerHorn (X : SSet.{u}) :
    (∃ (C : Type u) (_ : SmallCategory C), Nonempty (X ≅ nerve C)) ↔ ∀ ⦃n : ℕ⦄ (i : Fin (n + 1)),
      0 < i → i < Fin.last n → ∀ σ₀ : (Λ[n, i] : SSet.{u}) ⟶ X,
      ∃! σ : Δ[n] ⟶ X, Λ[n, i].ι ≫ σ = σ₀ := (isStrictSegal_tfae X).out 3 4

/-- Pairwise equivalence `(3) ↔ (5)` of `isStrictSegal_tfae`. -/
theorem exists_iso_nerve_iff_existsUnique_spineSubcomplex (X : SSet.{u}) :
    (∃ (C : Type u) (_ : SmallCategory C), Nonempty (X ≅ nerve C)) ↔
      ∀ (n : ℕ) (f : (stdSimplex.spineSubcomplex n : SSet.{u}) ⟶ X),
        ∃! g : Δ[n] ⟶ X, (stdSimplex.spineSubcomplex n).ι ≫ g = f := (isStrictSegal_tfae X).out 3 5

/-- Pairwise equivalence `(3) ↔ (6)` of `isStrictSegal_tfae`. -/
theorem exists_iso_nerve_iff_quasicategory_and_isCoskeletal_two (X : SSet.{u}) :
    (∃ (C : Type u) (_ : SmallCategory C), Nonempty (X ≅ nerve C)) ↔ Quasicategory X ∧
      SimplicialObject.IsCoskeletal X 2 ∧ ∀ σ₀ : (Λ[2, 1] : SSet.{u}) ⟶ X,
      ∃! σ : Δ[2] ⟶ X, Λ[2, 1].ι ≫ σ = σ₀ := (isStrictSegal_tfae X).out 3 6

/-- Pairwise equivalence `(4) ↔ (5)` of `isStrictSegal_tfae`. -/
theorem existsUnique_innerHorn_iff_existsUnique_spineSubcomplex (X : SSet.{u}) :
    (∀ ⦃n : ℕ⦄ (i : Fin (n + 1)), 0 < i → i < Fin.last n →
      ∀ σ₀ : (Λ[n, i] : SSet.{u}) ⟶ X, ∃! σ : Δ[n] ⟶ X, Λ[n, i].ι ≫ σ = σ₀) ↔
      ∀ (n : ℕ) (f : (stdSimplex.spineSubcomplex n : SSet.{u}) ⟶ X),
        ∃! g : Δ[n] ⟶ X, (stdSimplex.spineSubcomplex n).ι ≫ g = f := (isStrictSegal_tfae X).out 4 5

/-- Pairwise equivalence `(4) ↔ (6)` of `isStrictSegal_tfae`. -/
theorem existsUnique_innerHorn_iff_quasicategory_and_isCoskeletal_two (X : SSet.{u}) :
    (∀ ⦃n : ℕ⦄ (i : Fin (n + 1)), 0 < i → i < Fin.last n →
      ∀ σ₀ : (Λ[n, i] : SSet.{u}) ⟶ X, ∃! σ : Δ[n] ⟶ X, Λ[n, i].ι ≫ σ = σ₀) ↔ Quasicategory X ∧
      SimplicialObject.IsCoskeletal X 2 ∧ ∀ σ₀ : (Λ[2, 1] : SSet.{u}) ⟶ X,
      ∃! σ : Δ[2] ⟶ X, Λ[2, 1].ι ≫ σ = σ₀ := (isStrictSegal_tfae X).out 4 6

/-- Pairwise equivalence `(5) ↔ (6)` of `isStrictSegal_tfae`. -/
theorem existsUnique_spineSubcomplex_iff_quasicategory_and_isCoskeletal_two (X : SSet.{u}) :
    (∀ (n : ℕ) (f : (stdSimplex.spineSubcomplex n : SSet.{u}) ⟶ X),
      ∃! g : Δ[n] ⟶ X, (stdSimplex.spineSubcomplex n).ι ≫ g = f) ↔ Quasicategory X ∧
      SimplicialObject.IsCoskeletal X 2 ∧ ∀ σ₀ : (Λ[2, 1] : SSet.{u}) ⟶ X,
      ∃! σ : Δ[2] ⟶ X, Λ[2, 1].ι ≫ σ = σ₀ := (isStrictSegal_tfae X).out 5 6

/-- Positive witness: `Δ[1]` has nontrivial vertices and satisfies `IsStrictSegal`. -/
theorem isStrictSegal_stdSimplex_one :
    Nontrivial ((Δ[1] : SSet.{u}) _⦋0⦌) ∧ (Δ[1] : SSet.{u}).IsStrictSegal :=
  ⟨stdSimplex.obj₀Equiv.nontrivial, inferInstance⟩

/-- Negative witness: `∂Δ[2]` has `3` vertices (`[Nontrivial]`) and is not strict Segal. -/
theorem not_isStrictSegal_boundary_two : ¬ (∂Δ[2] : SSet.{u}).IsStrictSegal :=
  fun _ ↦ not_quasicategory_boundary_two inferInstance

/-- Negative witness on a Kan complex: `singReal` has continuum-many vertices and is Kan, yet is
not strict Segal because `singRealBump` and constant `0` agree on `Λ[2, 1]` while `∂Δ[2] ≠ ⊤`. -/
theorem not_isStrictSegal_singReal : ¬ singReal.{u}.IsStrictSegal := by
  intro _
  have hΛ : Λ[2, 1] ≤ ∂Δ[2] := by
    rw [horn_eq_iSup, boundary_eq_iSup]
    exact iSup_le fun j ↦ le_iSup (fun k : Fin 3 ↦ stdSimplex.face {k}ᶜ) j.val
  have hhorn : Λ[2, 1].ι ≫ singRealBump.{u} =
      Λ[2, 1].ι ≫ (stdSimplex.isTerminalObj₀.from Δ[2] ≫ singRealZero.{u}) := by
    rw [← Subcomplex.homOfLE_ι hΛ, Category.assoc, Category.assoc, boundaryTwoIsPullback.w,
      ← Category.assoc (Subcomplex.homOfLE hΛ), stdSimplex.isTerminalObj₀.hom_ext
        (Subcomplex.homOfLE hΛ ≫ _) (Subcomplex.homOfLE hΛ ≫ ∂Δ[2].ι ≫ _),
      Category.assoc, Category.assoc]
  have heq : singRealBump.{u} = stdSimplex.isTerminalObj₀.from Δ[2] ≫ singRealZero.{u} :=
    IsStrictSegal.hom_ext_of_innerHorn (by decide) (by decide) hhorn
  have hpb := boundaryTwoIsPullback.{u}; rw [heq] at hpb
  obtain ⟨s, hs, -⟩ := IsPullback.exists_lift hpb (𝟙 Δ[2]) (stdSimplex.isTerminalObj₀.from Δ[2]) rfl
  have hmem : SSet.yonedaEquiv (𝟙 (Δ[2] : SSet.{u})) ∈
      (∂Δ[2] : (Δ[2] : SSet.{u}).Subcomplex).obj (op ⦋2⦌) := by
    rw [← hs, SSet.yonedaEquiv_comp]; exact (s.app (op ⦋2⦌) (SSet.yonedaEquiv (𝟙 Δ[2]))).property
  exact stdSimplex.notMem_boundary 2 hmem

end SSet
