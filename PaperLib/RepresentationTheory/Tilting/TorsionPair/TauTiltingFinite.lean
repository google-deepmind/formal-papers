module

public import PaperLib.RepresentationTheory.Tilting.TorsionPair.RadicalFiltration

import Mathlib.Data.Finset.Max
import TauCeti.Algebra.Category.ModuleCat.Indecomposable
import TauCeti.Algebra.Category.ModuleCat.KrullSchmidt

/-!
# Demonet–Iyama–Jasso Torsion-Finiteness

Building on `PaperLib.RepresentationTheory.Tilting.TorsionPair.RadicalFiltration`,
`PaperLib.RepresentationTheory.Tilting.TorsionPair.SmaloDuality`, and
`PaperLib.RepresentationTheory.Tilting.TorsionPair.CrawleyBoevey`, this module proves the
Demonet–Iyama–Jasso covering-neighborhood theorem and the torsion-finiteness characterization
unconditionally under standard Lean axioms for every finite-dimensional `k`-algebra `Λ`:

1. **Finite covering neighborhood (`PaperLib.ModuleCat.exists_finset_lt_isFinDimTorsionClass_le`)**:
   for every finitely generated finite-dimensional torsion class `W = Fac(M) ⊓ finDimProp k Λ`,
   there is a finite set `S` of strictly smaller finitely generated finite-dimensional torsion
   classes `W' < W` such that every finite-dimensional torsion class `V < W` satisfies `V ≤ W'`
   for some `W' ∈ S`.
   `PaperLib.ModuleCat.finite_isFinDimTorsionClass_iff_forall_eq_fac`:
   there are only finitely many finite-dimensional torsion classes in `mod(Λ)` if and only if
   every finite-dimensional torsion class in `mod(Λ)` is of the form `Fac(M) ⊓ finDimProp k Λ`
   for some finite-dimensional `Λ`-module `M`.

## Main declarations

* `PaperLib.ModuleCat.exists_finset_lt_isFinDimTorsionClass_le`: finite covering neighborhood below
  any finitely generated finite-dimensional torsion class.
* `PaperLib.ModuleCat.finite_isFinDimTorsionClass_iff_forall_eq_fac`: finiteness of
  finite-dimensional torsion classes iff every finite-dimensional torsion class is finitely
  generated.

## References

* Sverre O. Smalø, *Torsion Theories and Tilting Modules*, Bull. London Math. Soc. (1984),
  DOI: 10.1112/blms/16.5.518.
* Maurice Auslander, Idun Reiten, and Sverre O. Smalø, *Representation Theory of Artin Algebras*,
  Cambridge Studies in Advanced Mathematics **36**, Cambridge University Press (1995),
  ISBN: 978-0-521-41134-9, DOI: 10.1017/cbo9780511623608.
* Ibrahim Assem, Daniel Simson, and Andrzej Skowroński, *Elements of the Representation Theory of
  Associative Algebras*, London Mathematical Society Student Texts **65**, Cambridge University
  Press (2006), DOI: 10.1017/cbo9780511614309.
* Takahide Adachi, Osamu Iyama, and Idun Reiten, *$\tau$-tilting theory*, Compositio Math.
  (2014), DOI: 10.1112/s0010437x13007422.
* Laurent Demonet, Osamu Iyama, and Gustavo Jasso, *$\tau$-Tilting Finite Algebras, Bricks, and
  $g$-Vectors*, Int. Math. Res. Not. (2019), DOI: 10.1093/imrn/rnx135.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open _root_.ModuleCat (biproductIsoPi)
open scoped _root_.ModuleCat ZeroObject

universe u

namespace PaperLib.ModuleCat

section AuxiliaryHelpers

variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]

private lemma isFinDimTorsionClass_finDimProp :
    IsFinDimTorsionClass k Λ (finDimProp k Λ) := by
  refine ⟨IsZero, le_rfl, fun X hX ↦ ?_, inferInstance, inferInstance, ?_, ?_⟩
  · have := ModuleCat.isZero_iff_subsingleton.mp hX
    exact (finDimProp_iff k Λ X).mpr inferInstance
  · intro A B f _ hB
    exact hB.eq_of_tgt f 0
  · intro X hX
    let S : ShortComplex (ModuleCat.{u} Λ) := ShortComplex.mk (𝟙 X) (0 : X ⟶ 0) (by simp)
    have hExact : S.Exact := by
      rw [ShortComplex.moduleCat_exact_iff]
      intro x _
      exact ⟨x, rfl⟩
    exact ⟨S, rfl, ShortComplex.ShortExact.mk hExact, hX, isZero_zero _⟩

private lemma finDimProp_eq_fac_self :
    finDimProp k Λ =
      ObjectProperty.isFinitelyGeneratedByObj (ModuleCat.of Λ Λ) ⊓ finDimProp k Λ := by
  refine le_antisymm (fun X hX ↦ ⟨?_, hX⟩) inf_le_right
  have : FiniteDimensional k X := hX
  have : Module.Finite Λ X := Module.Finite.of_restrictScalars_finite k Λ X
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := Λ) (M := X)
  let π : biproduct (C := ModuleCat.{u} Λ) (fun _ : Fin n ↦ ModuleCat.of Λ Λ) ⟶ X :=
    biproduct.desc fun i ↦ ModuleCat.ofHom (LinearMap.toSpanSingleton Λ X (s i))
  refine ⟨n, π, (ModuleCat.epi_iff_surjective π).mpr fun x ↦ ?_⟩
  have hx : x ∈ Submodule.span Λ (Set.range s) := hs.symm ▸ Submodule.mem_top
  rw [← Finsupp.range_linearCombination] at hx
  obtain ⟨c, rfl⟩ := hx
  let v : biproduct (C := ModuleCat.{u} Λ) (fun _ : Fin n ↦ ModuleCat.of Λ Λ) :=
    ∑ i : Fin n, (biproduct.ι (fun _ : Fin n ↦ ModuleCat.of Λ Λ) i).hom (c i)
  refine ⟨v, ?_⟩
  simp only [Finsupp.linearCombination_apply]
  change π.hom (∑ i : Fin n, (biproduct.ι (fun _ : Fin n ↦ ModuleCat.of Λ Λ) i).hom (c i)) =
    Finsupp.sum c fun i a ↦ a • s i
  rw [map_sum, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (biproduct.ι (fun _ : Fin n ↦ ModuleCat.of Λ Λ) i ≫ π).hom (c i) = c i • s i
  rw [biproduct.ι_desc]
  exact LinearMap.toSpanSingleton_apply Λ X (s i) (c i)

end AuxiliaryHelpers

/-! ### 2. Demonet–Iyama–Jasso Theorem 3.1 (Finite Covering Neighborhood) -/

section DIJTheorem31

variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ] [FiniteDimensional k Λ]

omit [FiniteDimensional k Λ] in
private lemma isIso_of_shortExact_isZero_X₃ {S : ShortComplex (ModuleCat.{u} Λ)}
    (hSex : S.ShortExact) (h0 : IsZero S.X₃) : IsIso S.f := by
  have := hSex.mono_f
  have : Epi S.f := by
    rw [ModuleCat.epi_iff_surjective]
    intro y
    have hg0 : S.g.hom y = 0 := by
      have := ModuleCat.isZero_iff_subsingleton.mp h0
      exact Subsingleton.elim _ _
    exact (ShortComplex.moduleCat_exact_iff S).mp hSex.exact y hg0
  exact isIso_of_mono_of_epi S.f

omit [FiniteDimensional k Λ] in
private lemma isZero_of_epi_zero {X Y : ModuleCat.{u} Λ} (h : Epi (0 : X ⟶ Y)) : IsZero Y :=
  (IsZero.iff_id_eq_zero Y).mpr ((cancel_epi (0 : X ⟶ Y)).mp (by simp))

omit [FiniteDimensional k Λ] in
private lemma exists_summand_comp_ne_zero {n : ℕ} {D : Fin n → ModuleCat.{u} Λ}
    {X Y : ModuleCat.{u} Λ} (e : X ≅ biproduct D) {f : X ⟶ Y} (hf : f ≠ 0) :
    ∃ v : Fin n, biproduct.ι D v ≫ e.inv ≫ f ≠ 0 := by
  by_contra! hall
  apply hf
  have h1 : e.inv ≫ f = 0 := biproduct.hom_ext' _ _ fun v ↦ by simpa using hall v
  have h2 := congrArg (e.hom ≫ ·) h1
  simpa using h2

omit [FiniteDimensional k Λ] in
private noncomputable def biproductFinMulIso {d n : ℕ} (A : ModuleCat.{u} Λ) :
    biproduct (C := ModuleCat.{u} Λ) (fun _ : Fin (d * n) ↦ A) ≅
      biproduct (C := ModuleCat.{u} Λ)
        (fun _ : Fin d ↦ biproduct (C := ModuleCat.{u} Λ) (fun _ : Fin n ↦ A)) where
  hom := biproduct.lift fun j ↦ biproduct.lift fun a ↦
    biproduct.π (fun _ : Fin (d * n) ↦ A) (finProdFinEquiv (j, a))
  inv := biproduct.desc fun j ↦ biproduct.desc fun a ↦
    biproduct.ι (fun _ : Fin (d * n) ↦ A) (finProdFinEquiv (j, a))
  hom_inv_id := by
    apply biproduct.hom_ext'; intro s
    obtain ⟨⟨j, a⟩, rfl⟩ := finProdFinEquiv.surjective s
    have hleft : biproduct.ι (fun _ : Fin (d * n) ↦ A) (finProdFinEquiv (j, a)) ≫
        biproduct.lift (fun j₁ ↦ biproduct.lift fun a₁ ↦
          biproduct.π (fun _ : Fin (d * n) ↦ A) (finProdFinEquiv (j₁, a₁))) =
        biproduct.ι (fun _ : Fin n ↦ A) a ≫
          biproduct.ι (fun _ : Fin d ↦
            biproduct (C := ModuleCat.{u} Λ) (fun _ : Fin n ↦ A)) j := by
      apply biproduct.hom_ext; intro j₁
      apply biproduct.hom_ext; intro a₁
      by_cases hj : j = j₁
      · subst hj
        by_cases ha : a = a₁
        · subst ha; simp
        · have hne : finProdFinEquiv (j, a) ≠ finProdFinEquiv (j, a₁) :=
            fun h ↦ ha (congrArg Prod.snd (finProdFinEquiv.injective h))
          simp [biproduct.ι_π_ne _ ha, biproduct.ι_π_ne _ hne]
      · have hne : finProdFinEquiv (j, a) ≠ finProdFinEquiv (j₁, a₁) :=
          fun h ↦ hj (congrArg Prod.fst (finProdFinEquiv.injective h))
        simp [biproduct.ι_π_ne _ hj, biproduct.ι_π_ne _ hne]
    rw [← Category.assoc, hleft, Category.assoc, biproduct.ι_desc, biproduct.ι_desc,
      Category.comp_id]
  inv_hom_id := by
    apply biproduct.hom_ext'; intro j
    apply biproduct.hom_ext'; intro a
    apply biproduct.hom_ext; intro j'
    apply biproduct.hom_ext; intro a'
    by_cases hj : j = j'
    · subst hj
      by_cases ha : a = a'
      · subst ha; simp
      · have hne : finProdFinEquiv (j, a) ≠ finProdFinEquiv (j, a') :=
          fun h ↦ ha (congrArg Prod.snd (finProdFinEquiv.injective h))
        simp [biproduct.ι_π_ne _ ha, biproduct.ι_π_ne _ hne]
    · have hne : finProdFinEquiv (j, a) ≠ finProdFinEquiv (j', a') :=
        fun h ↦ hj (congrArg Prod.fst (finProdFinEquiv.injective h))
      simp [biproduct.ι_π_ne _ hj, biproduct.ι_π_ne _ hne]

omit [FiniteDimensional k Λ] in
private lemma epi_biproduct_map_const {d : ℕ} {A B : ModuleCat.{u} Λ} (f : A ⟶ B) [hf : Epi f] :
    Epi (biproduct.map (fun _ : Fin d ↦ f)) := by
  rw [ModuleCat.epi_iff_surjective]
  intro y
  have hcoord : ∀ j : Fin d, ∃ x : A, f.hom x = (biproduct.π (fun _ : Fin d ↦ B) j).hom y :=
    fun j ↦ (ModuleCat.epi_iff_surjective f).mp hf _
  choose x hx using hcoord
  refine ⟨∑ j : Fin d, (biproduct.ι (fun _ : Fin d ↦ A) j).hom (x j), ?_⟩
  apply (ModuleCat.mono_iff_injective (biproductIsoPi _).hom).mp inferInstance
  funext j
  change (biproduct.π (fun _ : Fin d ↦ B) j).hom ((biproduct.map (fun _ : Fin d ↦ f)).hom _) =
    (biproduct.π (fun _ : Fin d ↦ B) j).hom y
  rw [map_sum, map_sum, Finset.sum_eq_single j]
  · change (biproduct.ι (fun _ : Fin d ↦ A) j ≫ biproduct.map (fun _ : Fin d ↦ f) ≫
      biproduct.π (fun _ : Fin d ↦ B) j).hom (x j) = _
    rw [← Category.assoc, biproduct.ι_map, Category.assoc, biproduct.ι_π_self, Category.comp_id]
    exact hx j
  · intro j' _ hne
    change (biproduct.ι (fun _ : Fin d ↦ A) j' ≫ biproduct.map (fun _ : Fin d ↦ f) ≫
      biproduct.π (fun _ : Fin d ↦ B) j).hom (x j') = 0
    rw [← Category.assoc, biproduct.ι_map, Category.assoc, biproduct.ι_π_ne _ hne, comp_zero]
    rfl
  · intro hj; exact (hj (Finset.mem_univ j)).elim

omit [FiniteDimensional k Λ] in
private lemma fac_biproduct_of_epi_summands {n r : ℕ} {Q : Fin n → ModuleCat.{u} Λ}
    {U : Fin r → ModuleCat.{u} Λ} {T : ModuleCat.{u} Λ}
    (hQtoU : ∀ a : Fin n, ∃ i, Nonempty (Q a ≅ U i))
    (pQT : biproduct Q ⟶ T) [Epi pQT]
    {X : ModuleCat.{u} Λ} {d : ℕ} (π : (⨁ fun _ : Fin d ↦ T) ⟶ X) [Epi π] :
    ObjectProperty.isFinitelyGeneratedByObj (biproduct U) X := by
  classical
  let A : ModuleCat.{u} Λ := biproduct U
  choose idx hidx using hQtoU
  let eQ (a : Fin n) : Q a ≅ U (idx a) := Classical.choice (hidx a)
  let toQ : biproduct Q ⟶ biproduct (fun _ : Fin n ↦ A) :=
    biproduct.desc fun a ↦
      (eQ a).hom ≫ biproduct.ι U (idx a) ≫ biproduct.ι (fun _ : Fin n ↦ A) a
  let fromQ : biproduct (fun _ : Fin n ↦ A) ⟶ biproduct Q :=
    biproduct.desc fun a ↦ biproduct.π U (idx a) ≫ (eQ a).inv ≫ biproduct.ι Q a
  have hsec : toQ ≫ fromQ = 𝟙 (biproduct Q) := by
    apply biproduct.hom_ext'; intro a
    simp [toQ, fromQ, Category.assoc]
  have hEpi_fromQ : Epi fromQ := by
    have : Epi (toQ ≫ fromQ) := by rw [hsec]; infer_instance
    exact epi_of_epi toQ fromQ
  let fromA : biproduct (fun _ : Fin n ↦ A) ⟶ T := fromQ ≫ pQT
  have : Epi fromA := epi_comp fromQ pQT
  have : Epi (biproduct.map (fun _ : Fin d ↦ fromA) ≫ π) := epi_comp _ π
  exact ⟨d * n, (biproductFinMulIso A).hom ≫ biproduct.map (fun _ : Fin d ↦ fromA) ≫ π,
    epi_comp (biproductFinMulIso A).hom (biproduct.map (fun _ : Fin d ↦ fromA) ≫ π)⟩

omit [FiniteDimensional k Λ] in
private noncomputable def kernel_radBrickProj_iso {r : ℕ} (U : Fin r → ModuleCat.{u} Λ)
    (i : Fin r) :
    kernel (radBrickProj U i) ≅ ModuleCat.of Λ (radKernel U i) :=
  ModuleCat.kernelIsoKer (radBrickProj U i) ≪≫
    (LinearEquiv.ofEq _ _ (Submodule.ker_mkQ (radKernel U i))).toModuleIso

omit [FiniteDimensional k Λ] in
private lemma hom_radBrick_zero_of_ne {r : ℕ} (U : Fin r → ModuleCat.{u} Λ)
    (hsplit : ∀ i j : Fin r, IsExtOneSplit (U j) (ModuleCat.of Λ (radKernel U i)))
    {i j : Fin r} (hji : j ≠ i) (φ : U j ⟶ radBrick U i) : φ = 0 := by
  have hsp : IsExtOneSplit (U j) (kernel (radBrickProj U i)) :=
    isExtOneSplit_of_iso (Iso.refl (U j)) (kernel_radBrickProj_iso U i).symm (hsplit i j)
  obtain ⟨u, hu⟩ := exists_lift_of_isExtOneSplit (radBrickProj U i) hsp φ
  rw [← hu]
  ext x
  change (radKernel U i).mkQ (u.hom x) = 0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.mem_sup_left
    (Submodule.mem_iSup_of_mem ⟨j, hji⟩ (Submodule.mem_iSup_of_mem u ⟨x, rfl⟩))

omit [FiniteDimensional k Λ] in
private lemma epi_radBrick_of_ne_zero {r : ℕ} (U : Fin r → ModuleCat.{u} Λ)
    (hsplit : ∀ i : Fin r, IsExtOneSplit (U i) (ModuleCat.of Λ (radKernel U i)))
    {i : Fin r} (φ : U i ⟶ radBrick U i) (hφ : φ ≠ 0) : Epi φ := by
  have hsp : IsExtOneSplit (U i) (kernel (radBrickProj U i)) :=
    isExtOneSplit_of_iso (Iso.refl (U i)) (kernel_radBrickProj_iso U i).symm (hsplit i)
  obtain ⟨u, hu⟩ := exists_lift_of_isExtOneSplit (radBrickProj U i) hsp φ
  have hiso : IsIso u := by
    by_contra hnot
    apply hφ
    rw [← hu]
    ext x
    change (radKernel U i).mkQ (u.hom x) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.mem_sup_right
      (Submodule.mem_iSup_of_mem u (Submodule.mem_iSup_of_mem hnot ⟨x, rfl⟩))
  rw [← hu]
  exact epi_comp u (radBrickProj U i)

private lemma exists_fin_idx_of_epi_biproduct {m : ℕ} {P : Fin m → ModuleCat.{u} Λ}
    {Y : ModuleCat.{u} Λ} (eΛ : ModuleCat.of Λ Λ ≅ biproduct P)
    {x0 : Y} (hx0 : x0 ≠ 0) :
    ∃ (t : Fin m) (φ : P t ⟶ Y), φ ≠ 0 := by
  let φΛ : ModuleCat.of Λ Λ ⟶ Y := ModuleCat.ofHom (LinearMap.toSpanSingleton Λ Y x0)
  let ψP : biproduct P ⟶ Y := eΛ.inv ≫ φΛ
  have hψP_ne : ψP ≠ 0 := fun h0 ↦ by
    have h1 : φΛ = 0 := by
      have := congrArg (eΛ.hom ≫ ·) h0
      simpa [ψP] using this
    have h2 : x0 = 0 := by
      have := ConcreteCategory.congr_hom h1 (1 : Λ)
      simpa [φΛ] using this
    exact hx0 h2
  by_contra! hall
  apply hψP_ne
  apply biproduct.hom_ext'; intro t
  simpa using hall t (biproduct.ι P t ≫ ψP)

private lemma radBrick_quot_mem_compl {m r : ℕ} {P T : Fin m → ModuleCat.{u} Λ}
    (f : (t : Fin m) → P t ⟶ T t) (U : Fin r → ModuleCat.{u} Λ)
    {W : ObjectProperty (ModuleCat.{u} Λ)} (hW : IsFinDimTorsionClass k Λ W)
    (eΛ : ModuleCat.of Λ Λ ≅ biproduct P)
    (hWT : ∀ t, W (T t)) (hWU : ∀ i, W (U i))
    (happrox : ∀ t (Y : ModuleCat.{u} Λ), W Y → ∀ g : P t ⟶ Y, ∃ h, f t ≫ h = g)
    (hmin : ∀ t (e : T t ⟶ T t), f t ≫ e = f t → IsIso e)
    (hT_to_U : ∀ t {nT : ℕ} {DT : Fin nT → ModuleCat.{u} Λ},
      (∀ v, Indecomposable (DT v)) → (T t ≅ biproduct DT) →
      ∀ v, ∃ j : Fin r, Nonempty (DT v ≅ U j))
    (hCok_to_U : ∀ t {nC : ℕ} {DC : Fin nC → ModuleCat.{u} Λ},
      (∀ l, Indecomposable (DC l)) → (cokernel (f t) ≅ biproduct DC) →
      ∀ l, ∃ j : Fin r, Nonempty (DC l ≅ U j))
    (hHom0 : ∀ i j : Fin r, j ≠ i → ∀ φ : U j ⟶ radBrick U i, φ = 0)
    (hEpi_of_ne : ∀ (i : Fin r) (φ : U i ⟶ radBrick U i), φ ≠ 0 → Epi φ)
    (Wcompl : Fin r → ObjectProperty (ModuleCat.{u} Λ))
    (hWcompl_class : ∀ i, IsFinDimTorsionClass k Λ (Wcompl i))
    (hUj_mem : ∀ i j : Fin r, j ≠ i → Wcompl i (U j))
    (i : Fin r) {Q' : ModuleCat.{u} Λ} (q : radBrick U i ⟶ Q') [Epi q]
    (hnotIso_q : ¬ IsIso q) :
    Wcompl i Q' := by
  classical
  have : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
  obtain ⟨VW, hWVW⟩ := hW
  have : W.IsClosedUnderIsomorphisms := hWVW.2.2.1
  have : W.IsClosedUnderQuotients := ((isFinDimTorsionClass_iff_closed W hWVW.1).mp ⟨VW, hWVW⟩).2.1
  obtain ⟨Vi, hWiVi⟩ := hWcompl_class i
  have : (Wcompl i).IsClosedUnderIsomorphisms := hWiVi.2.2.1
  have hWBi : W (radBrick U i) := W.prop_of_epi (radBrickProj U i) (hWU i)
  have hWQ' : W Q' := W.prop_of_epi q hWBi
  obtain ⟨S, hSX2, hSex, hS1, hS3⟩ := hWiVi.2.2.2.2.2 Q' (hWVW.1 Q' hWQ')
  by_contra hnotMem
  have hS3_nz : ¬ IsZero S.X₃ := fun h0 ↦ by
    have : IsIso S.f := isIso_of_shortExact_isZero_X₃ hSex h0
    exact hnotMem ((Wcompl i).prop_of_iso (asIso S.f ≪≫ eqToIso hSX2) hS1)
  have : Epi S.g := hSex.epi_g
  let q' : radBrick U i ⟶ S.X₃ := q ≫ eqToHom hSX2.symm ≫ S.g
  have hEpi_q' : Epi q' := epi_comp q (eqToHom hSX2.symm ≫ S.g)
  have hker_ne_bot : LinearMap.ker q'.hom ≠ ⊥ := fun hbot ↦ by
    have hker_q : LinearMap.ker q.hom = ⊥ :=
      le_bot_iff.mp (hbot ▸ fun x hx ↦ by
        change (eqToHom hSX2.symm ≫ S.g).hom (q.hom x) = 0
        rw [LinearMap.mem_ker.mp hx, map_zero])
    have : Mono q := (ModuleCat.mono_iff_injective q).mpr (LinearMap.ker_eq_bot.mp hker_q)
    exact hnotIso_q (isIso_of_mono_of_epi q)
  obtain ⟨x0, hx0_mem, hx0_ne⟩ : ∃ x ∈ LinearMap.ker q'.hom, x ≠ 0 := by
    by_contra! hall
    exact hker_ne_bot (le_antisymm (fun x hx ↦ by rw [Submodule.mem_bot]; exact hall x hx) bot_le)
  let xker : ModuleCat.of Λ (LinearMap.ker q'.hom) := ⟨x0, hx0_mem⟩
  have hxker_ne : xker ≠ 0 := fun h0 ↦ hx0_ne (congrArg Subtype.val h0)
  obtain ⟨t, ψt, hψt_ne⟩ := exists_fin_idx_of_epi_biproduct eΛ hxker_ne
  let φt : P t ⟶ radBrick U i := ψt ≫ ModuleCat.ofHom (LinearMap.ker q'.hom).subtype
  have hφt_ne : φt ≠ 0 := fun h0 ↦ hψt_ne (by
    have : Mono (ModuleCat.ofHom (LinearMap.ker q'.hom).subtype :
        ModuleCat.of Λ (LinearMap.ker q'.hom) ⟶ radBrick U i) :=
      (ModuleCat.mono_iff_injective _).mpr (LinearMap.ker q'.hom).injective_subtype
    exact (cancel_mono (ModuleCat.ofHom (LinearMap.ker q'.hom).subtype)).mp (by
      rw [zero_comp]; exact h0))
  have hφt_q' : φt ≫ q' = 0 := by
    ext y
    change q'.hom (ψt.hom y).val = 0
    exact LinearMap.mem_ker.mp (ψt.hom y).property
  obtain ⟨g, hg⟩ := happrox t (radBrick U i) hWBi φt
  have hg_ne : g ≠ 0 := fun h0 ↦ hφt_ne (by rw [← hg, h0, comp_zero])
  have : FiniteDimensional k (T t) := hWVW.1 (T t) (hWT t)
  have : IsArtinian Λ (T t) := isArtinian_of_tower k inferInstance
  obtain ⟨nT, DT, hDTind, ⟨eTt⟩⟩ := TauCeti.exists_indecomposable_iso_biproduct (T t)
  have hDT_to_U := hT_to_U t hDTind eTt
  have hEpi_g : Epi g := by
    obtain ⟨v, hv_ne⟩ := exists_summand_comp_ne_zero eTt hg_ne
    obtain ⟨j, ⟨eDT⟩⟩ := hDT_to_U v
    have hji : j = i := by
      by_contra hne
      have h0 : eDT.inv ≫ biproduct.ι DT v ≫ eTt.inv ≫ g = 0 := hHom0 i j hne _
      exact hv_ne (by
        have := congrArg (eDT.hom ≫ ·) h0
        simpa [Category.assoc] using this)
    rcases hji.symm with rfl
    have hcomp_ne : eDT.inv ≫ biproduct.ι DT v ≫ eTt.inv ≫ g ≠ 0 := fun h0 ↦ hv_ne (by
      have := congrArg (eDT.hom ≫ ·) h0
      simpa [Category.assoc] using this)
    have : Epi (eDT.inv ≫ biproduct.ι DT v ≫ eTt.inv ≫ g) := hEpi_of_ne i _ hcomp_ne
    exact epi_of_epi (eDT.inv ≫ biproduct.ι DT v ≫ eTt.inv) g
  have hfgq' : f t ≫ (g ≫ q') = 0 := by rw [← Category.assoc, hg, hφt_q']
  let hCok : cokernel (f t) ⟶ S.X₃ := cokernel.desc (f t) (g ≫ q') hfgq'
  have hEpi_hCok : Epi hCok := by
    have : Epi (cokernel.π (f t) ≫ hCok) := by rw [cokernel.π_desc]; exact epi_comp g q'
    exact epi_of_epi (cokernel.π (f t)) hCok
  have hhCok_ne : hCok ≠ 0 := fun h0 ↦ hS3_nz (isZero_of_epi_zero (h0 ▸ hEpi_hCok))
  have hWCok : W (cokernel (f t)) := W.prop_of_epi (cokernel.π (f t)) (hWT t)
  have : FiniteDimensional k (cokernel (f t) : ModuleCat.{u} Λ) := hWVW.1 _ hWCok
  have : IsArtinian Λ (cokernel (f t) : ModuleCat.{u} Λ) := isArtinian_of_tower k inferInstance
  obtain ⟨nC, DC, hDCind, ⟨eCok⟩⟩ := TauCeti.exists_indecomposable_iso_biproduct (cokernel (f t))
  have hDC_to_U := hCok_to_U t hDCind eCok
  obtain ⟨l, hl_ne⟩ := exists_summand_comp_ne_zero eCok hhCok_ne
  obtain ⟨j, ⟨eDC⟩⟩ := hDC_to_U l
  have hji : j = i := by
    by_contra hne
    have h0 : eDC.inv ≫ biproduct.ι DC l ≫ eCok.inv ≫ hCok = 0 :=
      hWiVi.2.2.2.2.1 _ (hUj_mem i j hne) hS3
    exact hl_ne (by
      have := congrArg (eDC.hom ≫ ·) h0
      simpa [Category.assoc] using this)
  rcases hji.symm with rfl
  let p : T t ⟶ U i := cokernel.π (f t) ≫ eCok.hom ≫ biproduct.π DC l ≫ eDC.hom
  have hfp : f t ≫ p = 0 := by simp [p]
  have : Epi p := by dsimp only [p]; infer_instance
  have hBi_nz : ¬ IsZero (radBrick U i) := fun h0 ↦
    hS3_nz (isZero_of_epi_zero ((h0.eq_of_src q' 0) ▸ hEpi_q'))
  have hp_mkB_ne : p ≫ radBrickProj U i ≠ 0 := fun h0 ↦
    hBi_nz (isZero_of_epi_zero (h0 ▸ epi_comp p (radBrickProj U i)))
  obtain ⟨v, hv_ne⟩ := exists_summand_comp_ne_zero eTt hp_mkB_ne
  obtain ⟨j', ⟨eDT⟩⟩ := hDT_to_U v
  have hj'i : j' = i := by
    by_contra hne
    have h0 : eDT.inv ≫ biproduct.ι DT v ≫ eTt.inv ≫ p ≫ radBrickProj U i = 0 :=
      hHom0 i j' hne _
    exact hv_ne (by
      have := congrArg (eDT.hom ≫ ·) h0
      simpa [Category.assoc] using this)
  rcases hj'i.symm with rfl
  let s0 : U i ⟶ T t := eDT.inv ≫ biproduct.ι DT v ≫ eTt.inv
  have hs0p_iso : IsIso (s0 ≫ p) := by
    by_contra hnot
    have h0 : (s0 ≫ p) ≫ radBrickProj U i = 0 := by
      ext x
      change (radKernel U i).mkQ ((s0 ≫ p).hom x) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.mem_sup_right
        (Submodule.mem_iSup_of_mem (s0 ≫ p) (Submodule.mem_iSup_of_mem hnot ⟨x, rfl⟩))
    exact hv_ne (by
      have := congrArg (eDT.hom ≫ ·) h0
      simpa [s0, Category.assoc] using this)
  let s : U i ⟶ T t := inv (s0 ≫ p) ≫ s0
  have hsp : s ≫ p = 𝟙 (U i) := by simp [s, Category.assoc]
  let e : T t ⟶ T t := 𝟙 (T t) - p ≫ s
  have hfe : f t ≫ e = f t := by simp [e, Preadditive.comp_sub, ← Category.assoc, hfp]
  have he_iso : IsIso e := hmin t e hfe
  have hep : e ≫ p = 0 := by simp [e, Preadditive.sub_comp, Category.assoc, hsp]
  have hp0 : p = 0 := by
    calc p = inv e ≫ e ≫ p := by rw [← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
      _ = 0 := by rw [hep, comp_zero]
  exact hp_mkB_ne (by rw [hp0, zero_comp])

omit [FiniteDimensional k Λ] in
private lemma le_compl_of_not_mem_radBrick {r : ℕ} (U : Fin r → ModuleCat.{u} Λ)
    (hUind : ∀ i, Indecomposable (U i)) (hUfin : ∀ i, FiniteDimensional k (U i))
    (hUneq : ∀ i j : Fin r, i ≠ j → ¬ Nonempty (U i ≅ U j))
    {W : ObjectProperty (ModuleCat.{u} Λ)}
    (hW_le_facA : W ≤ ObjectProperty.isFinitelyGeneratedByObj (biproduct U) ⊓ finDimProp k Λ)
    (Wcompl : Fin r → ObjectProperty (ModuleCat.{u} Λ))
    (hWcompl_def : ∀ i, Wcompl i =
      ObjectProperty.isFinitelyGeneratedByObj
        (biproduct fun j : {j : Fin r // j ≠ i} ↦ U j.val) ⊓ finDimProp k Λ)
    (hWcompl_class : ∀ i, IsFinDimTorsionClass k Λ (Wcompl i))
    (hUj_mem : ∀ i j : Fin r, j ≠ i → Wcompl i (U j))
    (hUcompl_split : ∀ i (Y : ModuleCat.{u} Λ), W Y →
      IsExtOneSplit (biproduct fun j : {j : Fin r // j ≠ i} ↦ U j.val) Y)
    (hWUcompl_gen : ∀ i (d : ℕ), Wcompl i (⨁ fun _ : Fin d ↦
      biproduct fun j : {j : Fin r // j ≠ i} ↦ U j.val))
    (hStepA4 : ∀ (i : Fin r) (Q' : ModuleCat.{u} Λ) (q : radBrick U i ⟶ Q') [Epi q],
      ¬ IsIso q → Wcompl i Q')
    (hWB : ∀ i, W (radBrick U i)) (hBfin : ∀ i, FiniteDimensional k (radBrick U i))
    {V : ObjectProperty (ModuleCat.{u} Λ)} (hV : IsFinDimTorsionClass k Λ V) (hVW : V ≤ W)
    (i : Fin r) (hnotVBi : ¬ V (radBrick U i)) :
    V ≤ Wcompl i := by
  classical
  let K := radKernel U i
  let B := radBrick U i
  let I := radSubmodule (k := k) U hUfin hUind hUneq
  let Ipow := radPow (k := k) U hUfin hUind hUneq
  obtain ⟨Nnil, _, hNnil⟩ := exists_radPow_eq_bot (k := k) U hUfin hUind hUneq
  obtain ⟨VV, hVV⟩ := hV
  have : V.IsClosedUnderIsomorphisms := hVV.2.2.1
  have : V.ContainsZero := ((isFinDimTorsionClass_iff_closed V hVV.1).mp ⟨VV, hVV⟩).1
  have : V.IsClosedUnderQuotients := ((isFinDimTorsionClass_iff_closed V hVV.1).mp ⟨VV, hVV⟩).2.1
  have hBi_nz : ¬ IsZero B := fun h0 ↦ hnotVBi (V.prop_of_isZero h0)
  obtain ⟨Vi, hWiVi⟩ := hWcompl_class i
  have : (Wcompl i).IsClosedUnderIsomorphisms := hWiVi.2.2.1
  have : Vi.IsClosedUnderIsomorphisms := hWiVi.2.2.2.1
  have : Vi.IsClosedUnderSubobjects :=
    ((isFinDimTorsionFreeClass_iff_closed Vi hWiVi.2.1).mp ⟨Wcompl i, hWiVi⟩).2.1
  by_contra hnotLe
  obtain ⟨X0, hVX0, hnotWiX0⟩ : ∃ X : ModuleCat.{u} Λ, V X ∧ ¬ Wcompl i X := by
    by_contra! hall; exact hnotLe hall
  obtain ⟨S0, hS0X2, hS0ex, hS01, hS03⟩ := hWiVi.2.2.2.2.2 X0 (hVV.1 X0 hVX0)
  have hS03_nz : ¬ IsZero S0.X₃ := fun h0 ↦ by
    have : IsIso S0.f := isIso_of_shortExact_isZero_X₃ hS0ex h0
    exact hnotWiX0 ((Wcompl i).prop_of_iso (asIso S0.f ≪≫ eqToIso hS0X2) hS01)
  have : Epi S0.g := hS0ex.epi_g
  have hVS03 : V S0.X₃ := V.prop_of_epi (eqToHom hS0X2.symm ≫ S0.g) hVX0
  let DimSet : Set ℕ :=
    {d | ∃ Z : ModuleCat.{u} Λ, V Z ∧ Vi Z ∧ ¬ IsZero Z ∧ Module.finrank k Z = d}
  have hDimSet_ne : DimSet.Nonempty := ⟨Module.finrank k S0.X₃, S0.X₃, hVS03, hS03, hS03_nz, rfl⟩
  let dZ := Nat.find hDimSet_ne
  obtain ⟨Z, hVZ, hViZ, hZ_nz, _⟩ := Nat.find_spec hDimSet_ne
  have : FiniteDimensional k Z := hVV.1 Z hVZ
  -- Step 1: get a nonzero morphism `φ0 : U i ⟶ Z`
  obtain ⟨⟨dA, πZ, hEpi_πZ⟩, _⟩ := hW_le_facA Z (hVW Z hVZ)
  have hπZ_ne : πZ ≠ 0 := fun h0 ↦ hZ_nz (isZero_of_epi_zero (h0 ▸ hEpi_πZ))
  have hex_j : ∃ j : Fin r, ∃ φ : U j ⟶ Z, φ ≠ 0 := by
    by_contra! hall
    apply hπZ_ne
    apply biproduct.hom_ext'; intro l
    apply biproduct.hom_ext'; intro j
    simpa using hall j (biproduct.ι U j ≫ biproduct.ι (fun _ : Fin dA ↦ biproduct U) l ≫ πZ)
  obtain ⟨j0, φ0, hφ0_ne⟩ := hex_j
  have hj0 : j0 = i := by
    by_contra hne
    exact hφ0_ne (hWiVi.2.2.2.2.1 φ0 (hUj_mem i j0 hne) hViZ)
  rcases hj0.symm with rfl
  -- Step 2: nilpotency of non-isos in `End (U i)` yields nonzero `ψ : U i ⟶ Z` killing `K i`
  let Chain : ℕ → Set (U i ⟶ Z) := Nat.rec {φ0} fun _ prev ↦
    {ψ | ∃ h : U i ⟶ U i, ¬ IsIso h ∧ ∃ ψ' ∈ prev, ψ = h ≫ ψ'}
  have hChain_nil : ∀ ψ ∈ Chain Nnil, ψ = 0 := by
    have hChain_mem : ∀ (s : ℕ) (ψ : U i ⟶ Z), ψ ∈ Chain s →
        ∃ a ∈ Ipow s, ψ = (biproduct.ι U i ≫ a ≫ biproduct.π U i) ≫ φ0 := fun s ↦ by
      induction s with
      | zero =>
        rintro ψ hψ
        have hEq : ψ = φ0 := hψ
        exact ⟨𝟙 (biproduct U), Submodule.mem_top, by simp [hEq]⟩
      | succ s ih =>
        rintro ψ ⟨h, hh, ψ', hψ', rfl⟩
        obtain ⟨a, ha, rfl⟩ := ih ψ' hψ'
        let ah : biproduct U ⟶ biproduct U := biproduct.π U i ≫ h ≫ biproduct.ι U i
        have hah : ah ∈ I := fun l ↦ by
          by_cases hli : l = i
          · subst hli; simpa [ah] using hh
          · have hz : biproduct.ι U l ≫ ah ≫ biproduct.π U l = 0 := by
              simp [ah, biproduct.ι_π_ne_assoc _ hli]
            rw [hz]; exact not_isIso_zero_of_indecomposable (hUind l)
        refine ⟨ah ≫ a, Submodule.subset_span ⟨ah, hah, a, ha, rfl⟩, ?_⟩
        simp [ah, Category.assoc]
    intro ψ hψ
    obtain ⟨a, ha, rfl⟩ := hChain_mem Nnil ψ hψ
    dsimp only [Ipow] at ha
    have ha0 : a = 0 := by rw [hNnil, Submodule.mem_bot] at ha; exact ha
    simp [ha0]
  have hex_m : ∃ m : ℕ, (∃ ψ ∈ Chain m, ψ ≠ 0) ∧ ∀ ψ ∈ Chain (m + 1), ψ = 0 := by
    let pS : ℕ → Prop := fun s ↦ ∃ ψ ∈ Chain s, ψ ≠ 0
    let _ : DecidablePred pS := Classical.decPred pS
    let Sfin : Finset ℕ := (Finset.range (Nnil + 1)).filter pS
    have h0mem : 0 ∈ Sfin := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.zero_lt_succ Nnil), φ0, rfl, hφ0_ne⟩
    let mmax := Sfin.max' ⟨0, h0mem⟩
    have hm_mem : mmax ∈ Sfin := Finset.max'_mem Sfin ⟨0, h0mem⟩
    obtain ⟨hm_range, hm_ex⟩ := Finset.mem_filter.mp hm_mem
    have hm_lt : mmax < Nnil := by
      have hm_le : mmax ≤ Nnil := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm_range)
      refine lt_of_le_of_ne hm_le fun heq ↦ ?_
      obtain ⟨ψ, hψ, hne⟩ := hm_ex
      exact hne (hChain_nil ψ (heq ▸ hψ))
    refine ⟨mmax, hm_ex, fun ψ hψ ↦ ?_⟩
    by_contra hne
    have hsucc_mem : mmax + 1 ∈ Sfin := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), ψ, hψ, hne⟩
    have := Finset.le_max' Sfin (mmax + 1) hsucc_mem
    omega
  obtain ⟨_, ⟨ψ, hψ_mem, hψ_ne⟩, hψ_max⟩ := hex_m
  have hK_le_ker : K ≤ LinearMap.ker ψ.hom := by
    refine sup_le (iSup₂_le fun j α ↦ ?_) (iSup₂_le fun h hh ↦ ?_)
    · rintro _ ⟨x, rfl⟩
      exact ConcreteCategory.congr_hom (hWiVi.2.2.2.2.1 (α ≫ ψ) (hUj_mem i j.val j.property) hViZ) x
    · rintro _ ⟨x, rfl⟩
      exact ConcreteCategory.congr_hom (hψ_max (h ≫ ψ) ⟨h, hh, ψ, hψ_mem, rfl⟩) x
  let ψbar : B ⟶ Z := ModuleCat.ofHom (K.liftQ ψ.hom hK_le_ker)
  have hψbar_ne : ψbar ≠ 0 := fun h0 ↦ hψ_ne (by
    ext x
    have h1 := ConcreteCategory.congr_hom h0 (K.mkQ x)
    change K.liftQ ψ.hom hK_le_ker (Submodule.Quotient.mk x) = 0 at h1
    rw [Submodule.liftQ_apply] at h1
    exact h1)
  -- Step 3: `ψbar : B ⟶ Z` is a monomorphism by `hStepA4`
  have hMono_ψbar : Mono ψbar := by
    let Im := ModuleCat.of Λ (LinearMap.range ψbar.hom)
    let qIm : B ⟶ Im := ModuleCat.ofHom ψbar.hom.rangeRestrict
    let ιIm : Im ⟶ Z := ModuleCat.ofHom (LinearMap.range ψbar.hom).subtype
    have : Epi qIm := (ModuleCat.epi_iff_surjective qIm).mpr ψbar.hom.surjective_rangeRestrict
    have : Mono ιIm :=
      (ModuleCat.mono_iff_injective ιIm).mpr (LinearMap.range ψbar.hom).injective_subtype
    have hViIm : Vi Im := Vi.prop_of_mono ιIm hViZ
    have hqIm_iso : IsIso qIm := by
      by_contra hnot
      have hIm0 : (𝟙 Im : Im ⟶ Im) = 0 := hWiVi.2.2.2.2.1 (𝟙 Im) (hStepA4 i Im qIm hnot) hViIm
      apply hψbar_ne
      ext x
      have h1 : (qIm ≫ 𝟙 Im ≫ ιIm).hom x = ψbar.hom x := rfl
      rw [hIm0, zero_comp, comp_zero] at h1
      exact h1.symm
    exact mono_comp qIm ιIm
  -- Step 4: `Y := cokernel ψbar` has strictly smaller `finrank`, so `Y ∈ Wcompl i`
  let Y := cokernel ψbar
  have hVY : V Y := V.prop_of_epi (cokernel.π ψbar) hVZ
  have : FiniteDimensional k Y := hVV.1 Y hVY
  have : FiniteDimensional k B := hBfin i
  have hdim_lt : Module.finrank k Y < Module.finrank k Z := by
    let Sψ := ShortComplex.mk ψbar (cokernel.π ψbar) (cokernel.condition ψbar)
    have hker_eq : LinearMap.ker (cokernel.π ψbar).hom = LinearMap.range ψbar.hom := by
      ext z
      change (cokernel.π ψbar).hom z = 0 ↔ ∃ x, ψbar.hom x = z
      refine ⟨fun hz ↦ (ShortComplex.moduleCat_exact_iff Sψ).mp
        (Sψ.exact_of_g_is_cokernel (cokernelIsCokernel ψbar)) z hz, ?_⟩
      rintro ⟨x, rfl⟩
      exact ConcreteCategory.congr_hom (cokernel.condition ψbar) x
    have h1 := LinearMap.finrank_range_add_finrank_ker ((cokernel.π ψbar).hom.restrictScalars k)
    have hrange : Module.finrank k (LinearMap.range ((cokernel.π ψbar).hom.restrictScalars k)) =
        Module.finrank k Y := by
      have hsurj : Function.Surjective ((cokernel.π ψbar).hom.restrictScalars k) :=
        (ModuleCat.epi_iff_surjective (cokernel.π ψbar)).mp inferInstance
      rw [LinearMap.range_eq_top.mpr hsurj]
      exact finrank_top k Y
    have hker : Module.finrank k (LinearMap.ker ((cokernel.π ψbar).hom.restrictScalars k)) =
        Module.finrank k B := by
      have heq1 : LinearMap.ker ((cokernel.π ψbar).hom.restrictScalars k) =
          (LinearMap.range ψbar.hom).restrictScalars k := by
        ext z; exact LinearMap.mem_ker.trans (by
          change (cokernel.π ψbar).hom z = 0 ↔ z ∈ LinearMap.range ψbar.hom
          rw [← LinearMap.mem_ker, hker_eq])
      rw [heq1]
      have hinj : Function.Injective (ψbar.hom.restrictScalars k) :=
        (ModuleCat.mono_iff_injective ψbar).mp hMono_ψbar
      exact (LinearEquiv.ofInjective (ψbar.hom.restrictScalars k) hinj).symm.finrank_eq
    have hBi_pos : 0 < Module.finrank k B := by
      by_contra h0
      have hfr0 : Module.finrank k B = 0 := by omega
      exact hBi_nz (ModuleCat.isZero_iff_subsingleton.mpr (Module.finrank_zero_iff.mp hfr0))
    omega
  obtain ⟨SY, hSYX2, hSYex, hSY1, hSY3⟩ := hWiVi.2.2.2.2.2 Y inferInstance
  have : Epi SY.g := hSYex.epi_g
  have hVSY3 : V SY.X₃ := V.prop_of_epi (eqToHom hSYX2.symm ≫ SY.g) hVY
  have : FiniteDimensional k SY.X₃ := hVV.1 SY.X₃ hVSY3
  have hSY3_le : Module.finrank k SY.X₃ ≤ Module.finrank k Y := by
    have hsurj : Function.Surjective ((eqToHom hSYX2.symm ≫ SY.g).hom.restrictScalars k) :=
      (ModuleCat.epi_iff_surjective (eqToHom hSYX2.symm ≫ SY.g)).mp inferInstance
    have hrange : LinearMap.range ((eqToHom hSYX2.symm ≫ SY.g).hom.restrictScalars k) = ⊤ :=
      LinearMap.range_eq_top.mpr hsurj
    calc Module.finrank k SY.X₃
        = Module.finrank k (⊤ : Submodule k SY.X₃) := (finrank_top k SY.X₃).symm
      _ = Module.finrank k
          (LinearMap.range ((eqToHom hSYX2.symm ≫ SY.g).hom.restrictScalars k)) := by rw [hrange]
      _ ≤ Module.finrank k Y := LinearMap.finrank_range_le _
  have hSY3_zero : IsZero SY.X₃ := by
    by_contra hnz
    have hmin_le : dZ ≤ Module.finrank k SY.X₃ :=
      Nat.find_min' hDimSet_ne ⟨SY.X₃, hVSY3, hSY3, hnz, rfl⟩
    omega
  have hWiY : Wcompl i Y := by
    have : IsIso SY.f := isIso_of_shortExact_isZero_X₃ hSYex hSY3_zero
    exact (Wcompl i).prop_of_iso (asIso SY.f ≪≫ eqToIso hSYX2) hSY1
  -- Step 5: lift an epi `Ucompl^d ↠ Y` to `Z`, forcing `Y = 0` and `B ≅ Z`
  rw [hWcompl_def i] at hWiY
  obtain ⟨⟨dY, qY, hEpi_qY⟩, _⟩ := hWiY
  let Xcompl : ModuleCat.{u} Λ := ⨁ fun _ : Fin dY ↦
    biproduct fun j : {j : Fin r // j ≠ i} ↦ U j.val
  let Sψ := ShortComplex.mk ψbar (cokernel.π ψbar) (cokernel.condition ψbar)
  have hEx : Sψ.Exact := Sψ.exact_of_g_is_cokernel (cokernelIsCokernel ψbar)
  have hKerIso : kernel (cokernel.π ψbar) ≅ B :=
    IsLimit.conePointUniqueUpToIso (limit.isLimit _) hEx.fIsKernel
  have hsplit_X : IsExtOneSplit Xcompl (kernel (cokernel.π ψbar)) :=
    isExtOneSplit_of_iso (Iso.refl Xcompl) hKerIso.symm
      (isExtOneSplit_biproduct _ _ fun _ ↦ hUcompl_split i B (hWB i))
  obtain ⟨u, hu⟩ := exists_lift_of_isExtOneSplit (cokernel.π ψbar) hsplit_X qY
  have hqY0 : qY = 0 := by rw [← hu, hWiVi.2.2.2.2.1 u (hWUcompl_gen i dY) hViZ, zero_comp]
  have hY0 : IsZero Y := isZero_of_epi_zero (hqY0 ▸ hEpi_qY)
  have hEpi_ψbar : Epi ψbar := by
    rw [ModuleCat.epi_iff_surjective]
    intro z
    have h0 : (cokernel.π ψbar).hom z = 0 := by
      have := ModuleCat.isZero_iff_subsingleton.mp hY0
      exact Subsingleton.elim _ _
    exact (ShortComplex.moduleCat_exact_iff Sψ).mp hEx z h0
  have hIso_ψbar : IsIso ψbar := isIso_of_mono_of_epi ψbar
  exact hnotVBi (V.prop_of_iso (asIso ψbar).symm hVZ)

/-- **Demonet–Iyama–Jasso Theorem 3.1 (2019)**: for any finite-dimensional `k`-algebra `Λ` and any
finitely generated finite-dimensional torsion class `W = Fac(M) ⊓ finDimProp k Λ` in `mod(Λ)`,
there exists a finite set `S` of strictly smaller finitely generated finite-dimensional torsion
classes `W' < W` such that every finite-dimensional torsion class `V < W` satisfies `V ≤ W'` for
some `W' ∈ S`. -/
theorem exists_finset_lt_isFinDimTorsionClass_le {M : ModuleCat.{u} Λ} [FiniteDimensional k M]
    {W : ObjectProperty (ModuleCat.{u} Λ)}
    (hW : IsFinDimTorsionClass k Λ W)
    (hWfac : W = ObjectProperty.isFinitelyGeneratedByObj M ⊓ finDimProp k Λ) :
    ∃ S : Finset (ObjectProperty (ModuleCat.{u} Λ)),
      (∀ W' ∈ S, W' < W ∧ IsFinDimTorsionClass k Λ W' ∧
        ∃ M' : ModuleCat.{u} Λ, FiniteDimensional k M' ∧
          W' = ObjectProperty.isFinitelyGeneratedByObj M' ⊓ finDimProp k Λ) ∧
      (∀ V : ObjectProperty (ModuleCat.{u} Λ), IsFinDimTorsionClass k Λ V → V < W →
        ∃ W' ∈ S, V ≤ W') := by
  classical
  have : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
  obtain ⟨VW, hWVW⟩ := hW
  have : W.IsClosedUnderIsomorphisms := hWVW.2.2.1
  have hWcl := (isFinDimTorsionClass_iff_closed (k := k) (Λ := Λ) W hWVW.1).mp ⟨VW, hWVW⟩
  have : W.ContainsZero := hWcl.1
  have : W.IsClosedUnderQuotients := hWcl.2.1
  have : W.IsClosedUnderExtensions := hWcl.2.2.1
  have : W.IsClosedUnderBinaryProducts := hWcl.2.2.2
  -- Step A1: minimal left W-approximations of indecomposable projectives
  obtain ⟨m, P, T, f, _, _, _, ⟨eΛ⟩, hWT, happrox, hmin, hTsplit, hCokSplit,
    hWfacT⟩ := exists_proj_minimal_leftApprox (k := k) ⟨VW, hWVW⟩ hWfac
  -- Step A2: basic Ext-projectives `U : Fin r → ModuleCat Λ`
  let Mtot : ModuleCat.{u} Λ := biproduct T ⊞ biproduct (fun t ↦ cokernel (f t))
  have hWMtot : W Mtot := by
    have h1 : W (biproduct T) := prop_biproduct_fin T hWT
    have h2 : W (biproduct (fun t ↦ cokernel (f t))) :=
      prop_biproduct_fin _ fun t ↦ W.prop_of_epi (cokernel.π (f t)) (hWT t)
    exact W.prop_of_iso (biprod.isoProd _ _).symm (W.prop_prod _ _ h1 h2)
  have : FiniteDimensional k Mtot := hWVW.1 Mtot hWMtot
  have : IsArtinian Λ Mtot := isArtinian_of_tower k inferInstance
  have hMtot_split : ∀ Y : ModuleCat.{u} Λ, W Y → IsExtOneSplit Mtot Y := fun Y hY ↦ by
    have h1 : IsExtOneSplit (biproduct T) Y := isExtOneSplit_biproduct T Y fun t ↦ hTsplit t Y hY
    have h2 : IsExtOneSplit (biproduct (fun t ↦ cokernel (f t))) Y :=
      isExtOneSplit_biproduct (fun t ↦ cokernel (f t)) Y fun t ↦ hCokSplit t Y hY
    let FBool : Bool → ModuleCat.{u} Λ :=
      fun b ↦ cond b (biproduct T) (biproduct (fun t ↦ cokernel (f t)))
    have e2 : biproduct FBool ≅ Mtot :=
      { hom := biproduct.desc fun | true => biprod.inl | false => biprod.inr
        inv := biprod.desc (biproduct.ι FBool true) (biproduct.ι FBool false)
        hom_inv_id := biproduct.hom_ext' _ _ fun | true => by simp | false => by simp
        inv_hom_id := biprod.hom_ext' _ _ (by simp; rfl) (by simp; rfl) }
    exact isExtOneSplit_of_iso e2 (Iso.refl Y)
      (isExtOneSplit_biproduct FBool Y fun | true => h1 | false => h2)
  obtain ⟨n, Q, hQind, ⟨eMtot⟩⟩ := TauCeti.exists_indecomposable_iso_biproduct Mtot
  have hWQ : ∀ a : Fin n, W (Q a) := fun a ↦
    W.prop_of_epi (eMtot.hom ≫ biproduct.π Q a) hWMtot
  have hQsplit : ∀ a (Y : ModuleCat.{u} Λ), W Y → IsExtOneSplit (Q a) Y := fun a Y hY ↦
    isExtOneSplit_of_retract (biproduct.ι Q a ≫ eMtot.inv) (eMtot.hom ≫ biproduct.π Q a)
      (by simp) (hMtot_split Y hY)
  obtain ⟨r, U, hUsub, hQtoU, hUneq⟩ := exists_dedup_indecomposables Q
  have hUind : ∀ i : Fin r, Indecomposable (U i) := fun i ↦ by
    obtain ⟨a, ha⟩ := hUsub i; exact ha ▸ hQind a
  have hWU : ∀ i : Fin r, W (U i) := fun i ↦ by
    obtain ⟨a, ha⟩ := hUsub i; exact ha ▸ hWQ a
  have hUfin : ∀ i : Fin r, FiniteDimensional k (U i) := fun i ↦ hWVW.1 (U i) (hWU i)
  have hUsplit : ∀ i (Y : ModuleCat.{u} Λ), W Y → IsExtOneSplit (U i) Y := fun i Y hY ↦ by
    obtain ⟨a, ha⟩ := hUsub i; exact ha ▸ hQsplit a Y hY
  have hRetract_iso_U : ∀ {X : ModuleCat.{u} Λ} [FiniteDimensional k X],
      Indecomposable X → ∀ (iX : X ⟶ Mtot) (rX : Mtot ⟶ X), iX ≫ rX = 𝟙 X →
      ∃ i : Fin r, Nonempty (X ≅ U i) := fun {X} _ hX iX rX hir ↦ by
    obtain ⟨a, ⟨e1⟩⟩ := exists_iso_summand_of_retract_biproduct (k := k) hQind hX
      (iX ≫ eMtot.hom) (eMtot.inv ≫ rX) (by simp [Category.assoc, hir])
    obtain ⟨i, ⟨e2⟩⟩ := hQtoU a
    exact ⟨i, ⟨e1.trans e2⟩⟩
  have hW_le_facA : W ≤ ObjectProperty.isFinitelyGeneratedByObj (biproduct U) ⊓ finDimProp k Λ := by
    intro X hWX
    obtain ⟨d, π, hEpi_π⟩ := (hWfacT ▸ hWX).1
    exact ⟨fac_biproduct_of_epi_summands hQtoU (eMtot.inv ≫ biprod.fst) π, hWVW.1 X hWX⟩
  -- Complementary subclasses `Wcompl i := Fac(Ucompl i) ⊓ finDim`
  let Ucompl (i : Fin r) : ModuleCat.{u} Λ := biproduct fun j : {j : Fin r // j ≠ i} ↦ U j.val
  let Wcompl (i : Fin r) : ObjectProperty (ModuleCat.{u} Λ) :=
    ObjectProperty.isFinitelyGeneratedByObj (Ucompl i) ⊓ finDimProp k Λ
  have hWUcompl : ∀ i, W (Ucompl i) := fun i ↦ prop_biproduct_finite _ fun j ↦ hWU j.val
  have hUcompl_fin : ∀ i, FiniteDimensional k (Ucompl i) := fun i ↦ hWVW.1 _ (hWUcompl i)
  have hWcompl_le : ∀ i, Wcompl i ≤ W := fun i X ⟨⟨d, π, _⟩, _⟩ ↦
    W.prop_of_epi π (prop_biproduct_fin (fun _ : Fin d ↦ Ucompl i) fun _ ↦ hWUcompl i)
  have hUcompl_split : ∀ i (Y : ModuleCat.{u} Λ), W Y → IsExtOneSplit (Ucompl i) Y :=
    fun i Y hY ↦ isExtOneSplit_biproduct _ Y fun j ↦ hUsplit j.val Y hY
  have hWcompl_class : ∀ i, IsFinDimTorsionClass k Λ (Wcompl i) := fun i ↦ by
    have : FiniteDimensional k (Ucompl i) := hUcompl_fin i
    exact isFinDimTorsionClass_fac_of_isExtOneSplit (k := k) (Ucompl i) fun Y hY ↦
      hUcompl_split i Y (hWcompl_le i Y hY)
  have hUj_mem_Wcompl : ∀ i j : Fin r, j ≠ i → Wcompl i (U j) := fun i j hji ↦
    ⟨⟨1, biproduct.π (fun _ : Fin 1 ↦ Ucompl i) 0 ≫
      biproduct.π (fun l : {l : Fin r // l ≠ i} ↦ U l.val) ⟨j, hji⟩, epi_comp _ _⟩, hUfin j⟩
  -- Step A3: Bricks `radBrick U i`
  have hWB : ∀ i, W (radBrick U i) := fun i ↦ W.prop_of_epi (radBrickProj U i) (hWU i)
  have hBfin : ∀ i, FiniteDimensional k (radBrick U i) := fun i ↦ hWVW.1 _ (hWB i)
  have hWK : ∀ i, W (ModuleCat.of Λ (radKernel U i)) := fun i ↦
    mem_radKernel_of_isFinDimTorsionClass (k := k) U ⟨VW, hWVW⟩ hWU i
  have hHom0 : ∀ i j : Fin r, j ≠ i → ∀ φ : U j ⟶ radBrick U i, φ = 0 := fun i j hji φ ↦
    hom_radBrick_zero_of_ne U (fun i' j' ↦ hUsplit j' _ (hWK i')) hji φ
  have hEpi_of_ne : ∀ (i : Fin r) (φ : U i ⟶ radBrick U i), φ ≠ 0 → Epi φ := fun i φ hφ ↦
    epi_radBrick_of_ne_zero U (fun i' ↦ hUsplit i' _ (hWK i')) φ hφ
  have hStepA3 : ∀ V : ObjectProperty (ModuleCat.{u} Λ),
      IsFinDimTorsionClass k Λ V → V ≤ W → (∀ i : Fin r, V (radBrick U i)) → V = W :=
    fun V hV hVW hVB ↦
      eq_of_le_of_forall_radBrick (k := k) U hUfin hUind hUneq hW_le_facA hV hVW hVB
  -- Step A4: every proper quotient of `radBrick U i` lies in `Wcompl i`
  have hStepA4 : ∀ (i : Fin r) (Q' : ModuleCat.{u} Λ) (q : radBrick U i ⟶ Q') [Epi q],
      ¬ IsIso q → Wcompl i Q' := fun i Q' q _ hnotIso ↦
    radBrick_quot_mem_compl f U ⟨VW, hWVW⟩ eΛ hWT hWU happrox hmin
      (fun t {nT} DT hDTind eTt v ↦ by
        have hDTfin : FiniteDimensional k (DT v) :=
          hWVW.1 (DT v) (W.prop_of_epi (eTt.hom ≫ biproduct.π DT v) (hWT t))
        exact hRetract_iso_U (hDTind v)
          (biproduct.ι DT v ≫ eTt.inv ≫ biproduct.ι T t ≫ biprod.inl)
          (biprod.fst ≫ biproduct.π T t ≫ eTt.hom ≫ biproduct.π DT v) (by simp))
      (fun t {nC} DC hDCind eCok l ↦ by
        have hWCok : W (cokernel (f t)) := W.prop_of_epi (cokernel.π (f t)) (hWT t)
        have hDCfin : FiniteDimensional k (DC l) :=
          hWVW.1 (DC l) (W.prop_of_epi (eCok.hom ≫ biproduct.π DC l) hWCok)
        exact hRetract_iso_U (hDCind l)
          (biproduct.ι DC l ≫ eCok.inv ≫
            biproduct.ι (fun s : Fin m ↦ cokernel (f s)) t ≫ biprod.inr)
          (biprod.snd ≫ biproduct.π (fun s : Fin m ↦ cokernel (f s)) t ≫
            eCok.hom ≫ biproduct.π DC l)
          (by simp))
      hHom0 hEpi_of_ne Wcompl hWcompl_class hUj_mem_Wcompl i q hnotIso
  -- Step A5: build the finite set `S` and verify every `V < W` lies below some `W' ∈ S`
  let S : Finset (ObjectProperty (ModuleCat.{u} Λ)) :=
    (Finset.univ.image Wcompl).filter (fun W' ↦ W' < W)
  refine ⟨S, ?_, ?_⟩
  · intro W' hW'
    obtain ⟨hmem, hlt⟩ := Finset.mem_filter.mp hW'
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hmem
    exact ⟨hlt, hWcompl_class i, Ucompl i, hUcompl_fin i, rfl⟩
  · intro V hV hVlt
    obtain ⟨VV, hVV⟩ := hV
    have : V.IsClosedUnderIsomorphisms := hVV.2.2.1
    have : V.ContainsZero := ((isFinDimTorsionClass_iff_closed V hVV.1).mp ⟨VV, hVV⟩).1
    obtain ⟨i, hnotVBi⟩ : ∃ i : Fin r, ¬ V (radBrick U i) := by
      by_contra! hall
      exact hVlt.ne (hStepA3 V ⟨VV, hVV⟩ hVlt.le hall)
    have hBi_nz : ¬ IsZero (radBrick U i) := fun h0 ↦ hnotVBi (V.prop_of_isZero h0)
    have hWcompl_lt : Wcompl i < W := by
      refine lt_of_le_of_ne (hWcompl_le i) fun heq ↦ ?_
      obtain ⟨⟨d, π, hEpi_π⟩, _⟩ := heq.symm ▸ hWB i
      have hπ0 : π = 0 := by
        apply biproduct.hom_ext'; intro _
        apply biproduct.hom_ext'; intro j
        exact hHom0 i j.val j.property _
      exact hBi_nz (isZero_of_epi_zero (hπ0 ▸ hEpi_π))
    refine ⟨Wcompl i, Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem Wcompl (Finset.mem_univ i), hWcompl_lt⟩, ?_⟩
    exact le_compl_of_not_mem_radBrick U hUind hUfin hUneq hW_le_facA Wcompl
      (fun _ ↦ rfl) hWcompl_class hUj_mem_Wcompl hUcompl_split
      (fun i' d ↦ by
        obtain ⟨Vi', hWi'Vi'⟩ := hWcompl_class i'
        have : (Wcompl i').IsClosedUnderIsomorphisms := hWi'Vi'.2.2.1
        have hcl := (isFinDimTorsionClass_iff_closed (Wcompl i') hWi'Vi'.1).mp ⟨Vi', hWi'Vi'⟩
        have : (Wcompl i').ContainsZero := hcl.1
        have : (Wcompl i').IsClosedUnderBinaryProducts := hcl.2.2.2
        exact prop_biproduct_fin _ fun _ ↦
          ⟨ObjectProperty.isFinitelyGeneratedByObj_self (Ucompl i'), hUcompl_fin i'⟩)
      hStepA4 hWB hBfin ⟨VV, hVV⟩ hVlt.le i hnotVBi

end DIJTheorem31

/-! ### 3. Demonet–Iyama–Jasso Proposition 3.8 (Torsion-Finiteness Characterization) -/

section DIJProposition38

variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ] [FiniteDimensional k Λ]

private lemma exists_dual_ne_zero_op {V : Type u} [AddCommGroup V] [Module k V] {v : V}
    (hv : v ≠ 0) : ∃ φ : Module.Dual k V, φ v ≠ 0 := by
  let b := Module.Basis.ofVectorSpace k V
  have hne : b.repr v ≠ 0 := fun h0 ↦ hv (b.repr.injective (h0.trans (map_zero _).symm))
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hne
  exact ⟨b.coord i, hi⟩

private lemma forall_op_eq_fac_of_forall_eq_fac
    (hAll : ∀ U : ObjectProperty (ModuleCat.{u} Λ), IsFinDimTorsionClass k Λ U →
      ∃ M : ModuleCat.{u} Λ, FiniteDimensional k M ∧
        U = ObjectProperty.isFinitelyGeneratedByObj M ⊓ finDimProp k Λ) :
    ∀ T' : ObjectProperty (ModuleCat.{u} Λᵐᵒᵖ), IsFinDimTorsionClass k Λᵐᵒᵖ T' →
      ∃ N : ModuleCat.{u} Λᵐᵒᵖ, FiniteDimensional k N ∧
        T' = ObjectProperty.isFinitelyGeneratedByObj N ⊓ finDimProp k Λᵐᵒᵖ := by
  intro T' ⟨F', hT'F'⟩
  have : T'.IsClosedUnderIsomorphisms := hT'F'.2.2.1
  have : F'.IsClosedUnderIsomorphisms := hT'F'.2.2.2.1
  let W : ObjectProperty (ModuleCat.{u} Λ) := fun X ↦
    FiniteDimensional k X ∧ F' (finDimDual k X)
  let V : ObjectProperty (ModuleCat.{u} Λ) := fun X ↦
    FiniteDimensional k X ∧ T' (finDimDual k X)
  have hWiso : W.IsClosedUnderIsomorphisms :=
    ⟨fun e hX ↦ by
      have : FiniteDimensional k _ := hX.1
      refine ⟨(e.toLinearEquiv.restrictScalars k).finiteDimensional, ?_⟩
      let e' : finDimDual k _ ≅ finDimDual k _ :=
        { hom := finDimDualMap k e.inv
          inv := finDimDualMap k e.hom
          hom_inv_id := by rw [← finDimDualMap_comp, e.hom_inv_id, finDimDualMap_id]
          inv_hom_id := by rw [← finDimDualMap_comp, e.inv_hom_id, finDimDualMap_id] }
      exact F'.prop_of_iso e' hX.2⟩
  have hViso : V.IsClosedUnderIsomorphisms :=
    ⟨fun e hX ↦ by
      have : FiniteDimensional k _ := hX.1
      refine ⟨(e.toLinearEquiv.restrictScalars k).finiteDimensional, ?_⟩
      let e' : finDimDual k _ ≅ finDimDual k _ :=
        { hom := finDimDualMap k e.inv
          inv := finDimDualMap k e.hom
          hom_inv_id := by rw [← finDimDualMap_comp, e.hom_inv_id, finDimDualMap_id]
          inv_hom_id := by rw [← finDimDualMap_comp, e.inv_hom_id, finDimDualMap_id] }
      exact T'.prop_of_iso e' hX.2⟩
  have hWV : IsFinDimTorsionPair k Λ W V := by
    refine ⟨fun _ h ↦ h.1, fun _ h ↦ h.1, hWiso, hViso, ?_, ?_⟩
    · intro A B f hA hB
      have : FiniteDimensional k A := hA.1
      have : FiniteDimensional k B := hB.1
      have h0 : finDimDualMap k f = 0 := hT'F'.2.2.2.2.1 (finDimDualMap k f) hB.2 hA.2
      apply ModuleCat.hom_ext
      ext a
      by_contra hfa
      obtain ⟨φ, hφ⟩ := exists_dual_ne_zero_op (k := k) hfa
      have h1 : finDimDualEquiv k A
          ((finDimDualMap k f).hom ((finDimDualEquiv k B).symm φ)) a = 0 := by
        rw [h0]; rfl
      rw [finDimDualMap_apply] at h1
      have h2 : finDimDualEquiv k B ((finDimDualEquiv k B).symm φ) (f.hom a) = 0 := h1
      rw [(finDimDualEquiv k B).apply_symm_apply] at h2
      exact hφ h2
    · intro X hX
      have : FiniteDimensional k X := hX
      obtain ⟨S, hSX2, hSex, hS1, hS3⟩ := hT'F'.2.2.2.2.2 (finDimDual k X) inferInstance
      have : FiniteDimensional k S.X₁ := hT'F'.1 S.X₁ hS1
      have : FiniteDimensional k S.X₃ := hT'F'.2.1 S.X₃ hS3
      have : Mono S.f := hSex.mono_f
      have : Epi S.g := hSex.epi_g
      let eX2 : S.X₂ ≅ finDimDual k X := eqToIso hSX2
      let f' : finDimDualLeft k S.X₃ ⟶ X :=
        finDimDualLeftMap k S.g ≫ finDimDualLeftMap k eX2.inv ≫ (finDimDualEvalIso k X).inv
      let g' : X ⟶ finDimDualLeft k S.X₁ :=
        (finDimDualEvalIso k X).hom ≫ finDimDualLeftMap k eX2.hom ≫ finDimDualLeftMap k S.f
      have hzero : f' ≫ g' = 0 := by
        dsimp only [f', g']
        simp only [Category.assoc]
        rw [Iso.inv_hom_id_assoc, ← finDimDualLeftMap_comp, ← finDimDualLeftMap_comp,
          Category.assoc, eX2.hom_inv_id, Category.comp_id, ← finDimDualLeftMap_comp, S.zero]
        ext ψ
        apply (finDimDualLeftEquiv k S.X₁).injective
        ext a
        rw [finDimDualLeftMap_apply]
        simp
      let S' : ShortComplex (ModuleCat.{u} Λ) := ShortComplex.mk f' g' hzero
      have hMono_f' : Mono f' := by
        have : Mono (finDimDualLeftMap k S.g) := by
          rw [ModuleCat.mono_iff_injective]
          intro ψ₁ ψ₂ h
          apply (finDimDualLeftEquiv k S.X₃).injective
          ext z
          obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective S.g).mp inferInstance z
          have h1 := LinearMap.congr_fun (congrArg (finDimDualLeftEquiv k S.X₂) h) y
          simpa [finDimDualLeftMap_apply] using h1
        have : IsIso (finDimDualLeftMap k eX2.inv) := by
          refine ⟨finDimDualLeftMap k eX2.hom, ?_, ?_⟩
          · rw [← finDimDualLeftMap_comp, eX2.hom_inv_id, finDimDualLeftMap_id]
          · rw [← finDimDualLeftMap_comp, eX2.inv_hom_id, finDimDualLeftMap_id]
        exact mono_comp (finDimDualLeftMap k S.g)
          (finDimDualLeftMap k eX2.inv ≫ (finDimDualEvalIso k X).inv)
      have hEpi_g' : Epi g' := by
        have : Epi (finDimDualLeftMap k S.f) := by
          rw [ModuleCat.epi_iff_surjective]
          intro ψ
          let φ0 : S.X₁ →ₗ[k] k := finDimDualLeftEquiv k S.X₁ ψ
          have hinj : Function.Injective (S.f.hom.restrictScalars k) :=
            (ModuleCat.mono_iff_injective S.f).mp inferInstance
          let φim : LinearMap.range (S.f.hom.restrictScalars k) →ₗ[k] k :=
            φ0.comp (LinearEquiv.ofInjective (S.f.hom.restrictScalars k) hinj).symm.toLinearMap
          obtain ⟨φext, hφext⟩ := φim.exists_extend
          refine ⟨(finDimDualLeftEquiv k S.X₂).symm φext, ?_⟩
          apply (finDimDualLeftEquiv k S.X₁).injective
          ext x
          rw [finDimDualLeftMap_apply, (finDimDualLeftEquiv k S.X₂).apply_symm_apply]
          have h1 := LinearMap.congr_fun hφext ⟨S.f.hom x, ⟨x, rfl⟩⟩
          change φext (S.f.hom x) =
            φ0 ((LinearEquiv.ofInjective _ hinj).symm ⟨S.f.hom x, ⟨x, rfl⟩⟩) at h1
          rw [h1]
          have h2 : (LinearEquiv.ofInjective (S.f.hom.restrictScalars k) hinj).symm
              ⟨S.f.hom x, ⟨x, rfl⟩⟩ = x :=
            (LinearEquiv.ofInjective (S.f.hom.restrictScalars k) hinj).injective (by
              rw [(LinearEquiv.ofInjective _ hinj).apply_symm_apply]; rfl)
          rw [h2]
        have : IsIso (finDimDualLeftMap k eX2.hom) := by
          refine ⟨finDimDualLeftMap k eX2.inv, ?_, ?_⟩
          · rw [← finDimDualLeftMap_comp, eX2.inv_hom_id, finDimDualLeftMap_id]
          · rw [← finDimDualLeftMap_comp, eX2.hom_inv_id, finDimDualLeftMap_id]
        exact epi_comp ((finDimDualEvalIso k X).hom ≫ finDimDualLeftMap k eX2.hom)
          (finDimDualLeftMap k S.f)
      have hExact' : S'.Exact := by
        rw [ShortComplex.moduleCat_exact_iff]
        intro x hx
        let evx : S.X₂ →ₗ[k] k := finDimDualLeftEquiv k S.X₂
          ((finDimDualLeftMap k eX2.hom).hom ((finDimDualEvalIso k X).hom.hom x))
        have hker : ∀ a : S.X₁, evx (S.f.hom a) = 0 := fun a ↦ by
          have h1 : finDimDualLeftEquiv k S.X₁ (g'.hom x) a = 0 := by rw [hx]; rfl
          have h2 : finDimDualLeftEquiv k S.X₁ (g'.hom x) a = evx (S.f.hom a) := by
            change finDimDualLeftEquiv k S.X₁
              ((finDimDualLeftMap k S.f).hom
                ((finDimDualLeftMap k eX2.hom).hom ((finDimDualEvalIso k X).hom.hom x))) a = _
            rw [finDimDualLeftMap_apply]
          exact h2.symm.trans h1
        have hker_le : LinearMap.ker (S.g.hom.restrictScalars k) ≤ LinearMap.ker evx := by
          intro y hy
          obtain ⟨a, rfl⟩ := (ShortComplex.moduleCat_exact_iff S).mp hSex.exact y hy
          rw [LinearMap.mem_ker]
          exact hker a
        let qg := LinearMap.quotKerEquivOfSurjective (S.g.hom.restrictScalars k)
          ((ModuleCat.epi_iff_surjective S.g).mp inferInstance)
        let ψ3 : S.X₃ →ₗ[k] k :=
          ((LinearMap.ker (S.g.hom.restrictScalars k)).liftQ evx hker_le).comp qg.symm.toLinearMap
        refine ⟨(finDimDualLeftEquiv k S.X₃).symm ψ3, ?_⟩
        apply (ModuleCat.mono_iff_injective (finDimDualEvalIso k X).hom).mp inferInstance
        have : IsIso (finDimDualLeftMap k eX2.hom) := by
          refine ⟨finDimDualLeftMap k eX2.inv, ?_, ?_⟩
          · rw [← finDimDualLeftMap_comp, eX2.inv_hom_id, finDimDualLeftMap_id]
          · rw [← finDimDualLeftMap_comp, eX2.hom_inv_id, finDimDualLeftMap_id]
        apply (ModuleCat.mono_iff_injective (finDimDualLeftMap k eX2.hom)).mp inferInstance
        apply (finDimDualLeftEquiv k S.X₂).injective
        ext φ
        have hcomp :
            f' ≫ (finDimDualEvalIso k X).hom ≫ finDimDualLeftMap k eX2.hom =
              finDimDualLeftMap k S.g := by
          dsimp only [f']
          rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, ← finDimDualLeftMap_comp,
            eX2.hom_inv_id, finDimDualLeftMap_id, Category.comp_id]
        change finDimDualLeftEquiv k S.X₂
          ((f' ≫ (finDimDualEvalIso k X).hom ≫ finDimDualLeftMap k eX2.hom).hom
            ((finDimDualLeftEquiv k S.X₃).symm ψ3)) φ = evx φ
        rw [hcomp, finDimDualLeftMap_apply, (finDimDualLeftEquiv k S.X₃).apply_symm_apply]
        have hqg : qg.symm (S.g.hom φ) = Submodule.Quotient.mk φ :=
          qg.injective (by rw [qg.apply_symm_apply]; rfl)
        change ((LinearMap.ker (S.g.hom.restrictScalars k)).liftQ evx hker_le)
          (qg.symm (S.g.hom φ)) = evx φ
        rw [hqg]; rfl
      refine ⟨S', rfl, ShortComplex.ShortExact.mk hExact', ?_, ?_⟩
      · refine ⟨inferInstance, F'.prop_of_iso (finDimDualLeftEvalIso k S.X₃) ?_⟩
        exact hS3
      · refine ⟨inferInstance, T'.prop_of_iso (finDimDualLeftEvalIso k S.X₁) ?_⟩
        exact hS1
  obtain ⟨M, hMfin, hWfac⟩ := hAll W ⟨V, hWV⟩
  have : FiniteDimensional k M := hMfin
  obtain ⟨N, hNfin, hDualEq⟩ := exists_dual_torsionFree_eq_fac (k := k) ⟨V, hWV⟩ hWfac
  refine ⟨N, hNfin, ?_⟩
  have hVeq : W.rightOrthogonal ⊓ finDimProp k Λ = V := hWV.rightOrthogonal_inf_finDim
  rw [hVeq] at hDualEq
  have hT'eq : finDimDualProp k V = T' := by
    ext Z
    rw [finDimDualProp_iff]
    constructor
    · rintro ⟨hZfin, _, hTZ⟩
      have : FiniteDimensional k Z := hZfin
      exact T'.prop_of_iso (finDimDualLeftEvalIso k Z).symm hTZ
    · intro hTZ
      have : FiniteDimensional k Z := hT'F'.1 Z hTZ
      exact ⟨inferInstance, inferInstance, T'.prop_of_iso (finDimDualLeftEvalIso k Z) hTZ⟩
  exact hT'eq.symm.trans hDualEq

omit [FiniteDimensional k Λ] in
private lemma isFinDimTorsionClass_iSup_of_monotone (U_seq : ℕ → ObjectProperty (ModuleCat.{u} Λ))
    (hmono : Monotone U_seq) (hU : ∀ n, IsFinDimTorsionClass k Λ (U_seq n)) :
    IsFinDimTorsionClass k Λ (⨆ n, U_seq n) := by
  have hle : (⨆ n, U_seq n) ≤ finDimProp k Λ := iSup_le fun n ↦ by
    obtain ⟨V, hUV⟩ := hU n; exact hUV.1
  have hcl_n : ∀ n, (U_seq n).IsClosedUnderIsomorphisms ∧ (U_seq n).ContainsZero ∧
      (U_seq n).IsClosedUnderQuotients ∧ (U_seq n).IsClosedUnderExtensions ∧
      (U_seq n).IsClosedUnderBinaryProducts := fun n ↦ by
    obtain ⟨V, hUV⟩ := hU n
    have : (U_seq n).IsClosedUnderIsomorphisms := hUV.2.2.1
    exact ⟨this, (isFinDimTorsionClass_iff_closed (U_seq n) hUV.1).mp ⟨V, hUV⟩⟩
  have hiso : (⨆ n, U_seq n).IsClosedUnderIsomorphisms :=
    ⟨fun e hX ↦ by
      rw [ObjectProperty.prop_iSup_iff] at hX ⊢
      obtain ⟨n, hn⟩ := hX
      have := (hcl_n n).1
      exact ⟨n, (U_seq n).prop_of_iso e hn⟩⟩
  rw [isFinDimTorsionClass_iff_closed (⨆ n, U_seq n) hle]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨⟨0, isZero_zero _, ?_⟩⟩
    rw [ObjectProperty.prop_iSup_iff]
    have := (hcl_n 0).1
    have := (hcl_n 0).2.1
    exact ⟨0, (U_seq 0).prop_zero⟩
  · refine ⟨fun {X Y} f _ hX ↦ ?_⟩
    rw [ObjectProperty.prop_iSup_iff] at hX ⊢
    obtain ⟨n, hn⟩ := hX
    have := (hcl_n n).2.2.1
    exact ⟨n, (U_seq n).prop_of_epi f hn⟩
  · refine ⟨fun {S} hS h1 h3 ↦ ?_⟩
    rw [ObjectProperty.prop_iSup_iff] at h1 h3 ⊢
    obtain ⟨a, ha⟩ := h1
    obtain ⟨b, hb⟩ := h3
    have := (hcl_n (max a b)).2.2.2.1
    exact ⟨max a b, (U_seq (max a b)).prop_X₂_of_shortExact hS
      (hmono (le_max_left a b) _ ha) (hmono (le_max_right a b) _ hb)⟩
  · refine ObjectProperty.isClosedUnderBinaryProducts_of_prop_biprod _ fun X Y hX hY ↦ ?_
    rw [ObjectProperty.prop_iSup_iff] at hX hY ⊢
    obtain ⟨a, ha⟩ := hX
    obtain ⟨b, hb⟩ := hY
    have := (hcl_n (max a b)).1
    have := (hcl_n (max a b)).2.2.2.2
    exact ⟨max a b, (U_seq (max a b)).prop_of_iso (biprod.isoProd X Y).symm
      ((U_seq (max a b)).prop_prod X Y (hmono (le_max_left a b) _ ha)
        (hmono (le_max_right a b) _ hb))⟩

/-- **Demonet–Iyama–Jasso Proposition 3.8 (2019)**: over any finite-dimensional `k`-algebra `Λ`,
there are only finitely many finite-dimensional torsion classes in `mod(Λ)` if and only if every
finite-dimensional torsion class in `mod(Λ)` is of the form
`ObjectProperty.isFinitelyGeneratedByObj M ⊓ finDimProp k Λ` for some finite-dimensional
`Λ`-module `M`. -/
theorem finite_isFinDimTorsionClass_iff_forall_eq_fac :
    Finite {U : ObjectProperty (ModuleCat.{u} Λ) // IsFinDimTorsionClass k Λ U} ↔
      ∀ U : ObjectProperty (ModuleCat.{u} Λ), IsFinDimTorsionClass k Λ U →
        ∃ M : ModuleCat.{u} Λ, FiniteDimensional k M ∧
          U = ObjectProperty.isFinitelyGeneratedByObj M ⊓ finDimProp k Λ := by
  classical
  constructor
  · intro hFin U hU
    by_contra hnotFac
    let Step (W : ObjectProperty (ModuleCat.{u} Λ)) : Prop :=
      IsFinDimTorsionClass k Λ W ∧
      (∃ M : ModuleCat.{u} Λ, FiniteDimensional k M ∧
        W = ObjectProperty.isFinitelyGeneratedByObj M ⊓ finDimProp k Λ) ∧
      U < W
    have hΛfin : finDimProp k Λ (ModuleCat.of Λ Λ) := by
      have haux : ∀ (X : ModuleCat.{u} Λ), X = ModuleCat.of Λ Λ → FiniteDimensional k X := by
        intro X hX
        let e : X ≃ₗ[k] Λ :=
          { toFun := fun x ↦ (eqToHom hX).hom x
            invFun := fun x ↦ (eqToHom hX.symm).hom x
            left_inv := fun x ↦ by
              change (eqToHom hX ≫ eqToHom hX.symm).hom x = x; simp
            right_inv := fun x ↦ by
              change (eqToHom hX.symm ≫ eqToHom hX).hom x = x; simp
            map_add' := fun x y ↦ map_add (eqToHom hX).hom x y
            map_smul' := fun c x ↦ by
              change (eqToHom hX).hom ((algebraMap k Λ c) • x) = c • (eqToHom hX).hom x
              rw [(eqToHom hX).hom.map_smul]
              change algebraMap k Λ c * (eqToHom hX).hom x = c • (eqToHom hX).hom x
              rw [Algebra.smul_def] }
        exact e.symm.finiteDimensional
      exact haux (ModuleCat.of Λ Λ) rfl
    have hStep0 : Step (finDimProp k Λ) := by
      refine ⟨isFinDimTorsionClass_finDimProp,
        ⟨ModuleCat.of Λ Λ, hΛfin, finDimProp_eq_fac_self⟩, ?_⟩
      obtain ⟨VU, hUVU⟩ := hU
      refine lt_of_le_of_ne hUVU.1 fun heq ↦
        hnotFac ⟨ModuleCat.of Λ Λ, hΛfin, heq.trans finDimProp_eq_fac_self⟩
    have hNext : ∀ W, Step W → ∃ W', Step W' ∧ W' < W := by
      rintro W ⟨hW, ⟨M, hMfin, hWfac⟩, hUlt⟩
      have : FiniteDimensional k M := hMfin
      obtain ⟨S, hSprop, hScov⟩ := exists_finset_lt_isFinDimTorsionClass_le (k := k) hW hWfac
      obtain ⟨W', hW'mem, hUle⟩ := hScov U hU hUlt
      obtain ⟨hW'lt, hW'class, M', hM'fin, hW'fac⟩ := hSprop W' hW'mem
      have hUlt' : U < W' := lt_of_le_of_ne hUle fun heq ↦ hnotFac ⟨M', hM'fin, heq.trans hW'fac⟩
      exact ⟨W', ⟨hW'class, ⟨M', hM'fin, hW'fac⟩, hUlt'⟩, hW'lt⟩
    let seq : ℕ → {W : ObjectProperty (ModuleCat.{u} Λ) // Step W} :=
      Nat.rec ⟨finDimProp k Λ, hStep0⟩ fun _ cur ↦
        ⟨Classical.choose (hNext cur.val cur.property), (Classical.choose_spec
            (hNext cur.val cur.property)).1⟩
    have hseq_lt : ∀ n : ℕ, (seq (n + 1)).val < (seq n).val := fun n ↦
      (Classical.choose_spec (hNext (seq n).val (seq n).property)).2
    have hanti : StrictAnti (fun n ↦ (seq n).val) := strictAnti_nat_of_succ_lt hseq_lt
    let ι : ℕ → {U : ObjectProperty (ModuleCat.{u} Λ) // IsFinDimTorsionClass k Λ U} :=
      fun n ↦ ⟨(seq n).val, (seq n).property.1⟩
    have hι_inj : Function.Injective ι := fun a b hab ↦
      hanti.injective (congrArg (fun x ↦ x.val) hab)
    have : Finite ℕ := Finite.of_injective ι hι_inj
    exact _root_.not_finite ℕ
  · intro hAll
    have hAllOp := forall_op_eq_fac_of_forall_eq_fac (k := k) hAll
    by_contra hInf
    let Good (W : ObjectProperty (ModuleCat.{u} Λ)) : Prop :=
      IsFinDimTorsionClass k Λ W ∧
      Set.Infinite {U : ObjectProperty (ModuleCat.{u} Λ) | IsFinDimTorsionClass k Λ U ∧ U ≤ W}
    have hGood0 : Good (finDimProp k Λ) := by
      refine ⟨isFinDimTorsionClass_finDimProp, fun hSetFin ↦ hInf ?_⟩
      let f : {U : ObjectProperty (ModuleCat.{u} Λ) // IsFinDimTorsionClass k Λ U} →
          {U : ObjectProperty (ModuleCat.{u} Λ) |
            IsFinDimTorsionClass k Λ U ∧ U ≤ finDimProp k Λ} :=
        fun U ↦ ⟨U.val, U.property, by obtain ⟨V, hUV⟩ := U.property; exact hUV.1⟩
      have : Finite {U : ObjectProperty (ModuleCat.{u} Λ) |
          IsFinDimTorsionClass k Λ U ∧ U ≤ finDimProp k Λ} := hSetFin.to_subtype
      exact Finite.of_injective f fun a b h ↦ Subtype.ext (congrArg (fun x ↦ x.val) h)
    have hNext : ∀ W, Good W → ∃ W', Good W' ∧ W' < W := by
      rintro W ⟨hW, hWinf⟩
      obtain ⟨M, hMfin, hWfac⟩ := hAll W hW
      have : FiniteDimensional k M := hMfin
      obtain ⟨S, hSprop, hScov⟩ := exists_finset_lt_isFinDimTorsionClass_le (k := k) hW hWfac
      have hInfLt : Set.Infinite
          {U : ObjectProperty (ModuleCat.{u} Λ) | IsFinDimTorsionClass k Λ U ∧ U < W} := by
        intro hFinLt
        apply hWinf
        refine (hFinLt.union (Set.finite_singleton W)).subset ?_
        rintro U ⟨hU, hUle⟩
        rcases eq_or_lt_of_le hUle with rfl | hUlt
        · exact Or.inr rfl
        · exact Or.inl ⟨hU, hUlt⟩
      have hsub : {U : ObjectProperty (ModuleCat.{u} Λ) | IsFinDimTorsionClass k Λ U ∧ U < W} ⊆
          ⋃ W' ∈ (S : Set (ObjectProperty (ModuleCat.{u} Λ))),
            {U : ObjectProperty (ModuleCat.{u} Λ) | IsFinDimTorsionClass k Λ U ∧ U ≤ W'} := by
        rintro U ⟨hU, hUlt⟩
        obtain ⟨W', hW'mem, hUle⟩ := hScov U hU hUlt
        exact Set.mem_biUnion hW'mem ⟨hU, hUle⟩
      have hexW' : ∃ W' ∈ S, Set.Infinite
          {U : ObjectProperty (ModuleCat.{u} Λ) | IsFinDimTorsionClass k Λ U ∧ U ≤ W'} := by
        by_contra! hAllFin
        exact hInfLt ((S.finite_toSet.biUnion fun W' hW' ↦ hAllFin W' hW').subset hsub)
      obtain ⟨W', hW'mem, hW'inf⟩ := hexW'
      obtain ⟨hW'lt, hW'class, _⟩ := hSprop W' hW'mem
      exact ⟨W', ⟨hW'class, hW'inf⟩, hW'lt⟩
    let seq : ℕ → {W : ObjectProperty (ModuleCat.{u} Λ) // Good W} :=
      Nat.rec ⟨finDimProp k Λ, hGood0⟩ fun _ cur ↦
        ⟨Classical.choose (hNext cur.val cur.property), (Classical.choose_spec
            (hNext cur.val cur.property)).1⟩
    have hseq_lt : ∀ n : ℕ, (seq (n + 1)).val < (seq n).val := fun n ↦
      (Classical.choose_spec (hNext (seq n).val (seq n).property)).2
    -- Dualize into a strictly ascending chain `T'_seq` in `mod(Λᵐᵒᵖ)`
    let T'_seq (n : ℕ) : ObjectProperty (ModuleCat.{u} Λᵐᵒᵖ) :=
      finDimDualProp k ((seq n).val.rightOrthogonal ⊓ finDimProp k Λ)
    have hT'_class : ∀ n : ℕ, IsFinDimTorsionClass k Λᵐᵒᵖ (T'_seq n) := fun n ↦ by
      obtain ⟨Vn, hUVn⟩ := (seq n).property.1
      have hVn : (seq n).val.rightOrthogonal ⊓ finDimProp k Λ = Vn :=
          hUVn.rightOrthogonal_inf_finDim
      rw [show T'_seq n = finDimDualProp k Vn from by dsimp [T'_seq]; rw [hVn]]
      exact ⟨finDimDualProp k (seq n).val, isFinDimTorsionPair_finDimDualProp (k := k) hUVn⟩
    have hT'_lt : ∀ n : ℕ, T'_seq n < T'_seq (n + 1) := fun n ↦ by
      obtain ⟨Vn, hUVn⟩ := (seq n).property.1
      obtain ⟨Vn1, hUVn1⟩ := (seq (n + 1)).property.1
      have hVn : (seq n).val.rightOrthogonal ⊓ finDimProp k Λ = Vn :=
          hUVn.rightOrthogonal_inf_finDim
      have hVn1 : (seq (n + 1)).val.rightOrthogonal ⊓ finDimProp k Λ = Vn1 :=
        hUVn1.rightOrthogonal_inf_finDim
      have : Vn.IsClosedUnderIsomorphisms := hUVn.2.2.2.1
      have : Vn1.IsClosedUnderIsomorphisms := hUVn1.2.2.2.1
      have hVlt : Vn < Vn1 := by
        rw [← hVn, ← hVn1]
        refine lt_of_le_of_ne (inf_le_inf_right _
          (ObjectProperty.antitone_rightOrthogonal (hseq_lt n).le)) fun heq ↦ ?_
        have hEqW : (seq n).val = (seq (n + 1)).val := by
          rw [← hUVn.leftOrthogonal_inf_finDim, ← hUVn1.leftOrthogonal_inf_finDim, ← hVn, ← hVn1,
            heq]
        exact (hseq_lt n).ne hEqW.symm
      dsimp only [T'_seq]
      rw [hVn, hVn1]
      exact finDimDualProp_lt_finDimDualProp k hUVn.2.1 hUVn1.2.1 hVlt
    have hT'_mono : Monotone T'_seq := (strictMono_nat_of_lt_succ hT'_lt).monotone
    have hSup_class : IsFinDimTorsionClass k Λᵐᵒᵖ (⨆ n, T'_seq n) :=
      isFinDimTorsionClass_iSup_of_monotone T'_seq hT'_mono hT'_class
    obtain ⟨N, hNfin, hSup_fac⟩ := hAllOp (⨆ n, T'_seq n) hSup_class
    obtain ⟨K, hK⟩ := stabilizes_of_iSup_eq_isFinitelyGeneratedByObj_inf_finDim N hNfin T'_seq
      hT'_mono hT'_class hSup_fac
    have hEq := (hK K le_rfl).trans (hK (K + 1) (Nat.le_succ K)).symm
    exact (hT'_lt K).ne hEq

end DIJProposition38

end PaperLib.ModuleCat
