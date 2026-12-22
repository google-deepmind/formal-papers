module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal

/-!
# Voevodsky's C0-Systems, C-Systems, Homomorphisms, and Distinguished Pullbacks

This module defines Voevodsky's C0-systems (`PaperLib.CategoryTheory.C0SystemCat`), C-systems
(`PaperLib.CategoryTheory.CSystemCat`), homomorphisms of C0-systems
(`PaperLib.CategoryTheory.C0SystemHom`), homomorphisms and isomorphisms of C-systems
(`PaperLib.CategoryTheory.CSystemHom`, `PaperLib.CategoryTheory.CSystemIso`), the
distinguished-square pullback theorem
(`PaperLib.CategoryTheory.CSystemCat.isPullback_distinguishedSquare`), and the characterization of
injective-on-morphisms functors (`PaperLib.CategoryTheory.Functor.IsInjectiveOnMorphisms`).

## Main declarations

- `PaperLib.CategoryTheory.C0SystemCat`, `PaperLib.CategoryTheory.C0SystemCat.ftHom`,
  `PaperLib.CategoryTheory.C0SystemCat.ftHom_def`, `PaperLib.CategoryTheory.C0SystemCat.len_pt`,
  `PaperLib.CategoryTheory.C0SystemCat.len_pullbackObj`: Voevodsky's C0-systems, induced base
  morphisms, and length formulas for the terminal object and canonical pullbacks.
- `PaperLib.CategoryTheory.CSystemCat`, `PaperLib.CategoryTheory.CSystemCat.sHom_section_eq`,
  `PaperLib.CategoryTheory.CSystemCat.sHom_unique`,
  `PaperLib.CategoryTheory.CSystemCat.isPullback_distinguishedSquare`,
  `PaperLib.CategoryTheory.CSystemCat.isPullback_distinguishedSquare_flip`: Voevodsky's C-systems,
  section identities, and the distinguished pullback square theorem.
- `PaperLib.CategoryTheory.Functor.IsInjectiveOnMorphisms`,
  `PaperLib.CategoryTheory.Functor.isInjectiveOnMorphisms_def`,
  `PaperLib.CategoryTheory.Functor.isInjectiveOnMorphisms_iff`,
  `PaperLib.CategoryTheory.Functor.isInjectiveOnMorphisms_iff_injective_obj_and_faithful`:
  injective-on-morphisms functors and their equivalence with object-injective faithful functors.
- `PaperLib.CategoryTheory.C0SystemHom`, `PaperLib.CategoryTheory.CSystemHom`,
  `PaperLib.CategoryTheory.CSystemIso`: homomorphisms of C0-systems and C-systems, strict
  isomorphisms of C-systems, identity, composition, extensionality, and induced categorical
  equivalences.

## References

- V. Voevodsky, *A C-system defined by a universe category*, Theory and Applications of Categories
  **30** (2015), 1181–1215, doi:10.70930/tac/a8860iyd.
- V. Voevodsky, *Subsystems and regular quotients of C-systems*, in *A Panorama of Mathematics:
  Pure and Applied*, Contemporary Mathematics **658**, Amer. Math. Soc., 2016, pp. 127–137,
  doi:10.1090/conm/658/13124.
- J. Cartmell, *Generalised algebraic theories and contextual categories*, Annals of Pure and
  Applied Logic **32** (1986), 209–243, doi:10.1016/0168-0072(86)90053-9.
* Anthony Bordg, *The Interpretation Lifting Theorem for C-Systems*, arXiv:1710.02028 (2017)
  (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory

namespace PaperLib.CategoryTheory

universe v u v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄

section C0System

/-- A C0-system on a category `CC` equips `CC` with a length function `len : CC → ℕ`, a unique
length-zero terminal object `pt`, a father operation `ft : CC → CC` with canonical projections
`proj X : X ⟶ ft X`, and canonical pullback objects `pullbackObj hX f` with morphisms
`qHom hX f : pullbackObj hX f ⟶ X` satisfying Voevodsky's C0-system axioms. -/
class C0SystemCat (CC : Type u) [Category.{v} CC] where
  /-- The length of an object in `CC`. -/
  len : CC → ℕ
  /-- The distinguished terminal object of length zero. -/
  pt : CC
  /-- The father object of an object in `CC`. -/
  ft : CC → CC
  /-- The canonical projection morphism from `X` to `ft X`. -/
  proj : ∀ (X : CC), X ⟶ ft X
  /-- The canonical pullback object `f^* X` for `0 < len X` and `f : Y ⟶ ft X`. -/
  pullbackObj : ∀ {X Y : CC}, 0 < len X → (Y ⟶ ft X) → CC
  /-- The canonical top morphism `q(f, X) : f^* X ⟶ X` in the distinguished square. -/
  qHom : ∀ {X Y : CC} (hX : 0 < len X) (f : Y ⟶ ft X), pullbackObj hX f ⟶ X
  /-- An object has length zero if and only if it is `pt`. -/
  len_eq_zero_iff (X : CC) : len X = 0 ↔ X = pt
  /-- Taking `ft` of a positive-length object decreases its length by `1`. -/
  len_ft {X : CC} (hX : 0 < len X) : len (ft X) = len X - 1
  /-- The father of `pt` is `pt`. -/
  ft_pt : ft pt = pt
  /-- `pt` is a terminal object of `CC`. -/
  isTerminalPt : Limits.IsTerminal pt
  /-- Every canonical pullback object has positive length. -/
  len_pullbackObj_pos {X Y : CC} (hX : 0 < len X) (f : Y ⟶ ft X) :
    0 < len (pullbackObj hX f)
  /-- The father of `pullbackObj hX f` is `Y`. -/
  ft_pullbackObj {X Y : CC} (hX : 0 < len X) (f : Y ⟶ ft X) :
    ft (pullbackObj hX f) = Y
  /-- Commutativity of the canonical square formed by `qHom hX f`, `proj`, and `f`. -/
  qHom_comp_proj {X Y : CC} (hX : 0 < len X) (f : Y ⟶ ft X) :
    qHom hX f ≫ proj X = proj (pullbackObj hX f) ≫ eqToHom (ft_pullbackObj hX f) ≫ f
  /-- Pulling back along `𝟙 (ft X)` yields `X`. -/
  pullbackObj_id {X : CC} (hX : 0 < len X) :
    pullbackObj hX (𝟙 (ft X)) = X
  /-- The canonical morphism `q(𝟙 (ft X), X)` is the identity up to `eqToHom`. -/
  qHom_id {X : CC} (hX : 0 < len X) :
    qHom hX (𝟙 (ft X)) = eqToHom (pullbackObj_id hX)
  /-- Pullback along a composite `g ≫ f` equals iterated pullback. -/
  pullbackObj_comp {X Y Z : CC} (hX : 0 < len X) (g : Z ⟶ Y) (f : Y ⟶ ft X) :
    pullbackObj hX (g ≫ f) =
      pullbackObj (len_pullbackObj_pos hX f) (g ≫ eqToHom (ft_pullbackObj hX f).symm)
  /-- The canonical morphism `q(g ≫ f, X)` factors through the iterated pullback up to
  `eqToHom`. -/
  qHom_comp {X Y Z : CC} (hX : 0 < len X) (g : Z ⟶ Y) (f : Y ⟶ ft X) :
    qHom hX (g ≫ f) =
      eqToHom (pullbackObj_comp hX g f) ≫
        qHom (len_pullbackObj_pos hX f) (g ≫ eqToHom (ft_pullbackObj hX f).symm) ≫
        qHom hX f

namespace C0SystemCat

attribute [reassoc] qHom_comp_proj qHom_id qHom_comp

variable {CC : Type u} [Category.{v} CC] [C0SystemCat CC]

/-- The distinguished terminal object `pt` has length zero. -/
@[simp]
lemma len_pt : len (pt : CC) = 0 :=
  (len_eq_zero_iff pt).mpr rfl

/-- Any object of length zero equals `pt`. -/
lemma eq_pt_of_len_eq_zero {X : CC} (h : len X = 0) : X = pt :=
  (len_eq_zero_iff X).mp h

/-- Any object distinct from `pt` has positive length. -/
lemma len_pos_of_ne_pt {X : CC} (h : X ≠ pt) : 0 < len X :=
  Nat.pos_of_ne_zero fun h0 ↦ h (eq_pt_of_len_eq_zero h0)

/-- Any positive-length object is distinct from `pt`. -/
lemma ne_pt_of_len_pos {X : CC} (h : 0 < len X) : X ≠ pt :=
  fun hpt ↦ h.ne' (hpt ▸ len_pt)

/-- The length of `pullbackObj hX f` equals `len Y + 1`. -/
@[simp]
lemma len_pullbackObj {X Y : CC} (hX : 0 < len X) (f : Y ⟶ ft X) :
    len (pullbackObj hX f) = len Y + 1 := by
  have hpos := len_pullbackObj_pos hX f
  have hft := len_ft hpos
  rw [ft_pullbackObj] at hft
  omega

/-- The morphism `f ≫ proj X : Y ⟶ ft X` induced by `f : Y ⟶ X` in a C0-system. -/
@[expose]
def ftHom {Y X : CC} (f : Y ⟶ X) : Y ⟶ ft X :=
  f ≫ proj X

/-- Definitional unfolding of `C0SystemCat.ftHom`. -/
@[reassoc]
lemma ftHom_def {Y X : CC} (f : Y ⟶ X) : ftHom f = f ≫ proj X :=
  rfl

/-- Transporting `proj` along an object equality `h : X = X'`. -/
@[reassoc]
lemma eqToHom_comp_proj {X X' : CC} (h : X = X') :
    eqToHom h ≫ proj X' = proj X ≫ eqToHom (congrArg ft h) := by
  subst h
  simp

/-- Congruence of `pullbackObj` under object equalities and compatible base morphisms. -/
lemma pullbackObj_congr {X X' Y Y' : CC} (hpos : 0 < len X) (hpos' : 0 < len X')
    (hX : X = X') (hY : Y = Y') {f : Y ⟶ ft X} {f' : Y' ⟶ ft X'}
    (hf : f ≫ eqToHom (congrArg ft hX) = eqToHom hY ≫ f') :
    pullbackObj hpos f = pullbackObj hpos' f' := by
  subst hX
  subst hY
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hf
  subst hf
  rfl

/-- Congruence of `qHom` under object equalities and compatible base morphisms. -/
lemma qHom_congr {X X' Y Y' : CC} (hpos : 0 < len X) (hpos' : 0 < len X')
    (hX : X = X') (hY : Y = Y') {f : Y ⟶ ft X} {f' : Y' ⟶ ft X'}
    (hf : f ≫ eqToHom (congrArg ft hX) = eqToHom hY ≫ f') :
    qHom hpos f =
      eqToHom (pullbackObj_congr hpos hpos' hX hY hf) ≫ qHom hpos' f' ≫ eqToHom hX.symm := by
  subst hX
  subst hY
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hf
  subst hf
  simp

/-- Equality of `pullbackObj` from equal base morphisms. -/
lemma pullbackObj_eq_of_eq {X Y : CC} (hX : 0 < len X) {f f' : Y ⟶ ft X} (hf : f = f') :
    pullbackObj hX f = pullbackObj hX f' := by
  subst hf
  rfl

/-- Compatibility of `qHom` with equal base morphisms. -/
lemma qHom_eq_of_eq {X Y : CC} (hX : 0 < len X) {f f' : Y ⟶ ft X} (hf : f = f') :
    qHom hX f = eqToHom (pullbackObj_eq_of_eq hX hf) ≫ qHom hX f' := by
  subst hf
  simp

/-- Base morphism of a composite along `qHom hU g` when `h : X = pullbackObj hU g`:
`ftHom (f ≫ eqToHom h ≫ qHom hU g) = ftHom f ≫ g`. -/
lemma ftHom_comp_qHom {U X Y : CC} (hU : 0 < len U)
    (g : ft X ⟶ ft U) (h : X = pullbackObj hU g) (f : Y ⟶ X) :
    ftHom (f ≫ eqToHom h ≫ qHom hU g) = ftHom f ≫ g := by
  calc
    ftHom (f ≫ eqToHom h ≫ qHom hU g)
      = f ≫ eqToHom h ≫ qHom hU g ≫ proj U := by simp [ftHom_def, Category.assoc]
    _ = f ≫ eqToHom h ≫ proj (pullbackObj hU g) ≫ eqToHom (ft_pullbackObj hU g) ≫ g := by
      rw [qHom_comp_proj]
    _ = f ≫ proj X ≫ eqToHom (congrArg ft h) ≫ eqToHom (ft_pullbackObj hU g) ≫ g := by
      rw [eqToHom_comp_proj_assoc h]
    _ = ftHom f ≫ g := by
      rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, ← Category.assoc, ftHom_def]

/-- Equality between `pullbackObj hU (ftHom (f ≫ eqToHom h ≫ qHom hU g))` and
`pullbackObj hX (ftHom f)` when `h : X = pullbackObj hU g`. -/
lemma pullbackObj_ftHom_eq {U X Y : CC} (hU : 0 < len U) (hX : 0 < len X)
    (g : ft X ⟶ ft U) (h : X = pullbackObj hU g) (f : Y ⟶ X) :
    pullbackObj hU (ftHom (f ≫ eqToHom h ≫ qHom hU g)) = pullbackObj hX (ftHom f) := by
  have h1 : pullbackObj hU (ftHom (f ≫ eqToHom h ≫ qHom hU g)) = pullbackObj hU (ftHom f ≫ g) :=
    pullbackObj_eq_of_eq hU (ftHom_comp_qHom hU g h f)
  have h2 : pullbackObj hU (ftHom f ≫ g) =
      pullbackObj (len_pullbackObj_pos hU g) (ftHom f ≫ eqToHom (ft_pullbackObj hU g).symm) :=
    pullbackObj_comp hU (ftHom f) g
  have h3 : pullbackObj (len_pullbackObj_pos hU g)
      (ftHom f ≫ eqToHom (ft_pullbackObj hU g).symm) = pullbackObj hX (ftHom f) :=
    pullbackObj_congr (len_pullbackObj_pos hU g) hX h.symm rfl (by simp)
  exact h1.trans (h2.trans h3)

end C0SystemCat

end C0System

section CSystem

/-- A C-system on a category `CC` extends a `C0SystemCat` structure with an operation
`sHom hX f : Y ⟶ pullbackObj hX (ftHom f)` for every `f : Y ⟶ X` with `0 < len X`, producing a
canonical section lifting `f` and satisfying Voevodsky's fourth C-system compatibility axiom. -/
class CSystemCat (CC : Type u) [Category.{v} CC] extends C0SystemCat CC where
  /-- The canonical section `s_f : Y ⟶ (ftHom f)^* X` associated to `f : Y ⟶ X` with
  `0 < len X`. -/
  sHom : ∀ {X Y : CC} (hX : 0 < len X) (f : Y ⟶ X),
    Y ⟶ pullbackObj hX (C0SystemCat.ftHom f)
  /-- Composing `sHom hX f` with the canonical projection on `(ftHom f)^* X` yields `𝟙 Y`. -/
  sHom_comp_proj : ∀ {X Y : CC} (hX : 0 < len X) (f : Y ⟶ X),
    sHom hX f ≫ proj (pullbackObj hX (C0SystemCat.ftHom f)) ≫
      eqToHom (ft_pullbackObj hX (C0SystemCat.ftHom f)) = 𝟙 Y
  /-- Composing `sHom hX f` with `qHom hX (ftHom f)` recovers `f`. -/
  sHom_comp_qHom : ∀ {X Y : CC} (hX : 0 < len X) (f : Y ⟶ X),
    sHom hX f ≫ qHom hX (C0SystemCat.ftHom f) = f
  /-- Voevodsky's fourth C-system axiom: if `X = pullbackObj hU g` for `g : ft X ⟶ ft U`, then
  `sHom hX f` coincides with `sHom hU (f ≫ eqToHom h ≫ qHom hU g)` up to `eqToHom`. -/
  sHom_eq_of_pullbackObj : ∀ {U X Y : CC} (hU : 0 < len U) (hX : 0 < len X)
    (g : ft X ⟶ ft U) (h : X = pullbackObj hU g) (f : Y ⟶ X),
    sHom hX f =
      sHom hU (f ≫ eqToHom h ≫ qHom hU g) ≫
        eqToHom (C0SystemCat.pullbackObj_ftHom_eq hU hX g h f)

namespace CSystemCat

open C0SystemCat

attribute [reassoc] sHom_comp_proj sHom_comp_qHom sHom_eq_of_pullbackObj

variable {CC : Type u} [Category.{v} CC] [CSystemCat CC]

/-- Compatibility of `sHom` with equal morphisms `f = f'`. -/
lemma sHom_eq_of_eq {X Y : CC} (hX : 0 < len X) {f f' : Y ⟶ X} (hf : f = f') :
    sHom hX f =
      sHom hX f' ≫ eqToHom (pullbackObj_eq_of_eq hX (congrArg ftHom hf)).symm := by
  subst hf
  simp only [eqToHom_refl, Category.comp_id]

/-- If `s : ft X ⟶ X` is a section of `proj X` (so `s ≫ proj X = 𝟙 (ft X)`), then `sHom hX s`
agrees with `s` up to the canonical object equality `pullbackObj hX (ftHom s) = X`. -/
theorem sHom_section_eq {X : CC} (hX : 0 < len X) {s : ft X ⟶ X}
    (hs : s ≫ proj X = 𝟙 (ft X)) :
    sHom hX s =
      s ≫ eqToHom ((pullbackObj_eq_of_eq hX (by rw [ftHom_def, hs])).trans
        (pullbackObj_id hX)).symm := by
  have hft : ftHom s = 𝟙 (ft X) := by rw [ftHom_def, hs]
  have hp : pullbackObj hX (ftHom s) = X :=
    (pullbackObj_eq_of_eq hX hft).trans (pullbackObj_id hX)
  have hq : qHom hX (ftHom s) = eqToHom hp := by
    rw [qHom_eq_of_eq hX hft, qHom_id hX, eqToHom_trans]
  have hcomp : sHom hX s ≫ eqToHom hp = s := by
    calc
      sHom hX s ≫ eqToHom hp = sHom hX s ≫ qHom hX (ftHom s) := by rw [hq]
      _ = s := sHom_comp_qHom hX s
  calc
    sHom hX s = sHom hX s ≫ eqToHom hp ≫ eqToHom hp.symm := by
      simp only [eqToHom_trans, eqToHom_refl, Category.comp_id]
    _ = (sHom hX s ≫ eqToHom hp) ≫ eqToHom hp.symm := (Category.assoc _ _ _).symm
    _ = s ≫ eqToHom hp.symm := by rw [hcomp]

/-- Every distinguished square in a C-system is a pullback square in `CC`. -/
theorem isPullback_distinguishedSquare {X Y : CC} (hX : 0 < len X) (f : Y ⟶ ft X) :
    IsPullback (qHom hX f) (proj (pullbackObj hX f) ≫ eqToHom (ft_pullbackObj hX f))
      (proj X) f := by
  have w : qHom hX f ≫ proj X = (proj (pullbackObj hX f) ≫ eqToHom (ft_pullbackObj hX f)) ≫ f := by
    rw [qHom_comp_proj, Category.assoc]
  refine IsPullback.of_isLimit' ⟨w⟩ ?_
  refine Limits.PullbackCone.IsLimit.mk w (fun s ↦ ?_) (fun s ↦ ?_) (fun s ↦ ?_) ?_
  · have hc : ftHom s.fst = s.snd ≫ f := (ftHom_def s.fst).trans s.condition
    let hcomp : pullbackObj hX (ftHom s.fst) =
        pullbackObj (len_pullbackObj_pos hX f) (s.snd ≫ eqToHom (ft_pullbackObj hX f).symm) :=
      (pullbackObj_eq_of_eq hX hc).trans (pullbackObj_comp hX s.snd f)
    exact sHom hX s.fst ≫ eqToHom hcomp ≫
      qHom (len_pullbackObj_pos hX f) (s.snd ≫ eqToHom (ft_pullbackObj hX f).symm)
  · dsimp only
    have hc : ftHom s.fst = s.snd ≫ f := (ftHom_def s.fst).trans s.condition
    have hq : eqToHom ((pullbackObj_eq_of_eq hX hc).trans (pullbackObj_comp hX s.snd f)) ≫
        qHom (len_pullbackObj_pos hX f) (s.snd ≫ eqToHom (ft_pullbackObj hX f).symm) ≫
        qHom hX f = qHom hX (ftHom s.fst) := by
      rw [qHom_eq_of_eq hX hc, qHom_comp hX s.snd f]
      simp only [← Category.assoc, eqToHom_trans]
    rw [Category.assoc, Category.assoc, hq, sHom_comp_qHom]
  · dsimp only
    let hcomp : pullbackObj hX (ftHom s.fst) =
        pullbackObj (len_pullbackObj_pos hX f) (s.snd ≫ eqToHom (ft_pullbackObj hX f).symm) :=
      (pullbackObj_eq_of_eq hX ((ftHom_def s.fst).trans s.condition)).trans
        (pullbackObj_comp hX s.snd f)
    calc
      (sHom hX s.fst ≫ eqToHom hcomp ≫
          qHom (len_pullbackObj_pos hX f) (s.snd ≫ eqToHom (ft_pullbackObj hX f).symm)) ≫
          proj (pullbackObj hX f) ≫ eqToHom (ft_pullbackObj hX f)
        = sHom hX s.fst ≫ eqToHom hcomp ≫
            (qHom (len_pullbackObj_pos hX f) (s.snd ≫ eqToHom (ft_pullbackObj hX f).symm) ≫
              proj (pullbackObj hX f)) ≫
            eqToHom (ft_pullbackObj hX f) := by
          simp only [Category.assoc]
      _ = sHom hX s.fst ≫ eqToHom hcomp ≫
            proj (pullbackObj (len_pullbackObj_pos hX f)
              (s.snd ≫ eqToHom (ft_pullbackObj hX f).symm)) ≫
            eqToHom (ft_pullbackObj (len_pullbackObj_pos hX f)
              (s.snd ≫ eqToHom (ft_pullbackObj hX f).symm)) ≫
            (s.snd ≫ eqToHom (ft_pullbackObj hX f).symm) ≫
            eqToHom (ft_pullbackObj hX f) := by
          rw [qHom_comp_proj]
          simp only [Category.assoc]
      _ = sHom hX s.fst ≫
            (eqToHom hcomp ≫
              proj (pullbackObj (len_pullbackObj_pos hX f)
                (s.snd ≫ eqToHom (ft_pullbackObj hX f).symm))) ≫
            eqToHom (ft_pullbackObj (len_pullbackObj_pos hX f)
              (s.snd ≫ eqToHom (ft_pullbackObj hX f).symm)) ≫ s.snd := by
          simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      _ = (sHom hX s.fst ≫ proj (pullbackObj hX (ftHom s.fst)) ≫
            eqToHom (ft_pullbackObj hX (ftHom s.fst))) ≫ s.snd := by
          rw [eqToHom_comp_proj hcomp]
          simp only [Category.assoc, eqToHom_trans_assoc]
      _ = s.snd := by rw [sHom_comp_proj, Category.id_comp]
  · intro s m hm₁ hm₂
    let P := pullbackObj hX f
    have hP : 0 < len P := len_pullbackObj_pos hX f
    have hftm : ftHom m = s.snd ≫ eqToHom (ft_pullbackObj hX f).symm := by
      calc
        ftHom m = m ≫ proj P := ftHom_def m
        _ = (m ≫ proj P ≫ eqToHom (ft_pullbackObj hX f)) ≫
            eqToHom (ft_pullbackObj hX f).symm := by
          simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
        _ = s.snd ≫ eqToHom (ft_pullbackObj hX f).symm := by
          rw [hm₂]
    let g' : ft P ⟶ ft X := eqToHom (ft_pullbackObj hX f) ≫ f
    have hg' : f ≫ eqToHom (congrArg ft (rfl : X = X)) =
        eqToHom (ft_pullbackObj hX f).symm ≫ g' := by
      simp only [g', eqToHom_refl, Category.comp_id, ← Category.assoc, eqToHom_trans,
        Category.id_comp]
    have hPeq : P = pullbackObj hX g' :=
      pullbackObj_congr hX hX rfl (ft_pullbackObj hX f).symm hg'
    have hqeq : eqToHom hPeq ≫ qHom hX g' = qHom hX f := by
      have hq := qHom_congr hX hX rfl (ft_pullbackObj hX f).symm hg'
      rw [hq, eqToHom_refl, Category.comp_id]
    have hm' : m ≫ eqToHom hPeq ≫ qHom hX g' = s.fst := by
      rw [hqeq, hm₁]
    have hs : sHom hP m =
        sHom hX s.fst ≫
          eqToHom ((pullbackObj_eq_of_eq hX (congrArg ftHom hm')).symm.trans
            (pullbackObj_ftHom_eq hX hP g' hPeq m)) := by
      rw [sHom_eq_of_pullbackObj hX hP g' hPeq m, sHom_eq_of_eq hX hm', Category.assoc,
        eqToHom_trans]
    calc
      m = sHom hP m ≫ qHom hP (ftHom m) := (sHom_comp_qHom hP m).symm
      _ = sHom hX s.fst ≫
            eqToHom ((pullbackObj_eq_of_eq hX (congrArg ftHom hm')).symm.trans
              (pullbackObj_ftHom_eq hX hP g' hPeq m)) ≫
            eqToHom (pullbackObj_eq_of_eq hP hftm) ≫
            qHom hP (s.snd ≫ eqToHom (ft_pullbackObj hX f).symm) := by
        rw [hs, qHom_eq_of_eq hP hftm, Category.assoc]
      _ = sHom hX s.fst ≫ eqToHom _ ≫
            qHom hP (s.snd ≫ eqToHom (ft_pullbackObj hX f).symm) := by
        rw [← Category.assoc (eqToHom _), eqToHom_trans]

/-- The flipped form of `PaperLib.CategoryTheory.CSystemCat.isPullback_distinguishedSquare`. -/
theorem isPullback_distinguishedSquare_flip {X Y : CC} (hX : 0 < len X) (f : Y ⟶ ft X) :
    IsPullback (proj (pullbackObj hX f) ≫ eqToHom (ft_pullbackObj hX f)) (qHom hX f)
      f (proj X) :=
  (isPullback_distinguishedSquare hX f).flip

/-- Any morphism `m : Y ⟶ pullbackObj hX (ftHom f)` whose projections along `proj` and `qHom`
equal `𝟙 Y` and `f` respectively equals `sHom hX f`. -/
theorem sHom_unique {X Y : CC} (hX : 0 < len X) {f : Y ⟶ X}
    {m : Y ⟶ pullbackObj hX (ftHom f)}
    (hm_proj : m ≫ proj (pullbackObj hX (ftHom f)) ≫
      eqToHom (ft_pullbackObj hX (ftHom f)) = 𝟙 Y)
    (hm_q : m ≫ qHom hX (ftHom f) = f) :
    m = sHom hX f := by
  refine (isPullback_distinguishedSquare hX (ftHom f)).hom_ext ?_ ?_
  · rw [hm_q, sHom_comp_qHom]
  · simpa only [Category.assoc] using hm_proj.trans (sHom_comp_proj hX f).symm

end CSystemCat

end CSystem

section InjectiveOnMorphisms

namespace Functor

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E]

private lemma sigma_hom_ext {A₁ B₁ A₂ B₂ : D} {u : A₁ ⟶ B₁} {v : A₂ ⟶ B₂}
    (hA : A₁ = A₂) (hB : B₁ = B₂) (huv : u ≍ v) :
    (⟨A₁, B₁, u⟩ : Σ A B : D, A ⟶ B) = ⟨A₂, B₂, v⟩ := by
  subst hA
  subst hB
  cases eq_of_heq huv
  rfl

private lemma sigma_hom_inj {A₁ B₁ A₂ B₂ : D} {u : A₁ ⟶ B₁} {v : A₂ ⟶ B₂}
    (h : (⟨A₁, B₁, u⟩ : Σ A B : D, A ⟶ B) = ⟨A₂, B₂, v⟩) :
    A₁ = A₂ ∧ B₁ = B₂ ∧ u ≍ v := by
  obtain ⟨hA, hrest⟩ := Sigma.ext_iff.mp h
  have hB : B₁ = B₂ := by
    have aux : ∀ {X₁ X₂ : D} {p₁ : Σ B : D, X₁ ⟶ B} {p₂ : Σ B : D, X₂ ⟶ B},
        X₁ = X₂ → p₁ ≍ p₂ → p₁.1 = p₂.1 := by
      rintro X _ p₁ p₂ rfl hp
      exact congrArg Sigma.fst (eq_of_heq hp)
    exact aux hA hrest
  have huv : u ≍ v := by
    have aux : ∀ {X₁ X₂ : D} {p₁ : Σ B : D, X₁ ⟶ B} {p₂ : Σ B : D, X₂ ⟶ B},
        X₁ = X₂ → p₁ ≍ p₂ → p₁.2 ≍ p₂.2 := by
      rintro X _ ⟨_, m₁⟩ ⟨_, m₂⟩ rfl hp
      exact (Sigma.ext_iff.mp (eq_of_heq hp)).2
    exact aux hA hrest
  exact ⟨hA, hB, huv⟩

/-- A functor `F : C ⥤ D` is *injective on morphisms* if the induced map on the total space
of morphisms `(X, Y, f) ↦ (F.obj X, F.obj Y, F.map f)` is injective. -/
@[expose]
def IsInjectiveOnMorphisms (F : C ⥤ D) : Prop :=
  Function.Injective
    (fun t : Σ X Y : C, X ⟶ Y ↦ (⟨F.obj t.1, F.obj t.2.1, F.map t.2.2⟩ : Σ A B : D, A ⟶ B))

/-- Untagged definitional unfolding of `PaperLib.CategoryTheory.Functor.IsInjectiveOnMorphisms`. -/
lemma isInjectiveOnMorphisms_def (F : C ⥤ D) :
    IsInjectiveOnMorphisms F =
      Function.Injective
        (fun t : Σ X Y : C, X ⟶ Y ↦
          (⟨F.obj t.1, F.obj t.2.1, F.map t.2.2⟩ : Σ A B : D, A ⟶ B)) :=
  rfl

/-- Elementwise characterization of `PaperLib.CategoryTheory.Functor.IsInjectiveOnMorphisms`. -/
@[grind =]
lemma isInjectiveOnMorphisms_iff (F : C ⥤ D) :
    IsInjectiveOnMorphisms F ↔
      ∀ ⦃X₁ Y₁ X₂ Y₂ : C⦄ {f : X₁ ⟶ Y₁} {g : X₂ ⟶ Y₂},
        F.obj X₁ = F.obj X₂ → F.obj Y₁ = F.obj Y₂ → F.map f ≍ F.map g →
          X₁ = X₂ ∧ Y₁ = Y₂ ∧ f ≍ g := by
  constructor
  · intro h X₁ Y₁ X₂ Y₂ f g hX hY hfg
    exact sigma_hom_inj (h (sigma_hom_ext hX hY hfg))
  · intro h ⟨X₁, Y₁, f⟩ ⟨X₂, Y₂, g⟩ ht
    obtain ⟨hX, hY, hfg⟩ := sigma_hom_inj ht
    obtain ⟨rfl, rfl, hfg'⟩ := h hX hY hfg
    cases eq_of_heq hfg'
    rfl

/-- A functor is injective on morphisms if and only if it is injective on objects and faithful. -/
theorem isInjectiveOnMorphisms_iff_injective_obj_and_faithful (F : C ⥤ D) :
    IsInjectiveOnMorphisms F ↔ Function.Injective F.obj ∧ F.Faithful := by
  constructor
  · intro hF
    rw [isInjectiveOnMorphisms_iff] at hF
    refine ⟨fun X₁ X₂ hX ↦ ?_, ⟨fun {X Y f g} hfg ↦ ?_⟩⟩
    · have hid : F.map (𝟙 X₁) ≍ F.map (𝟙 X₂) := by
        simp only [CategoryTheory.Functor.map_id]
        rw [hX]
      exact (hF hX hX hid).1
    · exact eq_of_heq (hF rfl rfl (by rw [hfg])).2.2
  · rintro ⟨hObj, hFaith⟩
    rw [isInjectiveOnMorphisms_iff]
    intro X₁ Y₁ X₂ Y₂ f g hX hY hfg
    have hX' : X₁ = X₂ := hObj hX
    have hY' : Y₁ = Y₂ := hObj hY
    subst hX'
    subst hY'
    exact ⟨rfl, rfl, heq_of_eq (F.map_injective (eq_of_heq hfg))⟩

/-- An injective-on-morphisms functor is injective on objects. -/
lemma IsInjectiveOnMorphisms.injective_obj {F : C ⥤ D} (hF : IsInjectiveOnMorphisms F) :
    Function.Injective F.obj :=
  ((isInjectiveOnMorphisms_iff_injective_obj_and_faithful F).mp hF).1

/-- An injective-on-morphisms functor is faithful. -/
lemma IsInjectiveOnMorphisms.faithful {F : C ⥤ D} (hF : IsInjectiveOnMorphisms F) :
    F.Faithful :=
  ((isInjectiveOnMorphisms_iff_injective_obj_and_faithful F).mp hF).2

/-- A faithful functor that is injective on objects is injective on morphisms. -/
lemma IsInjectiveOnMorphisms.of_injective_obj_of_faithful {F : C ⥤ D}
    (hObj : Function.Injective F.obj) [F.Faithful] : IsInjectiveOnMorphisms F :=
  (isInjectiveOnMorphisms_iff_injective_obj_and_faithful F).mpr ⟨hObj, inferInstance⟩

/-- The identity functor is injective on morphisms. -/
lemma IsInjectiveOnMorphisms.id (C : Type u₁) [Category.{v₁} C] :
    IsInjectiveOnMorphisms (𝟭 C) :=
  IsInjectiveOnMorphisms.of_injective_obj_of_faithful Function.injective_id

/-- The composite of two injective-on-morphisms functors is injective on morphisms. -/
lemma IsInjectiveOnMorphisms.comp {F : C ⥤ D} {G : D ⥤ E}
    (hF : IsInjectiveOnMorphisms F) (hG : IsInjectiveOnMorphisms G) :
    IsInjectiveOnMorphisms (F ⋙ G) := by
  have := hF.faithful
  have := hG.faithful
  exact IsInjectiveOnMorphisms.of_injective_obj_of_faithful
    (hG.injective_obj.comp hF.injective_obj)

end Functor

end InjectiveOnMorphisms

section Homomorphisms

/-- A homomorphism of C0-systems from `CC` to `DD` is a functor `toFunctor : CC ⥤ DD`
preserving lengths, the terminal object `pt`, the father operation `ft`, canonical projections
`proj`, canonical pullback objects `pullbackObj`, and canonical morphisms `qHom`. -/
structure C0SystemHom (CC : Type u₁) (DD : Type u₂)
    [Category.{v₁} CC] [C0SystemCat CC] [Category.{v₂} DD] [C0SystemCat DD] where
  /-- The underlying functor between the underlying categories. -/
  toFunctor : CC ⥤ DD
  /-- Preservation of object lengths. -/
  map_len (X : CC) : C0SystemCat.len (toFunctor.obj X) = C0SystemCat.len X
  /-- Preservation of the distinguished length-zero object `pt`. -/
  map_pt : toFunctor.obj C0SystemCat.pt = C0SystemCat.pt := by
    rw [← C0SystemCat.len_eq_zero_iff, map_len, C0SystemCat.len_pt]
  /-- Preservation of the father operation `ft`. -/
  map_ft (X : CC) : toFunctor.obj (C0SystemCat.ft X) = C0SystemCat.ft (toFunctor.obj X)
  /-- Preservation of the canonical projections `proj X`. -/
  map_proj (X : CC) :
    toFunctor.map (C0SystemCat.proj X) =
      C0SystemCat.proj (toFunctor.obj X) ≫ eqToHom (map_ft X).symm
  /-- Preservation of the canonical pullback objects `pullbackObj hX f`. -/
  map_pullbackObj {X Y : CC} (hX : 0 < C0SystemCat.len X) (f : Y ⟶ C0SystemCat.ft X) :
    toFunctor.obj (C0SystemCat.pullbackObj hX f) =
      C0SystemCat.pullbackObj (by rw [map_len]; exact hX)
        (toFunctor.map f ≫ eqToHom (map_ft X))
  /-- Preservation of the canonical morphisms `qHom hX f`. -/
  map_qHom {X Y : CC} (hX : 0 < C0SystemCat.len X) (f : Y ⟶ C0SystemCat.ft X) :
    toFunctor.map (C0SystemCat.qHom hX f) =
      eqToHom (map_pullbackObj hX f) ≫
        C0SystemCat.qHom (by rw [map_len]; exact hX)
          (toFunctor.map f ≫ eqToHom (map_ft X))

namespace C0SystemHom

open C0SystemCat

attribute [simp] map_len map_pt map_ft
attribute [reassoc] map_proj map_qHom

section Basic

/-- The identity C0-system homomorphism on `CC`. -/
@[expose]
def id (CC : Type u₁) [Category.{v₁} CC] [C0SystemCat CC] : C0SystemHom CC CC where
  toFunctor := 𝟭 CC
  map_len _ := rfl
  map_pt := rfl
  map_ft _ := rfl
  map_proj _ := by simp
  map_pullbackObj _ _ := by
    dsimp only [CategoryTheory.Functor.id_obj, CategoryTheory.Functor.id_map]
    rw [eqToHom_refl, Category.comp_id]
  map_qHom _ f := by
    dsimp only [CategoryTheory.Functor.id_obj, CategoryTheory.Functor.id_map]
    have hf : f = f ≫ eqToHom rfl := by simp
    exact qHom_eq_of_eq _ hf

variable {CC : Type u₁} [Category.{v₁} CC] [C0SystemCat CC]
variable {DD : Type u₂} [Category.{v₂} DD] [C0SystemCat DD]
variable {EE : Type u₃} [Category.{v₃} EE] [C0SystemCat EE]

/-- Two C0-system homomorphisms are equal if and only if their underlying functors are equal. -/
@[ext]
theorem ext {F G : C0SystemHom CC DD} (h : F.toFunctor = G.toFunctor) : F = G := by
  cases F
  cases G
  congr

/-- Compatibility of `C0SystemHom` with `ftHom`: `F.toFunctor.map (ftHom f) ≫ eqToHom (F.map_ft X)`
equals `ftHom (F.toFunctor.map f)`. -/
@[reassoc]
lemma map_ftHom (F : C0SystemHom CC DD) {X Y : CC} (f : Y ⟶ X) :
    F.toFunctor.map (ftHom f) ≫ eqToHom (F.map_ft X) = ftHom (F.toFunctor.map f) := by
  rw [ftHom_def, F.toFunctor.map_comp, Category.assoc, F.map_proj, Category.assoc,
    eqToHom_trans, eqToHom_refl, Category.comp_id, ftHom_def]

/-- Equality between `F.toFunctor.obj (pullbackObj hX (ftHom f))` and
`pullbackObj _ (ftHom (F.toFunctor.map f))`. -/
lemma pullbackObj_ftHom_map (F : C0SystemHom CC DD) {X Y : CC} (hX : 0 < len X) (f : Y ⟶ X) :
    F.toFunctor.obj (pullbackObj hX (ftHom f)) =
      pullbackObj (by rw [F.map_len]; exact hX) (ftHom (F.toFunctor.map f)) := by
  refine (F.map_pullbackObj hX (ftHom f)).trans ?_
  exact pullbackObj_eq_of_eq (by rw [F.map_len]; exact hX) (F.map_ftHom f)

/-- Composition of C0-system homomorphisms in diagrammatic order. -/
@[expose]
def comp (F : C0SystemHom CC DD) (G : C0SystemHom DD EE) : C0SystemHom CC EE where
  toFunctor := F.toFunctor ⋙ G.toFunctor
  map_len X := (G.map_len _).trans (F.map_len X)
  map_pt := (congrArg G.toFunctor.obj F.map_pt).trans G.map_pt
  map_ft X := (congrArg G.toFunctor.obj (F.map_ft X)).trans (G.map_ft _)
  map_proj X := by
    dsimp only [CategoryTheory.Functor.comp_obj, CategoryTheory.Functor.comp_map]
    rw [F.map_proj, G.toFunctor.map_comp, G.map_proj, eqToHom_map, Category.assoc, eqToHom_trans]
  map_pullbackObj {X Y} hX f := by
    dsimp only [CategoryTheory.Functor.comp_obj, CategoryTheory.Functor.comp_map]
    have hFX : 0 < len (F.toFunctor.obj X) := by rw [F.map_len]; exact hX
    have hm : G.toFunctor.map (F.toFunctor.map f ≫ eqToHom (F.map_ft X)) ≫
        eqToHom (G.map_ft (F.toFunctor.obj X)) =
        G.toFunctor.map (F.toFunctor.map f) ≫
          eqToHom ((congrArg G.toFunctor.obj (F.map_ft X)).trans (G.map_ft _)) := by
      rw [G.toFunctor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans]
    calc
      G.toFunctor.obj (F.toFunctor.obj (pullbackObj hX f))
        = G.toFunctor.obj (pullbackObj hFX (F.toFunctor.map f ≫ eqToHom (F.map_ft X))) := by
          rw [F.map_pullbackObj]
      _ = pullbackObj (by rw [G.map_len]; exact hFX)
            (G.toFunctor.map (F.toFunctor.map f ≫ eqToHom (F.map_ft X)) ≫
              eqToHom (G.map_ft (F.toFunctor.obj X))) := G.map_pullbackObj hFX _
      _ = pullbackObj _
            (G.toFunctor.map (F.toFunctor.map f) ≫
              eqToHom ((congrArg G.toFunctor.obj (F.map_ft X)).trans (G.map_ft _))) :=
          pullbackObj_eq_of_eq _ hm
  map_qHom {X Y} hX f := by
    dsimp only [CategoryTheory.Functor.comp_obj, CategoryTheory.Functor.comp_map]
    have hFX : 0 < len (F.toFunctor.obj X) := by rw [F.map_len]; exact hX
    have hm : G.toFunctor.map (F.toFunctor.map f ≫ eqToHom (F.map_ft X)) ≫
        eqToHom (G.map_ft (F.toFunctor.obj X)) =
        G.toFunctor.map (F.toFunctor.map f) ≫
          eqToHom ((congrArg G.toFunctor.obj (F.map_ft X)).trans (G.map_ft _)) := by
      rw [G.toFunctor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans]
    rw [F.map_qHom, G.toFunctor.map_comp, G.map_qHom hFX, eqToHom_map, ← Category.assoc,
      eqToHom_trans, qHom_eq_of_eq _ hm, ← Category.assoc, eqToHom_trans]

/-- The underlying functor of `C0SystemHom.id CC` is `𝟭 CC`. -/
@[simp]
lemma id_toFunctor : (C0SystemHom.id CC).toFunctor = 𝟭 CC := rfl

/-- The underlying functor of `F.comp G` is `F.toFunctor ⋙ G.toFunctor`. -/
@[simp]
lemma comp_toFunctor (F : C0SystemHom CC DD) (G : C0SystemHom DD EE) :
    (F.comp G).toFunctor = F.toFunctor ⋙ G.toFunctor := rfl

/-- Left identity law for `C0SystemHom.comp`. -/
@[simp]
lemma id_comp (F : C0SystemHom CC DD) : (C0SystemHom.id CC).comp F = F := by ext1; rfl

/-- Right identity law for `C0SystemHom.comp`. -/
@[simp]
lemma comp_id (F : C0SystemHom CC DD) : F.comp (C0SystemHom.id DD) = F := by ext1; rfl

/-- Associativity of `C0SystemHom.comp`. -/
lemma comp_assoc {FF : Type u₄} [Category.{v₄} FF] [C0SystemCat FF]
    (F : C0SystemHom CC DD) (G : C0SystemHom DD EE) (H : C0SystemHom EE FF) :
    (F.comp G).comp H = F.comp (G.comp H) := by ext1; rfl

end Basic

/-- Any C0-system homomorphism between C-systems automatically preserves `sHom`. -/
theorem map_sHom_of_cSystemCat {CC : Type u₁} [Category.{v₁} CC] [CSystemCat CC]
    {DD : Type u₂} [Category.{v₂} DD] [CSystemCat DD]
    (F : C0SystemHom CC DD) {X Y : CC} (hX : 0 < len X) (f : Y ⟶ X) :
    F.toFunctor.map (CSystemCat.sHom hX f) =
      CSystemCat.sHom (by rw [F.map_len]; exact hX) (F.toFunctor.map f) ≫
        eqToHom (F.pullbackObj_ftHom_map hX f).symm := by
  have hX' : 0 < len (F.toFunctor.obj X) := by rw [F.map_len]; exact hX
  let m : F.toFunctor.obj Y ⟶ pullbackObj hX' (ftHom (F.toFunctor.map f)) :=
    F.toFunctor.map (CSystemCat.sHom hX f) ≫ eqToHom (F.pullbackObj_ftHom_map hX f)
  have hm_proj : m ≫ proj (pullbackObj hX' (ftHom (F.toFunctor.map f))) ≫
      eqToHom (ft_pullbackObj hX' (ftHom (F.toFunctor.map f))) = 𝟙 (F.toFunctor.obj Y) := by
    calc
      m ≫ proj (pullbackObj hX' (ftHom (F.toFunctor.map f))) ≫
          eqToHom (ft_pullbackObj hX' (ftHom (F.toFunctor.map f)))
        = F.toFunctor.map (CSystemCat.sHom hX f) ≫
            (eqToHom (F.pullbackObj_ftHom_map hX f) ≫
              proj (pullbackObj hX' (ftHom (F.toFunctor.map f)))) ≫
            eqToHom (ft_pullbackObj hX' (ftHom (F.toFunctor.map f))) := by
          simp only [m, Category.assoc]
      _ = F.toFunctor.map (CSystemCat.sHom hX f) ≫
            (proj (F.toFunctor.obj (pullbackObj hX (ftHom f))) ≫
              eqToHom (F.map_ft (pullbackObj hX (ftHom f))).symm) ≫
            eqToHom (congrArg F.toFunctor.obj (ft_pullbackObj hX (ftHom f))) := by
          rw [eqToHom_comp_proj]
          simp only [Category.assoc, eqToHom_trans]
      _ = F.toFunctor.map (CSystemCat.sHom hX f) ≫
            F.toFunctor.map (proj (pullbackObj hX (ftHom f))) ≫
            F.toFunctor.map (eqToHom (ft_pullbackObj hX (ftHom f))) := by
          rw [← F.map_proj (pullbackObj hX (ftHom f)),
            ← eqToHom_map F.toFunctor (ft_pullbackObj hX (ftHom f))]
      _ = F.toFunctor.map (CSystemCat.sHom hX f ≫ proj (pullbackObj hX (ftHom f)) ≫
            eqToHom (ft_pullbackObj hX (ftHom f))) := by
          rw [F.toFunctor.map_comp, F.toFunctor.map_comp]
      _ = 𝟙 (F.toFunctor.obj Y) := by
          rw [CSystemCat.sHom_comp_proj, F.toFunctor.map_id]
  have hm_q : m ≫ qHom hX' (ftHom (F.toFunctor.map f)) = F.toFunctor.map f := by
    calc
      m ≫ qHom hX' (ftHom (F.toFunctor.map f))
        = F.toFunctor.map (CSystemCat.sHom hX f) ≫
            eqToHom (F.pullbackObj_ftHom_map hX f) ≫
            qHom hX' (ftHom (F.toFunctor.map f)) := by
          simp only [m, Category.assoc]
      _ = F.toFunctor.map (CSystemCat.sHom hX f) ≫
            eqToHom (F.map_pullbackObj hX (ftHom f)) ≫
            qHom hX' (F.toFunctor.map (ftHom f) ≫ eqToHom (F.map_ft X)) := by
          rw [qHom_eq_of_eq hX' (F.map_ftHom f).symm, ← Category.assoc (eqToHom _), eqToHom_trans]
      _ = F.toFunctor.map (CSystemCat.sHom hX f) ≫ F.toFunctor.map (qHom hX (ftHom f)) := by
          rw [← F.map_qHom hX (ftHom f)]
      _ = F.toFunctor.map f := by
          rw [← F.toFunctor.map_comp, CSystemCat.sHom_comp_qHom]
  have huniq : m = CSystemCat.sHom hX' (F.toFunctor.map f) :=
    CSystemCat.sHom_unique hX' hm_proj hm_q
  calc
    F.toFunctor.map (CSystemCat.sHom hX f)
      = m ≫ eqToHom (F.pullbackObj_ftHom_map hX f).symm := by
        simp only [m, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    _ = CSystemCat.sHom hX' (F.toFunctor.map f) ≫
          eqToHom (F.pullbackObj_ftHom_map hX f).symm := by
        rw [huniq]

end C0SystemHom

/-- A homomorphism of C-systems from `CC` to `DD` is a C0-system homomorphism preserving the
canonical section operation `sHom`. -/
structure CSystemHom (CC : Type u₁) (DD : Type u₂)
    [Category.{v₁} CC] [CSystemCat CC] [Category.{v₂} DD] [CSystemCat DD]
    extends C0SystemHom CC DD where
  /-- Preservation of the canonical section operation `sHom`. -/
  map_sHom {X Y : CC} (hX : 0 < C0SystemCat.len X) (f : Y ⟶ X) :
    toFunctor.map (CSystemCat.sHom hX f) =
      CSystemCat.sHom (by rw [map_len]; exact hX) (toFunctor.map f) ≫
        eqToHom (toC0SystemHom.pullbackObj_ftHom_map hX f).symm :=
    toC0SystemHom.map_sHom_of_cSystemCat hX f

namespace CSystemHom

open C0SystemCat CSystemCat

attribute [reassoc] map_sHom

/-- Promote any C0-system homomorphism between C-systems to a C-system homomorphism. -/
@[expose]
def ofC0SystemHom {CC : Type u₁} {DD : Type u₂}
    [Category.{v₁} CC] [CSystemCat CC] [Category.{v₂} DD] [CSystemCat DD]
    (F : C0SystemHom CC DD) : CSystemHom CC DD where
  toC0SystemHom := F

/-- The identity C-system homomorphism on `CC`. -/
@[expose]
def id (CC : Type u₁) [Category.{v₁} CC] [CSystemCat CC] : CSystemHom CC CC :=
  ofC0SystemHom (C0SystemHom.id CC)

variable {CC : Type u₁} [Category.{v₁} CC] [CSystemCat CC]
variable {DD : Type u₂} [Category.{v₂} DD] [CSystemCat DD]
variable {EE : Type u₃} [Category.{v₃} EE] [CSystemCat EE]

/-- Two C-system homomorphisms are equal if and only if their underlying functors are equal. -/
@[ext]
theorem ext {F G : CSystemHom CC DD} (h : F.toFunctor = G.toFunctor) : F = G := by
  cases F with
  | mk F₀ _ =>
    cases G with
    | mk G₀ _ =>
      have h₀ : F₀ = G₀ := C0SystemHom.ext h
      subst h₀
      rfl

/-- Composition of C-system homomorphisms in diagrammatic order. -/
@[expose]
def comp (F : CSystemHom CC DD) (G : CSystemHom DD EE) : CSystemHom CC EE :=
  ofC0SystemHom (F.toC0SystemHom.comp G.toC0SystemHom)

/-- Unfolding the underlying C0-system homomorphism of `CSystemHom.ofC0SystemHom`. -/
@[simp]
lemma ofC0SystemHom_toC0SystemHom (F : C0SystemHom CC DD) :
    (ofC0SystemHom F).toC0SystemHom = F := rfl

/-- The underlying C0-system homomorphism of `CSystemHom.id CC` is `C0SystemHom.id CC`. -/
@[simp]
lemma id_toC0SystemHom : (CSystemHom.id CC).toC0SystemHom = C0SystemHom.id CC := rfl

/-- The underlying C0-system homomorphism of `F.comp G` is
`F.toC0SystemHom.comp G.toC0SystemHom`. -/
@[simp]
lemma comp_toC0SystemHom (F : CSystemHom CC DD) (G : CSystemHom DD EE) :
    (F.comp G).toC0SystemHom = F.toC0SystemHom.comp G.toC0SystemHom := rfl

/-- The underlying functor of `CSystemHom.id CC` is `𝟭 CC`. -/
lemma id_toFunctor : (CSystemHom.id CC).toFunctor = 𝟭 CC := rfl

/-- The underlying functor of `F.comp G` is `F.toFunctor ⋙ G.toFunctor`. -/
lemma comp_toFunctor (F : CSystemHom CC DD) (G : CSystemHom DD EE) :
    (F.comp G).toFunctor = F.toFunctor ⋙ G.toFunctor := rfl

/-- Left identity law for `CSystemHom.comp`. -/
@[simp]
lemma id_comp (F : CSystemHom CC DD) : (CSystemHom.id CC).comp F = F := by ext1; rfl

/-- Right identity law for `CSystemHom.comp`. -/
@[simp]
lemma comp_id (F : CSystemHom CC DD) : F.comp (CSystemHom.id DD) = F := by ext1; rfl

/-- Associativity of `CSystemHom.comp`. -/
lemma comp_assoc {FF : Type u₄} [Category.{v₄} FF] [CSystemCat FF]
    (F : CSystemHom CC DD) (G : CSystemHom DD EE) (H : CSystemHom EE FF) :
    (F.comp G).comp H = F.comp (G.comp H) := by ext1; rfl

end CSystemHom

/-- A strict isomorphism of C-systems between `CC` and `DD`, consisting of mutually inverse
C-system homomorphisms `hom : CSystemHom CC DD` and `inv : CSystemHom DD CC`. -/
structure CSystemIso (CC : Type u₁) (DD : Type u₂)
    [Category.{v₁} CC] [CSystemCat CC] [Category.{v₂} DD] [CSystemCat DD] where
  /-- The forward C-system homomorphism. -/
  hom : CSystemHom CC DD
  /-- The inverse C-system homomorphism. -/
  inv : CSystemHom DD CC
  /-- Composing `hom` followed by `inv` yields `CSystemHom.id CC`. -/
  hom_inv_id : hom.comp inv = CSystemHom.id CC
  /-- Composing `inv` followed by `hom` yields `CSystemHom.id DD`. -/
  inv_hom_id : inv.comp hom = CSystemHom.id DD

namespace CSystemIso

/-- The identity C-system isomorphism on `CC`. -/
@[expose]
def refl (CC : Type u₁) [Category.{v₁} CC] [CSystemCat CC] : CSystemIso CC CC where
  hom := CSystemHom.id CC
  inv := CSystemHom.id CC
  hom_inv_id := CSystemHom.id_comp _
  inv_hom_id := CSystemHom.id_comp _

variable {CC : Type u₁} [Category.{v₁} CC] [CSystemCat CC]
variable {DD : Type u₂} [Category.{v₂} DD] [CSystemCat DD]
variable {EE : Type u₃} [Category.{v₃} EE] [CSystemCat EE]

/-- The underlying forward functor of a C-system isomorphism. -/
@[expose]
def toFunctor (e : CSystemIso CC DD) : CC ⥤ DD :=
  e.hom.toFunctor

/-- Definitional unfolding of `CSystemIso.toFunctor`. -/
lemma toFunctor_def (e : CSystemIso CC DD) : e.toFunctor = e.hom.toFunctor :=
  rfl

/-- Two C-system isomorphisms are equal if and only if their forward homomorphisms are equal. -/
@[ext]
theorem ext {e₁ e₂ : CSystemIso CC DD} (h : e₁.hom = e₂.hom) : e₁ = e₂ := by
  have hinv : e₁.inv = e₂.inv := by
    calc
      e₁.inv = e₁.inv.comp (CSystemHom.id CC) := (CSystemHom.comp_id e₁.inv).symm
      _ = e₁.inv.comp (e₂.hom.comp e₂.inv) := by rw [e₂.hom_inv_id]
      _ = (e₁.inv.comp e₂.hom).comp e₂.inv := (CSystemHom.comp_assoc _ _ _).symm
      _ = (e₁.inv.comp e₁.hom).comp e₂.inv := by rw [h]
      _ = (CSystemHom.id DD).comp e₂.inv := by rw [e₁.inv_hom_id]
      _ = e₂.inv := CSystemHom.id_comp e₂.inv
  cases e₁
  cases e₂
  cases h
  cases hinv
  rfl

/-- The inverse of a C-system isomorphism. -/
@[expose]
def symm (e : CSystemIso CC DD) : CSystemIso DD CC where
  hom := e.inv
  inv := e.hom
  hom_inv_id := e.inv_hom_id
  inv_hom_id := e.hom_inv_id

/-- Composition of C-system isomorphisms in diagrammatic order. -/
@[expose]
def trans (e₁ : CSystemIso CC DD) (e₂ : CSystemIso DD EE) : CSystemIso CC EE where
  hom := e₁.hom.comp e₂.hom
  inv := e₂.inv.comp e₁.inv
  hom_inv_id := by
    rw [CSystemHom.comp_assoc, ← CSystemHom.comp_assoc e₂.hom, e₂.hom_inv_id,
      CSystemHom.id_comp, e₁.hom_inv_id]
  inv_hom_id := by
    rw [CSystemHom.comp_assoc, ← CSystemHom.comp_assoc e₁.inv, e₁.inv_hom_id,
      CSystemHom.id_comp, e₂.inv_hom_id]

/-- Associativity of `CSystemIso.trans`. -/
lemma trans_assoc {FF : Type u₄} [Category.{v₄} FF] [CSystemCat FF]
    (e₁ : CSystemIso CC DD) (e₂ : CSystemIso DD EE) (e₃ : CSystemIso EE FF) :
    (e₁.trans e₂).trans e₃ = e₁.trans (e₂.trans e₃) := by ext1; rfl

/-- The underlying categorical equivalence induced by a C-system isomorphism. -/
@[expose]
def toEquivalence (e : CSystemIso CC DD) : CC ≌ DD where
  functor := e.hom.toFunctor
  inverse := e.inv.toFunctor
  unitIso := eqToIso (by rw [← CSystemHom.comp_toFunctor, e.hom_inv_id, CSystemHom.id_toFunctor])
  counitIso := eqToIso (by rw [← CSystemHom.comp_toFunctor, e.inv_hom_id, CSystemHom.id_toFunctor])
  functor_unitIso_comp X := by
    simp only [eqToIso.hom, eqToHom_app, eqToHom_map, eqToHom_trans, eqToHom_refl]

/-- The forward homomorphism of `CSystemIso.refl CC` is `CSystemHom.id CC`. -/
@[simp]
lemma refl_hom : (CSystemIso.refl CC).hom = CSystemHom.id CC := rfl

/-- The inverse homomorphism of `CSystemIso.refl CC` is `CSystemHom.id CC`. -/
@[simp]
lemma refl_inv : (CSystemIso.refl CC).inv = CSystemHom.id CC := rfl

/-- The forward homomorphism of `e.symm` is `e.inv`. -/
@[simp]
lemma symm_hom (e : CSystemIso CC DD) : e.symm.hom = e.inv := rfl

/-- The inverse homomorphism of `e.symm` is `e.hom`. -/
@[simp]
lemma symm_inv (e : CSystemIso CC DD) : e.symm.inv = e.hom := rfl

/-- Taking the inverse of a C-system isomorphism twice is the identity. -/
@[simp]
lemma symm_symm (e : CSystemIso CC DD) : e.symm.symm = e := rfl

/-- The forward homomorphism of `e₁.trans e₂` is `e₁.hom.comp e₂.hom`. -/
@[simp]
lemma trans_hom (e₁ : CSystemIso CC DD) (e₂ : CSystemIso DD EE) :
    (e₁.trans e₂).hom = e₁.hom.comp e₂.hom := rfl

/-- The inverse homomorphism of `e₁.trans e₂` is `e₂.inv.comp e₁.inv`. -/
@[simp]
lemma trans_inv (e₁ : CSystemIso CC DD) (e₂ : CSystemIso DD EE) :
    (e₁.trans e₂).inv = e₂.inv.comp e₁.inv := rfl

/-- Left identity law for `CSystemIso.trans`. -/
@[simp]
lemma refl_trans (e : CSystemIso CC DD) : (CSystemIso.refl CC).trans e = e := by ext1; rfl

/-- Right identity law for `CSystemIso.trans`. -/
@[simp]
lemma trans_refl (e : CSystemIso CC DD) : e.trans (CSystemIso.refl DD) = e := by ext1; rfl

/-- Composing `e.symm` with `e` yields `CSystemIso.refl DD`. -/
@[simp]
lemma symm_trans_self (e : CSystemIso CC DD) : e.symm.trans e = CSystemIso.refl DD := by
  ext1; exact e.inv_hom_id

/-- Composing `e` with `e.symm` yields `CSystemIso.refl CC`. -/
@[simp]
lemma self_trans_symm (e : CSystemIso CC DD) : e.trans e.symm = CSystemIso.refl CC := by
  ext1; exact e.hom_inv_id

/-- The forward functor of `e.toEquivalence` is `e.hom.toFunctor`. -/
@[simp]
lemma toEquivalence_functor (e : CSystemIso CC DD) :
    e.toEquivalence.functor = e.hom.toFunctor := rfl

/-- The inverse functor of `e.toEquivalence` is `e.inv.toFunctor`. -/
@[simp]
lemma toEquivalence_inverse (e : CSystemIso CC DD) :
    e.toEquivalence.inverse = e.inv.toFunctor := rfl

end CSystemIso

end Homomorphisms

end PaperLib.CategoryTheory
