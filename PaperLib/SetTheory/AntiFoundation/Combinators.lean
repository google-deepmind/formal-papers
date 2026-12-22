module

public import PaperLib.ModelTheory.Arithmetic.PeanoTheory
public import PaperLib.SetTheory.AntiFoundation.ZFCMinus

/-!
# Internal Relations, Bijections, Class Relativization, and Uniform Definability Combinators

Extends `PaperLib.SetTheory.AntiFoundation.ZFCMinus` with:
1. **Internal relations, bijections, and foundation-free fresh elements**: `isMapInto_ext`,
   `IsReflOnRel`, `IsSymmOnRel`, `IsTransOnRel`, `IsEquivOnRel`, `IsInjOn`, `IsSurjOnto`,
   `IsBijInto`, Separation-built inverse `invFn` (`exists_inv_isBijInto`), and Russell's
   foundation-free `freshElem` (`freshElem_not_setMem`).
2. **Syntactic `BoundedFormula` combinators**: `letExistsB`, `substFormula1`, `letCoordB`,
   `isInterSetB`, `isSdiffSetB`, `isFreshElemB`, `isCartProdB`, `isRelOnB`, `isReflOnRelB`,
   `isSymmOnRelB`, `isTransOnRelB`, `isEquivOnRelB`, `isInjOnB`, `isSurjOntoB`, `isBijIntoB`.
3. **Syntactic class relativization**: `BoundedFormula.relativizeSet`, `Formula.relativizeSentence`,
   `classSetStructure`, `BoundedFormula.realize_relativizeSet`, and
   `Formula.realize_relativizeSentence_iff`.
4. **Extended `UniformFODef` combinators**: `relabel`, `of_eq`, `of_mem`, `or`, `iff`, `bdEx`,
   `bdAll`, `eq_emptySet`–`eq_cartProd`, `isFn`–`isBijInto`, `isSubset`, `mem_kuratowskiPair`,
   `letUnique₁`, and `relativize`.
5. **Concrete witnesses on `ZFSet`**: positive and negative checks on `ZFSet.model_zfcMinusTheory`.

## Main declarations

* `FirstOrder.Language.isFn_iff`, `isMapInto_iff`, `isRelOn_iff`,
  `fnApp_eq_empty_of_not_exists`, `isMapInto_ext`, `IsEquivOnRel`, `IsBijInto`, `invFn`,
  `exists_inv_isBijInto`, `freshElem`, `freshElem_not_setMem`.
* `FirstOrder.Language.BoundedFormula.isFreshElemB`, `isCartProdB`, `isRelOnB`, `isEquivOnRelB`,
  `isBijIntoB`, `letExistsB`, `substFormula1`, `letCoordB`.
* `FirstOrder.Language.BoundedFormula.relativizeSet`, `Formula.relativizeSentence`,
  `classSetStructure`, `BoundedFormula.realize_relativizeSet`,
  `Formula.realize_relativizeSentence_iff`.
* `FirstOrder.Language.UniformFODef.relabel`, `of_eq`, `of_mem`, `or`, `iff`, `bdEx`, `bdAll`,
  `eq_freshElem`, `eq_cartProd`, `isEquivOnRel`, `isBijInto`, `letUnique₁`, `relativize`.

## References

* Daheng Ju, *A new kind of anti-foundation axioms*, arXiv:2608.21682 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

universe u

open FirstOrder

namespace FirstOrder.Language

open Structure

/-- Realization of atomic membership `bmem i j`. -/
@[simp]
theorem realize_bmem {V : Type u} [Language.set.Structure V] {n : ℕ} (i j : Fin n)
    (v : Empty → V) (xs : Fin n → V) : (bmem i j).Realize v xs ↔ xs i ∈ₛ xs j :=
  (Term.realize_bdMem (Term.var (Sum.inr i)) (Term.var (Sum.inr j)) v xs).trans
    (setMem_iff (xs i) (xs j)).symm

/-- Realization of atomic equality `beq i j`. -/
@[simp]
theorem realize_beq {V : Type u} [Language.set.Structure V] {n : ℕ} (i j : Fin n)
    (v : Empty → V) (xs : Fin n → V) : (beq i j).Realize v xs ↔ xs i = xs j :=
  BoundedFormula.realize_bdEqual (Term.var (Sum.inr i)) (Term.var (Sum.inr j))

/-! ### 1. Internal relations, functions, bijections, and foundation-free fresh elements -/

section InternalRelFn

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)

/-- Characterization of internal functionality `IsFn`. -/
theorem isFn_iff {f : V} : IsFn hV f ↔
      (∀ p : V, p ∈ₛ f → ∃ x y : V, p = kuratowskiPair hV x y) ∧
        ∀ x y₁ y₂ : V,
          kuratowskiPair hV x y₁ ∈ₛ f → kuratowskiPair hV x y₂ ∈ₛ f → y₁ = y₂ := Iff.rfl

/-- Characterization of an internal total map `IsMapInto`. -/
theorem isMapInto_iff {f a b : V} : IsMapInto hV f a b ↔
      (∀ p : V, p ∈ₛ f → ∃ x y : V, x ∈ₛ a ∧ y ∈ₛ b ∧ p = kuratowskiPair hV x y) ∧
        ∀ x : V, x ∈ₛ a → ∃! y : V, kuratowskiPair hV x y ∈ₛ f := Iff.rfl

/-- Characterization of an internal binary relation `IsRelOn`. -/
theorem isRelOn_iff {r a : V} : IsRelOn hV r a ↔
      ∀ p : V, p ∈ₛ r → ∃ x y : V, x ∈ₛ a ∧ y ∈ₛ a ∧ p = kuratowskiPair hV x y := Iff.rfl

/-- Value of `fnApp` off the domain of `f`. -/
theorem fnApp_eq_empty_of_not_exists {f x : V}
    (hx : ¬ ∃ y : V, kuratowskiPair hV x y ∈ₛ f) : fnApp hV f x = emptySet hV := by
  change @dite V (∃ y : V, kuratowskiPair hV x y ∈ₛ f) (Classical.dec _) _ _ = emptySet hV
  split_ifs; rfl

/-- Value of `fnApp` on an ordered pair `(x, y) ∈ f` when `f` is an internal function. -/
theorem fnApp_eq_of_mem {f x y : V} (hf : IsFn hV f) (hmem : kuratowskiPair hV x y ∈ₛ f) :
    fnApp hV f x = y := (fnApp_eq_iff hV hf ⟨y, hmem⟩).mpr hmem

/-- Extensionality for internal maps agreeing pointwise on their common domain `a`. -/
theorem isMapInto_ext {f g a b c : V} (hf : IsMapInto hV f a b) (hg : IsMapInto hV g a c)
    (hfg : ∀ x : V, x ∈ₛ a → fnApp hV f x = fnApp hV g x) : f = g := by
  refine ext_of_model hV fun p ↦ ⟨fun hpf ↦ ?_, fun hpg ↦ ?_⟩
  · obtain ⟨x, y, hx, -, hp⟩ := ((isMapInto_iff hV).mp hf).1 p hpf; subst hp
    rw [← fnApp_eq_of_mem hV (isMapInto_isFn hV hf) hpf, hfg x hx]
    exact (fnApp_mem_of_isMapInto hV hg hx).1
  · obtain ⟨x, y, hx, -, hp⟩ := ((isMapInto_iff hV).mp hg).1 p hpg; subst hp
    rw [← fnApp_eq_of_mem hV (isMapInto_isFn hV hg) hpg, ← hfg x hx]
    exact (fnApp_mem_of_isMapInto hV hf hx).1

/-- Reflexivity of an internal binary relation `r` on `a`. -/
def IsReflOnRel (r a : V) : Prop :=
  IsRelOn hV r a ∧ ∀ x : V, x ∈ₛ a → kuratowskiPair hV x x ∈ₛ r

/-- Characterization of `IsReflOnRel`. -/
theorem isReflOnRel_iff {r a : V} :
    IsReflOnRel hV r a ↔ IsRelOn hV r a ∧ ∀ x : V, x ∈ₛ a → kuratowskiPair hV x x ∈ₛ r := Iff.rfl

/-- Symmetry of an internal binary relation `r` on `a`. -/
def IsSymmOnRel (r a : V) : Prop :=
  IsRelOn hV r a ∧
    ∀ x y : V, x ∈ₛ a → y ∈ₛ a → kuratowskiPair hV x y ∈ₛ r → kuratowskiPair hV y x ∈ₛ r

/-- Characterization of `IsSymmOnRel`. -/
theorem isSymmOnRel_iff {r a : V} : IsSymmOnRel hV r a ↔ IsRelOn hV r a ∧
      ∀ x y : V, x ∈ₛ a → y ∈ₛ a → kuratowskiPair hV x y ∈ₛ r → kuratowskiPair hV y x ∈ₛ r :=
  Iff.rfl

/-- Transitivity of an internal binary relation `r` on `a`. -/
def IsTransOnRel (r a : V) : Prop :=
  IsRelOn hV r a ∧
    ∀ x y z : V, x ∈ₛ a → y ∈ₛ a → z ∈ₛ a →
      kuratowskiPair hV x y ∈ₛ r → kuratowskiPair hV y z ∈ₛ r → kuratowskiPair hV x z ∈ₛ r

/-- Characterization of `IsTransOnRel`. -/
theorem isTransOnRel_iff {r a : V} : IsTransOnRel hV r a ↔ IsRelOn hV r a ∧
      ∀ x y z : V, x ∈ₛ a → y ∈ₛ a → z ∈ₛ a →
        kuratowskiPair hV x y ∈ₛ r → kuratowskiPair hV y z ∈ₛ r → kuratowskiPair hV x z ∈ₛ r :=
  Iff.rfl

/-- Equivalence relation `r` on `a` inside `V ⊨ zfcMinusTheory`. -/
def IsEquivOnRel (r a : V) : Prop :=
  IsReflOnRel hV r a ∧ IsSymmOnRel hV r a ∧ IsTransOnRel hV r a

/-- Characterization of `IsEquivOnRel`. -/
theorem isEquivOnRel_iff {r a : V} :
    IsEquivOnRel hV r a ↔ IsReflOnRel hV r a ∧ IsSymmOnRel hV r a ∧ IsTransOnRel hV r a := Iff.rfl

/-- Underlying `IsRelOn` projection of `IsEquivOnRel`. -/
theorem IsEquivOnRel.isRelOn {hV : V ⊨ zfcMinusTheory} {r a : V}
    (hr : IsEquivOnRel hV r a) : IsRelOn hV r a := hr.1.1

/-- Reflexivity projection of `IsEquivOnRel`. -/
theorem IsEquivOnRel.refl {hV : V ⊨ zfcMinusTheory} {r a x : V}
    (hr : IsEquivOnRel hV r a) (hx : x ∈ₛ a) : kuratowskiPair hV x x ∈ₛ r := hr.1.2 x hx

/-- Symmetry projection of `IsEquivOnRel`. -/
theorem IsEquivOnRel.symm {hV : V ⊨ zfcMinusTheory} {r a x y : V} (hr : IsEquivOnRel hV r a)
    (hxy : kuratowskiPair hV x y ∈ₛ r) : kuratowskiPair hV y x ∈ₛ r := by
  obtain ⟨x', y', hx', hy', heq⟩ := ((isRelOn_iff hV).mp hr.isRelOn) _ hxy
  obtain ⟨hx_eq, hy_eq⟩ := (kuratowskiPair_inj hV).mp heq
  rw [hx_eq, hy_eq] at hxy ⊢; exact hr.2.1.2 x' y' hx' hy' hxy

/-- Transitivity projection of `IsEquivOnRel`. -/
theorem IsEquivOnRel.trans {hV : V ⊨ zfcMinusTheory} {r a x y z : V}
    (hr : IsEquivOnRel hV r a) (hxy : kuratowskiPair hV x y ∈ₛ r)
    (hyz : kuratowskiPair hV y z ∈ₛ r) : kuratowskiPair hV x z ∈ₛ r := by
  obtain ⟨x', y', hx', hy', heq1⟩ := ((isRelOn_iff hV).mp hr.isRelOn) _ hxy
  obtain ⟨hx_eq, hy_eq⟩ := (kuratowskiPair_inj hV).mp heq1
  obtain ⟨y'', z', -, hz', heq2⟩ := ((isRelOn_iff hV).mp hr.isRelOn) _ hyz
  obtain ⟨hy_eq2, hz_eq⟩ := (kuratowskiPair_inj hV).mp heq2
  rw [hx_eq, hy_eq] at hxy; rw [hy_eq2, hz_eq] at hyz; rw [hx_eq, hz_eq]
  exact hr.2.2.2 x' y'' z' hx' (hy_eq2 ▸ hy_eq ▸ hy') hz' (hy_eq2 ▸ hy_eq ▸ hxy) hyz

/-- Injectivity of an internal relation/function `f` on domain `a`. -/
def IsInjOn (f a : V) : Prop :=
  ∀ x₁ x₂ y : V, x₁ ∈ₛ a → x₂ ∈ₛ a →
    kuratowskiPair hV x₁ y ∈ₛ f → kuratowskiPair hV x₂ y ∈ₛ f → x₁ = x₂

/-- Characterization of `IsInjOn`. -/
theorem isInjOn_iff {f a : V} : IsInjOn hV f a ↔
      ∀ x₁ x₂ y : V, x₁ ∈ₛ a → x₂ ∈ₛ a →
        kuratowskiPair hV x₁ y ∈ₛ f → kuratowskiPair hV x₂ y ∈ₛ f → x₁ = x₂ := Iff.rfl

/-- `fnApp` characterization of `IsInjOn` for internal maps. -/
theorem isInjOn_iff_fnApp {f a b : V} (hf : IsMapInto hV f a b) :
    IsInjOn hV f a ↔
      ∀ x₁ x₂ : V, x₁ ∈ₛ a → x₂ ∈ₛ a → fnApp hV f x₁ = fnApp hV f x₂ → x₁ = x₂ :=
  ⟨fun hinj x₁ x₂ hx₁ hx₂ heq ↦ hinj x₁ x₂ (fnApp hV f x₁) hx₁ hx₂
      (fnApp_mem_of_isMapInto hV hf hx₁).1 (heq ▸ (fnApp_mem_of_isMapInto hV hf hx₂).1),
    fun hinj x₁ x₂ _ hx₁ hx₂ h1 h2 ↦ hinj x₁ x₂ hx₁ hx₂
      ((fnApp_eq_of_mem hV (isMapInto_isFn hV hf) h1).trans
        (fnApp_eq_of_mem hV (isMapInto_isFn hV hf) h2).symm)⟩

/-- Surjectivity of `f` from `a` onto `b`. -/
def IsSurjOnto (f a b : V) : Prop :=
  ∀ y : V, y ∈ₛ b → ∃ x : V, x ∈ₛ a ∧ kuratowskiPair hV x y ∈ₛ f

/-- Characterization of `IsSurjOnto`. -/
theorem isSurjOnto_iff {f a b : V} : IsSurjOnto hV f a b ↔
      ∀ y : V, y ∈ₛ b → ∃ x : V, x ∈ₛ a ∧ kuratowskiPair hV x y ∈ₛ f := Iff.rfl

/-- `fnApp` characterization of `IsSurjOnto` for internal maps. -/
theorem isSurjOnto_iff_fnApp {f a b : V} (hf : IsMapInto hV f a b) :
    IsSurjOnto hV f a b ↔ ∀ y : V, y ∈ₛ b → ∃ x : V, x ∈ₛ a ∧ fnApp hV f x = y :=
  ⟨fun hsurj y hy ↦ let ⟨x, hx, hm⟩ := hsurj y hy
      ⟨x, hx, fnApp_eq_of_mem hV (isMapInto_isFn hV hf) hm⟩,
    fun hsurj y hy ↦ let ⟨x, hx, heq⟩ := hsurj y hy
      ⟨x, hx, heq ▸ (fnApp_mem_of_isMapInto hV hf hx).1⟩⟩

/-- Internal bijection `f : a → b` inside `V ⊨ zfcMinusTheory`. -/
def IsBijInto (f a b : V) : Prop := IsMapInto hV f a b ∧ IsInjOn hV f a ∧ IsSurjOnto hV f a b

/-- Characterization of `IsBijInto`. -/
theorem isBijInto_iff {f a b : V} :
    IsBijInto hV f a b ↔ IsMapInto hV f a b ∧ IsInjOn hV f a ∧ IsSurjOnto hV f a b := Iff.rfl

/-- `fnApp` characterization of `IsBijInto`. -/
theorem isBijInto_iff_fnApp {f a b : V} : IsBijInto hV f a b ↔ IsMapInto hV f a b ∧
      (∀ x₁ x₂ : V, x₁ ∈ₛ a → x₂ ∈ₛ a → fnApp hV f x₁ = fnApp hV f x₂ → x₁ = x₂) ∧
      (∀ y : V, y ∈ₛ b → ∃ x : V, x ∈ₛ a ∧ fnApp hV f x = y) :=
  ⟨fun ⟨hmap, hinj, hsurj⟩ ↦
      ⟨hmap, (isInjOn_iff_fnApp hV hmap).mp hinj, (isSurjOnto_iff_fnApp hV hmap).mp hsurj⟩,
    fun ⟨hmap, hinj, hsurj⟩ ↦
      ⟨hmap, (isInjOn_iff_fnApp hV hmap).mpr hinj, (isSurjOnto_iff_fnApp hV hmap).mpr hsurj⟩⟩

/-- Map projection of `IsBijInto`. -/
theorem IsBijInto.isMapInto {hV : V ⊨ zfcMinusTheory} {f a b : V}
    (hf : IsBijInto hV f a b) : IsMapInto hV f a b := hf.1

/-- Injectivity projection of `IsBijInto`. -/
theorem IsBijInto.isInjOn {hV : V ⊨ zfcMinusTheory} {f a b : V}
    (hf : IsBijInto hV f a b) : IsInjOn hV f a := hf.2.1

/-- Surjectivity projection of `IsBijInto`. -/
theorem IsBijInto.isSurjOnto {hV : V ⊨ zfcMinusTheory} {f a b : V}
    (hf : IsBijInto hV f a b) : IsSurjOnto hV f a b := hf.2.2

/-- Inverse internal function `invFn hV f a b ⊆ b × a` via Separation on `cartProd hV b a`. -/
noncomputable def invFn (f a b : V) : V :=
  let φ : Language.set.BoundedFormula Empty 3 :=
    (isPairB (Fin.last 2).castSucc.castSucc (Fin.last 3).castSucc (Fin.last 4) ⊓
      BoundedFormula.isAppliedB (Fin.last 0).castSucc.castSucc.castSucc.castSucc
        (Fin.last 4) (Fin.last 3).castSucc).ex.ex
  sepFormulaSet hV φ ![f] (cartProd hV b a)

/-- Membership characterization for `invFn`. -/
@[simp]
theorem setMem_invFn_iff {f a b p : V} :
    p ∈ₛ invFn hV f a b ↔
      ∃ y x : V, y ∈ₛ b ∧ x ∈ₛ a ∧ p = kuratowskiPair hV y x ∧ kuratowskiPair hV x y ∈ₛ f := by
  dsimp only [invFn]; rw [setMem_sepFormulaSet_iff, setMem_cartProd_iff]
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_isPairB_iff_isKuratowskiPair, BoundedFormula.realize_isAppliedB, Fin.snoc_last,
    Fin.snoc_castSucc, isKuratowskiPair_iff_eq hV]
  refine ⟨?_, fun ⟨y, x, hy, hx, heq, hxy⟩ ↦ heq ▸ ⟨⟨y, x, hy, hx, rfl⟩, y, x, rfl, _, hxy, rfl⟩⟩
  rintro ⟨⟨y, x, hy, hx, rfl⟩, y', x', heq, q, hqf, hqeq⟩
  obtain ⟨hy_eq, hx_eq⟩ := (kuratowskiPair_inj hV).mp heq
  exact ⟨y, x, hy, hx, rfl, by rw [hx_eq, hy_eq, ← hqeq]; exact hqf⟩

/-- Ordered-pair membership characterization for `invFn`. -/
theorem kuratowskiPair_mem_invFn_iff {f a b x y : V} :
    kuratowskiPair hV y x ∈ₛ invFn hV f a b ↔
      y ∈ₛ b ∧ x ∈ₛ a ∧ kuratowskiPair hV x y ∈ₛ f := by
  rw [setMem_invFn_iff]
  refine ⟨?_, fun ⟨hy, hx, hxy⟩ ↦ ⟨y, x, hy, hx, rfl, hxy⟩⟩
  rintro ⟨y', x', hy', hx', heq, hxy⟩
  obtain ⟨hy_eq, hx_eq⟩ := (kuratowskiPair_inj hV).mp heq
  rw [hy_eq, hx_eq]; exact ⟨hy', hx', hxy⟩

/-- The inverse `invFn hV f a b` of a bijection `f : a → b` is a bijection `b → a`. -/
theorem invFn_isBijInto {f a b : V} (hf : IsBijInto hV f a b) :
    IsBijInto hV (invFn hV f a b) b a := by
  refine (isBijInto_iff hV).mpr ⟨(isMapInto_iff hV).mpr ⟨fun p hp ↦ ?_, fun y hy ↦ ?_⟩, ?_, ?_⟩
  · obtain ⟨y, x, hy, hx, rfl, -⟩ := (setMem_invFn_iff hV).mp hp; exact ⟨y, x, hy, hx, rfl⟩
  · obtain ⟨x, hx, hxy⟩ := hf.isSurjOnto y hy
    refine ⟨x, (kuratowskiPair_mem_invFn_iff hV).mpr ⟨hy, hx, hxy⟩, fun x' hx' ↦ ?_⟩
    exact hf.isInjOn x' x y ((kuratowskiPair_mem_invFn_iff hV).mp hx').2.1 hx
      ((kuratowskiPair_mem_invFn_iff hV).mp hx').2.2 hxy
  · intro y₁ y₂ x _ _ h1 h2
    exact (isMapInto_isFn hV hf.isMapInto).2 x y₁ y₂
      ((kuratowskiPair_mem_invFn_iff hV).mp h1).2.2
      ((kuratowskiPair_mem_invFn_iff hV).mp h2).2.2
  · intro x hx; obtain ⟨hmem, hyb⟩ := fnApp_mem_of_isMapInto hV hf.isMapInto hx
    exact ⟨fnApp hV f x, hyb, (kuratowskiPair_mem_invFn_iff hV).mpr ⟨hyb, hx, hmem⟩⟩

/-- Left inverse identity for `invFn` on `IsBijInto`. -/
theorem fnApp_invFn_left {f a b x : V} (hf : IsBijInto hV f a b) (hx : x ∈ₛ a) :
    fnApp hV (invFn hV f a b) (fnApp hV f x) = x :=
  have hmem := fnApp_mem_of_isMapInto hV hf.isMapInto hx
  fnApp_eq_of_mem hV (isMapInto_isFn hV (invFn_isBijInto hV hf).isMapInto)
    ((kuratowskiPair_mem_invFn_iff hV).mpr ⟨hmem.2, hx, hmem.1⟩)

/-- Right inverse identity for `invFn` on `IsBijInto`. -/
theorem fnApp_invFn_right {f a b y : V} (hf : IsBijInto hV f a b) (hy : y ∈ₛ b) :
    fnApp hV f (fnApp hV (invFn hV f a b) y) = y :=
  have hmem := fnApp_mem_of_isMapInto hV (invFn_isBijInto hV hf).isMapInto hy
  fnApp_eq_of_mem hV (isMapInto_isFn hV hf.isMapInto)
    ((kuratowskiPair_mem_invFn_iff hV).mp hmem.1).2.2

/-- Existence of an internal inverse bijection `g : b → a` for any `IsBijInto hV f a b`. -/
theorem exists_inv_isBijInto {f a b : V} (hf : IsBijInto hV f a b) : ∃ g : V, IsBijInto hV g b a ∧
      (∀ x : V, x ∈ₛ a → fnApp hV g (fnApp hV f x) = x) ∧
      (∀ y : V, y ∈ₛ b → fnApp hV f (fnApp hV g y) = y) :=
  ⟨invFn hV f a b, invFn_isBijInto hV hf,
    fun _ hx ↦ fnApp_invFn_left hV hf hx, fun _ hy ↦ fnApp_invFn_right hV hf hy⟩

/-- Russell's foundation-free fresh element `{z ∈ S | ¬ (z ∈ₛ z)}` in `V ⊨ zfcMinusTheory`. -/
noncomputable def freshElem (S : V) : V :=
  sepFormulaSet hV (bmem (Fin.last 1) (Fin.last 1)).not ![] S

/-- Membership characterization for `freshElem hV S`. -/
@[simp]
theorem setMem_freshElem_iff {S z : V} : z ∈ₛ freshElem hV S ↔ z ∈ₛ S ∧ ¬ (z ∈ₛ z) := by
  dsimp only [freshElem]; rw [setMem_sepFormulaSet_iff]
  simp only [BoundedFormula.realize_not, realize_bmem, Fin.snoc_last]

/-- `freshElem hV S` is never an element of `S` (valid without the Axiom of Foundation). -/
theorem freshElem_not_setMem (S : V) : ¬ (freshElem hV S ∈ₛ S) := fun hmem ↦
  let h := (setMem_freshElem_iff hV (S := S) (z := freshElem hV S)).mpr
    ⟨hmem, fun hself ↦ ((setMem_freshElem_iff hV).mp hself).2 hself⟩
  ((setMem_freshElem_iff hV).mp h).2 h

end InternalRelFn

/-! ### 2. Syntactic `BoundedFormula` combinators -/

namespace BoundedFormula

/-- Existential witness binding `∃ z, witness(xs, z) ∧ body(xs, z)`. -/
def letExistsB {n : ℕ} (witness body : Language.set.BoundedFormula Empty (n + 1)) :
    Language.set.BoundedFormula Empty n := (witness ⊓ body).ex

/-- Realization of `letExistsB`. -/
@[simp]
theorem realize_letExistsB {V : Type u} [Language.set.Structure V] {n : ℕ}
    (witness body : Language.set.BoundedFormula Empty (n + 1)) (v : Empty → V) (xs : Fin n → V) :
    (letExistsB witness body).Realize v xs ↔
      ∃ z : V, witness.Realize v (Fin.snoc xs z) ∧ body.Realize v (Fin.snoc xs z) := by
  simp [letExistsB]

/-- Substituting a uniquely characterizing witness formula into `letExistsB`. -/
theorem realize_letExistsB_of_unique {V : Type u} [Language.set.Structure V] {n : ℕ}
    (witness body : Language.set.BoundedFormula Empty (n + 1))
    (f : (Fin n → V) → V) (v : Empty → V) (xs : Fin n → V)
    (hw : ∀ z : V, witness.Realize v (Fin.snoc xs z) ↔ z = f xs) :
    (letExistsB witness body).Realize v xs ↔ body.Realize v (Fin.snoc xs (f xs)) := by
  rw [realize_letExistsB]
  exact ⟨fun ⟨z, hz, hb⟩ ↦ (hw z).mp hz ▸ hb, fun hb ↦ ⟨f xs, (hw (f xs)).mpr rfl, hb⟩⟩

/-- Substitute bound variable `x : Fin n` for the last bound variable `Fin.last n` in `φ`. -/
def substFormula1 {n : ℕ} (φ : Language.set.BoundedFormula Empty (n + 1)) (x : Fin n) :
    Language.set.BoundedFormula Empty n := φ.reindexBound (Fin.snoc id x)

/-- Realization of `substFormula1`. -/
@[simp]
theorem realize_substFormula1 {V : Type u} [Language.set.Structure V] {n : ℕ}
    (φ : Language.set.BoundedFormula Empty (n + 1)) (x : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (substFormula1 φ x).Realize v xs ↔ φ.Realize v (Fin.snoc xs (xs x)) := by
  rw [substFormula1, realize_reindexBound]
  exact iff_of_eq (congrArg (φ.Realize v) (funext fun i ↦
    Fin.lastCases (by simp) (fun _ ↦ by simp) i))

/-- Bind a witness `z` into coordinate `i : Fin n` of `body` via `letExistsB`. -/
def letCoordB {n : ℕ} (i : Fin n) (witness : Language.set.BoundedFormula Empty (n + 1))
    (body : Language.set.BoundedFormula Empty n) : Language.set.BoundedFormula Empty n :=
  letExistsB witness (body.reindexBound (Function.update Fin.castSucc i (Fin.last n)))

/-- Realization of `letCoordB`. -/
@[simp]
theorem realize_letCoordB {V : Type u} [Language.set.Structure V] {n : ℕ} (i : Fin n)
    (witness : Language.set.BoundedFormula Empty (n + 1))
    (body : Language.set.BoundedFormula Empty n) (v : Empty → V) (xs : Fin n → V) :
    (letCoordB i witness body).Realize v xs ↔
      ∃ z : V, witness.Realize v (Fin.snoc xs z) ∧ body.Realize v (Function.update xs i z) := by
  classical
  simp only [letCoordB, realize_letExistsB, realize_reindexBound]
  refine exists_congr fun z ↦ and_congr_right fun _ ↦ iff_of_eq (congrArg (body.Realize v) ?_)
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj, Fin.snoc_castSucc]

/-- Formula asserting `c = a ∩ b`. -/
def isInterSetB {n : ℕ} (c a b : Fin n) : Language.set.BoundedFormula Empty n :=
  ((bmem (Fin.last n) c.castSucc).iff
    (bmem (Fin.last n) a.castSucc ⊓ bmem (Fin.last n) b.castSucc)).all

/-- Realization of `isInterSetB` in `V ⊨ zfcMinusTheory`. -/
@[simp]
theorem realize_isInterSetB {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    {n : ℕ} (c a b : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (isInterSetB c a b).Realize v xs ↔ xs c = interSet hV (xs a) (xs b) := by
  simp only [isInterSetB, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_inf, realize_bmem, Fin.snoc_last, Fin.snoc_castSucc]
  exact ⟨fun h ↦ ext_of_model hV fun z ↦ by simp [h z], fun h z ↦ by simp [h]⟩

/-- Formula asserting `c = a \ b`. -/
def isSdiffSetB {n : ℕ} (c a b : Fin n) : Language.set.BoundedFormula Empty n :=
  ((bmem (Fin.last n) c.castSucc).iff
    (bmem (Fin.last n) a.castSucc ⊓ (bmem (Fin.last n) b.castSucc).not)).all

/-- Realization of `isSdiffSetB` in `V ⊨ zfcMinusTheory`. -/
@[simp]
theorem realize_isSdiffSetB {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    {n : ℕ} (c a b : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (isSdiffSetB c a b).Realize v xs ↔ xs c = sdiffSet hV (xs a) (xs b) := by
  simp only [isSdiffSetB, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_inf, BoundedFormula.realize_not, realize_bmem, Fin.snoc_last,
    Fin.snoc_castSucc]
  exact ⟨fun h ↦ ext_of_model hV fun z ↦ by simp [h z], fun h z ↦ by simp [h]⟩

/-- Formula asserting `r = freshElem hV s`. -/
def isFreshElemB {n : ℕ} (r s : Fin n) : Language.set.BoundedFormula Empty n :=
  ((bmem (Fin.last n) r.castSucc).iff
    (bmem (Fin.last n) s.castSucc ⊓ (bmem (Fin.last n) (Fin.last n)).not)).all

/-- Realization of `isFreshElemB` in `V ⊨ zfcMinusTheory`. -/
@[simp]
theorem realize_isFreshElemB {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    {n : ℕ} (r s : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (isFreshElemB r s).Realize v xs ↔ xs r = freshElem hV (xs s) := by
  simp only [isFreshElemB, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_inf, BoundedFormula.realize_not, realize_bmem, Fin.snoc_last,
    Fin.snoc_castSucc]
  exact ⟨fun h ↦ ext_of_model hV fun z ↦ by simp [h z], fun h z ↦ by simp [h]⟩

/-- Formula asserting `p = cartProd hV a b`. -/
def isCartProdB {n : ℕ} (p a b : Fin n) : Language.set.BoundedFormula Empty n :=
  ((bmem (Fin.last n) p.castSucc).iff (bdExB a.castSucc (bdExB b.castSucc.castSucc
    (isPairB (Fin.last n).castSucc.castSucc (Fin.last (n + 1)).castSucc (Fin.last (n + 2)))))).all

/-- Realization of `isCartProdB` in `V ⊨ zfcMinusTheory`. -/
@[simp]
theorem realize_isCartProdB {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    {n : ℕ} (p a b : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (isCartProdB p a b).Realize v xs ↔ xs p = cartProd hV (xs a) (xs b) := by
  simp only [isCartProdB, BoundedFormula.realize_all, BoundedFormula.realize_iff, realize_bmem,
    realize_bdExB, realize_isPairB_iff_isKuratowskiPair, Fin.snoc_last, Fin.snoc_castSucc,
    isKuratowskiPair_iff_eq hV]
  refine ⟨fun h ↦ ext_of_model hV fun q ↦ (h q).trans ?_, fun h q ↦ ?_⟩
  · rw [setMem_cartProd_iff]
    exact ⟨fun ⟨x, hx, y, hy, e⟩ ↦ ⟨x, y, hx, hy, e⟩, fun ⟨x, y, hx, hy, e⟩ ↦ ⟨x, hx, y, hy, e⟩⟩
  · rw [h, setMem_cartProd_iff]
    exact ⟨fun ⟨x, y, hx, hy, e⟩ ↦ ⟨x, hx, y, hy, e⟩, fun ⟨x, hx, y, hy, e⟩ ↦ ⟨x, y, hx, hy, e⟩⟩

/-- Formula asserting `IsRelOn hV r a`. -/
def isRelOnB {n : ℕ} (r a : Fin n) : Language.set.BoundedFormula Empty n :=
  bdAllB r (bdExB a.castSucc (bdExB a.castSucc.castSucc
    (isPairB (Fin.last n).castSucc.castSucc (Fin.last (n + 1)).castSucc (Fin.last (n + 2)))))

/-- Realization of `isRelOnB` in `V ⊨ zfcMinusTheory`. -/
@[simp]
theorem realize_isRelOnB {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    {n : ℕ} (r a : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (isRelOnB r a).Realize v xs ↔ IsRelOn hV (xs r) (xs a) := by
  simp only [isRelOnB, realize_bdAllB, realize_bdExB, realize_isPairB_iff_isKuratowskiPair,
    Fin.snoc_last, Fin.snoc_castSucc, isKuratowskiPair_iff_eq hV, isRelOn_iff hV]
  exact ⟨fun h p hp ↦ let ⟨x, hx, y, hy, heq⟩ := h p hp; ⟨x, y, hx, hy, heq⟩,
    fun h p hp ↦ let ⟨x, y, hx, hy, heq⟩ := h p hp; ⟨x, hx, y, hy, heq⟩⟩

/-- Formula asserting `IsReflOnRel hV r a`. -/
def isReflOnRelB {n : ℕ} (r a : Fin n) : Language.set.BoundedFormula Empty n :=
  isRelOnB r a ⊓ bdAllB a (isAppliedB r.castSucc (Fin.last n) (Fin.last n))

/-- Realization of `isReflOnRelB` in `V ⊨ zfcMinusTheory`. -/
@[simp]
theorem realize_isReflOnRelB {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    {n : ℕ} (r a : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (isReflOnRelB r a).Realize v xs ↔ IsReflOnRel hV (xs r) (xs a) := by
  simp only [isReflOnRelB, BoundedFormula.realize_inf, realize_isRelOnB hV, realize_bdAllB,
    realize_isAppliedB, Fin.snoc_last, Fin.snoc_castSucc, isKuratowskiPair_iff_eq hV,
    isReflOnRel_iff hV]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun x hx ↦ let ⟨_, hp, heq⟩ := h2 x hx; heq ▸ hp⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun x hx ↦ ⟨_, h2 x hx, rfl⟩⟩⟩

/-- Formula asserting `IsSymmOnRel hV r a`. -/
def isSymmOnRelB {n : ℕ} (r a : Fin n) : Language.set.BoundedFormula Empty n :=
  isRelOnB r a ⊓ bdAllB a (bdAllB a.castSucc
    (isAppliedB r.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n + 1)) ⟹
      isAppliedB r.castSucc.castSucc (Fin.last (n + 1)) (Fin.last n).castSucc))

/-- Realization of `isSymmOnRelB` in `V ⊨ zfcMinusTheory`. -/
@[simp]
theorem realize_isSymmOnRelB {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    {n : ℕ} (r a : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (isSymmOnRelB r a).Realize v xs ↔ IsSymmOnRel hV (xs r) (xs a) := by
  simp only [isSymmOnRelB, BoundedFormula.realize_inf, realize_isRelOnB hV, realize_bdAllB,
    BoundedFormula.realize_imp, realize_isAppliedB, Fin.snoc_last, Fin.snoc_castSucc,
    isKuratowskiPair_iff_eq hV, isSymmOnRel_iff hV]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun x y hx hy hxy ↦
      let ⟨_, hp, heq⟩ := h2 x hx y hy ⟨_, hxy, rfl⟩; heq ▸ hp⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun x hx y hy ⟨_, hp, heq⟩ ↦ ⟨_, h2 x y hx hy (heq ▸ hp), rfl⟩⟩⟩

/-- Formula asserting `IsTransOnRel hV r a`. -/
def isTransOnRelB {n : ℕ} (r a : Fin n) : Language.set.BoundedFormula Empty n :=
  isRelOnB r a ⊓ bdAllB a (bdAllB a.castSucc (bdAllB a.castSucc.castSucc
    (isAppliedB r.castSucc.castSucc.castSucc (Fin.last n).castSucc.castSucc
        (Fin.last (n + 1)).castSucc ⟹
      isAppliedB r.castSucc.castSucc.castSucc (Fin.last (n + 1)).castSucc (Fin.last (n + 2)) ⟹
      isAppliedB r.castSucc.castSucc.castSucc (Fin.last n).castSucc.castSucc (Fin.last (n + 2)))))

/-- Realization of `isTransOnRelB` in `V ⊨ zfcMinusTheory`. -/
@[simp]
theorem realize_isTransOnRelB {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    {n : ℕ} (r a : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (isTransOnRelB r a).Realize v xs ↔ IsTransOnRel hV (xs r) (xs a) := by
  simp only [isTransOnRelB, BoundedFormula.realize_inf, realize_isRelOnB hV, realize_bdAllB,
    BoundedFormula.realize_imp, realize_isAppliedB, Fin.snoc_last, Fin.snoc_castSucc,
    isKuratowskiPair_iff_eq hV, isTransOnRel_iff hV]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun x y z hx hy hz hxy hyz ↦
      let ⟨_, hp, heq⟩ := h2 x hx y hy z hz ⟨_, hxy, rfl⟩ ⟨_, hyz, rfl⟩; heq ▸ hp⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun x hx y hy z hz ⟨_, hp1, heq1⟩ ⟨_, hp2, heq2⟩ ↦
      ⟨_, h2 x y z hx hy hz (heq1 ▸ hp1) (heq2 ▸ hp2), rfl⟩⟩⟩

/-- Formula asserting `IsEquivOnRel hV r a`. -/
def isEquivOnRelB {n : ℕ} (r a : Fin n) : Language.set.BoundedFormula Empty n :=
  isReflOnRelB r a ⊓ isSymmOnRelB r a ⊓ isTransOnRelB r a

/-- Realization of `isEquivOnRelB` in `V ⊨ zfcMinusTheory`. -/
@[simp]
theorem realize_isEquivOnRelB {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    {n : ℕ} (r a : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (isEquivOnRelB r a).Realize v xs ↔ IsEquivOnRel hV (xs r) (xs a) := by
  simp only [isEquivOnRelB, BoundedFormula.realize_inf, realize_isReflOnRelB hV,
    realize_isSymmOnRelB hV, realize_isTransOnRelB hV, isEquivOnRel_iff hV, and_assoc]

/-- Formula asserting `IsInjOn hV f a`. -/
def isInjOnB {n : ℕ} (f a : Fin n) : Language.set.BoundedFormula Empty n :=
  bdAllB a (bdAllB a.castSucc
    ((isAppliedB f.castSucc.castSucc.castSucc (Fin.last n).castSucc.castSucc (Fin.last (n + 2)) ⟹
      isAppliedB f.castSucc.castSucc.castSucc (Fin.last (n + 1)).castSucc (Fin.last (n + 2)) ⟹
      beq (Fin.last n).castSucc.castSucc (Fin.last (n + 1)).castSucc).all))

/-- Realization of `isInjOnB` in `V ⊨ zfcMinusTheory`. -/
@[simp]
theorem realize_isInjOnB {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    {n : ℕ} (f a : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (isInjOnB f a).Realize v xs ↔ IsInjOn hV (xs f) (xs a) := by
  simp only [isInjOnB, realize_bdAllB, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    realize_isAppliedB, realize_beq, Fin.snoc_last, Fin.snoc_castSucc,
    isKuratowskiPair_iff_eq hV, isInjOn_iff hV]
  exact ⟨fun h x₁ x₂ y hx₁ hx₂ h1 h2 ↦ h x₁ hx₁ x₂ hx₂ y ⟨_, h1, rfl⟩ ⟨_, h2, rfl⟩,
    fun h x₁ hx₁ x₂ hx₂ y ⟨_, hp1, heq1⟩ ⟨_, hp2, heq2⟩ ↦
      h x₁ x₂ y hx₁ hx₂ (heq1 ▸ hp1) (heq2 ▸ hp2)⟩

/-- Formula asserting `IsSurjOnto hV f a b`. -/
def isSurjOntoB {n : ℕ} (f a b : Fin n) : Language.set.BoundedFormula Empty n :=
  bdAllB b (bdExB a.castSucc
    (isAppliedB f.castSucc.castSucc (Fin.last (n + 1)) (Fin.last n).castSucc))

/-- Realization of `isSurjOntoB` in `V ⊨ zfcMinusTheory`. -/
@[simp]
theorem realize_isSurjOntoB {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    {n : ℕ} (f a b : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (isSurjOntoB f a b).Realize v xs ↔ IsSurjOnto hV (xs f) (xs a) (xs b) := by
  simp only [isSurjOntoB, realize_bdAllB, realize_bdExB, realize_isAppliedB, Fin.snoc_last,
    Fin.snoc_castSucc, isKuratowskiPair_iff_eq hV, isSurjOnto_iff hV]
  exact ⟨fun h y hy ↦ let ⟨x, hx, _, hp, heq⟩ := h y hy; ⟨x, hx, heq ▸ hp⟩,
    fun h y hy ↦ let ⟨x, hx, hxy⟩ := h y hy; ⟨x, hx, _, hxy, rfl⟩⟩

/-- Formula asserting `IsBijInto hV f a b`. -/
def isBijIntoB {n : ℕ} (f a b : Fin n) : Language.set.BoundedFormula Empty n :=
  isMapIntoB f a b ⊓ isInjOnB f a ⊓ isSurjOntoB f a b

/-- Realization of `isBijIntoB` in `V ⊨ zfcMinusTheory`. -/
@[simp]
theorem realize_isBijIntoB {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    {n : ℕ} (f a b : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (isBijIntoB f a b).Realize v xs ↔ IsBijInto hV (xs f) (xs a) (xs b) := by
  simp only [isBijIntoB, BoundedFormula.realize_inf, realize_isMapIntoB hV,
    realize_isInjOnB hV, realize_isSurjOntoB hV, isBijInto_iff hV, and_assoc]

end BoundedFormula

/-! ### 3. Syntactic class relativization -/

/-- The $\mathcal{L}_\in$-structure on `{x : V // dom.Realize Empty.elim ![x]}` whose
membership relation is interpreted by `mem : Language.set.BoundedFormula Empty 2`. -/
@[instance_reducible]
def classSetStructure (V : Type u) [Language.set.Structure V]
    (dom : Language.set.BoundedFormula Empty 1)
    (mem : Language.set.BoundedFormula Empty 2) :
    Language.set.Structure {x : V // dom.Realize Empty.elim ![x]} :=
  setStructureOfRel (fun a b ↦ mem.Realize Empty.elim ![a.val, b.val])

private lemma realize_setTerm_subtype {V : Type u} [Language.set.Structure V]
    {P : V → Prop} [Language.set.Structure {x : V // P x}] {α : Type*}
    (t : Language.set.Term α) (v : α → {x : V // P x}) :
    (t.realize v).val = t.realize (Subtype.val ∘ v) := by
  cases t with | var _ => rfl | func f _ => exact isEmptyElim f

private lemma realize_rel_mem_classSet {V : Type u} [Language.set.Structure V]
    (dom : Language.set.BoundedFormula Empty 1)
    (mem : Language.set.BoundedFormula Empty 2) {n : ℕ}
    (ts : Fin 2 → Language.set.Term (Empty ⊕ Fin n))
    (xs : Fin n → {x : V // dom.Realize Empty.elim ![x]}) :
    @BoundedFormula.Realize Language.set _ (classSetStructure V dom mem) _ n
        (BoundedFormula.rel (L := Language.set) memSymb ts) Empty.elim xs ↔
      mem.Realize Empty.elim
        ![(@Term.realize Language.set _ (classSetStructure V dom mem) _
            (Sum.elim Empty.elim xs) (ts 0)).val,
          (@Term.realize Language.set _ (classSetStructure V dom mem) _
            (Sum.elim Empty.elim xs) (ts 1)).val] := by
  let _ := classSetStructure V dom mem
  have hvec : (fun i : Fin 2 ↦ (ts i).realize (Sum.elim Empty.elim xs)) =
      ![(ts 0).realize (Sum.elim Empty.elim xs), (ts 1).realize (Sum.elim Empty.elim xs)] := by
    funext i; fin_cases i <;> rfl
  change RelMap (L := Language.set) memSymb _ ↔ _; rw [hvec]
  exact relMap_memSymb_setStructureOfRel
    (fun (a b : {x : V // dom.Realize Empty.elim ![x]}) ↦ mem.Realize Empty.elim ![a.val, b.val]) _

namespace BoundedFormula

/-- Syntactic relativization of a bounded $\mathcal{L}_\in$-formula to domain predicate `dom`
and binary membership predicate `mem`. -/
def relativizeSet (dom : Language.set.BoundedFormula Empty 1)
    (mem : Language.set.BoundedFormula Empty 2) :
    ∀ {n : ℕ}, Language.set.BoundedFormula Empty n → Language.set.BoundedFormula Empty n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal t₁ t₂
  | _, .rel .mem ts => mem.substBound (fun i : Fin 2 ↦ ts i)
  | _, .imp φ₁ φ₂ => relativizeSet dom mem φ₁ ⟹ relativizeSet dom mem φ₂
  | _, .all φ => ((plug1 dom (Fin.last _)).imp (relativizeSet dom mem φ)).all

/-- Semantic correctness of `BoundedFormula.relativizeSet` with respect to `classSetStructure`. -/
@[simp]
theorem realize_relativizeSet {V : Type u} [Language.set.Structure V]
    (dom : Language.set.BoundedFormula Empty 1)
    (mem : Language.set.BoundedFormula Empty 2)
    {n : ℕ} (φ : Language.set.BoundedFormula Empty n) (v : Empty → V)
    (xs : Fin n → {x : V // dom.Realize Empty.elim ![x]}) :
    (relativizeSet dom mem φ).Realize v (Subtype.val ∘ xs) ↔
      @BoundedFormula.Realize Language.set _ (classSetStructure V dom mem) _ n φ
        Empty.elim xs := by
  let _ := classSetStructure V dom mem
  have hv : v = Empty.elim := Subsingleton.elim _ _; subst hv
  have hs : ∀ {k} (ys : Fin k → {x : V // dom.Realize Empty.elim ![x]}),
      Sum.elim (Empty.elim : Empty → V) (Subtype.val ∘ ys) = Subtype.val ∘ Sum.elim Empty.elim ys :=
    fun ys ↦ by ext x; cases x with | inl e => exact Empty.elim e | inr _ => rfl
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp only [relativizeSet, BoundedFormula.Realize, Subtype.ext_iff]
    rw [realize_setTerm_subtype, realize_setTerm_subtype, hs]
  | @rel _ _ R ts =>
    cases R; rw [relativizeSet, realize_substBound]
    have hvec : (fun i : Fin 2 ↦ (ts i).realize (Sum.elim Empty.elim (Subtype.val ∘ xs))) =
        ![((ts 0).realize (Sum.elim Empty.elim xs)).val,
          ((ts 1).realize (Sum.elim Empty.elim xs)).val] := by
      funext i; rw [hs, ← realize_setTerm_subtype]; fin_cases i <;> rfl
    rw [hvec]; exact (realize_rel_mem_classSet dom mem ts xs).symm
  | imp _ _ ih₁ ih₂ => simp only [relativizeSet, BoundedFormula.realize_imp, ih₁, ih₂]
  | all _ ih =>
    simp only [relativizeSet, BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_plug1,
      Fin.snoc_last]
    refine ⟨fun h a ↦ (ih (Fin.snoc xs a)).mp ?_, fun h a ha ↦ ?_⟩
    · have ha := h a.val a.property; rwa [← Fin.comp_snoc] at ha
    · have h' := (ih (Fin.snoc xs ⟨a, ha⟩)).mpr (h ⟨a, ha⟩); rwa [Fin.comp_snoc] at h'

end BoundedFormula

namespace Formula

/-- Syntactic relativization of an $\mathcal{L}_\in$-sentence to `(dom, mem)`. -/
def relativizeSentence (dom : Language.set.BoundedFormula Empty 1)
    (mem : Language.set.BoundedFormula Empty 2) (σ : Language.set.Sentence) :
    Language.set.Sentence := BoundedFormula.relativizeSet dom mem σ

/-- A sentence `σ` holds in `classSetStructure V dom mem` iff `relativizeSentence dom mem σ`
holds in `V`. -/
@[simp]
theorem realize_relativizeSentence_iff {V : Type u} [Language.set.Structure V]
    (dom : Language.set.BoundedFormula Empty 1)
    (mem : Language.set.BoundedFormula Empty 2) (σ : Language.set.Sentence) :
    (V ⊨ relativizeSentence dom mem σ) ↔
      @Sentence.Realize Language.set {x : V // dom.Realize Empty.elim ![x]}
        (classSetStructure V dom mem) σ := by
  have h0 := BoundedFormula.realize_relativizeSet (V := V) dom mem σ Empty.elim Fin.elim0
  have h1 : (V ⊨ relativizeSentence dom mem σ) = (BoundedFormula.relativizeSet dom mem σ).Realize
      Empty.elim (Subtype.val ∘ (Fin.elim0 : Fin 0 → {x : V // dom.Realize Empty.elim ![x]})) := by
    simp only [Sentence.Realize, Formula.Realize, relativizeSentence]
    exact congr (congrArg _ (Subsingleton.elim _ _)) (Subsingleton.elim _ _)
  have h2 : @Sentence.Realize Language.set {x : V // dom.Realize Empty.elim ![x]}
      (classSetStructure V dom mem) σ = @BoundedFormula.Realize Language.set _
      (classSetStructure V dom mem) _ 0 σ Empty.elim Fin.elim0 := by
    simp only [Sentence.Realize, Formula.Realize]
    exact congr (congrArg _ (Subsingleton.elim _ _)) (Subsingleton.elim _ _)
  exact (Eq.to_iff h1).trans (h0.trans (Eq.to_iff h2).symm)

end Formula

/-! ### 4. Extended `UniformFODef` combinators -/

namespace UniformFODef

private lemma uniform_of_ext {n : ℕ} (φ : Language.set.BoundedFormula Empty n)
    (F : ∀ (V : Type u) [Language.set.Structure V], (V ⊨ zfcMinusTheory) → (Fin n → V) → V)
    (i : Fin n)
    (h : ∀ (V : Type u) [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory) (xs : Fin n → V),
      φ.Realize Empty.elim xs ↔ ∀ z : V, z ∈ₛ xs i ↔ z ∈ₛ F V hV xs) :
    UniformFODef (fun V _ hV xs ↦ xs i = F V hV xs) :=
  ⟨φ, fun V _ hV xs ↦ (h V hV xs).trans
    ⟨fun hmem ↦ ext_of_model hV hmem, fun heq z ↦ by rw [heq]⟩⟩

/-- Reindex free bound-variable slots of a `UniformFODef` predicate along `f : Fin m → Fin n`. -/
theorem relabel {m n : ℕ} (f : Fin m → Fin n)
    {P : ∀ (V : Type u) [Language.set.Structure V], (V ⊨ zfcMinusTheory) → (Fin m → V) → Prop}
    (hP : UniformFODef P) : UniformFODef (fun V _ hV xs ↦ P V hV (xs ∘ f)) :=
  let ⟨φ, hφ⟩ := hP
  ⟨φ.reindexBound f, fun V _ hV xs ↦ (BoundedFormula.realize_reindexBound f φ Empty.elim xs).trans
    (hφ V hV (xs ∘ f))⟩

/-- Equality between two bound variables is `UniformFODef`. -/
theorem of_eq {n : ℕ} (i j : Fin n) :
    UniformFODef (fun V _ (_ : V ⊨ zfcMinusTheory) (xs : Fin n → V) ↦ xs i = xs j) :=
  ⟨beq i j, fun _ _ _ _ ↦ realize_beq i j _ _⟩

/-- Membership between two bound variables is `UniformFODef`. -/
theorem of_mem {n : ℕ} (i j : Fin n) :
    UniformFODef (fun V _ (_ : V ⊨ zfcMinusTheory) (xs : Fin n → V) ↦ xs i ∈ₛ xs j) :=
  ⟨bmem i j, fun _ _ _ _ ↦ realize_bmem i j _ _⟩

/-- Disjunction closure for `UniformFODef`. -/
theorem or {n : ℕ}
    {P Q : ∀ (V : Type u) [Language.set.Structure V], (V ⊨ zfcMinusTheory) → (Fin n → V) → Prop}
    (hP : UniformFODef P) (hQ : UniformFODef Q) :
    UniformFODef (fun V _ hV xs ↦ P V hV xs ∨ Q V hV xs) :=
  let ⟨φ, hφ⟩ := hP; let ⟨ψ, hψ⟩ := hQ
  ⟨φ ⊔ ψ, fun V _ hV xs ↦ by simpa using or_congr (hφ V hV xs) (hψ V hV xs)⟩

/-- Bi-implication closure for `UniformFODef`. -/
theorem iff {n : ℕ}
    {P Q : ∀ (V : Type u) [Language.set.Structure V], (V ⊨ zfcMinusTheory) → (Fin n → V) → Prop}
    (hP : UniformFODef P) (hQ : UniformFODef Q) :
    UniformFODef (fun V _ hV xs ↦ P V hV xs ↔ Q V hV xs) :=
  let ⟨φ, hφ⟩ := hP; let ⟨ψ, hψ⟩ := hQ
  ⟨φ.iff ψ, fun V _ hV xs ↦ by simpa using iff_congr (hφ V hV xs) (hψ V hV xs)⟩

/-- Bounded existential closure for `UniformFODef`. -/
theorem bdEx {n : ℕ} (i : Fin n)
    {P : ∀ (V : Type u) [Language.set.Structure V],
      (V ⊨ zfcMinusTheory) → (Fin (n + 1) → V) → Prop} (hP : UniformFODef P) :
    UniformFODef (fun V _ hV xs ↦ ∃ z : V, z ∈ₛ xs i ∧ P V hV (Fin.snoc xs z)) :=
  ((of_mem (Fin.last n) i.castSucc).and hP).ex.congr fun _ _ _ _ ↦ by simp

/-- Bounded universal closure for `UniformFODef`. -/
theorem bdAll {n : ℕ} (i : Fin n)
    {P : ∀ (V : Type u) [Language.set.Structure V],
      (V ⊨ zfcMinusTheory) → (Fin (n + 1) → V) → Prop} (hP : UniformFODef P) :
    UniformFODef (fun V _ hV xs ↦ ∀ z : V, z ∈ₛ xs i → P V hV (Fin.snoc xs z)) :=
  ((of_mem (Fin.last n) i.castSucc).imp hP).all.congr fun _ _ _ _ ↦ by simp

section
open BoundedFormula

/-- `xs i = emptySet hV` is `UniformFODef`. -/
theorem eq_emptySet {n : ℕ} (i : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ xs i = emptySet hV) :=
  uniform_of_ext (isEmptyB i) (fun _ _ hV _ ↦ emptySet hV) i
    fun _ _ hV _ ↦ by simp [not_setMem_emptySet hV]

/-- `xs p = pairSet hV (xs a) (xs b)` is `UniformFODef`. -/
theorem eq_pairSet {n : ℕ} (p a b : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ xs p = pairSet hV (xs a) (xs b)) :=
  uniform_of_ext (isPairSetB p a b) (fun _ _ hV xs ↦ pairSet hV (xs a) (xs b)) p
    fun _ _ _ _ ↦ by simp

/-- `xs s = singletonSet hV (xs a)` is `UniformFODef`. -/
theorem eq_singletonSet {n : ℕ} (s a : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ xs s = singletonSet hV (xs a)) :=
  (eq_pairSet s a a).congr fun _ _ _ _ ↦ Iff.rfl

/-- `xs s = succSet hV (xs x)` is `UniformFODef`. -/
theorem eq_succSet {n : ℕ} (s x : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ xs s = succSet hV (xs x)) :=
  uniform_of_ext (isSuccB s x) (fun _ _ hV xs ↦ succSet hV (xs x)) s fun _ _ _ _ ↦ by simp

/-- `xs u = sUnionSet hV (xs x)` is `UniformFODef`. -/
theorem eq_sUnionSet {n : ℕ} (u x : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ xs u = sUnionSet hV (xs x)) :=
  uniform_of_ext (isSUnionB u x) (fun _ _ hV xs ↦ sUnionSet hV (xs x)) u fun _ _ _ _ ↦ by simp

/-- `xs u = unionSet hV (xs a) (xs b)` is `UniformFODef`. -/
theorem eq_unionSet {n : ℕ} (u a b : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ xs u = unionSet hV (xs a) (xs b)) :=
  uniform_of_ext (isUnionB u a b) (fun _ _ hV xs ↦ unionSet hV (xs a) (xs b)) u
    fun _ _ _ _ ↦ by simp

/-- `xs p = powersetSet hV (xs x)` is `UniformFODef`. -/
theorem eq_powersetSet {n : ℕ} (p x : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ xs p = powersetSet hV (xs x)) :=
  uniform_of_ext (isPowersetB p x) (fun _ _ hV xs ↦ powersetSet hV (xs x)) p
    fun _ _ _ _ ↦ by simp

/-- `xs p = kuratowskiPair hV (xs a) (xs b)` is `UniformFODef`. -/
theorem eq_kuratowskiPair {n : ℕ} (p a b : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ xs p = kuratowskiPair hV (xs a) (xs b)) :=
  (of_formula (isPairB p a b)).congr fun _ _ hV _ ↦ by
    rw [realize_isPairB_iff_isKuratowskiPair, isKuratowskiPair_iff_eq hV]

/-- `xs t = kuratowskiPair hV (kuratowskiPair hV (xs a) (xs b)) (xs c)` is `UniformFODef`. -/
theorem eq_triple {n : ℕ} (t a b c : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦
      xs t = kuratowskiPair hV (kuratowskiPair hV (xs a) (xs b)) (xs c)) :=
  (of_formula (isTripleB t a b c)).congr fun _ _ hV _ ↦ by simp [isKuratowskiPair_iff_eq hV]

/-- `xs c = interSet hV (xs a) (xs b)` is `UniformFODef`. -/
theorem eq_interSet {n : ℕ} (c a b : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ xs c = interSet hV (xs a) (xs b)) :=
  (of_formula (isInterSetB c a b)).congr fun _ _ hV _ ↦ realize_isInterSetB hV c a b _ _

/-- `xs c = sdiffSet hV (xs a) (xs b)` is `UniformFODef`. -/
theorem eq_sdiffSet {n : ℕ} (c a b : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ xs c = sdiffSet hV (xs a) (xs b)) :=
  (of_formula (isSdiffSetB c a b)).congr fun _ _ hV _ ↦ realize_isSdiffSetB hV c a b _ _

/-- `xs r = freshElem hV (xs s)` is `UniformFODef`. -/
theorem eq_freshElem {n : ℕ} (r s : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ xs r = freshElem hV (xs s)) :=
  (of_formula (isFreshElemB r s)).congr fun _ _ hV _ ↦ realize_isFreshElemB hV r s _ _

/-- `xs p = cartProd hV (xs a) (xs b)` is `UniformFODef`. -/
theorem eq_cartProd {n : ℕ} (p a b : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ xs p = cartProd hV (xs a) (xs b)) :=
  (of_formula (isCartProdB p a b)).congr fun _ _ hV _ ↦ realize_isCartProdB hV p a b _ _

/-- `IsFn hV (xs f)` is `UniformFODef`. -/
theorem isFn {n : ℕ} (f : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ IsFn hV (xs f)) :=
  (of_formula (isFnB f)).congr fun _ _ hV _ ↦ realize_isFnB hV f _ _

/-- `IsMapInto hV (xs f) (xs a) (xs b)` is `UniformFODef`. -/
theorem isMapInto {n : ℕ} (f a b : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ IsMapInto hV (xs f) (xs a) (xs b)) :=
  (of_formula (isMapIntoB f a b)).congr fun _ _ hV _ ↦ realize_isMapIntoB hV f a b _ _

/-- `IsRelOn hV (xs r) (xs a)` is `UniformFODef`. -/
theorem isRelOn {n : ℕ} (r a : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ IsRelOn hV (xs r) (xs a)) :=
  (of_formula (isRelOnB r a)).congr fun _ _ hV _ ↦ realize_isRelOnB hV r a _ _

/-- `IsReflOnRel hV (xs r) (xs a)` is `UniformFODef`. -/
theorem isReflOnRel {n : ℕ} (r a : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ IsReflOnRel hV (xs r) (xs a)) :=
  (of_formula (isReflOnRelB r a)).congr fun _ _ hV _ ↦ realize_isReflOnRelB hV r a _ _

/-- `IsSymmOnRel hV (xs r) (xs a)` is `UniformFODef`. -/
theorem isSymmOnRel {n : ℕ} (r a : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ IsSymmOnRel hV (xs r) (xs a)) :=
  (of_formula (isSymmOnRelB r a)).congr fun _ _ hV _ ↦ realize_isSymmOnRelB hV r a _ _

/-- `IsTransOnRel hV (xs r) (xs a)` is `UniformFODef`. -/
theorem isTransOnRel {n : ℕ} (r a : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ IsTransOnRel hV (xs r) (xs a)) :=
  (of_formula (isTransOnRelB r a)).congr fun _ _ hV _ ↦ realize_isTransOnRelB hV r a _ _

/-- `IsEquivOnRel hV (xs r) (xs a)` is `UniformFODef`. -/
theorem isEquivOnRel {n : ℕ} (r a : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ IsEquivOnRel hV (xs r) (xs a)) :=
  (of_formula (isEquivOnRelB r a)).congr fun _ _ hV _ ↦ realize_isEquivOnRelB hV r a _ _

/-- `IsInjOn hV (xs f) (xs a)` is `UniformFODef`. -/
theorem isInjOn {n : ℕ} (f a : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ IsInjOn hV (xs f) (xs a)) :=
  (of_formula (isInjOnB f a)).congr fun _ _ hV _ ↦ realize_isInjOnB hV f a _ _

/-- `IsSurjOnto hV (xs f) (xs a) (xs b)` is `UniformFODef`. -/
theorem isSurjOnto {n : ℕ} (f a b : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ IsSurjOnto hV (xs f) (xs a) (xs b)) :=
  (of_formula (isSurjOntoB f a b)).congr fun _ _ hV _ ↦ realize_isSurjOntoB hV f a b _ _

/-- `IsBijInto hV (xs f) (xs a) (xs b)` is `UniformFODef`. -/
theorem isBijInto {n : ℕ} (f a b : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ IsBijInto hV (xs f) (xs a) (xs b)) :=
  (of_formula (isBijIntoB f a b)).congr fun _ _ hV _ ↦ realize_isBijIntoB hV f a b _ _

/-- `∀ z, z ∈ₛ xs a → z ∈ₛ xs b` is `UniformFODef`. -/
theorem isSubset {n : ℕ} (a b : Fin n) :
    UniformFODef (fun V _ (_ : V ⊨ zfcMinusTheory) (xs : Fin n → V) ↦
      ∀ z : V, z ∈ₛ xs a → z ∈ₛ xs b) :=
  (of_formula (isSubsetB a b)).congr fun _ _ _ _ ↦ realize_isSubsetB a b _ _

/-- `kuratowskiPair hV (xs x) (xs y) ∈ₛ xs f` is `UniformFODef`. -/
theorem mem_kuratowskiPair {n : ℕ} (f x y : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ kuratowskiPair hV (xs x) (xs y) ∈ₛ xs f) :=
  (of_formula (isAppliedB f x y)).congr fun _ _ hV _ ↦ by simp [isKuratowskiPair_iff_eq hV]

end

/-- Existential substitution of a uniquely definable function `F` into `P`. -/
theorem letUnique₁ {n : ℕ}
    (F : ∀ (V : Type u) [Language.set.Structure V], (V ⊨ zfcMinusTheory) → (Fin n → V) → V)
    {P : ∀ (V : Type u) [Language.set.Structure V],
      (V ⊨ zfcMinusTheory) → (Fin (n + 1) → V) → Prop}
    (hF : UniformFODef (fun V _ hV (ys : Fin (n + 1) → V) ↦
      ys (Fin.last n) = F V hV (Fin.init ys)))
    (hP : UniformFODef P) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ P V hV (Fin.snoc xs (F V hV xs))) :=
  (hF.and hP).ex.congr fun V _ hV xs ↦ by
    simp only [Fin.snoc_last, Fin.init_snoc]
    exact ⟨fun ⟨z, hz, hp⟩ ↦ hz ▸ hp, fun hp ↦ ⟨F V hV xs, rfl, hp⟩⟩

/-- Relativizing `P` to a syntactic class `(dom, mem)` modeling `zfcMinusTheory`. -/
theorem relativize {n : ℕ}
    (dom : Language.set.BoundedFormula Empty 1)
    (mem : Language.set.BoundedFormula Empty 2)
    (hM : ∀ (V : Type u) [Language.set.Structure V], (V ⊨ zfcMinusTheory) →
      @Theory.Model Language.set {x : V // dom.Realize Empty.elim ![x]}
        (classSetStructure V dom mem) zfcMinusTheory)
    {P : ∀ (V : Type u) [Language.set.Structure V],
      (V ⊨ zfcMinusTheory) → (Fin n → V) → Prop}
    (hP : UniformFODef P) :
    UniformFODef (fun V _ hV xs ↦
      ∃ hxs : ∀ i : Fin n, dom.Realize Empty.elim ![xs i],
        @P {x : V // dom.Realize Empty.elim ![x]} (classSetStructure V dom mem)
          (hM V hV) (fun i ↦ ⟨xs i, hxs i⟩)) := by
  obtain ⟨φ, hφ⟩ := hP
  let guard : Language.set.BoundedFormula Empty n :=
    ((List.finRange n).map (BoundedFormula.plug1 dom)).foldr (· ⊓ ·) ⊤
  refine ⟨guard ⊓ BoundedFormula.relativizeSet dom mem φ, fun V _ hV xs ↦ ?_⟩
  let _ := classSetStructure V dom mem
  have hguard : guard.Realize Empty.elim xs ↔ ∀ i, dom.Realize Empty.elim ![xs i] := by simp [guard]
  simp only [BoundedFormula.realize_inf, hguard]
  refine ⟨fun ⟨hxs, hrel⟩ ↦ ⟨hxs, (hφ _ (hM V hV) _).mp
      ((BoundedFormula.realize_relativizeSet dom mem φ Empty.elim
        (fun i ↦ ⟨xs i, hxs i⟩)).mp hrel)⟩,
    fun ⟨hxs, hP'⟩ ↦ ⟨hxs, (BoundedFormula.realize_relativizeSet dom mem φ Empty.elim
      (fun i ↦ ⟨xs i, hxs i⟩)).mpr ((hφ _ (hM V hV) _).mpr hP')⟩⟩

end UniformFODef

/-! ### 5. Concrete witnesses on `ZFSet` -/

section ZFSetWitnesses

private lemma zfset_pair_isMapInto {a₁ a₂ b₁ b₂ b : ZFSet.{u}} (hne : a₁ ≠ a₂)
    (hb1 : b₁ ∈ b) (hb2 : b₂ ∈ b) :
    let hZF : ZFSet.{u} ⊨ zfcMinusTheory := ZFSet.model_zfcMinusTheory
    let f : ZFSet.{u} := pairSet hZF (kuratowskiPair hZF a₁ b₁) (kuratowskiPair hZF a₂ b₂)
    IsMapInto hZF f ({a₁, a₂} : ZFSet.{u}) b := by
  intro hZF f
  have ha1 : a₁ ∈ₛ ({a₁, a₂} : ZFSet.{u}) := ZFSet.mem_insert_iff.mpr (Or.inl rfl)
  have ha2 : a₂ ∈ₛ ({a₁, a₂} : ZFSet.{u}) :=
    ZFSet.mem_insert_iff.mpr (Or.inr (ZFSet.mem_singleton.mpr rfl))
  refine (isMapInto_iff hZF).mpr ⟨fun p hp ↦ ?_, fun x hx ↦ ?_⟩
  · rcases (setMem_pairSet_iff hZF).mp hp with rfl | rfl
    exacts [⟨a₁, b₁, ha1, hb1, rfl⟩, ⟨a₂, b₂, ha2, hb2, rfl⟩]
  · change x ∈ ({a₁, a₂} : ZFSet.{u}) at hx
    rcases ZFSet.mem_insert_iff.mp hx with rfl | hx'
    · refine ⟨b₁, (setMem_pairSet_iff hZF).mpr (Or.inl rfl), fun y hy ↦ ?_⟩
      rcases (setMem_pairSet_iff hZF).mp hy with h | h
      exacts [((kuratowskiPair_inj hZF).mp h).2, False.elim (hne ((kuratowskiPair_inj hZF).mp h).1)]
    · rw [ZFSet.mem_singleton.mp hx']
      refine ⟨b₂, (setMem_pairSet_iff hZF).mpr (Or.inr rfl), fun y hy ↦ ?_⟩
      rcases (setMem_pairSet_iff hZF).mp hy with h | h
      exacts [False.elim (hne.symm ((kuratowskiPair_inj hZF).mp h).1),
        ((kuratowskiPair_inj hZF).mp h).2]

/-- Non-vacuity and non-triviality check for `freshElem` on `ZFSet.{u}`: on `{∅}`,
`freshElem` equals `{∅}`, is nonempty, and avoids `{∅}`. -/
theorem zfset_freshElem_singleton_empty :
    let hZF : ZFSet.{u} ⊨ zfcMinusTheory := ZFSet.model_zfcMinusTheory
    freshElem hZF ({∅} : ZFSet.{u}) = ({∅} : ZFSet.{u}) ∧
      freshElem hZF ({∅} : ZFSet.{u}) ≠ ∅ ∧
      freshElem hZF ({∅} : ZFSet.{u}) ∉ ({∅} : ZFSet.{u}) := by
  refine ⟨ext_of_model ZFSet.model_zfcMinusTheory fun z ↦ ?_, fun heq ↦ ?_,
    freshElem_not_setMem ZFSet.model_zfcMinusTheory {∅}⟩
  · rw [setMem_freshElem_iff]; change z ∈ ({∅} : ZFSet.{u}) ∧ z ∉ z ↔ z ∈ ({∅} : ZFSet.{u})
    refine ⟨fun h ↦ h.1, fun hz ↦ ⟨hz, fun hzz ↦ ?_⟩⟩
    rw [ZFSet.mem_singleton.mp hz] at hzz; exact ZFSet.notMem_empty ∅ hzz
  · have hm : (∅ : ZFSet.{u}) ∈ freshElem ZFSet.model_zfcMinusTheory ({∅} : ZFSet.{u}) :=
      (setMem_freshElem_iff ZFSet.model_zfcMinusTheory).mpr ⟨ZFSet.mem_singleton.mpr rfl,
        ZFSet.notMem_empty ∅⟩
    rw [heq] at hm; exact ZFSet.notMem_empty ∅ hm

/-- Positive and negative witnesses for `IsEquivOnRel` on `a = {∅, {∅}}`: `a × a` is an internal
equivalence relation while `{(∅, {∅})}` is an internal relation failing reflexivity. -/
theorem zfset_isEquivOnRel_witnesses :
    let hZF : ZFSet.{u} ⊨ zfcMinusTheory := ZFSet.model_zfcMinusTheory
    let a : ZFSet.{u} := {∅, {∅}}
    let rBad : ZFSet.{u} := singletonSet hZF (kuratowskiPair hZF ∅ {∅})
    IsEquivOnRel hZF (cartProd hZF a a) a ∧ IsRelOn hZF rBad a ∧ ¬ IsEquivOnRel hZF rBad a := by
  intro hZF a rBad
  refine ⟨(isEquivOnRel_iff hZF).mpr
      ⟨(isReflOnRel_iff hZF).mpr ⟨fun _ hp ↦ (setMem_cartProd_iff hZF).mp hp,
          fun x hx ↦ (setMem_cartProd_iff hZF).mpr ⟨x, x, hx, hx, rfl⟩⟩,
        (isSymmOnRel_iff hZF).mpr ⟨fun _ hp ↦ (setMem_cartProd_iff hZF).mp hp,
          fun x y hx hy _ ↦ (setMem_cartProd_iff hZF).mpr ⟨y, x, hy, hx, rfl⟩⟩,
        (isTransOnRel_iff hZF).mpr ⟨fun _ hp ↦ (setMem_cartProd_iff hZF).mp hp,
          fun x _ z hx _ hz _ _ ↦ (setMem_cartProd_iff hZF).mpr ⟨x, z, hx, hz, rfl⟩⟩⟩,
    (isRelOn_iff hZF).mpr fun p hp ↦ ?_, fun hr ↦ ?_⟩
  · rw [show p = kuratowskiPair hZF ∅ {∅} from (setMem_singletonSet_iff hZF).mp hp]
    exact ⟨∅, {∅}, ZFSet.mem_insert_iff.mpr (Or.inl rfl),
      ZFSet.mem_insert_iff.mpr (Or.inr (ZFSet.mem_singleton.mpr rfl)), rfl⟩
  · have heq : (∅ : ZFSet.{u}) = {∅} := ((kuratowskiPair_inj hZF).mp
      ((setMem_singletonSet_iff hZF).mp (hr.refl (ZFSet.mem_insert_iff.mpr (Or.inl rfl))))).2
    have hm : (∅ : ZFSet.{u}) ∈ ({∅} : ZFSet.{u}) := ZFSet.mem_singleton.mpr rfl
    rw [← heq] at hm; exact ZFSet.notMem_empty ∅ hm

/-- Positive and negative witnesses for `IsBijInto` and `invFn` on `ZFSet.{u}`: shifting
`{∅, {∅}}` to `{{∅}, {{∅}}}` yields a bijection (with inverse `invFn`), whereas the constant map
to `{∅}` satisfies `IsMapInto` without being bijective. -/
theorem zfset_isBijInto_witnesses :
    let hZF : ZFSet.{u} ⊨ zfcMinusTheory := ZFSet.model_zfcMinusTheory
    let a : ZFSet.{u} := {∅, {∅}}
    let b : ZFSet.{u} := {{∅}, {{∅}}}
    let f : ZFSet.{u} := pairSet hZF (kuratowskiPair hZF ∅ {∅}) (kuratowskiPair hZF {∅} {{∅}})
    let g : ZFSet.{u} := pairSet hZF (kuratowskiPair hZF ∅ {∅}) (kuratowskiPair hZF {∅} {∅})
    IsBijInto hZF f a b ∧ IsBijInto hZF (invFn hZF f a b) b a ∧
      IsMapInto hZF g a b ∧ ¬ IsBijInto hZF g a b := by
  intro hZF a b f g
  have hne01 : (∅ : ZFSet.{u}) ≠ {∅} := fun h ↦ by
    have hm : (∅ : ZFSet.{u}) ∈ ({∅} : ZFSet.{u}) := ZFSet.mem_singleton.mpr rfl
    rw [← h] at hm; exact ZFSet.notMem_empty ∅ hm
  have hne12 : ({∅} : ZFSet.{u}) ≠ {{∅}} := fun h ↦ by
    have hm : ({∅} : ZFSet.{u}) ∈ ({{∅}} : ZFSet.{u}) := ZFSet.mem_singleton.mpr rfl
    rw [← h, ZFSet.mem_singleton] at hm; exact hne01 hm.symm
  have ha0 : (∅ : ZFSet.{u}) ∈ₛ a := ZFSet.mem_insert_iff.mpr (Or.inl rfl)
  have ha1 : ({∅} : ZFSet.{u}) ∈ₛ a :=
    ZFSet.mem_insert_iff.mpr (Or.inr (ZFSet.mem_singleton.mpr rfl))
  have hb0 : ({∅} : ZFSet.{u}) ∈ b := ZFSet.mem_insert_iff.mpr (Or.inl rfl)
  have hb1 : ({{∅}} : ZFSet.{u}) ∈ b :=
    ZFSet.mem_insert_iff.mpr (Or.inr (ZFSet.mem_singleton.mpr rfl))
  have hfBij : IsBijInto hZF f a b := by
    refine (isBijInto_iff hZF).mpr ⟨zfset_pair_isMapInto hne01 hb0 hb1,
      fun _ _ _ _ _ h1 h2 ↦ ?_, fun y hy ↦ ?_⟩
    · rcases (setMem_pairSet_iff hZF).mp h1 with h1' | h1' <;>
        rcases (setMem_pairSet_iff hZF).mp h2 with h2' | h2'
      exacts [((kuratowskiPair_inj hZF).mp h1').1.trans ((kuratowskiPair_inj hZF).mp h2').1.symm,
        False.elim (hne12 (((kuratowskiPair_inj hZF).mp h1').2.symm.trans
          ((kuratowskiPair_inj hZF).mp h2').2)),
        False.elim (hne12.symm (((kuratowskiPair_inj hZF).mp h1').2.symm.trans
          ((kuratowskiPair_inj hZF).mp h2').2)),
        ((kuratowskiPair_inj hZF).mp h1').1.trans ((kuratowskiPair_inj hZF).mp h2').1.symm]
    · change y ∈ ({{∅}, {{∅}}} : ZFSet.{u}) at hy
      rcases ZFSet.mem_insert_iff.mp hy with rfl | hy'
      · exact ⟨∅, ha0, (setMem_pairSet_iff hZF).mpr (Or.inl rfl)⟩
      · rw [ZFSet.mem_singleton.mp hy']; exact ⟨{∅}, ha1, (setMem_pairSet_iff hZF).mpr (Or.inr rfl)⟩
  exact ⟨hfBij, invFn_isBijInto hZF hfBij, zfset_pair_isMapInto hne01 hb0 hb0, fun hbij ↦
    hne01 (hbij.isInjOn ∅ {∅} {∅} ha0 ha1 ((setMem_pairSet_iff hZF).mpr (Or.inl rfl))
      ((setMem_pairSet_iff hZF).mpr (Or.inr rfl)))⟩

private lemma realize_emptySentence_iff' {M : Type u} [Language.set.Structure M] :
    (M ⊨ emptySentence) ↔ ∃ e : M, ∀ z : M, ¬ (z ∈ₛ e) := by
  change @Sentence.Realize Language.set M _ (((bmem (1 : Fin 2) 0).not.all).ex) ↔ _
  simp [Sentence.Realize, Formula.Realize, Fin.snoc]

private lemma realize_pairingSentence_iff' {M : Type u} [Language.set.Structure M] :
    (M ⊨ pairingSentence) ↔ ∀ x y : M, ∃ p : M, ∀ z : M, z ∈ₛ p ↔ z = x ∨ z = y := by
  change @Sentence.Realize Language.set M _
    (((((bmem (3 : Fin 4) 2).iff (beq (3 : Fin 4) 0 ⊔ beq (3 : Fin 4) 1)).all).ex).all).all ↔ _
  simp [Sentence.Realize, Formula.Realize, Fin.snoc]

/-- Positive and negative witnesses for `Formula.relativizeSentence` on `ZFSet.{u}`: the singleton
class `{∅}` satisfies `emptySentence` and fails `pairingSentence` (while `ZFSet.{u}` satisfies
both), and interpreting membership as equality over `ZFSet.{u}` satisfies `∀ x, x ∈ x` (which
fails in `(ZFSet.{u}, ∈)`). -/
theorem zfset_relativizeSentence_witnesses :
    let domSing : Language.set.BoundedFormula Empty 1 := BoundedFormula.isEmptyB 0
    let stdMem : Language.set.BoundedFormula Empty 2 := bmem 0 1
    let eqMem : Language.set.BoundedFormula Empty 2 := beq 0 1
    let reflMemSent : Language.set.Sentence := (bmem (0 : Fin 1) 0).all
    (ZFSet.{u} ⊨ Formula.relativizeSentence domSing stdMem emptySentence) ∧
      (ZFSet.{u} ⊨ pairingSentence ∧
        ¬ (ZFSet.{u} ⊨ Formula.relativizeSentence domSing stdMem pairingSentence)) ∧
      (¬ (ZFSet.{u} ⊨ reflMemSent) ∧
        (ZFSet.{u} ⊨ Formula.relativizeSentence ⊤ eqMem reflMemSent)) := by
  intro domSing stdMem eqMem reflMemSent
  let _ := ZFSet.model_zfcMinusTheory.{u}; let _ := classSetStructure ZFSet.{u} domSing stdMem
  have h0 : domSing.Realize Empty.elim ![(∅ : ZFSet.{u})] := by
    simp only [domSing, BoundedFormula.realize_isEmptyB]; exact fun z hz ↦ ZFSet.notMem_empty z hz
  refine ⟨?_, ⟨Theory.realize_sentence_of_mem zfcMinusTheory pairingSentence_mem_zfcMinusTheory,
      ?_⟩, ⟨fun hrefl ↦ ZFSet.notMem_empty ∅ (hrefl (∅ : ZFSet.{u})), ?_⟩⟩
  · rw [Formula.realize_relativizeSentence_iff, realize_emptySentence_iff']
    refine ⟨⟨∅, h0⟩, fun z hz ↦ ?_⟩
    change stdMem.Realize Empty.elim ![z.val, (∅ : ZFSet.{u})] at hz
    simp only [stdMem, realize_bmem, Matrix.cons_val_zero, Matrix.cons_val_one] at hz
    exact ZFSet.notMem_empty z.val hz
  · rw [Formula.realize_relativizeSentence_iff, realize_pairingSentence_iff']
    intro hpair; obtain ⟨p, hp⟩ := hpair ⟨∅, h0⟩ ⟨∅, h0⟩
    have hmem : stdMem.Realize Empty.elim ![(∅ : ZFSet.{u}), p.val] :=
      (hp ⟨∅, h0⟩).mpr (Or.inl rfl)
    simp only [stdMem, realize_bmem, Matrix.cons_val_zero, Matrix.cons_val_one] at hmem
    exact (by simpa [domSing, BoundedFormula.realize_isEmptyB] using p.property :
      ∀ z : ZFSet.{u}, ¬ (z ∈ₛ p.val)) ∅ hmem
  · rw [Formula.realize_relativizeSentence_iff]; intro x
    change eqMem.Realize Empty.elim ![x.val, x.val]; simp [eqMem]

end ZFSetWitnesses

end FirstOrder.Language
