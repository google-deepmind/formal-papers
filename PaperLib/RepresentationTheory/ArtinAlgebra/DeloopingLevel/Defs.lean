module

public import PaperLib.CategoryTheory.Monad.Endofunctor.Iterate
public import TauCeti.Algebra.Category.FGModuleCat.Stable.Syzygy

/-!
# Delooping Levels of Finitely Generated Modules, Rings, and Algebras

For a right Noetherian ring `A` and a finitely generated right `A`-module `M : FGModuleCat Aᵐᵒᵖ`,
Vincent Gélinas (*The depth, the delooping level and the finitistic dimension*, Adv. Math. **394**
(2022), 108052) introduced the **delooping level** `dell M ∈ ℕ∞` as the least natural number `n`
such that the `n`-th syzygy `Ω^n M` is a direct summand, up to projective summands, of `Ω^(n + 1) N`
for some finitely generated right `A`-module `N` (equivalently, `Ω^n [M]` is a categorical retract
of `Ω^(n + 1) [N]` in the projective stable module category `stmod-A`), and defined the delooping
level `dell A` of `A` as the supremum of `dell S` over all finitely generated simple right
`A`-modules `S`.

This module develops iterated adjunctions on arbitrary categories via
`PaperLib.CategoryTheory.Functor.iter`, establishes left and right Noetherianity of
finite-dimensional algebras over a field, defines module, ring, and finite-dimensional algebra
delooping levels, and proves upward persistence of delooping witnesses, the sharp `≤ n` and `= ⊤`
characterizations, stable-isomorphism invariance, and vanishing on projective modules, first
syzygies, and division rings.

## Main definitions

- `PaperLib.CategoryTheory.Functor.iterAddObj`: object-level additivity
  `(iter F (m + n)).obj X ≅ (iter F n).obj ((iter F m).obj X)` for `Functor.iter`.
- `PaperLib.CategoryTheory.Adjunction.iter`: `n`-fold iterated adjunction `iter L n ⊣ iter R n`
  induced by `L ⊣ R`.
- `PaperLib.CategoryTheory.Retract.congrIso`: transport of categorical retracts along object
  isomorphisms.
- `PaperLib.FGModuleCat.deloopingLevel`: the delooping level `dell M : ℕ∞` of
  `M : FGModuleCat Aᵐᵒᵖ` over a right Noetherian ring `A`.
- `PaperLib.FGModuleCat.retractIterateStableModuleLoopOfLe`: upward persistence of stable syzygy
  retract witnesses from level `k` to any `m ≥ k`.
- `PaperLib.Ring.deloopingLevel`: the delooping level `dell A : ℕ∞` of a right Noetherian ring.
- `PaperLib.Algebra.moduleDeloopingLevel`, `PaperLib.Algebra.deloopingLevel`: delooping levels over
  finite-dimensional `k`-algebras without an explicit Noetherian typeclass binder.

## Main results

- `PaperLib.FiniteDimensional.isNoetherianRing_left`,
  `PaperLib.FiniteDimensional.isNoetherianRing_op`: left and right Noetherianity of any
  finite-dimensional algebra over a field.
- `PaperLib.FGModuleCat.nonempty_retract_iterate_stableModuleLoop_of_le`: propositional upward
  persistence of stable syzygy retract witnesses from level `k` to any `m ≥ k`.
- `PaperLib.FGModuleCat.deloopingLevel_le_natCast_iff`,
  `PaperLib.FGModuleCat.deloopingLevel_eq_zero_iff`,
  `PaperLib.FGModuleCat.deloopingLevel_eq_top_iff`: sharp characterizations of `dell M ≤ n`,
  `dell M = 0`, and `dell M = ⊤`.
- `PaperLib.FGModuleCat.deloopingLevel_eq_of_stableIso`,
  `PaperLib.FGModuleCat.deloopingLevel_eq_zero_of_projective`,
  `PaperLib.FGModuleCat.deloopingLevel_eq_zero_of_stableLoop_iso`: stable-isomorphism invariance
  and vanishing criteria for `PaperLib.FGModuleCat.deloopingLevel`.
- `PaperLib.Ring.le_deloopingLevel_of_isSimpleModule`,
  `PaperLib.Ring.deloopingLevel_eq_top_of_exists_isSimpleModule`,
  `PaperLib.Ring.deloopingLevel_eq_zero_of_divisionRing`: simple-module lower bounds and evaluation
  `dell D = 0` on division rings.
- `PaperLib.Algebra.moduleDeloopingLevel_eq`, `PaperLib.Algebra.deloopingLevel_eq`,
  `PaperLib.Algebra.le_deloopingLevel_of_isSimpleModule`,
  `PaperLib.Algebra.deloopingLevel_eq_top_of_exists_isSimpleModule`: algebra-level agreement and
  simple-module bounds.

## References

- V. Gélinas, *The depth, the delooping level and the finitistic dimension*, Adv. Math. **394**
  (2022), 108052, doi:10.1016/j.aim.2021.108052.
- M. Auslander, I. Reiten, S. O. Smalø, *Representation Theory of Artin Algebras*, Cambridge
  University Press, 1995, doi:10.1017/cbo9780511623608.
- I. Assem, D. Simson, A. Skowroński, *Elements of the Representation Theory of Associative
  Algebras, Vol. 1*, Cambridge University Press, 2006, ISBN:978-0-521-58423-4.
* Luke Kershaw, Jeremy Rickard, *A finite dimensional algebra with infinite delooping level*,
  arXiv:2305.09109 (2023) (source licensed under CC BY 4.0).
-/

public section

universe w u v

namespace PaperLib

/-! ### 1. Endofunctor iteration coherence, retract transport, and iterated adjunctions -/

namespace CategoryTheory

open _root_.CategoryTheory

namespace Functor

variable {C : Type u} [Category.{v} C]

/-- Object-level addition isomorphism `(iter F (m + n)).obj X ≅ (iter F n).obj ((iter F m).obj X)`
for `PaperLib.CategoryTheory.Functor.iter`. -/
@[expose] def iterAddObj (F : C ⥤ C) (m n : ℕ) (X : C) :
    (iter F (m + n)).obj X ≅ (iter F n).obj ((iter F m).obj X) :=
  (iterAddIso F m n).app X

end Functor

namespace Retract

variable {C : Type u} [Category.{v} C]

/-- Transport a retract `Retract X Y` along object isomorphisms `X ≅ X'` and `Y ≅ Y'`. -/
@[expose, simps]
def congrIso {X X' Y Y' : C} (eX : X ≅ X') (eY : Y ≅ Y') (h : Retract X Y) : Retract X' Y' where
  i := eX.inv ≫ h.i ≫ eY.hom
  r := eY.inv ≫ h.r ≫ eX.hom
  retract := by simp

end Retract

namespace Adjunction

variable {C : Type u} [Category.{v} C] {L R : C ⥤ C}

/-- Iterating an adjunction `L ⊣ R` between endofunctors yields `iter L n ⊣ iter R n` for every
`n : ℕ`. -/
@[expose] def iter (adj : L ⊣ R) :
    ∀ n : ℕ, PaperLib.CategoryTheory.Functor.iter L n ⊣ PaperLib.CategoryTheory.Functor.iter R n
  | 0 => _root_.CategoryTheory.Adjunction.id
  | n + 1 =>
    ((iter adj n).comp adj).ofNatIsoRight (PaperLib.CategoryTheory.Functor.iterSuccIso' R n).symm

end Adjunction

end CategoryTheory

/-! ### 2. Left and right Noetherianity of finite-dimensional algebras -/

namespace FiniteDimensional

/-- Every finite-dimensional algebra `A` over a field `k` is left Noetherian. -/
theorem isNoetherianRing_left (k : Type w) [Field k] (A : Type u) [Ring A] [Algebra k A]
    [FiniteDimensional k A] : IsNoetherianRing A :=
  isNoetherian_of_tower k inferInstance

/-- Every finite-dimensional algebra `A` over a field `k` is right Noetherian (`IsNoetherianRing
Aᵐᵒᵖ`). -/
theorem isNoetherianRing_op (k : Type w) [Field k] (A : Type u) [Ring A] [Algebra k A]
    [FiniteDimensional k A] : IsNoetherianRing Aᵐᵒᵖ := by
  have : FiniteDimensional k Aᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv k)
  exact isNoetherianRing_left k Aᵐᵒᵖ

end FiniteDimensional

/-! ### 3. Module delooping level over a right Noetherian ring -/

namespace FGModuleCat

open _root_.CategoryTheory TauCeti.FGModuleCat
open PaperLib.CategoryTheory.Functor (iter)

section ModuleDeloopingLevel

variable (A : Type u) [Ring A] [IsNoetherianRing Aᵐᵒᵖ]

/-- The **delooping level** `dell M ∈ ℕ∞` of a finitely generated right `A`-module
`M : FGModuleCat Aᵐᵒᵖ` over a right Noetherian ring `A` (Gélinas, Adv. Math. **394** (2022),
108052, Definition 1.2): the infimum of all `n : ℕ` such that `Ω^n [M]` is a retract of
`Ω^(n + 1) [N]` in `stableModuleCategory A` for some `N : FGModuleCat Aᵐᵒᵖ` (`⊤` when no such `n`
exists). -/
noncomputable def deloopingLevel (M : FGModuleCat.{u} Aᵐᵒᵖ) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : ∃ N : FGModuleCat.{u} Aᵐᵒᵖ,
    Nonempty (Retract
      ((iter (stableModuleLoop A) n).obj ((stableModuleFunctor A).obj M))
      ((iter (stableModuleLoop A) (n + 1)).obj ((stableModuleFunctor A).obj N)))), (n : ℕ∞)

/-- Definitional unfolding of `PaperLib.FGModuleCat.deloopingLevel`. -/
theorem deloopingLevel_def (M : FGModuleCat.{u} Aᵐᵒᵖ) :
    deloopingLevel A M =
      ⨅ (n : ℕ) (_ : ∃ N : FGModuleCat.{u} Aᵐᵒᵖ,
        Nonempty (Retract
          ((iter (stableModuleLoop A) n).obj ((stableModuleFunctor A).obj M))
          ((iter (stableModuleLoop A) (n + 1)).obj ((stableModuleFunctor A).obj N)))),
        (n : ℕ∞) := by
  rfl

variable {A}

/-- Upward persistence of delooping witnesses: if `Ω^k X` is a retract of `Ω^(k + 1) Y` in
`stableModuleCategory A` and `k ≤ m`, then `Ω^m X` is a retract of `Ω^(m + 1) Y`. -/
noncomputable def retractIterateStableModuleLoopOfLe {X Y : stableModuleCategory A} {k m : ℕ}
    (hkm : k ≤ m)
    (r : Retract ((iter (stableModuleLoop A) k).obj X)
      ((iter (stableModuleLoop A) (k + 1)).obj Y)) :
    Retract ((iter (stableModuleLoop A) m).obj X)
      ((iter (stableModuleLoop A) (m + 1)).obj Y) :=
  let e₁ : (iter (stableModuleLoop A) (m - k)).obj ((iter (stableModuleLoop A) k).obj X) ≅
      (iter (stableModuleLoop A) m).obj X :=
    (PaperLib.CategoryTheory.Functor.iterAddObj (stableModuleLoop A) k (m - k) X).symm ≪≫
      eqToIso (congrArg (fun t ↦ (iter (stableModuleLoop A) t).obj X) (Nat.add_sub_of_le hkm))
  let e₂ : (iter (stableModuleLoop A) (m - k)).obj ((iter (stableModuleLoop A) (k + 1)).obj Y) ≅
      (iter (stableModuleLoop A) (m + 1)).obj Y :=
    (PaperLib.CategoryTheory.Functor.iterAddObj (stableModuleLoop A) (k + 1) (m - k) Y).symm ≪≫
      eqToIso (congrArg (fun t ↦ (iter (stableModuleLoop A) t).obj Y)
        (show k + 1 + (m - k) = m + 1 by omega))
  PaperLib.CategoryTheory.Retract.congrIso e₁ e₂ (r.map (iter (stableModuleLoop A) (m - k)))

/-- Propositional form of upward persistence of stable syzygy retracts from `k` to `m ≥ k`. -/
theorem nonempty_retract_iterate_stableModuleLoop_of_le {X Y : stableModuleCategory A} {k m : ℕ}
    (hkm : k ≤ m)
    (hr : Nonempty (Retract ((iter (stableModuleLoop A) k).obj X)
      ((iter (stableModuleLoop A) (k + 1)).obj Y))) :
    Nonempty (Retract ((iter (stableModuleLoop A) m).obj X)
      ((iter (stableModuleLoop A) (m + 1)).obj Y)) :=
  let ⟨r⟩ := hr
  ⟨retractIterateStableModuleLoopOfLe hkm r⟩

/-- Sharp finite-bound characterization of `PaperLib.FGModuleCat.deloopingLevel`: `dell M ≤ n` if
and only if `Ω^n [M]` is a retract of `Ω^(n + 1) [N]` in `stableModuleCategory A` for some finitely
generated right `A`-module `N`. -/
theorem deloopingLevel_le_natCast_iff (M : FGModuleCat.{u} Aᵐᵒᵖ) (n : ℕ) :
    deloopingLevel A M ≤ (n : ℕ∞) ↔
      ∃ N : FGModuleCat.{u} Aᵐᵒᵖ,
        Nonempty (Retract
          ((iter (stableModuleLoop A) n).obj ((stableModuleFunctor A).obj M))
          ((iter (stableModuleLoop A) (n + 1)).obj ((stableModuleFunctor A).obj N))) := by
  rw [deloopingLevel_def]
  constructor
  · intro h
    have hlt :
        (⨅ (k : ℕ) (_ : ∃ N : FGModuleCat.{u} Aᵐᵒᵖ,
          Nonempty (Retract
            ((iter (stableModuleLoop A) k).obj ((stableModuleFunctor A).obj M))
            ((iter (stableModuleLoop A) (k + 1)).obj ((stableModuleFunctor A).obj N)))),
          (k : ℕ∞)) < ((n + 1 : ℕ) : ℕ∞) :=
      lt_of_le_of_lt h (Nat.cast_lt.mpr (Nat.lt_succ_self n))
    rw [iInf_lt_iff] at hlt
    obtain ⟨k, hk⟩ := hlt
    rw [iInf_lt_iff] at hk
    obtain ⟨⟨N, ⟨r⟩⟩, hkn⟩ := hk
    have hle : k ≤ n := Nat.lt_succ_iff.mp (Nat.cast_lt.mp hkn)
    exact ⟨N, ⟨retractIterateStableModuleLoopOfLe hle r⟩⟩
  · intro hn
    exact iInf₂_le n hn

/-- Characterization of delooping level zero: `dell M = 0` if and only if `[M]` is a retract of
`Ω [N]` in `stableModuleCategory A` for some `N : FGModuleCat Aᵐᵒᵖ`. -/
theorem deloopingLevel_eq_zero_iff (M : FGModuleCat.{u} Aᵐᵒᵖ) :
    deloopingLevel A M = 0 ↔
      ∃ N : FGModuleCat.{u} Aᵐᵒᵖ,
        Nonempty (Retract ((stableModuleFunctor A).obj M)
          ((stableModuleLoop A).obj ((stableModuleFunctor A).obj N))) := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero, deloopingLevel_le_natCast_iff]
  simp

/-- Characterization of infinite delooping level: `dell M = ⊤` if and only if for every `n : ℕ` and
`N : FGModuleCat Aᵐᵒᵖ`, `Ω^n [M]` is not a retract of `Ω^(n + 1) [N]` in `stableModuleCategory A`.
-/
theorem deloopingLevel_eq_top_iff (M : FGModuleCat.{u} Aᵐᵒᵖ) :
    deloopingLevel A M = ⊤ ↔
      ∀ (n : ℕ) (N : FGModuleCat.{u} Aᵐᵒᵖ),
        IsEmpty (Retract
          ((iter (stableModuleLoop A) n).obj ((stableModuleFunctor A).obj M))
          ((iter (stableModuleLoop A) (n + 1)).obj ((stableModuleFunctor A).obj N))) := by
  rw [deloopingLevel_def, iInf_eq_top]
  constructor
  · intro h n N
    refine ⟨fun r ↦ ?_⟩
    exact ENat.natCast_ne_top n (iInf_eq_top.mp (h n) ⟨N, ⟨r⟩⟩)
  · intro h n
    rw [iInf_eq_top]
    rintro ⟨N, ⟨r⟩⟩
    exact False.elim ((h n N).false r)

/-- Stable-isomorphism invariance of the delooping level: stably isomorphic finitely generated
right `A`-modules have equal delooping levels. -/
theorem deloopingLevel_eq_of_stableIso {M M' : FGModuleCat.{u} Aᵐᵒᵖ}
    (e : (stableModuleFunctor A).obj M ≅ (stableModuleFunctor A).obj M') :
    deloopingLevel A M = deloopingLevel A M' := by
  apply le_antisymm
  · cases h : deloopingLevel A M' with
    | top => exact le_top
    | coe n =>
      obtain ⟨N, ⟨r⟩⟩ := (deloopingLevel_le_natCast_iff M' n).mp (le_of_eq h)
      exact (deloopingLevel_le_natCast_iff M n).mpr
        ⟨N, ⟨PaperLib.CategoryTheory.Retract.congrIso
          ((iter (stableModuleLoop A) n).mapIso e.symm) (Iso.refl _) r⟩⟩
  · cases h : deloopingLevel A M with
    | top => exact le_top
    | coe n =>
      obtain ⟨N, ⟨r⟩⟩ := (deloopingLevel_le_natCast_iff M n).mp (le_of_eq h)
      exact (deloopingLevel_le_natCast_iff M' n).mpr
        ⟨N, ⟨PaperLib.CategoryTheory.Retract.congrIso
          ((iter (stableModuleLoop A) n).mapIso e) (Iso.refl _) r⟩⟩

/-- Every projective finitely generated right `A`-module has delooping level `0`. -/
theorem deloopingLevel_eq_zero_of_projective (M : FGModuleCat.{u} Aᵐᵒᵖ) [Projective M] :
    deloopingLevel A M = 0 := by
  rw [deloopingLevel_eq_zero_iff]
  have hz : Limits.IsZero ((stableModuleFunctor A).obj M) :=
    (_root_.FGModuleCat.isZero_stableModuleFunctor_obj_iff M).mpr inferInstance
  exact ⟨M, ⟨{ i := 0, r := 0, retract := hz.eq_of_src _ _ }⟩⟩

/-- Every finitely generated right `A`-module stably isomorphic to a first syzygy `Ω [N]` has
delooping level `0`. -/
theorem deloopingLevel_eq_zero_of_stableLoop_iso {M N : FGModuleCat.{u} Aᵐᵒᵖ}
    (e : (stableModuleFunctor A).obj M ≅
      (stableModuleLoop A).obj ((stableModuleFunctor A).obj N)) :
    deloopingLevel A M = 0 :=
  (deloopingLevel_eq_zero_iff M).mpr ⟨N, ⟨e.retract⟩⟩

end ModuleDeloopingLevel

end FGModuleCat

/-! ### 4. Delooping level of a right Noetherian ring and of a finite-dimensional algebra -/

namespace Ring

/-- The **delooping level** `dell A ∈ ℕ∞` of a right Noetherian ring `A` (Gélinas, Adv. Math.
**394** (2022), 108052, Definition 1.2): the supremum of `PaperLib.FGModuleCat.deloopingLevel A S`
over all finitely generated simple right `A`-modules `S`. -/
noncomputable def deloopingLevel (A : Type u) [Ring A] [IsNoetherianRing Aᵐᵒᵖ] : ℕ∞ :=
  ⨆ (S : FGModuleCat.{u} Aᵐᵒᵖ) (_ : IsSimpleModule Aᵐᵒᵖ S), FGModuleCat.deloopingLevel A S

/-- Definitional unfolding of `PaperLib.Ring.deloopingLevel`. -/
theorem deloopingLevel_def (A : Type u) [Ring A] [IsNoetherianRing Aᵐᵒᵖ] :
    deloopingLevel A =
      ⨆ (S : FGModuleCat.{u} Aᵐᵒᵖ) (_ : IsSimpleModule Aᵐᵒᵖ S),
        FGModuleCat.deloopingLevel A S := by
  rfl

/-- For every finitely generated simple right `A`-module `S`, `dell S ≤ dell A`. -/
theorem le_deloopingLevel_of_isSimpleModule {A : Type u} [Ring A] [IsNoetherianRing Aᵐᵒᵖ]
    (S : FGModuleCat.{u} Aᵐᵒᵖ) [IsSimpleModule Aᵐᵒᵖ S] :
    FGModuleCat.deloopingLevel A S ≤ deloopingLevel A :=
  le_iSup₂ (f := fun (S : FGModuleCat.{u} Aᵐᵒᵖ) (_ : IsSimpleModule Aᵐᵒᵖ S) ↦
    FGModuleCat.deloopingLevel A S) S ‹_›

/-- If `A` admits a finitely generated simple right `A`-module of infinite delooping level, then
`dell A = ⊤`. -/
theorem deloopingLevel_eq_top_of_exists_isSimpleModule {A : Type u} [Ring A]
    [IsNoetherianRing Aᵐᵒᵖ]
    (h : ∃ S : FGModuleCat.{u} Aᵐᵒᵖ,
      IsSimpleModule Aᵐᵒᵖ S ∧ FGModuleCat.deloopingLevel A S = ⊤) :
    deloopingLevel A = ⊤ := by
  obtain ⟨S, hS, htop⟩ := h
  exact top_unique (htop ▸ le_deloopingLevel_of_isSimpleModule S)

/-- Over any division ring `D`, every finitely generated right `D`-module is projective, so
`PaperLib.Ring.deloopingLevel D = 0`. -/
@[simp]
theorem deloopingLevel_eq_zero_of_divisionRing (D : Type u) [DivisionRing D] :
    deloopingLevel D = 0 := by
  rw [deloopingLevel_def, ENat.iSup_eq_zero]
  intro S
  rw [ENat.iSup_eq_zero]
  intro _
  have : _root_.CategoryTheory.Projective S := _root_.FGModuleCat.projective Dᵐᵒᵖ S
  exact FGModuleCat.deloopingLevel_eq_zero_of_projective S

end Ring

namespace Algebra

/-- The delooping level `dell M ∈ ℕ∞` of a finitely generated right `A`-module `M` over a
finite-dimensional `k`-algebra `A`. -/
noncomputable def moduleDeloopingLevel (k : Type w) [Field k] (A : Type u) [Ring A] [Algebra k A]
    [FiniteDimensional k A] (M : FGModuleCat.{u} Aᵐᵒᵖ) : ℕ∞ :=
  let _ := FiniteDimensional.isNoetherianRing_op k A
  FGModuleCat.deloopingLevel A M

/-- Definitional unfolding of `PaperLib.Algebra.moduleDeloopingLevel`. -/
theorem moduleDeloopingLevel_def (k : Type w) [Field k] (A : Type u) [Ring A] [Algebra k A]
    [FiniteDimensional k A] (M : FGModuleCat.{u} Aᵐᵒᵖ) :
    moduleDeloopingLevel k A M =
      @FGModuleCat.deloopingLevel A _ (FiniteDimensional.isNoetherianRing_op k A) M := by
  rfl

/-- When `[IsNoetherianRing Aᵐᵒᵖ]` is in scope, `PaperLib.Algebra.moduleDeloopingLevel k A M`
agrees with `PaperLib.FGModuleCat.deloopingLevel A M`. -/
@[simp, grind =]
theorem moduleDeloopingLevel_eq (k : Type w) [Field k] (A : Type u) [Ring A] [Algebra k A]
    [FiniteDimensional k A] [IsNoetherianRing Aᵐᵒᵖ] (M : FGModuleCat.{u} Aᵐᵒᵖ) :
    moduleDeloopingLevel k A M = FGModuleCat.deloopingLevel A M := by
  rfl

/-- The delooping level `dell A ∈ ℕ∞` of a finite-dimensional `k`-algebra `A`, defined as the
supremum of `PaperLib.Algebra.moduleDeloopingLevel k A S` over all simple right `A`-modules `S`. -/
noncomputable def deloopingLevel (k : Type w) [Field k] (A : Type u) [Ring A] [Algebra k A]
    [FiniteDimensional k A] : ℕ∞ :=
  let _ := FiniteDimensional.isNoetherianRing_op k A
  Ring.deloopingLevel A

/-- Definitional unfolding of `PaperLib.Algebra.deloopingLevel`. -/
theorem deloopingLevel_def (k : Type w) [Field k] (A : Type u) [Ring A] [Algebra k A]
    [FiniteDimensional k A] :
    deloopingLevel k A =
      @Ring.deloopingLevel A _ (FiniteDimensional.isNoetherianRing_op k A) := by
  rfl

/-- When `[IsNoetherianRing Aᵐᵒᵖ]` is in scope, `PaperLib.Algebra.deloopingLevel k A` agrees with
`PaperLib.Ring.deloopingLevel A`. -/
@[simp, grind =]
theorem deloopingLevel_eq (k : Type w) [Field k] (A : Type u) [Ring A] [Algebra k A]
    [FiniteDimensional k A] [IsNoetherianRing Aᵐᵒᵖ] :
    deloopingLevel k A = Ring.deloopingLevel A := by
  rfl

/-- Every simple right `A`-module over a finite-dimensional `k`-algebra satisfies
`Algebra.moduleDeloopingLevel k A S ≤ Algebra.deloopingLevel k A`. -/
theorem le_deloopingLevel_of_isSimpleModule {k : Type w} [Field k] {A : Type u} [Ring A]
    [Algebra k A] [FiniteDimensional k A] (S : FGModuleCat.{u} Aᵐᵒᵖ) [IsSimpleModule Aᵐᵒᵖ S] :
    moduleDeloopingLevel k A S ≤ deloopingLevel k A := by
  let _ := FiniteDimensional.isNoetherianRing_op k A
  exact Ring.le_deloopingLevel_of_isSimpleModule S

/-- If a finite-dimensional `k`-algebra `A` admits a simple right `A`-module of infinite delooping
level, then `Algebra.deloopingLevel k A = ⊤`. -/
theorem deloopingLevel_eq_top_of_exists_isSimpleModule {k : Type w} [Field k] {A : Type u} [Ring A]
    [Algebra k A] [FiniteDimensional k A]
    (h : ∃ S : FGModuleCat.{u} Aᵐᵒᵖ,
      IsSimpleModule Aᵐᵒᵖ S ∧ moduleDeloopingLevel k A S = ⊤) :
    deloopingLevel k A = ⊤ := by
  let _ := FiniteDimensional.isNoetherianRing_op k A
  exact Ring.deloopingLevel_eq_top_of_exists_isSimpleModule h

end Algebra

end PaperLib
