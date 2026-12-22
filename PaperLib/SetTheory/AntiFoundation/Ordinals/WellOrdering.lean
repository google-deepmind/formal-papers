module

public import PaperLib.SetTheory.AntiFoundation.Ordinals.Recursion

/-!
# Zermelo's Well-Ordering Theorem and Ordinal Collapse

This module formalizes internal strict well-orderings, order isomorphisms, Zermelo's 1908
well-ordering theorem via $c$-chains, ordinal rigidity, and ordinal collapse inside any first-order
model `(V : Type u) [Language.set.Structure V]` of `zfcMinusTheory`:

1. **Internal strict well-orderings and order isomorphisms**: `IsStrictWellOrder`, `IsOrderIso`,
   `epsRel`, `isStrictWellOrder_epsRel`, `isOrderIso_epsRel_iff`, `UniformFODef.isStrictWellOrder`,
   `UniformFODef.eq_epsRel`, and `UniformFODef.isOrderIso`.
2. **Zermelo's well-ordering theorem**: `predSet`, `UniformFODef.eq_predSet`, `IsCChain`,
   `zermelo_wellOrdering` (via comparability of $c$-chains along their common initial segment).
3. **Ordinal rigidity and ordinal collapse**: `restrictRel`, `compFn`, `ordinal_rigidity`,
   `ordinal_collapse`, and `exists_bij_ordinal`.

## Main declarations

* `FirstOrder.Language.IsStrictWellOrder`, `IsOrderIso`, `epsRel`,
  `UniformFODef.isStrictWellOrder`, `UniformFODef.isOrderIso`.
* `FirstOrder.Language.zermelo_wellOrdering`.
* `FirstOrder.Language.ordinal_rigidity`, `ordinal_collapse`, `exists_bij_ordinal`.

## References

* Daheng Ju, *A new kind of anti-foundation axioms*, arXiv:2608.21682 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

universe u

open FirstOrder

namespace FirstOrder.Language

open Structure

/-! ### 1. Internal strict well-orderings, `epsRel`, and order isomorphisms -/

section WellOrderDefs

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)

/-- `R` is an *internal strict well-ordering* on `A` if `R ⊆ A × A` is irreflexive, transitive,
trichotomous on `A`, and every nonempty internal subset `S ⊆ A` has an `R`-minimal element. -/
def IsStrictWellOrder (R A : V) : Prop :=
  IsRelOn hV R A ∧
    (∀ x : V, x ∈ₛ A → ¬ (kuratowskiPair hV x x ∈ₛ R)) ∧
    (∀ x y z : V, x ∈ₛ A → y ∈ₛ A → z ∈ₛ A →
      kuratowskiPair hV x y ∈ₛ R → kuratowskiPair hV y z ∈ₛ R → kuratowskiPair hV x z ∈ₛ R) ∧
    (∀ x y : V, x ∈ₛ A → y ∈ₛ A →
      kuratowskiPair hV x y ∈ₛ R ∨ x = y ∨ kuratowskiPair hV y x ∈ₛ R) ∧
    (∀ S : V, (∀ z : V, z ∈ₛ S → z ∈ₛ A) → (∃ z : V, z ∈ₛ S) →
      ∃ m : V, m ∈ₛ S ∧ ∀ z : V, z ∈ₛ S → ¬ (kuratowskiPair hV z m ∈ₛ R))

/-- Characterization of `IsStrictWellOrder`. -/
theorem isStrictWellOrder_iff {R A : V} :
    IsStrictWellOrder hV R A ↔
      IsRelOn hV R A ∧
        (∀ x : V, x ∈ₛ A → ¬ (kuratowskiPair hV x x ∈ₛ R)) ∧
        (∀ x y z : V, x ∈ₛ A → y ∈ₛ A → z ∈ₛ A →
          kuratowskiPair hV x y ∈ₛ R → kuratowskiPair hV y z ∈ₛ R → kuratowskiPair hV x z ∈ₛ R) ∧
        (∀ x y : V, x ∈ₛ A → y ∈ₛ A →
          kuratowskiPair hV x y ∈ₛ R ∨ x = y ∨ kuratowskiPair hV y x ∈ₛ R) ∧
        (∀ S : V, (∀ z : V, z ∈ₛ S → z ∈ₛ A) → (∃ z : V, z ∈ₛ S) →
          ∃ m : V, m ∈ₛ S ∧ ∀ z : V, z ∈ₛ S → ¬ (kuratowskiPair hV z m ∈ₛ R)) :=
  Iff.rfl

/-- `f` is an *internal order isomorphism* from `(A, R)` to `(B, S)` if `f : A → B` is an internal
bijection preserving and reflecting `<_R` to `<_S`. -/
def IsOrderIso (f A R B S : V) : Prop :=
  IsBijInto hV f A B ∧
    ∀ x y : V, x ∈ₛ A → y ∈ₛ A →
      (kuratowskiPair hV x y ∈ₛ R ↔ kuratowskiPair hV (fnApp hV f x) (fnApp hV f y) ∈ₛ S)

/-- Characterization of `IsOrderIso`. -/
theorem isOrderIso_iff {f A R B S : V} :
    IsOrderIso hV f A R B S ↔
      IsBijInto hV f A B ∧
        ∀ x y : V, x ∈ₛ A → y ∈ₛ A →
          (kuratowskiPair hV x y ∈ₛ R ↔ kuratowskiPair hV (fnApp hV f x) (fnApp hV f y) ∈ₛ S) :=
  Iff.rfl

/-- The internal membership relation `{(x, y) ∈ α × α | x ∈ₛ y}` on `α`. -/
noncomputable def epsRel (α : V) : V :=
  let φ : Language.set.BoundedFormula Empty 2 :=
    (isPairB (1 : Fin 4) 2 3 ⊓ bmem (2 : Fin 4) 3).ex.ex
  sepFormulaSet hV φ ![] (cartProd hV α α)

/-- Membership characterization for `epsRel hV α`. -/
@[simp]
theorem setMem_epsRel_iff {α p : V} :
    p ∈ₛ epsRel hV α ↔ ∃ x y : V, x ∈ₛ α ∧ y ∈ₛ α ∧ x ∈ₛ y ∧ p = kuratowskiPair hV x y := by
  dsimp only [epsRel]
  rw [setMem_sepFormulaSet_iff, setMem_cartProd_iff]
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_isPairB_iff_isKuratowskiPair, realize_bmem, isKuratowskiPair_iff_eq hV]
  constructor
  · rintro ⟨⟨x, y, hx, hy, rfl⟩, x', y', heq, hxy⟩
    obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp heq
    exact ⟨x, y, hx, hy, hxy, rfl⟩
  · rintro ⟨x, y, hx, hy, hxy, rfl⟩
    exact ⟨⟨x, y, hx, hy, rfl⟩, x, y, rfl, hxy⟩

/-- Ordered-pair membership in `epsRel hV α`. -/
theorem kuratowskiPair_mem_epsRel_iff {α x y : V} :
    kuratowskiPair hV x y ∈ₛ epsRel hV α ↔ x ∈ₛ α ∧ y ∈ₛ α ∧ x ∈ₛ y := by
  rw [setMem_epsRel_iff]
  constructor
  · rintro ⟨x', y', hx', hy', hxy', heq⟩
    obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp heq
    exact ⟨hx', hy', hxy'⟩
  · rintro ⟨hx, hy, hxy⟩
    exact ⟨x, y, hx, hy, hxy, rfl⟩

/-- `epsRel hV α` is an internal strict well-ordering on any internal ordinal `α`. -/
theorem isStrictWellOrder_epsRel {α : V} (hα : IsOrdinal α) :
    IsStrictWellOrder hV (epsRel hV α) α := by
  have hord := (isOrdinal_iff).mp hα
  refine (isStrictWellOrder_iff hV).mpr ⟨(isRelOn_iff hV).mpr fun p hp ↦ ?_,
    fun x hx hxx ↦ ?_, fun x y z hx hy hz hxy hyz ↦ ?_, fun x y hx hy ↦ ?_,
    fun S hS hne ↦ ?_⟩
  · obtain ⟨x, y, hx, hy, -, rfl⟩ := (setMem_epsRel_iff hV).mp hp
    exact ⟨x, y, hx, hy, rfl⟩
  · exact hord.2.1 x hx ((kuratowskiPair_mem_epsRel_iff hV).mp hxx).2.2
  · have h1 := ((kuratowskiPair_mem_epsRel_iff hV).mp hxy).2.2
    have h2 := ((kuratowskiPair_mem_epsRel_iff hV).mp hyz).2.2
    exact (kuratowskiPair_mem_epsRel_iff hV).mpr ⟨hx, hz, hord.2.2.1 x y z hx hy hz h1 h2⟩
  · rcases hord.2.2.2.1 x y hx hy with hxy | rfl | hyx
    · exact Or.inl ((kuratowskiPair_mem_epsRel_iff hV).mpr ⟨hx, hy, hxy⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ((kuratowskiPair_mem_epsRel_iff hV).mpr ⟨hy, hx, hyx⟩))
  · obtain ⟨m, hmS, hmin⟩ := hord.2.2.2.2 S hS hne
    exact ⟨m, hmS, fun z hzS hzm ↦ hmin z hzS ((kuratowskiPair_mem_epsRel_iff hV).mp hzm).2.2⟩

/-- Simplification of `IsOrderIso` into `(β, epsRel hV β)`. -/
theorem isOrderIso_epsRel_iff {f A R β : V} :
    IsOrderIso hV f A R β (epsRel hV β) ↔
      IsBijInto hV f A β ∧
        ∀ x y : V, x ∈ₛ A → y ∈ₛ A →
          (kuratowskiPair hV x y ∈ₛ R ↔ fnApp hV f x ∈ₛ fnApp hV f y) := by
  rw [isOrderIso_iff]
  refine and_congr_right fun hbij ↦ ⟨fun h x y hx hy ↦ ?_, fun h x y hx hy ↦ ?_⟩
  · have hxβ := (fnApp_mem_of_isMapInto hV hbij.isMapInto hx).2
    have hyβ := (fnApp_mem_of_isMapInto hV hbij.isMapInto hy).2
    have h' := h x y hx hy
    rw [kuratowskiPair_mem_epsRel_iff] at h'
    simpa [hxβ, hyβ] using h'
  · have hxβ := (fnApp_mem_of_isMapInto hV hbij.isMapInto hx).2
    have hyβ := (fnApp_mem_of_isMapInto hV hbij.isMapInto hy).2
    have h' := h x y hx hy
    rw [kuratowskiPair_mem_epsRel_iff]
    simpa [hxβ, hyβ] using h'

end WellOrderDefs

/-- `IsStrictWellOrder hV (xs r) (xs a)` is `UniformFODef`. -/
theorem UniformFODef.isStrictWellOrder {n : ℕ} (r a : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ IsStrictWellOrder hV (xs r) (xs a)) := by
  have h1 : UniformFODef (fun V _ hV (xs : Fin n → V) ↦ IsRelOn hV (xs r) (xs a)) :=
    UniformFODef.isRelOn r a
  have h2 : UniformFODef (fun V _ hV (xs : Fin n → V) ↦
      ∀ x : V, x ∈ₛ xs a → ¬ (kuratowskiPair hV x x ∈ₛ xs r)) :=
    (UniformFODef.bdAll a (UniformFODef.mem_kuratowskiPair r.castSucc (Fin.last n)
      (Fin.last n)).not).congr fun _ _ _ _ ↦ by simp only [Fin.snoc_last, Fin.snoc_castSucc]
  have h3 : UniformFODef (fun V _ hV (xs : Fin n → V) ↦
      ∀ x y z : V, x ∈ₛ xs a → y ∈ₛ xs a → z ∈ₛ xs a →
        kuratowskiPair hV x y ∈ₛ xs r → kuratowskiPair hV y z ∈ₛ xs r →
        kuratowskiPair hV x z ∈ₛ xs r) :=
    (UniformFODef.bdAll a (UniformFODef.bdAll a.castSucc (UniformFODef.bdAll a.castSucc.castSucc
      ((UniformFODef.mem_kuratowskiPair r.castSucc.castSucc.castSucc
          (Fin.last n).castSucc.castSucc (Fin.last (n + 1)).castSucc).imp
        ((UniformFODef.mem_kuratowskiPair r.castSucc.castSucc.castSucc
            (Fin.last (n + 1)).castSucc (Fin.last (n + 2))).imp
          (UniformFODef.mem_kuratowskiPair r.castSucc.castSucc.castSucc
            (Fin.last n).castSucc.castSucc (Fin.last (n + 2)))))))).congr
      fun _ _ _ _ ↦ by
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exact ⟨fun h x y z hx hy hz hxy hyz ↦ h x hx y hy z hz hxy hyz,
          fun h x hx y hy z hz hxy hyz ↦ h x y z hx hy hz hxy hyz⟩
  have h4 : UniformFODef (fun V _ hV (xs : Fin n → V) ↦
      ∀ x y : V, x ∈ₛ xs a → y ∈ₛ xs a →
        kuratowskiPair hV x y ∈ₛ xs r ∨ x = y ∨ kuratowskiPair hV y x ∈ₛ xs r) :=
    (UniformFODef.bdAll a (UniformFODef.bdAll a.castSucc
      ((UniformFODef.mem_kuratowskiPair r.castSucc.castSucc (Fin.last n).castSucc
          (Fin.last (n + 1))).or
        ((UniformFODef.of_eq (Fin.last n).castSucc (Fin.last (n + 1))).or
          (UniformFODef.mem_kuratowskiPair r.castSucc.castSucc (Fin.last (n + 1))
            (Fin.last n).castSucc))))).congr
      fun _ _ _ _ ↦ by
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exact ⟨fun h x y hx hy ↦ h x hx y hy, fun h x hx y hy ↦ h x y hx hy⟩
  have h5 : UniformFODef (fun V _ hV (xs : Fin n → V) ↦
      ∀ S : V, S ∈ₛ powersetSet hV (xs a) → (∃ z : V, z ∈ₛ S) →
        ∃ m : V, m ∈ₛ S ∧ ∀ z : V, z ∈ₛ S → ¬ (kuratowskiPair hV z m ∈ₛ xs r)) :=
    (UniformFODef.letUnique₁ (fun _ _ hV ys ↦ powersetSet hV (ys a))
      (UniformFODef.eq_powersetSet (Fin.last n) a.castSucc)
      (UniformFODef.bdAll (Fin.last n)
        ((UniformFODef.ex (UniformFODef.of_mem (Fin.last (n + 2)) (Fin.last (n + 1)).castSucc)).imp
          (UniformFODef.bdEx (Fin.last (n + 1))
            (UniformFODef.bdAll (Fin.last (n + 1)).castSucc
              (UniformFODef.mem_kuratowskiPair r.castSucc.castSucc.castSucc.castSucc
                (Fin.last (n + 3)) (Fin.last (n + 2)).castSucc).not))))).congr
      fun _ _ _ _ ↦ by simp only [Fin.snoc_last, Fin.snoc_castSucc]
  refine (h1.and (h2.and (h3.and (h4.and h5)))).congr fun _ _ hV _ ↦ ?_
  rw [isStrictWellOrder_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ?_
  exact ⟨fun h S hS ↦ h S ((setMem_powersetSet_iff hV).mpr hS),
    fun h S hS ↦ h S ((setMem_powersetSet_iff hV).mp hS)⟩

/-- `xs e = epsRel hV (xs α)` is `UniformFODef`. -/
theorem UniformFODef.eq_epsRel {n : ℕ} (e α : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ xs e = epsRel hV (xs α)) :=
  (UniformFODef.all ((UniformFODef.of_mem (Fin.last n) e.castSucc).iff
    (UniformFODef.bdEx α.castSucc (UniformFODef.bdEx α.castSucc.castSucc
      ((UniformFODef.of_mem (Fin.last (n + 1)).castSucc (Fin.last (n + 2))).and
        (UniformFODef.eq_kuratowskiPair (Fin.last n).castSucc.castSucc
          (Fin.last (n + 1)).castSucc (Fin.last (n + 2)))))))).congr fun _ _ hV _ ↦ by
    simp only [Fin.snoc_last, Fin.snoc_castSucc]
    refine ⟨fun h ↦ ext_of_model hV fun p ↦ (h p).trans ?_, fun h p ↦ ?_⟩
    · rw [setMem_epsRel_iff]
      exact ⟨fun ⟨x, hx, y, hy, hxy, heq⟩ ↦ ⟨x, y, hx, hy, hxy, heq⟩,
        fun ⟨x, y, hx, hy, hxy, heq⟩ ↦ ⟨x, hx, y, hy, hxy, heq⟩⟩
    · rw [h, setMem_epsRel_iff]
      exact ⟨fun ⟨x, y, hx, hy, hxy, heq⟩ ↦ ⟨x, hx, y, hy, hxy, heq⟩,
        fun ⟨x, hx, y, hy, hxy, heq⟩ ↦ ⟨x, y, hx, hy, hxy, heq⟩⟩

/-- `IsOrderIso hV (xs f) (xs a) (xs r) (xs b) (xs s)` is `UniformFODef`. -/
theorem UniformFODef.isOrderIso {n : ℕ} (f a r b s : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦
      IsOrderIso hV (xs f) (xs a) (xs r) (xs b) (xs s)) := by
  have hpres : UniformFODef (fun V _ hV (xs : Fin n → V) ↦
      ∀ x y : V, x ∈ₛ xs a → y ∈ₛ xs a →
        (kuratowskiPair hV x y ∈ₛ xs r ↔
          ∃ fx fy : V, kuratowskiPair hV x fx ∈ₛ xs f ∧ kuratowskiPair hV y fy ∈ₛ xs f ∧
            kuratowskiPair hV fx fy ∈ₛ xs s)) :=
    (UniformFODef.bdAll a (UniformFODef.bdAll a.castSucc
      ((UniformFODef.mem_kuratowskiPair r.castSucc.castSucc (Fin.last n).castSucc
          (Fin.last (n + 1))).iff
        (UniformFODef.ex (UniformFODef.ex
          ((UniformFODef.mem_kuratowskiPair f.castSucc.castSucc.castSucc.castSucc
              (Fin.last n).castSucc.castSucc.castSucc (Fin.last (n + 2)).castSucc).and
            ((UniformFODef.mem_kuratowskiPair f.castSucc.castSucc.castSucc.castSucc
                (Fin.last (n + 1)).castSucc.castSucc (Fin.last (n + 3))).and
              (UniformFODef.mem_kuratowskiPair s.castSucc.castSucc.castSucc.castSucc
                (Fin.last (n + 2)).castSucc (Fin.last (n + 3)))))))))).congr
      fun _ _ _ _ ↦ by
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exact ⟨fun h x y hx hy ↦ h x hx y hy, fun h x hx y hy ↦ h x y hx hy⟩
  refine ((UniformFODef.isBijInto f a b).and hpres).congr fun _ _ hV _ ↦ ?_
  rw [isOrderIso_iff]
  refine and_congr_right fun hbij ↦ ⟨fun h x y hx hy ↦ ?_, fun h x y hx hy ↦ ?_⟩
  · have hfx := (fnApp_mem_of_isMapInto hV hbij.isMapInto hx).1
    have hfy := (fnApp_mem_of_isMapInto hV hbij.isMapInto hy).1
    have hfn := isMapInto_isFn hV hbij.isMapInto
    refine (h x y hx hy).trans ⟨fun ⟨fx, fy, h1, h2, h3⟩ ↦ ?_, fun hp ↦ ⟨_, _, hfx, hfy, hp⟩⟩
    rwa [fnApp_eq_of_mem hV hfn h1, fnApp_eq_of_mem hV hfn h2]
  · have hfx := (fnApp_mem_of_isMapInto hV hbij.isMapInto hx).1
    have hfy := (fnApp_mem_of_isMapInto hV hbij.isMapInto hy).1
    have hfn := isMapInto_isFn hV hbij.isMapInto
    refine (h x y hx hy).trans ⟨fun hp ↦ ⟨_, _, hfx, hfy, hp⟩, fun ⟨fx, fy, h1, h2, h3⟩ ↦ ?_⟩
    rw [fnApp_eq_of_mem hV hfn h1, fnApp_eq_of_mem hV hfn h2]
    exact h3

/-! ### 2. Zermelo's well-ordering theorem via $c$-chains -/

section PredSet

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)

/-- The initial segment `{y ∈ₛ W | (y, x)_V ∈ₛ R}` of `x` in `(W, R)`. -/
noncomputable def predSet (W R x : V) : V :=
  let φ : Language.set.BoundedFormula Empty 4 :=
    BoundedFormula.isAppliedB 0 (Fin.last 3) 1
  sepFormulaSet hV φ ![R, x] W

/-- Membership characterization for `predSet hV W R x`. -/
@[simp]
theorem setMem_predSet_iff {W R x y : V} :
    y ∈ₛ predSet hV W R x ↔ y ∈ₛ W ∧ kuratowskiPair hV y x ∈ₛ R := by
  dsimp only [predSet]
  rw [setMem_sepFormulaSet_iff]
  simp only [BoundedFormula.realize_isAppliedB, isKuratowskiPair_iff_eq hV, Fin.snoc_last]
  exact and_congr_right fun _ ↦
    ⟨fun ⟨_, hp, heq⟩ ↦ heq ▸ hp, fun h ↦ ⟨_, h, rfl⟩⟩

end PredSet

/-- `xs p = predSet hV (xs w) (xs r) (xs x)` is `UniformFODef`. -/
theorem UniformFODef.eq_predSet {n : ℕ} (p w r x : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ xs p = predSet hV (xs w) (xs r) (xs x)) :=
  (UniformFODef.all ((UniformFODef.of_mem (Fin.last n) p.castSucc).iff
    ((UniformFODef.of_mem (Fin.last n) w.castSucc).and
      (UniformFODef.mem_kuratowskiPair r.castSucc (Fin.last n) x.castSucc)))).congr
    fun _ _ hV _ ↦ by
      simp only [Fin.snoc_last, Fin.snoc_castSucc]
      refine ⟨fun h ↦ ext_of_model hV fun y ↦ (h y).trans (setMem_predSet_iff hV).symm,
        fun h y ↦ ?_⟩
      rw [h, setMem_predSet_iff]

section Zermelo

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)

private def IsCChain (A c W R : V) : Prop :=
  IsStrictWellOrder hV R W ∧ (∀ x : V, x ∈ₛ W → x ∈ₛ A) ∧
    ∀ x : V, x ∈ₛ W → kuratowskiPair hV (sdiffSet hV A (predSet hV W R x)) x ∈ₛ c

private lemma uniformFODef_isCChain {n : ℕ} (a c w r : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ IsCChain hV (xs a) (xs c) (xs w) (xs r)) :=
  have h1 : UniformFODef (fun V _ hV (xs : Fin n → V) ↦ IsStrictWellOrder hV (xs r) (xs w)) :=
    UniformFODef.isStrictWellOrder r w
  have h2 : UniformFODef (fun V _ (_ : V ⊨ zfcMinusTheory) (xs : Fin n → V) ↦
      ∀ x : V, x ∈ₛ xs w → x ∈ₛ xs a) :=
    UniformFODef.isSubset w a
  have h3 : UniformFODef (fun V _ hV (xs : Fin n → V) ↦
      ∀ x : V, x ∈ₛ xs w →
        kuratowskiPair hV (sdiffSet hV (xs a) (predSet hV (xs w) (xs r) x)) x ∈ₛ xs c) :=
    (UniformFODef.bdAll w
      (UniformFODef.letUnique₁ (fun _ _ hV ys ↦ predSet hV (ys w.castSucc) (ys r.castSucc)
          (ys (Fin.last n)))
        (UniformFODef.eq_predSet (Fin.last (n + 1)) w.castSucc.castSucc r.castSucc.castSucc
          (Fin.last n).castSucc)
        (UniformFODef.letUnique₁ (fun _ _ hV zs ↦ sdiffSet hV (zs a.castSucc.castSucc)
            (zs (Fin.last (n + 1))))
          (UniformFODef.eq_sdiffSet (Fin.last (n + 2)) a.castSucc.castSucc.castSucc
            (Fin.last (n + 1)).castSucc)
          (UniformFODef.mem_kuratowskiPair c.castSucc.castSucc.castSucc
            (Fin.last (n + 2)) (Fin.last n).castSucc.castSucc)))).congr
      fun _ _ _ _ ↦ by simp only [Fin.snoc_last, Fin.snoc_castSucc]
  (h1.and (h2.and h3)).congr fun _ _ _ _ ↦ Iff.rfl

private lemma cChain_comparable {A c W₁ R₁ W₂ R₂ : V}
    (hc_fn : IsFn hV c) (h1 : IsCChain hV A c W₁ R₁) (h2 : IsCChain hV A c W₂ R₂) :
    (∀ x : V, x ∈ₛ W₁ → x ∈ₛ W₂ ∧ predSet hV W₁ R₁ x = predSet hV W₂ R₂ x) ∨
      (∀ x : V, x ∈ₛ W₂ → x ∈ₛ W₁ ∧ predSet hV W₂ R₂ x = predSet hV W₁ R₁ x) := by
  have hPredEqU : UniformFODef (fun V _ hV (xs : Fin 5 → V) ↦
      predSet hV (xs 0) (xs 1) (xs 4) = predSet hV (xs 2) (xs 3) (xs 4)) :=
    (UniformFODef.ex (UniformFODef.ex
      ((UniformFODef.eq_predSet 5 0 1 4).and
        ((UniformFODef.eq_predSet 6 2 3 4).and (UniformFODef.of_eq 5 6))))).congr
      fun _ _ _ xs ↦ by
        dsimp only [Fin.snoc]
        exact ⟨fun ⟨_, _, h1, h2, heq⟩ ↦ h1.symm.trans (heq.trans h2),
          fun h ↦ ⟨_, _, rfl, rfl, h⟩⟩
  have hPredEq : UniformFODef (fun V _ hV (xs : Fin 5 → V) ↦
      xs 4 ∈ₛ xs 2 ∧ predSet hV (xs 0) (xs 1) (xs 4) = predSet hV (xs 2) (xs 3) (xs 4)) :=
    (UniformFODef.of_mem 4 2).and hPredEqU
  have hI_def : FODefOn V (fun xs : Fin 5 → V ↦
      xs 4 ∈ₛ xs 2 ∧ predSet hV (xs 0) (xs 1) (xs 4) = predSet hV (xs 2) (xs 3) (xs 4) ∧
      ∀ y : V, kuratowskiPair hV y (xs 4) ∈ₛ xs 1 →
        y ∈ₛ xs 2 ∧ predSet hV (xs 0) (xs 1) y = predSet hV (xs 2) (xs 3) y) :=
    ((UniformFODef.of_mem 4 2).and (hPredEqU.and
      (UniformFODef.all ((UniformFODef.mem_kuratowskiPair 1 5 4).imp
        (UniformFODef.relabel ![0, 1, 2, 3, 5] hPredEq))))).foDefOn V hV |>.congr fun _ ↦ by
      dsimp only [Fin.snoc]; rfl
  let I := FODefOn.sepSet hV hI_def ![W₁, R₁, W₂, R₂] W₁
  have hI_mem : ∀ x : V, x ∈ₛ I ↔ x ∈ₛ W₁ ∧ x ∈ₛ W₂ ∧
      predSet hV W₁ R₁ x = predSet hV W₂ R₂ x ∧
      ∀ y : V, kuratowskiPair hV y x ∈ₛ R₁ →
        y ∈ₛ W₂ ∧ predSet hV W₁ R₁ y = predSet hV W₂ R₂ y := fun x ↦ by
    rw [FODefOn.setMem_sepSet_iff]
    exact Iff.rfl
  have hI_init₁ : ∀ x y : V, x ∈ₛ I → y ∈ₛ W₁ → kuratowskiPair hV y x ∈ₛ R₁ → y ∈ₛ I := by
    intro x y hxI hyW₁ hyx
    obtain ⟨hxW₁, -, -, hI_all⟩ := (hI_mem x).mp hxI
    obtain ⟨hyW₂, hpy⟩ := hI_all y hyx
    refine (hI_mem y).mpr ⟨hyW₁, hyW₂, hpy, fun z hzy ↦ ?_⟩
    obtain ⟨z', y', hz'W₁, -, heq⟩ := ((isRelOn_iff hV).mp h1.1.1) _ hzy
    obtain ⟨rfl, -⟩ := (kuratowskiPair_inj hV).mp heq
    exact hI_all z (h1.1.2.2.1 z y x hz'W₁ hyW₁ hxW₁ hzy hyx)
  have hI_init₂ : ∀ x y : V, x ∈ₛ I → y ∈ₛ W₂ → kuratowskiPair hV y x ∈ₛ R₂ → y ∈ₛ I := by
    intro x y hxI hyW₂ hyx
    obtain ⟨hxW₁, -, hpx, hI_all⟩ := (hI_mem x).mp hxI
    have hy₁ : y ∈ₛ predSet hV W₁ R₁ x := hpx ▸ (setMem_predSet_iff hV).mpr ⟨hyW₂, hyx⟩
    obtain ⟨hyW₁, hyx₁⟩ := (setMem_predSet_iff hV).mp hy₁
    exact hI_init₁ x y hxI hyW₁ hyx₁
  have hmin_pred : ∀ {W R : V}, IsStrictWellOrder hV R W → (∀ x : V, x ∈ₛ I → x ∈ₛ W) →
      (∀ x y : V, x ∈ₛ I → y ∈ₛ W → kuratowskiPair hV y x ∈ₛ R → y ∈ₛ I) →
      I ≠ W → ∃ x : V, x ∈ₛ W ∧ ¬ (x ∈ₛ I) ∧ predSet hV W R x = I := by
    intro W R hW hIW hinit hne
    have hdiff_ne : ∃ z : V, z ∈ₛ sdiffSet hV W I := by
      by_contra hem
      apply hne
      refine ext_of_model hV fun z ↦ ⟨hIW z, fun hzW ↦ ?_⟩
      by_contra hzI
      exact hem ⟨z, (setMem_sdiffSet_iff hV).mpr ⟨hzW, hzI⟩⟩
    obtain ⟨m, hm, hmin⟩ := hW.2.2.2.2 (sdiffSet hV W I)
      (fun z hz ↦ ((setMem_sdiffSet_iff hV).mp hz).1) hdiff_ne
    obtain ⟨hmW, hmI⟩ := (setMem_sdiffSet_iff hV).mp hm
    refine ⟨m, hmW, hmI, ext_of_model hV fun y ↦ ⟨fun hy ↦ ?_, fun hyI ↦ ?_⟩⟩
    · obtain ⟨hyW, hym⟩ := (setMem_predSet_iff hV).mp hy
      by_contra hyI
      exact hmin y ((setMem_sdiffSet_iff hV).mpr ⟨hyW, hyI⟩) hym
    · refine (setMem_predSet_iff hV).mpr ⟨hIW y hyI, ?_⟩
      rcases hW.2.2.2.1 y m (hIW y hyI) hmW with hlt | rfl | hgt
      · exact hlt
      · exact (hmI hyI).elim
      · exact (hmI (hinit y m hyI hmW hgt)).elim
  by_cases hIW₁ : I = W₁
  · left; intro x hxW₁
    obtain ⟨-, hxW₂, hpx, -⟩ := (hI_mem x).mp (hIW₁ ▸ hxW₁)
    exact ⟨hxW₂, hpx⟩
  · by_cases hIW₂ : I = W₂
    · right; intro x hxW₂
      obtain ⟨hxW₁, -, hpx, -⟩ := (hI_mem x).mp (hIW₂ ▸ hxW₂)
      exact ⟨hxW₁, hpx.symm⟩
    · obtain ⟨x₁, hx₁W₁, hx₁I, hp₁⟩ := hmin_pred h1.1 (fun x hx ↦ ((hI_mem x).mp hx).1)
        hI_init₁ hIW₁
      obtain ⟨x₂, hx₂W₂, hx₂I, hp₂⟩ := hmin_pred h2.1 (fun x hx ↦ ((hI_mem x).mp hx).2.1)
        hI_init₂ hIW₂
      have hc₁ := h1.2.2 x₁ hx₁W₁
      have hc₂ := h2.2.2 x₂ hx₂W₂
      rw [hp₁] at hc₁; rw [hp₂] at hc₂
      obtain rfl : x₁ = x₂ := hc_fn.2 _ x₁ x₂ hc₁ hc₂
      exfalso
      apply hx₁I
      refine (hI_mem x₁).mpr ⟨hx₁W₁, hx₂W₂, hp₁.trans hp₂.symm, fun y hyx₁ ↦ ?_⟩
      have hyI : y ∈ₛ I := by
        obtain ⟨a, _, ha, -, heq⟩ := ((isRelOn_iff hV).mp h1.1.1) _ hyx₁
        exact hp₁ ▸ (setMem_predSet_iff hV).mpr
          ⟨((kuratowskiPair_inj hV).mp heq).1 ▸ ha, hyx₁⟩
      obtain ⟨-, hyW₂, hpy, -⟩ := (hI_mem y).mp hyI
      exact ⟨hyW₂, hpy⟩

/-- Zermelo's well-ordering theorem: every set `A : V` in `V ⊨ zfcMinusTheory` admits an internal
strict well-ordering `R ⊆ A × A`. -/
theorem zermelo_wellOrdering (A : V) : ∃ R : V, IsStrictWellOrder hV R A := by
  let Ppos := FODefOn.sepSet hV (FODefOn.ex (FODefOn.of_mem 1 0)) ![] (powersetSet hV A)
  have hPpos_mem : ∀ S : V, S ∈ₛ Ppos ↔ (∀ z : V, z ∈ₛ S → z ∈ₛ A) ∧ ∃ z : V, z ∈ₛ S := by
    intro S
    rw [FODefOn.setMem_sepSet_iff, setMem_powersetSet_iff]
    exact Iff.rfl
  obtain ⟨c, hc1, hc2, hc3⟩ := exists_choice_of_model hV Ppos fun S hS ↦
    ((hPpos_mem S).mp hS).2
  have hc_fn : IsFn hV c := by
    refine (isFn_iff hV).mpr ⟨fun p hp ↦ ?_, fun S z₁ z₂ h1 h2 ↦ ?_⟩
    · obtain ⟨S, -, z, -, heq⟩ := hc1 p hp
      exact ⟨S, z, (isKuratowskiPair_iff_eq hV).mp heq⟩
    · exact hc3 S z₁ z₂ _ _ h1 h2 (isKuratowskiPair_kuratowskiPair hV S z₁)
        (isKuratowskiPair_kuratowskiPair hV S z₂)
  let C := FODefOn.sepSet hV
    ((UniformFODef.ex (UniformFODef.ex
      ((UniformFODef.eq_kuratowskiPair 2 3 4).and
        (uniformFODef_isCChain 0 1 3 4)))).foDefOn V hV)
    ![A, c] (cartProd hV (powersetSet hV A) (powersetSet hV (cartProd hV A A)))
  have hC_mem : ∀ W R : V, kuratowskiPair hV W R ∈ₛ C ↔ IsCChain hV A c W R := fun W R ↦ by
    rw [FODefOn.setMem_sepSet_iff]
    simp only [setMem_cartProd_iff, setMem_powersetSet_iff]
    constructor
    · rintro ⟨-, W', R', heq, hch⟩
      obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp heq
      exact hch
    · intro hch
      refine ⟨⟨W, R, fun z hz ↦ hch.2.1 z hz, fun p hp ↦ ?_, rfl⟩, W, R, rfl, hch⟩
      obtain ⟨x, y, hx, hy, rfl⟩ := ((isRelOn_iff hV).mp hch.1.1) p hp
      exact ⟨x, y, hch.2.1 x hx, hch.2.1 y hy, rfl⟩
  have hW_def : FODefOn V (fun xs : Fin 3 → V ↦
      ∃ W R : V, kuratowskiPair hV W R ∈ₛ xs 0 ∧ xs 2 ∈ₛ W) :=
    (UniformFODef.ex (UniformFODef.ex
      ((UniformFODef.mem_kuratowskiPair 0 3 4).and (UniformFODef.of_mem 2 3)))).foDefOn V hV
  let Wstar := FODefOn.sepSet hV hW_def ![C, A] A
  have hR_def : FODefOn V (fun xs : Fin 3 → V ↦
      ∃ W R : V, kuratowskiPair hV W R ∈ₛ xs 0 ∧ xs 2 ∈ₛ R) :=
    (UniformFODef.ex (UniformFODef.ex
      ((UniformFODef.mem_kuratowskiPair 0 3 4).and (UniformFODef.of_mem 2 4)))).foDefOn V hV
  let Rstar := FODefOn.sepSet hV hR_def ![C, A] (cartProd hV A A)
  have hWstar_mem : ∀ x : V, x ∈ₛ Wstar ↔ ∃ W R : V, IsCChain hV A c W R ∧ x ∈ₛ W := fun x ↦ by
    rw [FODefOn.setMem_sepSet_iff]
    exact ⟨fun ⟨_, W, R, hC, hxW⟩ ↦ ⟨W, R, (hC_mem W R).mp hC, hxW⟩,
      fun ⟨W, R, hch, hxW⟩ ↦ ⟨hch.2.1 x hxW, W, R, (hC_mem W R).mpr hch, hxW⟩⟩
  have hRstar_mem : ∀ p : V, p ∈ₛ Rstar ↔ ∃ W R : V, IsCChain hV A c W R ∧ p ∈ₛ R := fun p ↦ by
    rw [FODefOn.setMem_sepSet_iff, setMem_cartProd_iff]
    refine ⟨fun ⟨_, W, R, hC, hpR⟩ ↦ ⟨W, R, (hC_mem W R).mp hC, hpR⟩,
      fun ⟨W, R, hch, hpR⟩ ↦ ⟨?_, W, R, (hC_mem W R).mpr hch, hpR⟩⟩
    obtain ⟨x, y, hx, hy, rfl⟩ := ((isRelOn_iff hV).mp hch.1.1) p hpR
    exact ⟨x, y, hch.2.1 x hx, hch.2.1 y hy, rfl⟩
  have hrel_agree : ∀ {W₁ R₁ W₂ R₂ : V}, IsCChain hV A c W₁ R₁ → IsCChain hV A c W₂ R₂ →
      ∀ x y : V, x ∈ₛ W₁ → y ∈ₛ W₁ → kuratowskiPair hV x y ∈ₛ R₂ →
        kuratowskiPair hV x y ∈ₛ R₁ := by
    intro W₁ R₁ W₂ R₂ h1 h2 x y hxW₁ hyW₁ hxyR₂
    have hyW₂ : y ∈ₛ W₂ := by
      obtain ⟨_, y', -, hy', heq⟩ := ((isRelOn_iff hV).mp h2.1.1) _ hxyR₂
      exact ((kuratowskiPair_inj hV).mp heq).2 ▸ hy'
    have hxW₂ : x ∈ₛ W₂ := by
      obtain ⟨x', _, hx', -, heq⟩ := ((isRelOn_iff hV).mp h2.1.1) _ hxyR₂
      exact ((kuratowskiPair_inj hV).mp heq).1 ▸ hx'
    rcases cChain_comparable hV hc_fn h1 h2 with hsub | hsub
    · have hy_eq := (hsub y hyW₁).2
      have hmem : x ∈ₛ predSet hV W₁ R₁ y :=
        hy_eq ▸ (setMem_predSet_iff hV).mpr ⟨hxW₂, hxyR₂⟩
      exact ((setMem_predSet_iff hV).mp hmem).2
    · have hy_eq := (hsub y hyW₂).2
      have hmem : x ∈ₛ predSet hV W₁ R₁ y :=
        hy_eq ▸ (setMem_predSet_iff hV).mpr ⟨hxW₂, hxyR₂⟩
      exact ((setMem_predSet_iff hV).mp hmem).2
  have hpred_star : ∀ {W R x : V}, IsCChain hV A c W R → x ∈ₛ W →
      predSet hV Wstar Rstar x = predSet hV W R x := by
    intro W R x hch hxW
    refine ext_of_model hV fun y ↦ ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
    · obtain ⟨hyWstar, hyx⟩ := (setMem_predSet_iff hV).mp hy
      obtain ⟨W'', R'', hch'', hyx''⟩ := (hRstar_mem _).mp hyx
      obtain ⟨y', x', hy'', hx'', heq⟩ := ((isRelOn_iff hV).mp hch''.1.1) _ hyx''
      obtain ⟨hy_eq, hx_eq⟩ := (kuratowskiPair_inj hV).mp heq
      have hyW'' : y ∈ₛ W'' := hy_eq ▸ hy''
      have hxW'' : x ∈ₛ W'' := hx_eq ▸ hx''
      rcases cChain_comparable hV hc_fn hch hch'' with hsub | hsub
      · exact (hsub x hxW).2 ▸ (setMem_predSet_iff hV).mpr ⟨hyW'', hyx''⟩
      · exact (hsub x hxW'').2.symm ▸ (setMem_predSet_iff hV).mpr ⟨hyW'', hyx''⟩
    · obtain ⟨hyW, hyx⟩ := (setMem_predSet_iff hV).mp hy
      exact (setMem_predSet_iff hV).mpr
        ⟨(hWstar_mem y).mpr ⟨W, R, hch, hyW⟩, (hRstar_mem _).mpr ⟨W, R, hch, hyx⟩⟩
  have hstar_pair : ∀ {x y : V}, x ∈ₛ Wstar → y ∈ₛ Wstar →
      ∃ W R : V, IsCChain hV A c W R ∧ x ∈ₛ W ∧ y ∈ₛ W := by
    intro x y hx hy
    obtain ⟨W₁, R₁, h1, hx1⟩ := (hWstar_mem x).mp hx
    obtain ⟨W₂, R₂, h2, hy2⟩ := (hWstar_mem y).mp hy
    rcases cChain_comparable hV hc_fn h1 h2 with hsub | hsub
    · exact ⟨W₂, R₂, h2, (hsub x hx1).1, hy2⟩
    · exact ⟨W₁, R₁, h1, hx1, (hsub y hy2).1⟩
  have hstar_chain : IsCChain hV A c Wstar Rstar := by
    refine ⟨(isStrictWellOrder_iff hV).mpr ⟨(isRelOn_iff hV).mpr fun p hp ↦ ?_,
        fun x hx hxx ↦ ?_, fun x y z hx hy hz hxy hyz ↦ ?_, fun x y hx hy ↦ ?_,
        fun S hS hne ↦ ?_⟩,
      fun x hx ↦ let ⟨W, _, hch, hxW⟩ := (hWstar_mem x).mp hx; hch.2.1 x hxW,
      fun x hx ↦ ?_⟩
    · obtain ⟨W, R, hch, hpR⟩ := (hRstar_mem p).mp hp
      obtain ⟨x, y, hxW, hyW, rfl⟩ := ((isRelOn_iff hV).mp hch.1.1) p hpR
      exact ⟨x, y, (hWstar_mem x).mpr ⟨W, R, hch, hxW⟩,
        (hWstar_mem y).mpr ⟨W, R, hch, hyW⟩, rfl⟩
    · obtain ⟨W, R, hch, hxW⟩ := (hWstar_mem x).mp hx
      obtain ⟨W', R', hch', hxx'⟩ := (hRstar_mem _).mp hxx
      exact hch.1.2.1 x hxW (hrel_agree hch hch' x x hxW hxW hxx')
    · obtain ⟨W₁, R₁, hch₁, hx₁, hy₁⟩ := hstar_pair hx hy
      obtain ⟨W₂, R₂, hch₂, hxy₂⟩ := (hRstar_mem _).mp hxy
      obtain ⟨W₃, R₃, hch₃, hyz₃⟩ := (hRstar_mem _).mp hyz
      obtain ⟨W, R, hch, hxW, hzW⟩ := hstar_pair hx hz
      have hyW : y ∈ₛ W ∨ True := Or.inr trivial
      obtain ⟨W₀, R₀, hch₀, hx₀, hy₀, hz₀⟩ :
          ∃ W₀ R₀ : V, IsCChain hV A c W₀ R₀ ∧ x ∈ₛ W₀ ∧ y ∈ₛ W₀ ∧ z ∈ₛ W₀ := by
        rcases cChain_comparable hV hc_fn hch hch₁ with hsub | hsub
        · exact ⟨W₁, R₁, hch₁, hx₁, hy₁, (hsub z hzW).1⟩
        · exact ⟨W, R, hch, hxW, (hsub y hy₁).1, hzW⟩
      exact (hRstar_mem _).mpr ⟨W₀, R₀, hch₀, hch₀.1.2.2.1 x y z hx₀ hy₀ hz₀
        (hrel_agree hch₀ hch₂ x y hx₀ hy₀ hxy₂)
        (hrel_agree hch₀ hch₃ y z hy₀ hz₀ hyz₃)⟩
    · obtain ⟨W, R, hch, hxW, hyW⟩ := hstar_pair hx hy
      rcases hch.1.2.2.2.1 x y hxW hyW with hlt | rfl | hgt
      · exact Or.inl ((hRstar_mem _).mpr ⟨W, R, hch, hlt⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ((hRstar_mem _).mpr ⟨W, R, hch, hgt⟩))
    · obtain ⟨a, haS⟩ := hne
      obtain ⟨W, R, hch, haW⟩ := (hWstar_mem a).mp (hS a haS)
      obtain ⟨m, hm, hmin⟩ := hch.1.2.2.2.2 (interSet hV S W)
        (fun z hz ↦ ((setMem_interSet_iff hV).mp hz).2)
        ⟨a, (setMem_interSet_iff hV).mpr ⟨haS, haW⟩⟩
      obtain ⟨hmS, hmW⟩ := (setMem_interSet_iff hV).mp hm
      refine ⟨m, hmS, fun z hzS hzm ↦ ?_⟩
      obtain ⟨W', R', hch', hzm'⟩ := (hRstar_mem _).mp hzm
      have hzW : z ∈ₛ W := by
        have hmem : z ∈ₛ predSet hV Wstar Rstar m :=
          (setMem_predSet_iff hV).mpr ⟨hS z hzS, hzm⟩
        rw [hpred_star hch hmW] at hmem
        exact ((setMem_predSet_iff hV).mp hmem).1
      exact hmin z ((setMem_interSet_iff hV).mpr ⟨hzS, hzW⟩)
        (hrel_agree hch hch' z m hzW hmW hzm')
    · obtain ⟨W, R, hch, hxW⟩ := (hWstar_mem x).mp hx
      rw [hpred_star hch hxW]
      exact hch.2.2 x hxW
  have hWstar_eq : Wstar = A := by
    by_contra hne
    let D := sdiffSet hV A Wstar
    have hD_Ppos : D ∈ₛ Ppos := (hPpos_mem D).mpr
      ⟨fun z hz ↦ ((setMem_sdiffSet_iff hV).mp hz).1, by
        by_contra hem
        apply hne
        refine ext_of_model hV fun z ↦ ⟨hstar_chain.2.1 z, fun hzA ↦ ?_⟩
        by_contra hzW
        exact hem ⟨z, (setMem_sdiffSet_iff hV).mpr ⟨hzA, hzW⟩⟩⟩
    obtain ⟨a₀, ha₀D, p, hpc, hp_pair⟩ := hc2 D hD_Ppos
    have ha₀_pair : kuratowskiPair hV D a₀ ∈ₛ c :=
      ((isKuratowskiPair_iff_eq hV).mp hp_pair) ▸ hpc
    obtain ⟨ha₀A, ha₀W⟩ := (setMem_sdiffSet_iff hV).mp ha₀D
    let W' := insertSet hV a₀ Wstar
    let R' := unionSet hV Rstar (FODefOn.imageSet hV
      (FODefOn.eq_kuratowskiPair hV 2 1 0) ![a₀] Wstar (fun x _ y₁ y₂ h1 h2 ↦ by
        change y₁ = kuratowskiPair hV x a₀ at h1
        change y₂ = kuratowskiPair hV x a₀ at h2
        exact h1.trans h2.symm))
    have hR'_mem : ∀ p : V, p ∈ₛ R' ↔ p ∈ₛ Rstar ∨ ∃ x : V, x ∈ₛ Wstar ∧
        p = kuratowskiPair hV x a₀ := fun p ↦ by
      rw [setMem_unionSet_iff, FODefOn.setMem_imageSet_iff]
      exact Iff.rfl
    have hW'_sub : ∀ x : V, x ∈ₛ W' → x ∈ₛ A := fun x hx ↦ by
      rcases (setMem_insertSet_iff hV).mp hx with rfl | hxW
      exacts [ha₀A, hstar_chain.2.1 x hxW]
    have hpred_W' : ∀ x : V, x ∈ₛ Wstar → predSet hV W' R' x = predSet hV Wstar Rstar x := by
      intro x hxW
      refine ext_of_model hV fun y ↦ ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
      · obtain ⟨hyW', hyx⟩ := (setMem_predSet_iff hV).mp hy
        rcases (hR'_mem _).mp hyx with hyxR | ⟨z, -, heq⟩
        · obtain ⟨y', _, hy'W, _, heq'⟩ := ((isRelOn_iff hV).mp hstar_chain.1.1) _ hyxR
          exact (setMem_predSet_iff hV).mpr ⟨((kuratowskiPair_inj hV).mp heq').1 ▸ hy'W, hyxR⟩
        · exact (ha₀W (((kuratowskiPair_inj hV).mp heq).2 ▸ hxW)).elim
      · obtain ⟨hyW, hyx⟩ := (setMem_predSet_iff hV).mp hy
        exact (setMem_predSet_iff hV).mpr
          ⟨(setMem_insertSet_iff hV).mpr (Or.inr hyW), (hR'_mem _).mpr (Or.inl hyx)⟩
    have hpred_a₀ : predSet hV W' R' a₀ = Wstar := by
      refine ext_of_model hV fun y ↦ ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
      · obtain ⟨_, hya⟩ := (setMem_predSet_iff hV).mp hy
        rcases (hR'_mem _).mp hya with hyaR | ⟨z, hzW, heq⟩
        · obtain ⟨_, y', _, hy'W, heq'⟩ := ((isRelOn_iff hV).mp hstar_chain.1.1) _ hyaR
          exact (ha₀W (((kuratowskiPair_inj hV).mp heq').2 ▸ hy'W)).elim
        · exact ((kuratowskiPair_inj hV).mp heq).1 ▸ hzW
      · exact (setMem_predSet_iff hV).mpr
          ⟨(setMem_insertSet_iff hV).mpr (Or.inr hy), (hR'_mem _).mpr (Or.inr ⟨y, hy, rfl⟩)⟩
    have hW'_chain : IsCChain hV A c W' R' := by
      refine ⟨(isStrictWellOrder_iff hV).mpr ⟨(isRelOn_iff hV).mpr fun p hp ↦ ?_,
          fun x hx hxx ↦ ?_, fun x y z hx hy hz hxy hyz ↦ ?_, fun x y hx hy ↦ ?_,
          fun S hS hne' ↦ ?_⟩, hW'_sub, fun x hx ↦ ?_⟩
      · rcases (hR'_mem p).mp hp with hpR | ⟨x, hxW, rfl⟩
        · obtain ⟨x, y, hxW, hyW, rfl⟩ := ((isRelOn_iff hV).mp hstar_chain.1.1) p hpR
          exact ⟨x, y, (setMem_insertSet_iff hV).mpr (Or.inr hxW),
            (setMem_insertSet_iff hV).mpr (Or.inr hyW), rfl⟩
        · exact ⟨x, a₀, (setMem_insertSet_iff hV).mpr (Or.inr hxW),
            (setMem_insertSet_iff hV).mpr (Or.inl rfl), rfl⟩
      · rcases (hR'_mem _).mp hxx with hxxR | ⟨w, hwW, heq⟩
        · obtain ⟨x', _, hx'W, _, heq'⟩ := ((isRelOn_iff hV).mp hstar_chain.1.1) _ hxxR
          have hxW : x ∈ₛ Wstar := ((kuratowskiPair_inj hV).mp heq').1 ▸ hx'W
          exact hstar_chain.1.2.1 x hxW hxxR
        · obtain ⟨rfl, hxa⟩ := (kuratowskiPair_inj hV).mp heq
          exact ha₀W (hxa ▸ hwW)
      · rcases (hR'_mem _).mp hyz with hyzR | ⟨w, hwW, heq⟩
        · obtain ⟨y', z', hy'W, hz'W, heq'⟩ := ((isRelOn_iff hV).mp hstar_chain.1.1) _ hyzR
          have hyW : y ∈ₛ Wstar := ((kuratowskiPair_inj hV).mp heq').1 ▸ hy'W
          have hzW : z ∈ₛ Wstar := ((kuratowskiPair_inj hV).mp heq').2 ▸ hz'W
          rcases (hR'_mem _).mp hxy with hxyR | ⟨u, _, heq''⟩
          · obtain ⟨x', _, hx'W, _, heq'''⟩ := ((isRelOn_iff hV).mp hstar_chain.1.1) _ hxyR
            have hxW : x ∈ₛ Wstar := ((kuratowskiPair_inj hV).mp heq''').1 ▸ hx'W
            exact (hR'_mem _).mpr (Or.inl (hstar_chain.1.2.2.1 x y z hxW hyW hzW hxyR hyzR))
          · exact (ha₀W (((kuratowskiPair_inj hV).mp heq'').2 ▸ hyW)).elim
        · obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp heq
          rcases (hR'_mem _).mp hxy with hxyR | ⟨u, _, heq''⟩
          · obtain ⟨x', _, hx'W, _, heq'''⟩ := ((isRelOn_iff hV).mp hstar_chain.1.1) _ hxyR
            exact (hR'_mem _).mpr (Or.inr ⟨x, ((kuratowskiPair_inj hV).mp heq''').1 ▸ hx'W, rfl⟩)
          · exact (ha₀W (((kuratowskiPair_inj hV).mp heq'').2 ▸ hwW)).elim
      · rcases (setMem_insertSet_iff hV).mp hx with rfl | hxW <;>
          rcases (setMem_insertSet_iff hV).mp hy with rfl | hyW
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ((hR'_mem _).mpr (Or.inr ⟨y, hyW, rfl⟩)))
        · exact Or.inl ((hR'_mem _).mpr (Or.inr ⟨x, hxW, rfl⟩))
        · rcases hstar_chain.1.2.2.2.1 x y hxW hyW with hlt | rfl | hgt
          · exact Or.inl ((hR'_mem _).mpr (Or.inl hlt))
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr ((hR'_mem _).mpr (Or.inl hgt)))
      · by_cases hSW : ∃ w : V, w ∈ₛ interSet hV S Wstar
        · obtain ⟨m, hm, hmin⟩ := hstar_chain.1.2.2.2.2 (interSet hV S Wstar)
            (fun w hw ↦ ((setMem_interSet_iff hV).mp hw).2) hSW
          obtain ⟨hmS, hmW⟩ := (setMem_interSet_iff hV).mp hm
          refine ⟨m, hmS, fun z hzS hzm ↦ ?_⟩
          rcases (hR'_mem _).mp hzm with hzmR | ⟨w, _, heq⟩
          · obtain ⟨z', _, hz'W, _, heq'⟩ := ((isRelOn_iff hV).mp hstar_chain.1.1) _ hzmR
            exact hmin z ((setMem_interSet_iff hV).mpr
              ⟨hzS, ((kuratowskiPair_inj hV).mp heq').1 ▸ hz'W⟩) hzmR
          · exact ha₀W (((kuratowskiPair_inj hV).mp heq).2 ▸ hmW)
        · obtain ⟨w, hwS⟩ := hne'
          have hwW : ¬ (w ∈ₛ Wstar) := fun h ↦ hSW ⟨w, (setMem_interSet_iff hV).mpr ⟨hwS, h⟩⟩
          have hwa : w = a₀ := ((setMem_insertSet_iff hV).mp (hS w hwS)).elim id
            fun h ↦ (hwW h).elim
          refine ⟨a₀, hwa ▸ hwS, fun z hzS hza ↦ ?_⟩
          rcases (hR'_mem _).mp hza with hzaR | ⟨u, huW, heq⟩
          · obtain ⟨_, a', _, ha'W, heq'⟩ := ((isRelOn_iff hV).mp hstar_chain.1.1) _ hzaR
            exact ha₀W (((kuratowskiPair_inj hV).mp heq').2 ▸ ha'W)
          · exact hSW ⟨z, (setMem_interSet_iff hV).mpr
              ⟨hzS, ((kuratowskiPair_inj hV).mp heq).1 ▸ huW⟩⟩
      · rcases (setMem_insertSet_iff hV).mp hx with rfl | hxW
        · rw [hpred_a₀]
          exact ha₀_pair
        · rw [hpred_W' x hxW]
          exact hstar_chain.2.2 x hxW
    exact ha₀W ((hWstar_mem a₀).mpr ⟨W', R', hW'_chain, (setMem_insertSet_iff hV).mpr (Or.inl rfl)⟩)
  exact ⟨Rstar, hWstar_eq ▸ hstar_chain.1⟩

end Zermelo

/-! ### 3. Ordinal rigidity and ordinal collapse -/

section OrdinalCollapse

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)

/-- Internal restriction of a relation `R` to pairs whose coordinates lie in `B`. -/
noncomputable def restrictRel (R B : V) : V :=
  let φ : Language.set.BoundedFormula Empty 3 :=
    (bmem (3 : Fin 5) 0 ⊓ (bmem (4 : Fin 5) 0 ⊓ isPairB 2 3 4)).ex.ex
  sepFormulaSet hV φ ![B] R

/-- Membership characterization for `restrictRel hV R B`. -/
@[simp]
theorem setMem_restrictRel_iff {R B p : V} :
    p ∈ₛ restrictRel hV R B ↔
      p ∈ₛ R ∧ ∃ x y : V, x ∈ₛ B ∧ y ∈ₛ B ∧ p = kuratowskiPair hV x y := by
  dsimp only [restrictRel]
  rw [setMem_sepFormulaSet_iff]
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_bmem,
    realize_isPairB_iff_isKuratowskiPair, isKuratowskiPair_iff_eq hV]
  exact and_congr_right fun _ ↦
    ⟨fun ⟨x, y, hx, hy, heq⟩ ↦ ⟨x, y, hx, hy, heq⟩,
      fun ⟨x, y, hx, hy, heq⟩ ↦ ⟨x, y, hx, hy, heq⟩⟩

/-- Internal composition `g ∘ f` on domain `a` for internal maps `f : a → b` and `g : b → c`. -/
noncomputable def compFn (g f a : V) : V :=
  let φ : Language.set.BoundedFormula Empty 4 :=
    (isPairB (3 : Fin 7) 4 5 ⊓ (BoundedFormula.isAppliedB 1 4 6 ⊓
      BoundedFormula.isAppliedB 0 6 5)).ex.ex.ex
  sepFormulaSet hV φ ![g, f] (cartProd hV a (sUnionSet hV (sUnionSet hV g)))

/-- Membership characterization for `compFn hV g f a`. -/
@[simp]
theorem setMem_compFn_iff {g f a p : V} :
    p ∈ₛ compFn hV g f a ↔ ∃ x z : V, x ∈ₛ a ∧
      (∃ y : V, kuratowskiPair hV x y ∈ₛ f ∧ kuratowskiPair hV y z ∈ₛ g) ∧
      p = kuratowskiPair hV x z := by
  dsimp only [compFn]
  rw [setMem_sepFormulaSet_iff, setMem_cartProd_iff]
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_isPairB_iff_isKuratowskiPair, BoundedFormula.realize_isAppliedB,
    isKuratowskiPair_iff_eq hV]
  constructor
  · rintro ⟨⟨x, z, hx, -, rfl⟩, x', z', y, heq, ⟨w₁, hxy, hxy_eq⟩, ⟨w₂, hyz, hyz_eq⟩⟩
    change kuratowskiPair hV x z = kuratowskiPair hV x' z' at heq
    change w₁ ∈ₛ f at hxy
    change w₁ = kuratowskiPair hV x' y at hxy_eq
    change w₂ ∈ₛ g at hyz
    change w₂ = kuratowskiPair hV y z' at hyz_eq
    obtain ⟨hx_eq, hz_eq⟩ := (kuratowskiPair_inj hV).mp heq
    have hxy' : kuratowskiPair hV x y ∈ₛ f := by rw [hx_eq, ← hxy_eq]; exact hxy
    have hyz' : kuratowskiPair hV y z ∈ₛ g := by rw [hz_eq, ← hyz_eq]; exact hyz
    exact ⟨x, z, hx, ⟨y, hxy', hyz'⟩, rfl⟩
  · rintro ⟨x, z, hx, ⟨y, hxy, hyz⟩, rfl⟩
    obtain ⟨_, t, _, ht, hp⟩ := isKuratowskiPair_kuratowskiPair hV y z
    have hzs : z ∈ₛ sUnionSet hV (sUnionSet hV g) :=
      (setMem_sUnionSet_iff hV).mpr ⟨t, (setMem_sUnionSet_iff hV).mpr
        ⟨kuratowskiPair hV y z, hyz, (hp t).mpr (Or.inr rfl)⟩, (ht z).mpr (Or.inr rfl)⟩
    exact ⟨⟨x, z, hx, hzs, rfl⟩, x, z, y, rfl, ⟨_, hxy, rfl⟩, ⟨_, hyz, rfl⟩⟩

private lemma isOrderIso_comp_inv {f₁ f₂ A R β₁ β₂ : V}
    (hf₁ : IsOrderIso hV f₁ A R β₁ (epsRel hV β₁))
    (hf₂ : IsOrderIso hV f₂ A R β₂ (epsRel hV β₂)) :
    IsOrderIso hV (compFn hV f₂ (invFn hV f₁ A β₁) β₁) β₁ (epsRel hV β₁) β₂ (epsRel hV β₂) := by
  let g := invFn hV f₁ A β₁
  have hg : IsBijInto hV g β₁ A := invFn_isBijInto hV hf₁.1
  let h := compFn hV f₂ g β₁
  have hh_map : IsMapInto hV h β₁ β₂ := by
    refine (isMapInto_iff hV).mpr ⟨fun p hp ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨x, z, hx, ⟨y, -, hyz⟩, rfl⟩ := (setMem_compFn_iff hV).mp hp
      obtain ⟨y', z', -, hz'β₂, heq⟩ := ((isMapInto_iff hV).mp hf₂.1.isMapInto).1 _ hyz
      exact ⟨x, z, hx, ((kuratowskiPair_inj hV).mp heq).2 ▸ hz'β₂, rfl⟩
    · have hyA := (fnApp_mem_of_isMapInto hV hg.isMapInto hx).2
      have hmem₁ := (fnApp_mem_of_isMapInto hV hg.isMapInto hx).1
      have hmem₂ := (fnApp_mem_of_isMapInto hV hf₂.1.isMapInto hyA).1
      refine ⟨fnApp hV f₂ (fnApp hV g x),
        (setMem_compFn_iff hV).mpr ⟨x, _, hx, ⟨_, hmem₁, hmem₂⟩, rfl⟩, fun z' hz' ↦ ?_⟩
      obtain ⟨x', z'', -, ⟨y', hy', hz''⟩, heq⟩ := (setMem_compFn_iff hV).mp hz'
      obtain ⟨hx_eq, hz_eq⟩ := (kuratowskiPair_inj hV).mp heq
      have hy'' : kuratowskiPair hV x y' ∈ₛ g := by rwa [hx_eq]
      have hz''' : kuratowskiPair hV y' z' ∈ₛ f₂ := by rwa [hz_eq]
      have hy_eq : y' = fnApp hV g x :=
        (isMapInto_isFn hV hg.isMapInto).2 x y' _ hy'' hmem₁
      exact (isMapInto_isFn hV hf₂.1.isMapInto).2 _ z' _ (hy_eq ▸ hz''') hmem₂
  have hh_app : ∀ x : V, x ∈ₛ β₁ → fnApp hV h x = fnApp hV f₂ (fnApp hV g x) := fun x hx ↦
    fnApp_eq_of_mem hV (isMapInto_isFn hV hh_map)
      ((setMem_compFn_iff hV).mpr ⟨x, _, hx, ⟨_, (fnApp_mem_of_isMapInto hV hg.isMapInto hx).1,
        (fnApp_mem_of_isMapInto hV hf₂.1.isMapInto
          (fnApp_mem_of_isMapInto hV hg.isMapInto hx).2).1⟩, rfl⟩)
  refine (isOrderIso_iff hV).mpr ⟨(isBijInto_iff_fnApp hV).mpr ⟨hh_map, fun x₁ x₂ hx₁ hx₂ heq ↦ ?_,
      fun z hz ↦ ?_⟩, fun x y hx hy ↦ ?_⟩
  · rw [hh_app x₁ hx₁, hh_app x₂ hx₂] at heq
    have hx₁A := (fnApp_mem_of_isMapInto hV hg.isMapInto hx₁).2
    have hx₂A := (fnApp_mem_of_isMapInto hV hg.isMapInto hx₂).2
    have hgy := (isInjOn_iff_fnApp hV hf₂.1.isMapInto).mp hf₂.1.isInjOn _ _ hx₁A hx₂A heq
    exact (isInjOn_iff_fnApp hV hg.isMapInto).mp hg.isInjOn x₁ x₂ hx₁ hx₂ hgy
  · obtain ⟨y, hyA, hyz⟩ := (isSurjOnto_iff_fnApp hV hf₂.1.isMapInto).mp hf₂.1.isSurjOnto z hz
    obtain ⟨x, hx, hxy⟩ := (isSurjOnto_iff_fnApp hV hg.isMapInto).mp hg.isSurjOnto y hyA
    exact ⟨x, hx, by rw [hh_app x hx, hxy, hyz]⟩
  · rw [hh_app x hx, hh_app y hy]
    have hxA := (fnApp_mem_of_isMapInto hV hg.isMapInto hx).2
    have hyA := (fnApp_mem_of_isMapInto hV hg.isMapInto hy).2
    have h1 := (hf₁.2 (fnApp hV g x) (fnApp hV g y) hxA hyA).symm
    have hfx : fnApp hV f₁ (fnApp hV g x) = x := fnApp_invFn_right hV hf₁.1 hx
    have hfy : fnApp hV f₁ (fnApp hV g y) = y := fnApp_invFn_right hV hf₁.1 hy
    rw [hfx, hfy] at h1
    exact h1.trans (hf₂.2 (fnApp hV g x) (fnApp hV g y) hxA hyA)

/-- Ordinal rigidity: any internal order isomorphism between internal ordinals `(α, ∈)` and
`(β, ∈)` forces `α = β` and `f = id_α`. -/
theorem ordinal_rigidity {f α β : V} (hα : IsOrdinal α) (hβ : IsOrdinal β)
    (hf : IsOrderIso hV f α (epsRel hV α) β (epsRel hV β)) :
    α = β ∧ ∀ x : V, x ∈ₛ α → fnApp hV f x = x := by
  have hbij := (isOrderIso_epsRel_iff hV).mp hf
  have hfix : ∀ x : V, x ∈ₛ α → fnApp hV f x = x := by
    by_contra hne
    push Not at hne
    have hS_def : FODefOn V (fun xs : Fin 2 → V ↦ ¬ (kuratowskiPair hV (xs 1) (xs 1) ∈ₛ xs 0)) :=
      (FODefOn.mem_kuratowskiPair hV 0 1 1).not
    let S := FODefOn.sepSet hV hS_def ![f] α
    have hS_mem : ∀ x : V, x ∈ₛ S ↔ x ∈ₛ α ∧ fnApp hV f x ≠ x := fun x ↦ by
      rw [FODefOn.setMem_sepSet_iff]
      change x ∈ₛ α ∧ ¬ (kuratowskiPair hV x x ∈ₛ f) ↔ _
      exact and_congr_right fun hx ↦
        not_congr ⟨fun hm ↦ fnApp_eq_of_mem hV (isMapInto_isFn hV hbij.1.isMapInto) hm,
          fun heq ↦ by
            nth_rw 2 [← heq]
            exact (fnApp_mem_of_isMapInto hV hbij.1.isMapInto hx).1⟩
    obtain ⟨x₀, hx₀α, hx₀ne⟩ := hne
    obtain ⟨m, hmS, hmin⟩ := hα.2.2.2.2 S (fun z hz ↦ ((hS_mem z).mp hz).1)
      ⟨x₀, (hS_mem x₀).mpr ⟨hx₀α, hx₀ne⟩⟩
    obtain ⟨hmα, hmne⟩ := (hS_mem m).mp hmS
    apply hmne
    refine ext_of_model hV fun z ↦ ⟨fun hzm ↦ ?_, fun hzm ↦ ?_⟩
    · have hzβ : z ∈ₛ β :=
        hβ.1.mem_trans (fnApp_mem_of_isMapInto hV hbij.1.isMapInto hmα).2 hzm
      obtain ⟨ξ, hξα, hξz⟩ :=
        (isSurjOnto_iff_fnApp hV hbij.1.isMapInto).mp hbij.1.isSurjOnto z hzβ
      have hξm : ξ ∈ₛ m := ((kuratowskiPair_mem_epsRel_iff hV).mp ((hbij.2 ξ m hξα hmα).mpr
        (hξz.symm ▸ hzm))).2.2
      have hξ_fix : fnApp hV f ξ = ξ := by
        by_contra hξne
        exact hmin ξ ((hS_mem ξ).mpr ⟨hξα, hξne⟩) hξm
      exact (hξz ▸ hξ_fix) ▸ hξm
    · have hzα : z ∈ₛ α := hα.1.mem_trans hmα hzm
      have hz_fix : fnApp hV f z = z := by
        by_contra hzne
        exact hmin z ((hS_mem z).mpr ⟨hzα, hzne⟩) hzm
      exact hz_fix ▸ (hbij.2 z m hzα hmα).mp
        ((kuratowskiPair_mem_epsRel_iff hV).mpr ⟨hzα, hmα, hzm⟩)
  refine ⟨ext_of_model hV fun z ↦ ⟨fun hzα ↦ ?_, fun hzβ ↦ ?_⟩, hfix⟩
  · exact hfix z hzα ▸ (fnApp_mem_of_isMapInto hV hbij.1.isMapInto hzα).2
  · obtain ⟨x, hxα, hxz⟩ := (isSurjOnto_iff_fnApp hV hbij.1.isMapInto).mp hbij.1.isSurjOnto z hzβ
    rw [← hxz, hfix x hxα]
    exact hxα

private lemma ordinal_collapse_unique {f₁ f₂ A R β₁ β₂ : V}
    (hβ₁ : IsOrdinal β₁) (hβ₂ : IsOrdinal β₂)
    (hf₁ : IsOrderIso hV f₁ A R β₁ (epsRel hV β₁))
    (hf₂ : IsOrderIso hV f₂ A R β₂ (epsRel hV β₂)) : β₁ = β₂ ∧ f₁ = f₂ := by
  have hiso := isOrderIso_comp_inv hV hf₁ hf₂
  obtain ⟨rfl, hfix⟩ := ordinal_rigidity hV hβ₁ hβ₂ hiso
  refine ⟨rfl, isMapInto_ext hV hf₁.1.isMapInto hf₂.1.isMapInto fun x hxA ↦ ?_⟩
  have hmem := (fnApp_mem_of_isMapInto hV hf₁.1.isMapInto hxA).2
  have hfix' := hfix (fnApp hV f₁ x) hmem
  have happ : fnApp hV (compFn hV f₂ (invFn hV f₁ A β₁) β₁) (fnApp hV f₁ x) =
      fnApp hV f₂ (fnApp hV (invFn hV f₁ A β₁) (fnApp hV f₁ x)) := by
    let g := invFn hV f₁ A β₁
    have hg : IsBijInto hV g β₁ A := invFn_isBijInto hV hf₁.1
    have hmem₁ := (fnApp_mem_of_isMapInto hV hg.isMapInto hmem).1
    have hxA' := (fnApp_mem_of_isMapInto hV hg.isMapInto hmem).2
    have hmem₂ := (fnApp_mem_of_isMapInto hV hf₂.1.isMapInto hxA').1
    refine fnApp_eq_of_mem hV (isMapInto_isFn hV hiso.1.isMapInto) ?_
    exact (setMem_compFn_iff hV).mpr ⟨_, _, hmem, ⟨_, hmem₁, hmem₂⟩, rfl⟩
  rw [happ, fnApp_invFn_left hV hf₁.1 hxA] at hfix'
  exact hfix'.symm

private lemma isOrdinal_of_isTransitiveSet_of_isOrdinal (hV : V ⊨ zfcMinusTheory) {α : V}
    (htr : IsTransitiveSet α) (hmem : ∀ β : V, β ∈ₛ α → IsOrdinal β) : IsOrdinal α := by
  refine (isOrdinal_iff).mpr ⟨htr, fun x hx ↦ (hmem x hx).notMem_self,
    fun x y z _ _ hz hxy hyz ↦ (hmem z hz).isTransitiveSet.mem_trans hyz hxy,
    fun x y hx hy ↦ ordinal_trichotomy hV (hmem x hx) (hmem y hy),
    fun S hS ⟨a, haS⟩ ↦ ?_⟩
  have ha := isOrdinal_succSet hV (hmem a (hS a haS))
  obtain ⟨m, hm, hmin⟩ := ha.2.2.2.2 (interSet hV S (succSet hV a))
    (fun w hw ↦ ((setMem_interSet_iff hV).mp hw).2)
    ⟨a, (setMem_interSet_iff hV).mpr ⟨haS, (setMem_succSet_iff hV).mpr (Or.inr rfl)⟩⟩
  obtain ⟨hmS, hma⟩ := (setMem_interSet_iff hV).mp hm
  exact ⟨m, hmS, fun z hzS hzm ↦
    hmin z ((setMem_interSet_iff hV).mpr ⟨hzS, ha.isTransitiveSet.mem_trans hma hzm⟩) hzm⟩

private def HasCollapse (A R x β f : V) : Prop :=
  IsOrdinal β ∧
    IsOrderIso hV f (predSet hV A R x) (restrictRel hV R (predSet hV A R x)) β (epsRel hV β)

end OrdinalCollapse

private lemma uniformFODef_eq_restrictRel {n : ℕ} (r r0 b : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ xs r = restrictRel hV (xs r0) (xs b)) :=
  (UniformFODef.all ((UniformFODef.of_mem (Fin.last n) r.castSucc).iff
    ((UniformFODef.of_mem (Fin.last n) r0.castSucc).and
      (UniformFODef.bdEx b.castSucc (UniformFODef.bdEx b.castSucc.castSucc
        (UniformFODef.eq_kuratowskiPair (Fin.last n).castSucc.castSucc
          (Fin.last (n + 1)).castSucc (Fin.last (n + 2)))))))).congr fun _ _ hV _ ↦ by
    simp only [Fin.snoc_last, Fin.snoc_castSucc]
    refine ⟨fun h ↦ ext_of_model hV fun q ↦ (h q).trans ?_, fun h q ↦ ?_⟩
    · rw [setMem_restrictRel_iff]
      exact and_congr_right fun _ ↦
        ⟨fun ⟨x, hx, y, hy, heq⟩ ↦ ⟨x, y, hx, hy, heq⟩,
          fun ⟨x, y, hx, hy, heq⟩ ↦ ⟨x, hx, y, hy, heq⟩⟩
    · rw [h, setMem_restrictRel_iff]
      exact and_congr_right fun _ ↦
        ⟨fun ⟨x, y, hx, hy, heq⟩ ↦ ⟨x, hx, y, hy, heq⟩,
          fun ⟨x, hx, y, hy, heq⟩ ↦ ⟨x, y, hx, hy, heq⟩⟩

private lemma uniformFODef_hasCollapse {n : ℕ} (a r x β f : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦
      HasCollapse hV (xs a) (xs r) (xs x) (xs β) (xs f)) :=
  ((UniformFODef.isOrdinal β).and
    (UniformFODef.letUnique₁ (fun _ _ hV ys ↦ predSet hV (ys a) (ys r) (ys x))
      (UniformFODef.eq_predSet (Fin.last n) a.castSucc r.castSucc x.castSucc)
      (UniformFODef.letUnique₁ (fun _ _ hV zs ↦ restrictRel hV (zs r.castSucc) (zs (Fin.last n)))
        (uniformFODef_eq_restrictRel (Fin.last (n + 1)) r.castSucc.castSucc (Fin.last n).castSucc)
        (UniformFODef.letUnique₁ (fun _ _ hV ws ↦ epsRel hV (ws β.castSucc.castSucc))
          (UniformFODef.eq_epsRel (Fin.last (n + 2)) β.castSucc.castSucc.castSucc)
          (UniformFODef.isOrderIso f.castSucc.castSucc.castSucc (Fin.last n).castSucc.castSucc
            (Fin.last (n + 1)).castSucc β.castSucc.castSucc.castSucc (Fin.last (n + 2))))))).congr
    fun _ _ _ _ ↦ by
      simp only [Fin.snoc_last, Fin.snoc_castSucc]
      exact Iff.rfl

section OrdinalCollapseMain

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)

private lemma hasCollapse_restrict {A R y z β f : V} (hR : IsStrictWellOrder hV R A)
    (hyA : y ∈ₛ A) (hz : z ∈ₛ predSet hV A R y) (hcol : HasCollapse hV A R y β f) :
    HasCollapse hV A R z (fnApp hV f z) (restrictFn hV f (predSet hV A R z)) := by
  have hβ := hcol.1
  have hf := (isOrderIso_epsRel_iff hV).mp hcol.2
  have hzA := ((setMem_predSet_iff hV).mp hz).1
  have hz_sub : ∀ w : V, w ∈ₛ predSet hV A R z → w ∈ₛ predSet hV A R y := fun w hw ↦
    (setMem_predSet_iff hV).mpr ⟨((setMem_predSet_iff hV).mp hw).1,
      hR.2.2.1 w z y ((setMem_predSet_iff hV).mp hw).1 hzA hyA
        ((setMem_predSet_iff hV).mp hw).2 ((setMem_predSet_iff hV).mp hz).2⟩
  have hγ_ord : IsOrdinal (fnApp hV f z) :=
    hβ.mem_isOrdinal (fnApp_mem_of_isMapInto hV hf.1.isMapInto hz).2
  let fz := restrictFn hV f (predSet hV A R z)
  have hfz_map : IsMapInto hV fz (predSet hV A R z) (fnApp hV f z) := by
    refine (isMapInto_iff hV).mpr ⟨fun p hp ↦ ?_, fun w hw ↦ ?_⟩
    · obtain ⟨hpf, w, u, hwz, rfl⟩ := (setMem_restrictFn_iff hV).mp hp
      have hwy := hz_sub w hwz
      have hu_eq : fnApp hV f w = u := fnApp_eq_of_mem hV (isMapInto_isFn hV hf.1.isMapInto) hpf
      have hlt := (hf.2 w z hwy hz).mp
        ((setMem_restrictRel_iff hV).mpr ⟨((setMem_predSet_iff hV).mp hwz).2, w, z, hwy, hz, rfl⟩)
      exact ⟨w, u, hwz, hu_eq ▸ hlt, rfl⟩
    · have hwy := hz_sub w hw
      have hmem := (fnApp_mem_of_isMapInto hV hf.1.isMapInto hwy).1
      refine ⟨fnApp hV f w, (setMem_restrictFn_iff hV).mpr ⟨hmem, w, _, hw, rfl⟩, fun u hu ↦ ?_⟩
      exact (isMapInto_isFn hV hf.1.isMapInto).2 w u _
        ((setMem_restrictFn_iff hV).mp hu).1 hmem
  have hfz_app : ∀ w : V, w ∈ₛ predSet hV A R z → fnApp hV fz w = fnApp hV f w := fun w hw ↦
    fnApp_eq_of_mem hV (isMapInto_isFn hV hfz_map)
      ((setMem_restrictFn_iff hV).mpr ⟨(fnApp_mem_of_isMapInto hV hf.1.isMapInto
        (hz_sub w hw)).1, w, _, hw, rfl⟩)
  refine ⟨hγ_ord, (isOrderIso_epsRel_iff hV).mpr ⟨(isBijInto_iff_fnApp hV).mpr
      ⟨hfz_map, fun w₁ w₂ hw₁ hw₂ heq ↦ ?_, fun η hη ↦ ?_⟩, fun w₁ w₂ hw₁ hw₂ ↦ ?_⟩⟩
  · rw [hfz_app w₁ hw₁, hfz_app w₂ hw₂] at heq
    exact (isInjOn_iff_fnApp hV hf.1.isMapInto).mp hf.1.isInjOn w₁ w₂
      (hz_sub w₁ hw₁) (hz_sub w₂ hw₂) heq
  · have hηβ : η ∈ₛ β := hβ.1.mem_trans (fnApp_mem_of_isMapInto hV hf.1.isMapInto hz).2 hη
    obtain ⟨w, hwy, hwη⟩ := (isSurjOnto_iff_fnApp hV hf.1.isMapInto).mp hf.1.isSurjOnto η hηβ
    have hwz : w ∈ₛ predSet hV A R z := (setMem_predSet_iff hV).mpr
      ⟨((setMem_predSet_iff hV).mp hwy).1,
        ((setMem_restrictRel_iff hV).mp ((hf.2 w z hwy hz).mpr (hwη ▸ hη))).1⟩
    exact ⟨w, hwz, (hfz_app w hwz).trans hwη⟩
  · rw [hfz_app w₁ hw₁, hfz_app w₂ hw₂]
    have h1 := hf.2 w₁ w₂ (hz_sub w₁ hw₁) (hz_sub w₂ hw₂)
    simp only [setMem_restrictRel_iff]
    constructor
    · rintro ⟨hwR, -⟩
      exact h1.mp ((setMem_restrictRel_iff hV).mpr
        ⟨hwR, w₁, w₂, hz_sub w₁ hw₁, hz_sub w₂ hw₂, rfl⟩)
    · intro hlt
      exact ⟨((setMem_restrictRel_iff hV).mp (h1.mpr hlt)).1, w₁, w₂, hw₁, hw₂, rfl⟩

private lemma collapse_of_subset {A R S : V} (hR : IsStrictWellOrder hV R A)
    (hSA : ∀ x : V, x ∈ₛ S → x ∈ₛ A)
    (hSdown : ∀ y z : V, y ∈ₛ S → z ∈ₛ A → kuratowskiPair hV z y ∈ₛ R → z ∈ₛ S)
    (hScol : ∀ y : V, y ∈ₛ S → ∃ β f : V, HasCollapse hV A R y β f) :
    ∃ α f : V, IsOrdinal α ∧ IsOrderIso hV f S (restrictRel hV R S) α (epsRel hV α) := by
  have hPord : FODefOn V (fun xs : Fin 4 → V ↦
      ∃ f : V, HasCollapse hV (xs 0) (xs 1) (xs 2) (xs 3) f) :=
    (UniformFODef.ex (uniformFODef_hasCollapse 0 1 2 3 4)).foDefOn V hV
  have huniq_ord : ∀ y : V, y ∈ₛ S → ∀ β₁ β₂ : V,
      (∃ f₁ : V, HasCollapse hV A R y β₁ f₁) → (∃ f₂ : V, HasCollapse hV A R y β₂ f₂) →
      β₁ = β₂ := by
    rintro y _ β₁ β₂ ⟨f₁, hβ₁, hf₁⟩ ⟨f₂, hβ₂, hf₂⟩
    exact (ordinal_collapse_unique hV hβ₁ hβ₂ hf₁ hf₂).1
  let α := FODefOn.imageSet hV hPord ![A, R] S (fun y hy β₁ β₂ h1 h2 ↦
    huniq_ord y hy β₁ β₂ h1 h2)
  have hα_mem : ∀ β : V, β ∈ₛ α ↔ ∃ y : V, y ∈ₛ S ∧ ∃ f : V, HasCollapse hV A R y β f := fun β ↦ by
    rw [FODefOn.setMem_imageSet_iff]
    exact Iff.rfl
  have hα_trans : IsTransitiveSet α := (isTransitiveSet_iff).mpr fun β hβα γ hγβ ↦ by
    obtain ⟨y, hyS, f, hcol⟩ := (hα_mem β).mp hβα
    have hf := (isOrderIso_epsRel_iff hV).mp hcol.2
    obtain ⟨z, hzy, hfz⟩ := (isSurjOnto_iff_fnApp hV hf.1.isMapInto).mp hf.1.isSurjOnto γ hγβ
    obtain ⟨hzA, hzyR⟩ := (setMem_predSet_iff hV).mp hzy
    have hzS : z ∈ₛ S := hSdown y z hyS hzA hzyR
    exact (hα_mem γ).mpr ⟨z, hzS, _, hfz ▸ hasCollapse_restrict hV hR (hSA y hyS) hzy hcol⟩
  have hα_ord : IsOrdinal α := isOrdinal_of_isTransitiveSet_of_isOrdinal hV hα_trans fun β hβα ↦ by
    obtain ⟨_, -, _, hβ, -⟩ := (hα_mem β).mp hβα; exact hβ
  have hPmap : FODefOn V (fun xs : Fin 4 → V ↦
      ∃ β f : V, HasCollapse hV (xs 0) (xs 1) (xs 2) β f ∧
        xs 3 = kuratowskiPair hV (xs 2) β) :=
    (UniformFODef.ex (UniformFODef.ex
      ((uniformFODef_hasCollapse 0 1 2 4 5).and
        (UniformFODef.eq_kuratowskiPair 3 2 4)))).foDefOn V hV
  let f := FODefOn.imageSet hV hPmap ![A, R] S (fun y hy p₁ p₂ h1 h2 ↦ by
    obtain ⟨β₁, f₁, hc₁, hp₁⟩ := h1
    obtain ⟨β₂, f₂, hc₂, hp₂⟩ := h2
    change p₁ = kuratowskiPair hV y β₁ at hp₁
    change p₂ = kuratowskiPair hV y β₂ at hp₂
    rw [hp₁, hp₂]
    exact congrArg (kuratowskiPair hV y) (huniq_ord y hy β₁ β₂ ⟨f₁, hc₁⟩ ⟨f₂, hc₂⟩))
  have hf_mem : ∀ p : V, p ∈ₛ f ↔ ∃ y : V, y ∈ₛ S ∧
      ∃ β g : V, HasCollapse hV A R y β g ∧ p = kuratowskiPair hV y β := fun p ↦ by
    rw [FODefOn.setMem_imageSet_iff]
    exact Iff.rfl
  have hf_map : IsMapInto hV f S α := by
    refine (isMapInto_iff hV).mpr ⟨fun p hp ↦ ?_, fun y hy ↦ ?_⟩
    · obtain ⟨y, hyS, β, g, hc, rfl⟩ := (hf_mem p).mp hp
      exact ⟨y, β, hyS, (hα_mem β).mpr ⟨y, hyS, g, hc⟩, rfl⟩
    · obtain ⟨β, g, hc⟩ := hScol y hy
      refine ⟨β, (hf_mem _).mpr ⟨y, hy, β, g, hc, rfl⟩, fun β' hβ' ↦ ?_⟩
      obtain ⟨y', _, β'', g', hc', heq⟩ := (hf_mem _).mp hβ'
      obtain ⟨hy_eq, hβ_eq⟩ := (kuratowskiPair_inj hV).mp heq
      rw [← hy_eq, ← hβ_eq] at hc'
      exact huniq_ord y hy β' β ⟨g', hc'⟩ ⟨g, hc⟩
  have hf_app : ∀ {y β : V}, y ∈ₛ S → (∃ g : V, HasCollapse hV A R y β g) →
      fnApp hV f y = β := by
    rintro y β hy ⟨g, hc⟩
    exact fnApp_eq_of_mem hV (isMapInto_isFn hV hf_map) ((hf_mem _).mpr ⟨y, hy, β, g, hc, rfl⟩)
  refine ⟨α, f, hα_ord, (isOrderIso_epsRel_iff hV).mpr ⟨(isBijInto_iff_fnApp hV).mpr
      ⟨hf_map, fun y₁ y₂ hy₁ hy₂ heq ↦ ?_, fun β hβα ↦ ?_⟩, fun y₁ y₂ hy₁ hy₂ ↦ ?_⟩⟩
  · obtain ⟨β₁, g₁, hc₁⟩ := hScol y₁ hy₁
    obtain ⟨β₂, g₂, hc₂⟩ := hScol y₂ hy₂
    have hβeq : β₁ = β₂ := by
      rw [← hf_app hy₁ ⟨g₁, hc₁⟩, ← hf_app hy₂ ⟨g₂, hc₂⟩]; exact heq
    rcases hR.2.2.2.1 y₁ y₂ (hSA y₁ hy₁) (hSA y₂ hy₂) with hlt | rfl | hgt
    · have hlt_ord : β₁ ∈ₛ β₂ := by
        have hz : y₁ ∈ₛ predSet hV A R y₂ := (setMem_predSet_iff hV).mpr ⟨hSA y₁ hy₁, hlt⟩
        have hc₁' := hasCollapse_restrict hV hR (hSA y₂ hy₂) hz hc₂
        have hβ₁_eq : β₁ = fnApp hV g₂ y₁ := huniq_ord y₁ hy₁ β₁ _ ⟨g₁, hc₁⟩ ⟨_, hc₁'⟩
        have hmem := (fnApp_mem_of_isMapInto hV
          ((isOrderIso_epsRel_iff hV).mp hc₂.2).1.isMapInto hz).2
        exact hβ₁_eq ▸ hmem
      exact (hc₂.1.notMem_self (hβeq ▸ hlt_ord)).elim
    · rfl
    · have hlt_ord : β₂ ∈ₛ β₁ := by
        have hz : y₂ ∈ₛ predSet hV A R y₁ := (setMem_predSet_iff hV).mpr ⟨hSA y₂ hy₂, hgt⟩
        have hc₂' := hasCollapse_restrict hV hR (hSA y₁ hy₁) hz hc₁
        have hβ₂_eq : β₂ = fnApp hV g₁ y₂ := huniq_ord y₂ hy₂ β₂ _ ⟨g₂, hc₂⟩ ⟨_, hc₂'⟩
        have hmem := (fnApp_mem_of_isMapInto hV
          ((isOrderIso_epsRel_iff hV).mp hc₁.2).1.isMapInto hz).2
        exact hβ₂_eq ▸ hmem
      exact (hc₁.1.notMem_self (hβeq.symm ▸ hlt_ord)).elim
  · obtain ⟨y, hyS, g, hc⟩ := (hα_mem β).mp hβα
    exact ⟨y, hyS, hf_app hyS ⟨g, hc⟩⟩
  · obtain ⟨β₁, g₁, hc₁⟩ := hScol y₁ hy₁
    obtain ⟨β₂, g₂, hc₂⟩ := hScol y₂ hy₂
    rw [hf_app hy₁ ⟨g₁, hc₁⟩, hf_app hy₂ ⟨g₂, hc₂⟩]
    simp only [setMem_restrictRel_iff]
    constructor
    · rintro ⟨hyR, -⟩
      have hz : y₁ ∈ₛ predSet hV A R y₂ := (setMem_predSet_iff hV).mpr ⟨hSA y₁ hy₁, hyR⟩
      have hc₁' := hasCollapse_restrict hV hR (hSA y₂ hy₂) hz hc₂
      have hβ₁_eq : β₁ = fnApp hV g₂ y₁ := huniq_ord y₁ hy₁ β₁ _ ⟨g₁, hc₁⟩ ⟨_, hc₁'⟩
      exact hβ₁_eq ▸ (fnApp_mem_of_isMapInto hV
        ((isOrderIso_epsRel_iff hV).mp hc₂.2).1.isMapInto hz).2
    · intro hβ₁₂
      rcases hR.2.2.2.1 y₁ y₂ (hSA y₁ hy₁) (hSA y₂ hy₂) with hlt | rfl | hgt
      · exact ⟨hlt, y₁, y₂, hy₁, hy₂, rfl⟩
      · have hβeq : β₁ = β₂ := huniq_ord y₁ hy₁ β₁ β₂ ⟨g₁, hc₁⟩ ⟨g₂, hc₂⟩
        exact (hc₁.1.notMem_self (hβeq ▸ hβ₁₂)).elim
      · have hz : y₂ ∈ₛ predSet hV A R y₁ := (setMem_predSet_iff hV).mpr ⟨hSA y₂ hy₂, hgt⟩
        have hc₂' := hasCollapse_restrict hV hR (hSA y₁ hy₁) hz hc₁
        have hβ₂_eq : β₂ = fnApp hV g₁ y₂ := huniq_ord y₂ hy₂ β₂ _ ⟨g₂, hc₂⟩ ⟨_, hc₂'⟩
        have hβ₂₁ : β₂ ∈ₛ β₁ := hβ₂_eq ▸ (fnApp_mem_of_isMapInto hV
          ((isOrderIso_epsRel_iff hV).mp hc₁.2).1.isMapInto hz).2
        exact (hc₁.1.notMem_self (hc₁.1.isTransitiveSet.mem_trans hβ₂₁ hβ₁₂)).elim

/-- Ordinal collapse: every internal strict well-ordering `(A, R)` in `V ⊨ zfcMinusTheory` is
uniquely order-isomorphic to a unique internal ordinal `α`. -/
theorem ordinal_collapse {A R : V} (hR : IsStrictWellOrder hV R A) :
    ∃ α f : V, IsOrdinal α ∧ IsOrderIso hV f A R α (epsRel hV α) ∧
      ∀ α' f' : V, IsOrdinal α' → IsOrderIso hV f' A R α' (epsRel hV α') →
        α' = α ∧ f' = f := by
  let B := FODefOn.sepSet hV
    ((UniformFODef.ex (UniformFODef.ex (uniformFODef_hasCollapse 0 1 2 3 4))).not.foDefOn V hV)
    ![A, R] A
  have hB_mem : ∀ x : V, x ∈ₛ B ↔ x ∈ₛ A ∧ ¬ ∃ β f : V, HasCollapse hV A R x β f := fun x ↦ by
    rw [FODefOn.setMem_sepSet_iff]
    exact Iff.rfl
  have hall_col : ∀ x : V, x ∈ₛ A → ∃ β f : V, HasCollapse hV A R x β f := by
    by_contra hne
    push Not at hne
    obtain ⟨x₀, hx₀A, hx₀_not⟩ := hne
    obtain ⟨m, hmB, hmin⟩ := hR.2.2.2.2 B (fun z hz ↦ ((hB_mem z).mp hz).1)
      ⟨x₀, (hB_mem x₀).mpr ⟨hx₀A, fun ⟨β, f, h⟩ ↦ hx₀_not β f h⟩⟩
    obtain ⟨hmA, hm_not⟩ := (hB_mem m).mp hmB
    apply hm_not
    have hm_col : ∀ y : V, y ∈ₛ predSet hV A R m → ∃ β f : V, HasCollapse hV A R y β f := by
      intro y hy
      by_contra hy_not
      exact hmin y ((hB_mem y).mpr ⟨((setMem_predSet_iff hV).mp hy).1, hy_not⟩)
        ((setMem_predSet_iff hV).mp hy).2
    exact collapse_of_subset hV hR (fun z hz ↦ ((setMem_predSet_iff hV).mp hz).1)
      (fun y z hy hzA hzy ↦ (setMem_predSet_iff hV).mpr ⟨hzA,
        hR.2.2.1 z y m hzA ((setMem_predSet_iff hV).mp hy).1 hmA hzy
          ((setMem_predSet_iff hV).mp hy).2⟩)
      hm_col
  obtain ⟨α, f, hα, hf⟩ := collapse_of_subset hV hR (fun _ h ↦ h) (fun _ _ _ hz _ ↦ hz) hall_col
  have hRA : restrictRel hV R A = R := ext_of_model hV fun p ↦ by
    rw [setMem_restrictRel_iff]
    exact ⟨fun h ↦ h.1, fun hp ↦
      let ⟨x, y, hx, hy, heq⟩ := ((isRelOn_iff hV).mp hR.1) p hp
      ⟨hp, x, y, hx, hy, heq⟩⟩
  rw [hRA] at hf
  exact ⟨α, f, hα, hf, fun α' f' hα' hf' ↦ ordinal_collapse_unique hV hα' hα hf' hf⟩

/-- Every set `A : V` in `V ⊨ zfcMinusTheory` is internally bijective with an internal ordinal
`α`. -/
theorem exists_bij_ordinal (A : V) : ∃ α f : V, IsOrdinal α ∧ IsBijInto hV f A α := by
  obtain ⟨R, hR⟩ := zermelo_wellOrdering hV A
  obtain ⟨α, f, hα, hf, -⟩ := ordinal_collapse hV hR
  exact ⟨α, f, hα, hf.1⟩

end OrdinalCollapseMain

end FirstOrder.Language
