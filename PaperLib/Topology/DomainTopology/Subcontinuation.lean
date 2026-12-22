module

public import PaperLib.Topology.Order.ScottLawson
public import Mathlib.Topology.Order.ScottTopology
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.Sets.Opens
public import Mathlib.Basic.ENNReal.Action

import Mathlib.Basic.ENNReal.Inv
import Mathlib.Order.CompletePartialOrder

/-!
# Lower Semicontinuous Functions, Continuation Functor, and Subcontinuation Functors

This module develops lower semicontinuous $[0, \infty]$-valued functions on an arbitrary topological
space $X$ (`TopologicalSpace.LowerSemicontinuous X`), their pointwise complete lattice and
$\mathbb{R}_{\ge 0}$-cone structure, the Scott topology on `LowerSemicontinuous X`, the
continuation monad / endofunctor $K$ on `TopCat.{u}` (`TopologicalSpace.ContinuationFunctional X`
and `TopCat.continuationFunctor`), subcontinuation endofunctors
(`TopCat.IsSubcontinuationFunctor`), and non-degenerate positive and negative witnesses on `Bool`.

## Main declarations

- `TopologicalSpace.LowerSemicontinuous`: continuous maps $X \to \mathrm{WithScott}\,[0, \infty]$,
  with `DFunLike`, pointwise `PartialOrder`, `OrderBot`, `CompleteLattice`, `AddCommMonoid`,
  `Module NNReal`, threshold constructor `LowerSemicontinuous.ofForallIsOpenIoi`, constant
  `LowerSemicontinuous.one`, open-set indicator `LowerSemicontinuous.indicator`, precomposition
  `LowerSemicontinuous.comap`, and the canonical Scott topology (`Topology.IsScott` and
  `T0Space`).
- `TopologicalSpace.ContinuationFunctional`: Scott-continuous functionals
  $\mathcal{L}(X) \to [0, \infty]$, with `DFunLike`, pointwise `PartialOrder` and
  `CompleteLattice`, weak subbasic topology (`ContinuationFunctional.subbasic`,
  `ContinuationFunctional.specializes_iff_le`, `ContinuationFunctional.instT0Space`), Dirac
  evaluation (`ContinuationFunctional.eval`), and pushforward (`ContinuationFunctional.map`).
- `TopCat.continuationFunctor`, `TopCat.IsSubcontinuationFunctor`,
  `TopCat.isSubcontinuationFunctor_continuationFunctor`: the continuation endofunctor $K$ on
  `TopCat.{u}` and the subcontinuation functor predicate.
- `TopologicalSpace.LowerSemicontinuous.nontrivial_bool`,
  `TopologicalSpace.ContinuationFunctional.nontrivial_bool`,
  `TopologicalSpace.ContinuationFunctional.not_scottContinuous_antitone_bool`: non-degenerate
  positive and negative witnesses on `Bool`.
-/

public section

open CategoryTheory Set Topology

namespace TopologicalSpace

/-! ### 1. Lower Semicontinuous Functions -/

/-- A *lower semicontinuous function* on a topological space $X$ with values in $[0, \infty]$
is a continuous map $h : X \to \mathrm{WithScott}\,[0, \infty]$. -/
structure LowerSemicontinuous (X : Type*) [TopologicalSpace X] where
  /-- Underlying continuous map into `Topology.WithScott ENNReal`. -/
  toContinuousMap : C(X, Topology.WithScott ENNReal)

namespace LowerSemicontinuous

section Basic

variable {X : Type*} [TopologicalSpace X]

instance instFunLike : DFunLike (LowerSemicontinuous X) X (fun _ ↦ ENNReal) where
  coe h x := Topology.WithScott.ofScott (h.toContinuousMap x)
  coe_injective h₁ h₂ h := by
    cases h₁ with
    | mk f₁ =>
      cases h₂ with
      | mk f₂ =>
        congr 1
        ext x
        exact congrFun h x

/-- Coercion of a `LowerSemicontinuous` constructor reduces to `Topology.WithScott.ofScott`. -/
@[simp, grind =]
theorem coe_mk (f : C(X, Topology.WithScott ENNReal)) (x : X) :
    (⟨f⟩ : LowerSemicontinuous X) x = Topology.WithScott.ofScott (f x) :=
  rfl

/-- Two lower semicontinuous functions are equal if they agree pointwise on `X`. -/
@[ext]
theorem ext {h₁ h₂ : LowerSemicontinuous X} (h : ∀ x : X, h₁ x = h₂ x) : h₁ = h₂ :=
  DFunLike.ext h₁ h₂ h

/-- For every lower semicontinuous function `h` and threshold `r : NNReal`, the strict superlevel
set `{x | (r : ENNReal) < h x}` is open in `X`. -/
theorem isOpen_preimage_Ioi (h : LowerSemicontinuous X) (r : NNReal) :
    IsOpen {x : X | (r : ENNReal) < h x} := by
  have hopen : IsOpen (Set.Iic (Topology.WithScott.toScott (r : ENNReal)))ᶜ :=
    isClosed_Iic.isOpen_compl
  have hpre : h.toContinuousMap ⁻¹' (Set.Iic (Topology.WithScott.toScott (r : ENNReal)))ᶜ =
      {x : X | (r : ENNReal) < h x} := by
    ext x
    change ¬ (h x ≤ (r : ENNReal)) ↔ (r : ENNReal) < h x
    exact not_le
  rw [← hpre]
  exact hopen.preimage h.toContinuousMap.continuous

/-- Construct a lower semicontinuous function from a function `f : X → ENNReal` whose strict
superlevel sets `{x | (r : ENNReal) < f x}` are open for all `r : NNReal`. -/
@[expose] def ofForallIsOpenIoi (f : X → ENNReal)
    (hf : ∀ r : NNReal, IsOpen {x : X | (r : ENNReal) < f x}) : LowerSemicontinuous X where
  toContinuousMap :=
    { toFun := fun x ↦ Topology.WithScott.toScott (f x)
      continuous_toFun := by
        rw [continuous_def]
        intro U hU
        let tScott : TopologicalSpace ENNReal := Topology.scott ENNReal Set.univ
        have hScott : @Topology.IsScott ENNReal Set.univ _ tScott := ⟨rfl⟩
        let U₀ : Set ENNReal := Topology.WithScott.ofScott ⁻¹' U
        have hU₀ : @IsOpen ENNReal tScott U₀ := hU
        have hpre₀ : (fun x ↦ Topology.WithScott.toScott (f x)) ⁻¹' U = f ⁻¹' U₀ := rfl
        rw [hpre₀]
        rcases @Topology.IsScott.isOpen_iff_Iic_compl_or_univ ENNReal _ tScott hScott U₀ |>.mp
            hU₀ with hUniv | ⟨c, hcU⟩
        · rw [hUniv, preimage_univ]
          exact isOpen_univ
        · rw [← hcU]
          by_cases hc : c = ⊤
          · have hempty : f ⁻¹' (Set.Iic c)ᶜ = ∅ := by
              ext x
              simp [hc]
            rw [hempty]
            exact isOpen_empty
          · have hpre : f ⁻¹' (Set.Iic c)ᶜ =
                {x : X | ((c.toNNReal : NNReal) : ENNReal) < f x} := by
              ext x
              have hcoe : ((c.toNNReal : NNReal) : ENNReal) = c := ENNReal.coe_toNNReal hc
              simp [hcoe]
            rw [hpre]
            exact hf c.toNNReal }

/-- Definitional formula for `LowerSemicontinuous.ofForallIsOpenIoi`. -/
theorem ofForallIsOpenIoi_def (f : X → ENNReal)
    (hf : ∀ r : NNReal, IsOpen {x : X | (r : ENNReal) < f x}) :
    ⇑(ofForallIsOpenIoi f hf) = f :=
  rfl

/-- Evaluation of `LowerSemicontinuous.ofForallIsOpenIoi`. -/
@[simp, grind =]
theorem ofForallIsOpenIoi_apply (f : X → ENNReal)
    (hf : ∀ r : NNReal, IsOpen {x : X | (r : ENNReal) < f x}) (x : X) :
    ofForallIsOpenIoi f hf x = f x :=
  rfl

end Basic

section OrderAndLattice

variable {X : Type*} [TopologicalSpace X]

/-- Pointwise partial order on `LowerSemicontinuous X`. -/
instance instPartialOrder : PartialOrder (LowerSemicontinuous X) where
  le h₁ h₂ := ∀ x : X, h₁ x ≤ h₂ x
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ x := (h₁ x).trans (h₂ x)
  le_antisymm _ _ h₁ h₂ := ext fun x ↦ le_antisymm (h₁ x) (h₂ x)

/-- Definitional unfolding of `≤` on `LowerSemicontinuous X`. -/
theorem le_def (h₁ h₂ : LowerSemicontinuous X) :
    (h₁ ≤ h₂) = (∀ x : X, h₁ x ≤ h₂ x) :=
  rfl

/-- Pointwise characterization of `≤` on `LowerSemicontinuous X`. -/
@[simp, grind =]
theorem le_iff {h₁ h₂ : LowerSemicontinuous X} : h₁ ≤ h₂ ↔ ∀ x : X, h₁ x ≤ h₂ x :=
  Iff.rfl

/-- The constant zero lower semicontinuous function. -/
instance instZero : Zero (LowerSemicontinuous X) where
  zero := ⟨ContinuousMap.const X (Topology.WithScott.toScott (0 : ENNReal))⟩

/-- Evaluation of the zero lower semicontinuous function. -/
@[simp, grind =]
theorem zero_apply (x : X) : (0 : LowerSemicontinuous X) x = 0 :=
  rfl

instance instInhabited : Inhabited (LowerSemicontinuous X) :=
  ⟨0⟩

/-- The constant zero function is the least element of `LowerSemicontinuous X`. -/
instance instOrderBot : OrderBot (LowerSemicontinuous X) where
  bot := 0
  bot_le _ _ := _root_.bot_le

/-- The bottom element of `LowerSemicontinuous X` equals `0`. -/
@[simp, grind =]
theorem bot_eq_zero : (⊥ : LowerSemicontinuous X) = 0 :=
  rfl

/-- Evaluation of the bottom element of `LowerSemicontinuous X`. -/
@[simp, grind =]
theorem bot_apply (x : X) : (⊥ : LowerSemicontinuous X) x = 0 :=
  rfl

/-- Pointwise supremum of an arbitrary family of lower semicontinuous functions. -/
noncomputable instance instSupSet : SupSet (LowerSemicontinuous X) where
  sSup S :=
    ofForallIsOpenIoi (fun x ↦ ⨆ h ∈ S, h x) fun r ↦ by
      have heq : {x : X | (r : ENNReal) < ⨆ h ∈ S, h x} =
          ⋃ h ∈ S, {x : X | (r : ENNReal) < h x} := by
        ext x
        simp only [mem_ofPred_eq, mem_iUnion]
        constructor
        · intro hlt
          obtain ⟨_, ⟨h, rfl⟩, hlt'⟩ := lt_sSup_iff.mp hlt
          obtain ⟨_, ⟨hh, rfl⟩, hlt''⟩ := lt_sSup_iff.mp hlt'
          exact ⟨h, hh, hlt''⟩
        · rintro ⟨h, hh, hlt⟩
          exact lt_of_lt_of_le hlt (le_iSup₂ (f := fun g (_ : g ∈ S) ↦ g x) h hh)
      rw [heq]
      exact isOpen_biUnion fun h _ ↦ h.isOpen_preimage_Ioi r

/-- Pointwise evaluation of arbitrary suprema in `LowerSemicontinuous X`. -/
@[simp, grind =]
theorem sSup_apply (S : Set (LowerSemicontinuous X)) (x : X) :
    (sSup S) x = ⨆ h ∈ S, h x :=
  rfl

/-- Pointwise evaluation of indexed suprema in `LowerSemicontinuous X`. -/
@[simp, grind =]
theorem iSup_apply {ι : Sort*} (f : ι → LowerSemicontinuous X) (x : X) :
    (⨆ i, f i) x = ⨆ i, f i x := by
  rw [← sSup_range, sSup_apply]
  exact iSup_range

/-- Arbitrary pointwise suprema give `LowerSemicontinuous X` a complete lattice structure. -/
noncomputable instance instCompleteLattice : CompleteLattice (LowerSemicontinuous X) where
  toSupSet := instSupSet
  toOrderBot := instOrderBot
  isLUB_sSup S :=
    ⟨fun h hh x ↦ le_iSup₂ (f := fun g (_ : g ∈ S) ↦ g x) h hh,
      fun b hb x ↦ iSup₂_le fun h hh ↦ hb hh x⟩
  sInf S := sSup {g : LowerSemicontinuous X | ∀ h ∈ S, g ≤ h}
  isGLB_sInf S :=
    ⟨fun h hh x ↦ iSup₂_le fun g hg ↦ hg h hh x,
      fun b hb x ↦ le_iSup₂ (f := fun g (_ : g ∈ {g | ∀ h ∈ S, g ≤ h}) ↦ g x) b hb⟩
  top := sSup Set.univ
  le_top h x := le_iSup₂ (f := fun g (_ : g ∈ (Set.univ : Set (LowerSemicontinuous X))) ↦ g x)
    h (mem_univ h)
  sup h₁ h₂ := sSup {h₁, h₂}
  le_sup_left h₁ h₂ x :=
    le_iSup₂ (f := fun g (_ : g ∈ ({h₁, h₂} : Set (LowerSemicontinuous X))) ↦ g x) h₁ (by simp)
  le_sup_right h₁ h₂ x :=
    le_iSup₂ (f := fun g (_ : g ∈ ({h₁, h₂} : Set (LowerSemicontinuous X))) ↦ g x) h₂ (by simp)
  sup_le h₁ h₂ h₃ h13 h23 x :=
    iSup₂_le fun g hg ↦ by
      rcases mem_insert_iff.mp hg with rfl | hg'
      · exact h13 x
      · rw [mem_singleton_iff.mp hg']
        exact h23 x
  inf h₁ h₂ := sSup {g : LowerSemicontinuous X | g ≤ h₁ ∧ g ≤ h₂}
  inf_le_left h₁ h₂ x := iSup₂_le fun g hg ↦ hg.1 x
  inf_le_right h₁ h₂ x := iSup₂_le fun g hg ↦ hg.2 x
  le_inf h₁ h₂ h₃ h12 h13 x :=
    le_iSup₂ (f := fun g (_ : g ∈ {g : LowerSemicontinuous X | g ≤ h₂ ∧ g ≤ h₃}) ↦ g x)
      h₁ ⟨h12, h13⟩

end OrderAndLattice

section ConeOperations

variable {X : Type*} [TopologicalSpace X]

/-- Pointwise addition of lower semicontinuous functions. -/
instance instAdd : Add (LowerSemicontinuous X) where
  add h₁ h₂ :=
    ofForallIsOpenIoi (fun x ↦ h₁ x + h₂ x) fun r ↦ by
      have heq : {x : X | (r : ENNReal) < h₁ x + h₂ x} =
          ({x : X | (r : ENNReal) < h₁ x} ∪ {x : X | (r : ENNReal) < h₂ x}) ∪
            ⋃ (q₁ : NNReal) (q₂ : NNReal) (_ : r ≤ q₁ + q₂),
              ({x : X | (q₁ : ENNReal) < h₁ x} ∩ {x : X | (q₂ : ENNReal) < h₂ x}) := by
        ext x
        simp only [mem_union, mem_ofPred_eq, mem_iUnion, mem_inter_iff]
        constructor
        · intro hlt
          by_cases ha : h₁ x = ⊤
          · exact Or.inl (Or.inl (ha ▸ ENNReal.coe_lt_top))
          · by_cases hb : h₂ x = ⊤
            · exact Or.inl (Or.inr (hb ▸ ENNReal.coe_lt_top))
            · let a₀ : NNReal := (h₁ x).toNNReal
              let b₀ : NNReal := (h₂ x).toNNReal
              have haeq : (a₀ : ENNReal) = h₁ x := ENNReal.coe_toNNReal ha
              have hbeq : (b₀ : ENNReal) = h₂ x := ENNReal.coe_toNNReal hb
              have hrab : r < a₀ + b₀ := by
                have : (r : ENNReal) < ((a₀ + b₀ : NNReal) : ENNReal) := by
                  simpa [ENNReal.coe_add, haeq, hbeq] using hlt
                exact ENNReal.coe_lt_coe.mp this
              by_cases ha₀ : a₀ = 0
              · refine Or.inl (Or.inr ?_)
                rw [← hbeq]
                exact ENNReal.coe_lt_coe.mpr (by simpa [ha₀] using hrab)
              · by_cases hb₀ : b₀ = 0
                · refine Or.inl (Or.inl ?_)
                  rw [← haeq]
                  exact ENNReal.coe_lt_coe.mpr (by simpa [hb₀] using hrab)
                · refine Or.inr ?_
                  let δ : NNReal := (a₀ + b₀ - r) / 2
                  have hδpos : 0 < δ := half_pos (tsub_pos_of_lt hrab)
                  let ε₁ : NNReal := min (a₀ / 2) δ
                  let ε₂ : NNReal := min (b₀ / 2) δ
                  have hε₁pos : 0 < ε₁ := lt_min (half_pos (pos_iff_ne_zero.mpr ha₀)) hδpos
                  have hε₂pos : 0 < ε₂ := lt_min (half_pos (pos_iff_ne_zero.mpr hb₀)) hδpos
                  refine ⟨a₀ - ε₁, b₀ - ε₂, ?_, ?_, ?_⟩
                  · have hε₁le : ε₁ ≤ a₀ :=
                      (min_le_left _ _).trans (div_le_self zero_le (by norm_num))
                    have hε₂le : ε₂ ≤ b₀ :=
                      (min_le_left _ _).trans (div_le_self zero_le (by norm_num))
                    have hε₁δ : (ε₁ : ℝ) ≤ δ := NNReal.coe_le_coe.mpr (min_le_right _ _)
                    have hε₂δ : (ε₂ : ℝ) ≤ δ := NNReal.coe_le_coe.mpr (min_le_right _ _)
                    have h2δ : (δ : ℝ) + δ = (a₀ : ℝ) + b₀ - r := by
                      have hsub : ((a₀ + b₀ - r : NNReal) : ℝ) = (a₀ : ℝ) + b₀ - r := by
                        rw [NNReal.coe_sub (le_of_lt hrab), NNReal.coe_add]
                      have hdiv : (δ : ℝ) = ((a₀ + b₀ - r : NNReal) : ℝ) / 2 := by
                        simp [δ]
                      linarith
                    rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_sub hε₁le,
                      NNReal.coe_sub hε₂le]
                    linarith
                  · rw [← haeq]
                    exact ENNReal.coe_lt_coe.mpr (tsub_lt_self (pos_iff_ne_zero.mpr ha₀) hε₁pos)
                  · rw [← hbeq]
                    exact ENNReal.coe_lt_coe.mpr (tsub_lt_self (pos_iff_ne_zero.mpr hb₀) hε₂pos)
        · rintro ((h1 | h2) | ⟨q₁, q₂, hrq, hq₁, hq₂⟩)
          · exact lt_of_lt_of_le h1 le_self_add
          · exact lt_of_lt_of_le h2 le_add_self
          · refine lt_of_le_of_lt ?_ (ENNReal.add_lt_add hq₁ hq₂)
            exact_mod_cast hrq
      rw [heq]
      refine IsOpen.union (IsOpen.union (h₁.isOpen_preimage_Ioi r) (h₂.isOpen_preimage_Ioi r)) ?_
      refine isOpen_iUnion fun q₁ ↦ isOpen_iUnion fun q₂ ↦ isOpen_iUnion fun _ ↦ ?_
      exact IsOpen.inter (h₁.isOpen_preimage_Ioi q₁) (h₂.isOpen_preimage_Ioi q₂)

/-- Pointwise evaluation of a sum of lower semicontinuous functions. -/
@[simp, grind =]
theorem add_apply (h₁ h₂ : LowerSemicontinuous X) (x : X) :
    (h₁ + h₂) x = h₁ x + h₂ x :=
  rfl

/-- Additive commutative monoid structure on `LowerSemicontinuous X`. -/
instance instAddCommMonoid : AddCommMonoid (LowerSemicontinuous X) where
  add_assoc h₁ h₂ h₃ := ext fun x ↦ add_assoc (h₁ x) (h₂ x) (h₃ x)
  zero_add h := ext fun x ↦ zero_add (h x)
  add_zero h := ext fun x ↦ add_zero (h x)
  add_comm h₁ h₂ := ext fun x ↦ add_comm (h₁ x) (h₂ x)
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl

/-- Pointwise scalar multiplication of lower semicontinuous functions by `NNReal`. -/
noncomputable instance instSMul : SMul NNReal (LowerSemicontinuous X) where
  smul c h :=
    ofForallIsOpenIoi (fun x ↦ c • h x) fun r ↦ by
      by_cases hc : c = 0
      · have hempty : {x : X | (r : ENNReal) < c • h x} = ∅ := by
          ext x
          simp [hc]
        rw [hempty]
        exact isOpen_empty
      · have heq : {x : X | (r : ENNReal) < c • h x} =
            {x : X | ((r / c : NNReal) : ENNReal) < h x} := by
          ext x
          simp only [mem_ofPred_eq, ENNReal.smul_def, smul_eq_mul]
          rw [ENNReal.coe_div hc, ENNReal.div_lt_iff (Or.inl (ENNReal.coe_ne_zero.mpr hc))
            (Or.inl ENNReal.coe_ne_top), mul_comm]
        rw [heq]
        exact h.isOpen_preimage_Ioi (r / c)

/-- Pointwise evaluation of a scalar multiple of a lower semicontinuous function. -/
@[simp, grind =]
theorem smul_apply (c : NNReal) (h : LowerSemicontinuous X) (x : X) :
    (c • h) x = c • h x :=
  rfl

/-- Semimodule (cone) structure over `NNReal` on `LowerSemicontinuous X`. -/
noncomputable instance instModule : Module NNReal (LowerSemicontinuous X) where
  one_smul h := ext fun x ↦ one_smul NNReal (h x)
  mul_smul a b h := ext fun x ↦ mul_smul a b (h x)
  smul_zero c := ext fun _ ↦ smul_zero c
  smul_add c h₁ h₂ := ext fun x ↦ smul_add c (h₁ x) (h₂ x)
  add_smul a b h := ext fun x ↦ add_smul a b (h x)
  zero_smul h := ext fun x ↦ zero_smul NNReal (h x)

end ConeOperations

section ConstructorsAndComap

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The constant function $\mathbf{1}$ in `LowerSemicontinuous X`. -/
@[expose] def one : LowerSemicontinuous X :=
  ⟨ContinuousMap.const X (Topology.WithScott.toScott (1 : ENNReal))⟩

/-- Definitional formula for `LowerSemicontinuous.one`. -/
theorem one_def : ⇑(one : LowerSemicontinuous X) = fun _ : X ↦ (1 : ENNReal) :=
  rfl

/-- Evaluation of `LowerSemicontinuous.one`. -/
@[simp, grind =]
theorem one_apply (x : X) : (one : LowerSemicontinuous X) x = 1 :=
  rfl

/-- The characteristic lower semicontinuous function $\chi_U$ of an open subset `U : Opens X`,
taking value `1` on `U` and `0` outside `U`. -/
@[expose] noncomputable def indicator (U : Opens X) : LowerSemicontinuous X :=
  ofForallIsOpenIoi
    (fun x ↦
      let _ := Classical.propDecidable
      if x ∈ U then (1 : ENNReal) else 0)
    fun r ↦ by
      by_cases hr : (r : ENNReal) < 1
      · have heq :
            {x : X |
              (r : ENNReal) <
                let _ := Classical.propDecidable
                if x ∈ U then (1 : ENNReal) else 0} = (U : Set X) := by
          ext x
          by_cases hx : x ∈ U <;> simp [hx, hr]
        rw [heq]
        exact U.isOpen
      · have heq :
            {x : X |
              (r : ENNReal) <
                let _ := Classical.propDecidable
                if x ∈ U then (1 : ENNReal) else 0} = ∅ := by
          ext x
          by_cases hx : x ∈ U <;> simp [hx, hr]
        rw [heq]
        exact isOpen_empty

/-- Definitional formula for `LowerSemicontinuous.indicator`. -/
theorem indicator_def (U : Opens X) :
    ⇑(indicator U) = fun x : X ↦
      let _ := Classical.propDecidable
      if x ∈ U then (1 : ENNReal) else 0 :=
  rfl

/-- Evaluation of `LowerSemicontinuous.indicator U`. -/
@[simp, grind =]
theorem indicator_apply (U : Opens X) (x : X) :
    indicator U x =
      let _ := Classical.propDecidable
      if x ∈ U then 1 else 0 :=
  rfl

/-- Pullback (precomposition) of a lower semicontinuous function along a continuous map
`f : C(X, Y)`. -/
@[expose] def comap (f : C(X, Y)) (h : LowerSemicontinuous Y) : LowerSemicontinuous X :=
  ⟨h.toContinuousMap.comp f⟩

/-- Definitional formula for `LowerSemicontinuous.comap`. -/
theorem comap_def (f : C(X, Y)) (h : LowerSemicontinuous Y) :
    ⇑(comap f h) = fun x : X ↦ h (f x) :=
  rfl

/-- Evaluation of `LowerSemicontinuous.comap f h`. -/
@[simp, grind =]
theorem comap_apply (f : C(X, Y)) (h : LowerSemicontinuous Y) (x : X) :
    comap f h x = h (f x) :=
  rfl

/-- Precomposition with the identity map is the identity. -/
@[simp, grind =]
theorem comap_id (h : LowerSemicontinuous X) : comap (ContinuousMap.id X) h = h := by
  ext x
  rfl

/-- Precomposition is contravariantly functorial with respect to composition of continuous maps. -/
@[simp, grind =]
theorem comap_comp (g : C(Y, Z)) (f : C(X, Y)) (h : LowerSemicontinuous Z) :
    comap (g.comp f) h = comap f (comap g h) := by
  ext x
  rfl

/-- Precomposition along a continuous map is monotone. -/
theorem comap_mono (f : C(X, Y)) : Monotone (comap f) :=
  fun _ _ h x ↦ h (f x)

/-- Precomposition preserves the zero function. -/
@[simp, grind =]
theorem comap_zero (f : C(X, Y)) : comap f 0 = 0 := by
  ext x
  rfl

/-- Precomposition preserves the constant function `one`. -/
@[simp, grind =]
theorem comap_one (f : C(X, Y)) : comap f one = one := by
  ext x
  rfl

/-- Precomposition is additive. -/
@[simp, grind =]
theorem comap_add (f : C(X, Y)) (h₁ h₂ : LowerSemicontinuous Y) :
    comap f (h₁ + h₂) = comap f h₁ + comap f h₂ := by
  ext x
  rfl

/-- Precomposition commutes with `NNReal` scalar multiplication. -/
@[simp, grind =]
theorem comap_smul (f : C(X, Y)) (c : NNReal) (h : LowerSemicontinuous Y) :
    comap f (c • h) = c • comap f h := by
  ext x
  rfl

/-- Precomposition `LowerSemicontinuous.comap f` is Scott-continuous. -/
theorem comap_scottContinuous (f : C(X, Y)) : UpperScottContinuous (comap f) := by
  intro d _ _ w hw
  have hweq : w = sSup d := hw.unique (isLUB_sSup d)
  refine ⟨fun _ ⟨h, hhd, heq⟩ ↦ heq ▸ comap_mono f (hw.1 hhd), fun b hb x ↦ ?_⟩
  rw [comap_apply, hweq, sSup_apply]
  refine iSup₂_le fun h hhd ↦ ?_
  exact hb ⟨h, hhd, rfl⟩ x

end ConstructorsAndComap

section ScottTopology

variable {X : Type*} [TopologicalSpace X]

/-- The canonical Scott topology on `LowerSemicontinuous X`. -/
instance instTopologicalSpace : TopologicalSpace (LowerSemicontinuous X) :=
  Topology.scott (LowerSemicontinuous X) Set.univ

/-- `LowerSemicontinuous X` is equipped with its Scott topology. -/
instance instIsScott : Topology.IsScott (LowerSemicontinuous X) Set.univ :=
  ⟨rfl⟩

/-- The Scott topology on `LowerSemicontinuous X` is $T_0$. -/
instance instT0Space : T0Space (LowerSemicontinuous X) :=
  inferInstance

end ScottTopology

end LowerSemicontinuous

/-! ### 2. Continuation Functionals and Weak Topology -/

/-- A *continuation functional* on a topological space $X$ is a Scott-continuous map
$F : \mathcal{L}(X) \to [0, \infty]$ from lower semicontinuous functions on $X$ to `ENNReal`. -/
structure ContinuationFunctional (X : Type*) [TopologicalSpace X] where
  /-- Underlying assignment on lower semicontinuous functions on `X`. -/
  toFun : LowerSemicontinuous X → ENNReal
  /-- Scott continuity: `F` preserves directed suprema in `LowerSemicontinuous X`. -/
  scottContinuous' : UpperScottContinuous toFun

namespace ContinuationFunctional

section Basic

variable {X : Type*} [TopologicalSpace X]

instance instFunLike :
    DFunLike (ContinuationFunctional X) (LowerSemicontinuous X) (fun _ ↦ ENNReal) where
  coe F := F.toFun
  coe_injective F₁ F₂ h := by
    cases F₁
    cases F₂
    congr

/-- Coercion of a `ContinuationFunctional` constructor reduces to its underlying function. -/
@[simp, grind =]
theorem coe_mk (f : LowerSemicontinuous X → ENNReal) (hscott : UpperScottContinuous f)
    (h : LowerSemicontinuous X) :
    (⟨f, hscott⟩ : ContinuationFunctional X) h = f h :=
  rfl

/-- Two continuation functionals are equal if they agree on all lower semicontinuous functions. -/
@[ext]
theorem ext {F₁ F₂ : ContinuationFunctional X} (h : ∀ f : LowerSemicontinuous X, F₁ f = F₂ f) :
    F₁ = F₂ :=
  DFunLike.ext F₁ F₂ h

/-- Every continuation functional is Scott-continuous on `LowerSemicontinuous X`. -/
theorem scottContinuous (F : ContinuationFunctional X) : UpperScottContinuous F :=
  F.scottContinuous'

/-- Every continuation functional is monotone on `LowerSemicontinuous X`. -/
theorem monotone (F : ContinuationFunctional X) : Monotone F :=
  F.scottContinuous.monotone

/-- Monotonicity of a continuation functional applied to `h₁ ≤ h₂`. -/
theorem mono (F : ContinuationFunctional X) {h₁ h₂ : LowerSemicontinuous X} (h : h₁ ≤ h₂) :
    F h₁ ≤ F h₂ :=
  F.monotone h

/-- A continuation functional preserves the supremum of any nonempty directed family of lower
semicontinuous functions. -/
theorem map_sSup_of_directedOn (F : ContinuationFunctional X)
    {d : Set (LowerSemicontinuous X)} (hne : d.Nonempty) (hdir : DirectedOn (· ≤ ·) d) :
    F (sSup d) = sSup (F '' d) :=
  (F.scottContinuous hne hdir (isLUB_sSup d)).sSup_eq.symm

end Basic

section OrderAndLattice

variable {X : Type*} [TopologicalSpace X]

/-- Pointwise partial order on `ContinuationFunctional X`. -/
instance instPartialOrder : PartialOrder (ContinuationFunctional X) where
  le F₁ F₂ := ∀ h : LowerSemicontinuous X, F₁ h ≤ F₂ h
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ f := (h₁ f).trans (h₂ f)
  le_antisymm _ _ h₁ h₂ := ext fun f ↦ le_antisymm (h₁ f) (h₂ f)

/-- Definitional unfolding of `≤` on `ContinuationFunctional X`. -/
theorem le_def (F₁ F₂ : ContinuationFunctional X) :
    (F₁ ≤ F₂) = (∀ h : LowerSemicontinuous X, F₁ h ≤ F₂ h) :=
  rfl

/-- Pointwise characterization of `≤` on `ContinuationFunctional X`. -/
@[simp, grind =]
theorem le_iff {F₁ F₂ : ContinuationFunctional X} :
    F₁ ≤ F₂ ↔ ∀ h : LowerSemicontinuous X, F₁ h ≤ F₂ h :=
  Iff.rfl

/-- Pointwise supremum of an arbitrary family of continuation functionals. -/
noncomputable instance instSupSet : SupSet (ContinuationFunctional X) where
  sSup S :=
    { toFun := fun h ↦ ⨆ F ∈ S, F h
      scottContinuous' := by
        intro d hne hdir w hw
        refine ⟨?_, ?_⟩
        · rintro _ ⟨h, hhd, rfl⟩
          exact iSup₂_le fun F hFS ↦
            le_iSup₂_of_le F hFS (F.mono (hw.1 hhd))
        · intro b hb
          refine iSup₂_le fun F hFS ↦ ?_
          refine (F.scottContinuous hne hdir hw).2 fun y hy ↦ ?_
          rcases hy with ⟨h, hhd, rfl⟩
          exact (le_iSup₂ (f := fun G (_ : G ∈ S) ↦ G h) F hFS).trans (hb ⟨h, hhd, rfl⟩) }

/-- Pointwise evaluation of arbitrary suprema in `ContinuationFunctional X`. -/
@[simp, grind =]
theorem sSup_apply (S : Set (ContinuationFunctional X)) (h : LowerSemicontinuous X) :
    (sSup S) h = ⨆ F ∈ S, F h :=
  rfl

/-- Pointwise evaluation of indexed suprema in `ContinuationFunctional X`. -/
@[simp, grind =]
theorem iSup_apply {ι : Sort*} (f : ι → ContinuationFunctional X) (h : LowerSemicontinuous X) :
    (⨆ i, f i) h = ⨆ i, f i h := by
  rw [← sSup_range, sSup_apply]
  exact iSup_range

/-- Arbitrary pointwise suprema give `ContinuationFunctional X` a complete lattice structure. -/
noncomputable instance instCompleteLattice : CompleteLattice (ContinuationFunctional X) where
  toSupSet := instSupSet
  isLUB_sSup S :=
    ⟨fun F hFS h ↦ le_iSup₂ (f := fun G (_ : G ∈ S) ↦ G h) F hFS,
      fun G hG h ↦ iSup₂_le fun F hFS ↦ hG hFS h⟩
  sInf S := sSup {G : ContinuationFunctional X | ∀ F ∈ S, G ≤ F}
  isGLB_sInf S :=
    ⟨fun F hFS h ↦ iSup₂_le fun G hG ↦ hG F hFS h,
      fun G hG h ↦ le_iSup₂ (f := fun K (_ : K ∈ {K | ∀ F ∈ S, K ≤ F}) ↦ K h) G hG⟩
  top := sSup Set.univ
  le_top F h := le_iSup₂ (f := fun G (_ : G ∈ (Set.univ : Set (ContinuationFunctional X))) ↦ G h)
    F (mem_univ F)
  bot := sSup ∅
  bot_le F h := iSup₂_le fun _ hmem ↦ False.elim hmem
  sup F₁ F₂ := sSup {F₁, F₂}
  le_sup_left F₁ F₂ h :=
    le_iSup₂ (f := fun G (_ : G ∈ ({F₁, F₂} : Set (ContinuationFunctional X))) ↦ G h) F₁ (by simp)
  le_sup_right F₁ F₂ h :=
    le_iSup₂ (f := fun G (_ : G ∈ ({F₁, F₂} : Set (ContinuationFunctional X))) ↦ G h) F₂ (by simp)
  sup_le F₁ F₂ F₃ h13 h23 h :=
    iSup₂_le fun G hG ↦ by
      rcases mem_insert_iff.mp hG with rfl | hG'
      · exact h13 h
      · rw [mem_singleton_iff.mp hG']
        exact h23 h
  inf F₁ F₂ := sSup {G : ContinuationFunctional X | G ≤ F₁ ∧ G ≤ F₂}
  inf_le_left F₁ F₂ h := iSup₂_le fun G hG ↦ hG.1 h
  inf_le_right F₁ F₂ h := iSup₂_le fun G hG ↦ hG.2 h
  le_inf F₁ F₂ F₃ h12 h13 h :=
    le_iSup₂ (f := fun G (_ : G ∈ {G : ContinuationFunctional X | G ≤ F₂ ∧ G ≤ F₃}) ↦ G h)
      F₁ ⟨h12, h13⟩

/-- Pointwise evaluation of the bottom element of `ContinuationFunctional X`. -/
@[simp, grind =]
theorem bot_apply (h : LowerSemicontinuous X) : (⊥ : ContinuationFunctional X) h = 0 := by
  change (sSup (∅ : Set (ContinuationFunctional X))) h = 0
  rw [sSup_apply]
  simp

/-- Pointwise evaluation of the top element of `ContinuationFunctional X`. -/
@[simp, grind =]
theorem top_apply (h : LowerSemicontinuous X) : (⊤ : ContinuationFunctional X) h = ⊤ := by
  change (sSup (Set.univ : Set (ContinuationFunctional X))) h = ⊤
  rw [sSup_apply]
  refine le_antisymm le_top ?_
  let Ftop : ContinuationFunctional X := ⟨fun _ ↦ ⊤, UpperScottContinuous.const ⊤⟩
  exact le_iSup₂ (f := fun G (_ : G ∈ (Set.univ : Set (ContinuationFunctional X))) ↦ G h)
    Ftop (mem_univ Ftop)

noncomputable instance instInhabited : Inhabited (ContinuationFunctional X) :=
  ⟨⊥⟩

end OrderAndLattice

section WeakTopology

variable {X : Type*} [TopologicalSpace X]

/-- Weak subbasic open set $\{F \mid r < F(h)\}$ on `ContinuationFunctional X`. -/
@[expose] def subbasic (h : LowerSemicontinuous X) (r : NNReal) :
    Set (ContinuationFunctional X) :=
  { F | (r : ENNReal) < F h }

/-- Explicit set-builder formula for `ContinuationFunctional.subbasic`. -/
theorem subbasic_def (h : LowerSemicontinuous X) (r : NNReal) :
    subbasic h r = { F | (r : ENNReal) < F h } :=
  rfl

/-- Membership characterization for `ContinuationFunctional.subbasic`. -/
@[simp, grind =]
theorem mem_subbasic_iff {h : LowerSemicontinuous X} {r : NNReal}
    {F : ContinuationFunctional X} :
    F ∈ subbasic h r ↔ (r : ENNReal) < F h :=
  Iff.rfl

/-- `ContinuationFunctional.subbasic h r` is monotone in `h : LowerSemicontinuous X`. -/
theorem subbasic_mono {h₁ h₂ : LowerSemicontinuous X} (hle : h₁ ≤ h₂) (r : NNReal) :
    subbasic h₁ r ⊆ subbasic h₂ r :=
  fun F hF ↦ lt_of_lt_of_le hF (F.mono hle)

/-- The weak topology on `ContinuationFunctional X`, generated by the subbasis
$\{\{F \mid r < F(h)\} \mid h \in \mathcal{L}(X),\, r \in \mathbb{R}_{\ge 0}\}$. -/
instance instTopologicalSpace : TopologicalSpace (ContinuationFunctional X) :=
  TopologicalSpace.generateFrom
    { S | ∃ (h : LowerSemicontinuous X) (r : NNReal), S = subbasic h r }

/-- Every subbasic set `subbasic h r` is open in the weak topology on
`ContinuationFunctional X`. -/
theorem isOpen_subbasic (h : LowerSemicontinuous X) (r : NNReal) : IsOpen (subbasic h r) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨h, r, rfl⟩

private lemma le_of_forall_nnreal_lt {a b : ENNReal}
    (h : ∀ r : NNReal, (r : ENNReal) < a → (r : ENNReal) < b) : a ≤ b := by
  by_contra hba
  have hlt : b < a := lt_of_not_ge hba
  have hbne : b ≠ ⊤ := ne_top_of_lt hlt
  have hcoe : (b.toNNReal : ENNReal) = b := ENNReal.coe_toNNReal hbne
  have hself : b < b := by
    have := h b.toNNReal (by rwa [hcoe])
    rwa [hcoe] at this
  exact lt_irrefl b hself

/-- **Specialization equals pointwise ordering**: in the weak topology on
`ContinuationFunctional X`, `F₁ ⤳ F₂` if and only if `F₂ ≤ F₁` pointwise. -/
theorem specializes_iff_le {F₁ F₂ : ContinuationFunctional X} : F₁ ⤳ F₂ ↔ F₂ ≤ F₁ := by
  constructor
  · intro hsp h
    refine le_of_forall_nnreal_lt fun r hr ↦ ?_
    exact hsp.mem_open (isOpen_subbasic h r) hr
  · intro hle
    rw [specializes_iff_forall_open]
    intro S hS hF₂
    induction hS with
    | basic s hs =>
      rcases hs with ⟨h, r, rfl⟩
      exact lt_of_lt_of_le hF₂ (hle h)
    | univ => trivial
    | inter s t _ _ ihs iht => exact ⟨ihs hF₂.1, iht hF₂.2⟩
    | sUnion 𝒜 _ ih =>
      rcases hF₂ with ⟨s, hs, hF₂s⟩
      exact ⟨s, hs, ih s hs hF₂s⟩

/-- The weak topology on `ContinuationFunctional X` is $T_0$. -/
instance instT0Space : T0Space (ContinuationFunctional X) := by
  rw [t0Space_iff_inseparable]
  intro F₁ F₂ h
  exact le_antisymm (specializes_iff_le.mp h.specializes') (specializes_iff_le.mp h.specializes)

/-- The Dirac evaluation continuation functional $\eta_X(x) = (h \mapsto h(x))$. -/
@[expose] def eval (x : X) : ContinuationFunctional X where
  toFun h := h x
  scottContinuous' := by
    intro d _ _ w hw
    have hweq : w = sSup d := hw.unique (isLUB_sSup d)
    refine ⟨?_, ?_⟩
    · rintro _ ⟨h, hhd, rfl⟩
      exact hw.1 hhd x
    · intro b hb
      dsimp only
      rw [hweq, LowerSemicontinuous.sSup_apply]
      refine iSup₂_le fun h hhd ↦ ?_
      exact hb ⟨h, hhd, rfl⟩

/-- Definitional formula for `ContinuationFunctional.eval`. -/
theorem eval_def (x : X) : ⇑(eval x) = fun h : LowerSemicontinuous X ↦ h x :=
  rfl

/-- Evaluation of `ContinuationFunctional.eval x` at `h`. -/
@[simp, grind =]
theorem eval_apply (x : X) (h : LowerSemicontinuous X) : eval x h = h x :=
  rfl

/-- The Dirac evaluation map $x \mapsto \eta_X(x)$ is continuous into the weak topology. -/
theorem continuous_eval : Continuous (eval : X → ContinuationFunctional X) := by
  rw [continuous_generateFrom_iff]
  rintro _ ⟨h, r, rfl⟩
  exact h.isOpen_preimage_Ioi r

end WeakTopology

section Map

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Pushforward of a continuation functional along a continuous map $f : X \to Y$, defined by
$(K(f)(F))(h) = F(h \circ f)$. -/
@[expose] def map (f : C(X, Y)) (F : ContinuationFunctional X) : ContinuationFunctional Y where
  toFun h := F (h.comap f)
  scottContinuous' :=
    UpperScottContinuous.comp (LowerSemicontinuous.comap_scottContinuous f) F.scottContinuous

/-- Definitional formula for `ContinuationFunctional.map`. -/
theorem map_def (f : C(X, Y)) (F : ContinuationFunctional X) :
    ⇑(map f F) = fun h : LowerSemicontinuous Y ↦ F (h.comap f) :=
  rfl

/-- Evaluation of a pushforward continuation functional at `h`. -/
@[simp, grind =]
theorem map_apply (f : C(X, Y)) (F : ContinuationFunctional X) (h : LowerSemicontinuous Y) :
    map f F h = F (h.comap f) :=
  rfl

/-- Preimage of a weak subbasic open set under `ContinuationFunctional.map f`. -/
@[simp, grind =]
theorem preimage_map_subbasic (f : C(X, Y)) (h : LowerSemicontinuous Y) (r : NNReal) :
    map f ⁻¹' subbasic h r = subbasic (h.comap f) r :=
  rfl

/-- Pushforward `ContinuationFunctional.map f` is continuous for the weak topology. -/
theorem continuous_map (f : C(X, Y)) : Continuous (map f) := by
  rw [continuous_generateFrom_iff]
  rintro _ ⟨h, r, rfl⟩
  rw [preimage_map_subbasic]
  exact isOpen_subbasic (h.comap f) r

/-- Pushforward along the identity map is the identity. -/
@[simp, grind =]
theorem map_id (F : ContinuationFunctional X) : map (ContinuousMap.id X) F = F := by
  ext h
  rfl

/-- Pushforward is functorial with respect to composition of continuous maps. -/
@[simp, grind =]
theorem map_comp (g : C(Y, Z)) (f : C(X, Y)) (F : ContinuationFunctional X) :
    map (g.comp f) F = map g (map f F) := by
  ext h
  rfl

/-- Pushforward is monotone with respect to the pointwise order. -/
theorem map_mono (f : C(X, Y)) : Monotone (map f) :=
  fun _ _ hle h ↦ hle (h.comap f)

/-- Naturality of the Dirac evaluation unit with respect to pushforward. -/
@[simp, grind =]
theorem map_eval (f : C(X, Y)) (x : X) : map f (eval x) = eval (f x) := by
  ext h
  rfl

end Map

end ContinuationFunctional

end TopologicalSpace

/-! ### 3. Continuation Endofunctor and Subcontinuation Functors on `TopCat` -/

namespace TopCat

open TopologicalSpace

universe u

/-- The continuation endofunctor $K : \mathbf{Top} \to \mathbf{Top}$ sending a space $X$ to
`ContinuationFunctional X` endowed with the weak topology and a continuous map $f$ to
`ContinuationFunctional.map f`. -/
@[expose] def continuationFunctor : TopCat.{u} ⥤ TopCat.{u} where
  obj X := TopCat.of (ContinuationFunctional X)
  map f := TopCat.ofHom
    ⟨ContinuationFunctional.map f.hom, ContinuationFunctional.continuous_map f.hom⟩
  map_id _ := TopCat.ext fun F ↦ ContinuationFunctional.map_id F
  map_comp f g := TopCat.ext fun F ↦ ContinuationFunctional.map_comp g.hom f.hom F

/-- Object action of `TopCat.continuationFunctor`. -/
@[grind =]
theorem continuationFunctor_obj (X : TopCat.{u}) :
    continuationFunctor.obj X = TopCat.of (ContinuationFunctional X) :=
  rfl

/-- Morphism evaluation of `TopCat.continuationFunctor`. -/
@[simp, grind =]
theorem continuationFunctor_map_apply {X Y : TopCat.{u}} (f : X ⟶ Y)
    (F : ContinuationFunctional X) :
    continuationFunctor.map f F = ContinuationFunctional.map f.hom F :=
  rfl

/-- A *subcontinuation functor* on `TopCat.{u}` is an endofunctor
$T : \mathbf{Top} \to \mathbf{Top}$ equipped with componentwise topological embeddings
$\iota_X : T(X) \hookrightarrow K(X)$ that are natural in $X$, i.e.,
$\iota_Y \circ T(f) = K(f) \circ \iota_X$ for all $f : X \to Y$. -/
@[expose] def IsSubcontinuationFunctor (T : TopCat.{u} ⥤ TopCat.{u}) : Prop :=
  ∃ embed : ∀ X : TopCat.{u}, T.obj X → ContinuationFunctional X,
    (∀ X : TopCat.{u}, Topology.IsEmbedding (embed X)) ∧
      (∀ {X Y : TopCat.{u}} (f : X ⟶ Y) (x : T.obj X),
        embed Y (T.map f x) = ContinuationFunctional.map f.hom (embed X x))

/-- Explicit existential formula for `TopCat.IsSubcontinuationFunctor`. -/
theorem isSubcontinuationFunctor_def (T : TopCat.{u} ⥤ TopCat.{u}) :
    IsSubcontinuationFunctor T =
      (∃ embed : ∀ X : TopCat.{u}, T.obj X → ContinuationFunctional X,
        (∀ X : TopCat.{u}, Topology.IsEmbedding (embed X)) ∧
          (∀ {X Y : TopCat.{u}} (f : X ⟶ Y) (x : T.obj X),
            embed Y (T.map f x) = ContinuationFunctional.map f.hom (embed X x))) :=
  rfl

/-- Unfolding equivalence for `TopCat.IsSubcontinuationFunctor`. -/
@[simp, grind =]
theorem isSubcontinuationFunctor_iff {T : TopCat.{u} ⥤ TopCat.{u}} :
    IsSubcontinuationFunctor T ↔
      ∃ embed : ∀ X : TopCat.{u}, T.obj X → ContinuationFunctional X,
        (∀ X : TopCat.{u}, Topology.IsEmbedding (embed X)) ∧
          (∀ {X Y : TopCat.{u}} (f : X ⟶ Y) (x : T.obj X),
            embed Y (T.map f x) = ContinuationFunctional.map f.hom (embed X x)) :=
  Iff.rfl

/-- The continuation functor $K$ itself is a subcontinuation functor via the identity natural
embedding. -/
theorem isSubcontinuationFunctor_continuationFunctor :
    IsSubcontinuationFunctor continuationFunctor.{u} :=
  ⟨fun _ ↦ id, fun _ ↦ Topology.IsEmbedding.id, fun _ _ ↦ rfl⟩

/-- Every subcontinuation functor takes values in $T_0$ topological spaces. -/
theorem IsSubcontinuationFunctor.t0Space {T : TopCat.{u} ⥤ TopCat.{u}}
    (hT : IsSubcontinuationFunctor T) (X : TopCat.{u}) : T0Space (T.obj X) := by
  obtain ⟨embed, hembed, _⟩ := hT
  exact (hembed X).t0Space

end TopCat

/-! ### 4. Non-Degenerate Positive and Negative Witnesses -/

namespace TopologicalSpace

/-- Non-degenerate positive witness: `LowerSemicontinuous Bool` is nontrivial (distinguishing `0`
and `1`). -/
theorem LowerSemicontinuous.nontrivial_bool : Nontrivial (LowerSemicontinuous Bool) := by
  refine ⟨⟨0, LowerSemicontinuous.one, fun h ↦ ?_⟩⟩
  have htrue := DFunLike.congr_fun h true
  simp at htrue

/-- Non-degenerate positive witness: `ContinuationFunctional Bool` is nontrivial (distinguishing
Dirac evaluation at `true` and at `false`). -/
theorem ContinuationFunctional.nontrivial_bool : Nontrivial (ContinuationFunctional Bool) := by
  refine ⟨⟨ContinuationFunctional.eval true, ContinuationFunctional.eval false, fun h ↦ ?_⟩⟩
  let U : Opens Bool := ⟨{true}, isOpen_discrete _⟩
  have hU := DFunLike.congr_fun h (LowerSemicontinuous.indicator U)
  simp [U] at hU

/-- Negative witness: an antitone functional on `LowerSemicontinuous Bool` (sending `h` to `1` when
`h true = 0` and to `0` otherwise) is not Scott-continuous. -/
theorem ContinuationFunctional.not_scottContinuous_antitone_bool :
    ¬ UpperScottContinuous
      (fun h : LowerSemicontinuous Bool ↦ if h true = 0 then (1 : ENNReal) else 0) := by
  intro hscott
  have hmono : Monotone
      (fun h : LowerSemicontinuous Bool ↦ if h true = 0 then (1 : ENNReal) else 0) :=
    hscott.monotone
  have hle : (0 : LowerSemicontinuous Bool) ≤ LowerSemicontinuous.one := by
    intro x
    simp
  have hcontra := hmono hle
  simp at hcontra

end TopologicalSpace
