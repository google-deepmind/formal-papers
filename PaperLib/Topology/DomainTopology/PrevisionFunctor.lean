module

public import PaperLib.Topology.DomainTopology.Subcontinuation
public import PaperLib.Topology.DomainTopology.ContinuousValuation
public import PaperLib.Topology.DomainTopology.HyperspaceFunctor
public import PaperLib.Topology.DomainTopology.SemitopologicalCone

/-!
# Previsions, Forks, Convex Hoare Hyperspaces, and Prevision Functors

This module develops continuous previsions (`TopologicalSpace.Prevision X`), linear, sublinear,
superlinear, subnormalized, and normalized prevision subclasses (`TopologicalSpace.PrevisionKind`,
`TopologicalSpace.PrevisionSpace`), Walley-style forks (`TopologicalSpace.Fork X` and
`TopologicalSpace.ForkSpace v X`), convex Hoare hyperspaces
(`TopologicalSpace.HoareConvexHyperspace Z`), the resulting endofunctors on `TopCat.{u}` as
subcontinuation functors, and non-degenerate separating witnesses on `Bool`.

## Main declarations

- `TopologicalSpace.Prevision`: Scott-continuous, positively homogeneous functionals
  $\mathcal{L}(X) \to [0, \infty]$ with `DFunLike`, pointwise `PartialOrder`, `OrderBot`,
  `Lattice`, `AddCommMonoid`, `Module NNReal`, weak subbasic topology (`Prevision.subbasic`,
  `Prevision.specializes_iff_le`, `Prevision.instT0Space`), embedding into
  `ContinuationFunctional X` (`Prevision.toContinuation`, `Prevision.isEmbedding_toContinuation`),
  Dirac previsions (`Prevision.dirac`, `Prevision.continuous_dirac`), and continuous pushforward
  (`Prevision.map`).
- `TopologicalSpace.Prevision.IsLinear`, `TopologicalSpace.Prevision.IsSublinear`,
  `TopologicalSpace.Prevision.IsSuperlinear`, `TopologicalSpace.Prevision.IsSubnormalized`,
  `TopologicalSpace.Prevision.IsNormalized`, `TopologicalSpace.PrevisionKind`,
  `TopologicalSpace.PrevisionSpace`: linearity and normalization predicates, unified kind/mass
  subspaces (`LinearPrevision`, `SublinearPrevision`, `SuperlinearPrevision`,
  `LinearPrevisionSpace`, `SublinearPrevisionSpace`, `SuperlinearPrevisionSpace`), and preservation
  under Dirac and pushforward.
- `TopologicalSpace.Fork`, `TopologicalSpace.ForkSpace`: pairs $(F^-, F^+)$ of a superlinear and
  a sublinear prevision satisfying Walley's coherence inequalities, with product-induced weak
  topology, specialization order, $T_0$ separation, Dirac forks, and continuous pushforward.
- `TopologicalSpace.HoareConvexHyperspace`: subspace of nonempty closed cone-convex subsets in a
  topological `NNReal`-module.
- `TopCat.previsionFunctor`, `TopCat.previsionVariantFunctor`, `TopCat.linearPrevisionFunctor`,
  `TopCat.sublinearPrevisionFunctor`, `TopCat.superlinearPrevisionFunctor`, `TopCat.forkFunctor`,
  `TopCat.isSubcontinuationFunctor_previsionFunctor`,
  `TopCat.isSubcontinuationFunctor_previsionVariantFunctor`: endofunctors on `TopCat.{u}` and
  subcontinuation functor proofs.
- `TopologicalSpace.nontrivial_prevision_bool`,
  `TopologicalSpace.nontrivial_linearPrevisionSpace_bool`,
  `TopologicalSpace.nontrivial_fork_bool`, `TopologicalSpace.nontrivial_forkSpace_bool`,
  `TopologicalSpace.exists_sublinear_normalized_not_superlinear_bool`,
  `TopologicalSpace.exists_superlinear_normalized_not_sublinear_bool`: positive and negative
  witnesses on `Bool`.
-/

public section

open CategoryTheory Set Topology

namespace TopologicalSpace

/-! ### 1. Previsions, Weak Topology, and Pushforward -/

/-- A *prevision* on a topological space $X$ is a Scott-continuous, positively homogeneous
functional $F : \mathcal{L}(X) \to [0, \infty]$ on lower semicontinuous functions. -/
structure Prevision (X : Type*) [TopologicalSpace X] where
  /-- Underlying assignment on lower semicontinuous functions on `X`. -/
  toFun : LowerSemicontinuous X → ENNReal
  /-- Scott continuity: `F` preserves directed suprema in `LowerSemicontinuous X`. -/
  scottContinuous' : UpperScottContinuous toFun
  /-- Positive homogeneity: $F(a \cdot h) = a \cdot F(h)$ for all $a \in \mathbb{R}_{\ge 0}$. -/
  posHom' : ∀ (a : NNReal) (h : LowerSemicontinuous X), toFun (a • h) = a • toFun h

namespace Prevision

section Basic

variable {X : Type*} [TopologicalSpace X]

instance instFunLike : DFunLike (Prevision X) (LowerSemicontinuous X) (fun _ ↦ ENNReal) where
  coe F := F.toFun
  coe_injective F₁ F₂ h := by
    cases F₁
    cases F₂
    congr

/-- Coercion of a `Prevision` constructor reduces to its underlying function. -/
@[simp, grind =]
theorem coe_mk (f : LowerSemicontinuous X → ENNReal) (hscott : UpperScottContinuous f)
    (hhom : ∀ (a : NNReal) (h : LowerSemicontinuous X), f (a • h) = a • f h)
    (h : LowerSemicontinuous X) :
    (⟨f, hscott, hhom⟩ : Prevision X) h = f h :=
  rfl

/-- Two previsions are equal if they agree on all lower semicontinuous functions. -/
@[ext]
theorem ext {F₁ F₂ : Prevision X} (h : ∀ f : LowerSemicontinuous X, F₁ f = F₂ f) : F₁ = F₂ :=
  DFunLike.ext F₁ F₂ h

/-- Every prevision is Scott-continuous on `LowerSemicontinuous X`. -/
theorem scottContinuous (F : Prevision X) : UpperScottContinuous F :=
  F.scottContinuous'

/-- Every prevision is monotone on `LowerSemicontinuous X`. -/
theorem monotone (F : Prevision X) : Monotone F :=
  F.scottContinuous.monotone

/-- Monotonicity of a prevision applied to `h₁ ≤ h₂`. -/
theorem mono (F : Prevision X) {h₁ h₂ : LowerSemicontinuous X} (h : h₁ ≤ h₂) : F h₁ ≤ F h₂ :=
  F.monotone h

/-- Positive homogeneity of a prevision. -/
theorem posHom (F : Prevision X) (a : NNReal) (h : LowerSemicontinuous X) :
    F (a • h) = a • F h :=
  F.posHom' a h

/-- Every prevision vanishes at `0`. -/
@[simp, grind =]
theorem map_zero (F : Prevision X) : F 0 = 0 := by
  simpa using F.posHom 0 0

/-- A prevision preserves the supremum of any nonempty directed family of lower semicontinuous
functions. -/
theorem map_sSup_of_directedOn (F : Prevision X) {d : Set (LowerSemicontinuous X)}
    (hne : d.Nonempty) (hdir : DirectedOn (· ≤ ·) d) :
    F (sSup d) = sSup (F '' d) :=
  (F.scottContinuous hne hdir (isLUB_sSup d)).sSup_eq.symm

end Basic

section OrderAndCone

variable {X : Type*} [TopologicalSpace X]

/-- Pointwise partial order on `Prevision X`. -/
instance instPartialOrder : PartialOrder (Prevision X) where
  le F₁ F₂ := ∀ h : LowerSemicontinuous X, F₁ h ≤ F₂ h
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ f := (h₁ f).trans (h₂ f)
  le_antisymm _ _ h₁ h₂ := ext fun f ↦ le_antisymm (h₁ f) (h₂ f)

/-- Definitional unfolding of `≤` on `Prevision X`. -/
theorem le_def (F₁ F₂ : Prevision X) :
    (F₁ ≤ F₂) = (∀ h : LowerSemicontinuous X, F₁ h ≤ F₂ h) :=
  rfl

/-- Pointwise characterization of `≤` on `Prevision X`. -/
@[simp, grind =]
theorem le_iff {F₁ F₂ : Prevision X} : F₁ ≤ F₂ ↔ ∀ h : LowerSemicontinuous X, F₁ h ≤ F₂ h :=
  Iff.rfl

/-- The zero prevision assigning `0` to every lower semicontinuous function. -/
instance instZero : Zero (Prevision X) where
  zero :=
    { toFun := fun _ ↦ 0
      scottContinuous' := UpperScottContinuous.const 0
      posHom' := fun _ _ ↦ by simp }

/-- Evaluation of the zero prevision. -/
@[simp, grind =]
theorem zero_apply (h : LowerSemicontinuous X) : (0 : Prevision X) h = 0 :=
  rfl

instance instInhabited : Inhabited (Prevision X) :=
  ⟨0⟩

/-- The zero prevision is the least element under the pointwise order. -/
instance instOrderBot : OrderBot (Prevision X) where
  bot := 0
  bot_le _ _ := _root_.bot_le

/-- The bottom element of `Prevision X` equals `0`. -/
@[simp, grind =]
theorem bot_eq_zero : (⊥ : Prevision X) = 0 :=
  rfl

/-- Evaluation of the bottom element of `Prevision X`. -/
@[simp, grind =]
theorem bot_apply (h : LowerSemicontinuous X) : (⊥ : Prevision X) h = 0 :=
  rfl

/-- Pointwise lattice structure (`⊔` and `⊓`) on `Prevision X`. -/
instance instLattice : Lattice (Prevision X) where
  sup F₁ F₂ :=
    { toFun := fun h ↦ F₁ h ⊔ F₂ h
      scottContinuous' := by
        intro d hne hdir w hw
        have hweq : w = sSup d := hw.unique (isLUB_sSup d)
        refine ⟨?_, ?_⟩
        · rintro _ ⟨h, hhd, rfl⟩
          exact sup_le_sup (F₁.mono (hw.1 hhd)) (F₂.mono (hw.1 hhd))
        · intro b hb
          dsimp only
          have hb₁ : F₁ w ≤ b := (F₁.scottContinuous hne hdir hw).2 fun y ⟨h, hhd, hy⟩ ↦
            hy ▸ le_trans le_sup_left (hb ⟨h, hhd, rfl⟩)
          have hb₂ : F₂ w ≤ b := (F₂.scottContinuous hne hdir hw).2 fun y ⟨h, hhd, hy⟩ ↦
            hy ▸ le_trans le_sup_right (hb ⟨h, hhd, rfl⟩)
          exact sup_le hb₁ hb₂
      posHom' := fun a h ↦ by
        simp only [F₁.posHom a h, F₂.posHom a h]
        exact (Monotone.map_sup (fun x y hxy ↦ smul_le_smul_of_nonneg_left hxy zero_le)
          (F₁ h) (F₂ h)).symm }
  le_sup_left F₁ F₂ h := _root_.le_sup_left
  le_sup_right F₁ F₂ h := _root_.le_sup_right
  sup_le F₁ F₂ F₃ h13 h23 h := _root_.sup_le (h13 h) (h23 h)
  inf F₁ F₂ :=
    { toFun := fun h ↦ F₁ h ⊓ F₂ h
      scottContinuous' := by
        intro d hne hdir w hw
        have hweq : w = sSup d := hw.unique (isLUB_sSup d)
        refine ⟨?_, ?_⟩
        · rintro _ ⟨h, hhd, rfl⟩
          exact inf_le_inf (F₁.mono (hw.1 hhd)) (F₂.mono (hw.1 hhd))
        · intro b hb
          dsimp only
          by_contra hlt
          have hblt : b < F₁ w ⊓ F₂ w := lt_of_not_ge hlt
          obtain ⟨r, hbr, hrlt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hblt
          have hr₁ : (r : ENNReal) < sSup (F₁ '' d) := by
            rw [← F₁.map_sSup_of_directedOn hne hdir, ← hweq]
            exact lt_of_lt_of_le hrlt _root_.inf_le_left
          have hr₂ : (r : ENNReal) < sSup (F₂ '' d) := by
            rw [← F₂.map_sSup_of_directedOn hne hdir, ← hweq]
            exact lt_of_lt_of_le hrlt _root_.inf_le_right
          obtain ⟨_, ⟨h₁, hh₁, rfl⟩, h₁r⟩ := lt_sSup_iff.mp hr₁
          obtain ⟨_, ⟨h₂, hh₂, rfl⟩, h₂r⟩ := lt_sSup_iff.mp hr₂
          obtain ⟨h₃, hh₃, h₁₃, h₂₃⟩ := hdir h₁ hh₁ h₂ hh₂
          have hmin : (r : ENNReal) < F₁ h₃ ⊓ F₂ h₃ :=
            lt_inf_iff.mpr ⟨lt_of_lt_of_le h₁r (F₁.mono h₁₃), lt_of_lt_of_le h₂r (F₂.mono h₂₃)⟩
          have hle : F₁ h₃ ⊓ F₂ h₃ ≤ b := hb ⟨h₃, hh₃, rfl⟩
          exact not_lt_of_ge hle (lt_trans hbr hmin)
      posHom' := fun a h ↦ by
        simp only [F₁.posHom a h, F₂.posHom a h]
        exact (Monotone.map_inf (fun x y hxy ↦ smul_le_smul_of_nonneg_left hxy zero_le)
          (F₁ h) (F₂ h)).symm }
  inf_le_left F₁ F₂ h := _root_.inf_le_left
  inf_le_right F₁ F₂ h := _root_.inf_le_right
  le_inf F₁ F₂ F₃ h12 h13 h := _root_.le_inf (h12 h) (h13 h)

/-- Pointwise evaluation of the join `F₁ ⊔ F₂` of two previsions. -/
@[simp, grind =]
theorem sup_apply (F₁ F₂ : Prevision X) (h : LowerSemicontinuous X) :
    (F₁ ⊔ F₂) h = F₁ h ⊔ F₂ h :=
  rfl

/-- Pointwise evaluation of the meet `F₁ ⊓ F₂` of two previsions. -/
@[simp, grind =]
theorem inf_apply (F₁ F₂ : Prevision X) (h : LowerSemicontinuous X) :
    (F₁ ⊓ F₂) h = F₁ h ⊓ F₂ h :=
  rfl

/-- Pointwise addition of previsions. -/
instance instAdd : Add (Prevision X) where
  add F₁ F₂ :=
    { toFun := fun h ↦ F₁ h + F₂ h
      scottContinuous' := by
        intro d hne hdir w hw
        have hweq : w = sSup d := hw.unique (isLUB_sSup d)
        refine ⟨?_, ?_⟩
        · rintro _ ⟨h, hhd, rfl⟩
          exact add_le_add (F₁.mono (hw.1 hhd)) (F₂.mono (hw.1 hhd))
        · intro b hb
          dsimp only
          have : Nonempty d := hne.to_subtype
          have h1 : F₁ w = ⨆ h : d, F₁ h := by
            rw [hweq, F₁.map_sSup_of_directedOn hne hdir, sSup_image, iSup_subtype']
          have h2 : F₂ w = ⨆ h : d, F₂ h := by
            rw [hweq, F₂.map_sSup_of_directedOn hne hdir, sSup_image, iSup_subtype']
          rw [h1, h2]
          refine ENNReal.iSup_add_iSup_le fun h₁ h₂ ↦ ?_
          obtain ⟨h₃, h₃d, h₁₃, h₂₃⟩ := hdir h₁.val h₁.property h₂.val h₂.property
          exact (add_le_add (F₁.mono h₁₃) (F₂.mono h₂₃)).trans (hb ⟨h₃, h₃d, rfl⟩)
      posHom' := fun a h ↦ by
        rw [F₁.posHom a h, F₂.posHom a h, smul_add] }

/-- Pointwise evaluation of a sum of previsions. -/
@[simp, grind =]
theorem add_apply (F₁ F₂ : Prevision X) (h : LowerSemicontinuous X) :
    (F₁ + F₂) h = F₁ h + F₂ h :=
  rfl

/-- Additive commutative monoid structure on `Prevision X`. -/
instance instAddCommMonoid : AddCommMonoid (Prevision X) where
  add_assoc F₁ F₂ F₃ := ext fun h ↦ add_assoc (F₁ h) (F₂ h) (F₃ h)
  zero_add F := ext fun h ↦ zero_add (F h)
  add_zero F := ext fun h ↦ add_zero (F h)
  add_comm F₁ F₂ := ext fun h ↦ add_comm (F₁ h) (F₂ h)
  nsmul := nsmulRec

/-- Pointwise scalar multiplication of previsions by nonnegative real numbers. -/
noncomputable instance instSMul : SMul NNReal (Prevision X) where
  smul c F :=
    { toFun := fun h ↦ c • F h
      scottContinuous' := by
        intro d hne hdir w hw
        have hweq : w = sSup d := hw.unique (isLUB_sSup d)
        refine ⟨?_, ?_⟩
        · rintro _ ⟨h, hhd, rfl⟩
          exact smul_le_smul_of_nonneg_left (F.mono (hw.1 hhd)) zero_le
        · intro b hb
          dsimp only
          rw [hweq, F.map_sSup_of_directedOn hne hdir, ENNReal.smul_def, smul_eq_mul,
            ENNReal.mul_sSup]
          refine iSup₂_le fun a ha ↦ ?_
          rcases ha with ⟨h, hhd, rfl⟩
          have hmem : c • F h ∈ (fun g : LowerSemicontinuous X ↦ c • F g) '' d := ⟨h, hhd, rfl⟩
          simpa [ENNReal.smul_def, smul_eq_mul] using hb hmem
      posHom' := fun a h ↦ by
        rw [F.posHom a h, smul_comm] }

/-- Pointwise evaluation of a scalar multiple of a prevision. -/
@[simp, grind =]
theorem smul_apply (c : NNReal) (F : Prevision X) (h : LowerSemicontinuous X) :
    (c • F) h = c • F h :=
  rfl

/-- Semimodule (cone) structure over `NNReal` on `Prevision X`. -/
noncomputable instance instModule : Module NNReal (Prevision X) where
  one_smul F := ext fun h ↦ one_smul NNReal (F h)
  mul_smul a b F := ext fun h ↦ mul_smul a b (F h)
  smul_zero c := ext fun _ ↦ smul_zero c
  smul_add c F₁ F₂ := ext fun h ↦ smul_add c (F₁ h) (F₂ h)
  add_smul a b F := ext fun h ↦ add_smul a b (F h)
  zero_smul F := ext fun h ↦ zero_smul NNReal (F h)

end OrderAndCone

section WeakTopology

variable {X : Type*} [TopologicalSpace X]

/-- Weak subbasic open set $\{F \mid r < F(h)\}$ on `Prevision X`. -/
@[expose] def subbasic (h : LowerSemicontinuous X) (r : NNReal) : Set (Prevision X) :=
  { F | (r : ENNReal) < F h }

/-- Explicit set-builder formula for `Prevision.subbasic`. -/
theorem subbasic_def (h : LowerSemicontinuous X) (r : NNReal) :
    subbasic h r = { F | (r : ENNReal) < F h } :=
  rfl

/-- Membership characterization for `Prevision.subbasic`. -/
@[simp, grind =]
theorem mem_subbasic_iff {h : LowerSemicontinuous X} {r : NNReal} {F : Prevision X} :
    F ∈ subbasic h r ↔ (r : ENNReal) < F h :=
  Iff.rfl

/-- `Prevision.subbasic h r` is monotone in `h : LowerSemicontinuous X`. -/
theorem subbasic_mono {h₁ h₂ : LowerSemicontinuous X} (hle : h₁ ≤ h₂) (r : NNReal) :
    subbasic h₁ r ⊆ subbasic h₂ r :=
  fun F hF ↦ lt_of_lt_of_le hF (F.mono hle)

/-- The weak topology on `Prevision X`, generated by the subbasis
$\{\{F \mid r < F(h)\} \mid h \in \mathcal{L}(X),\, r \in \mathbb{R}_{\ge 0}\}$. -/
instance instTopologicalSpace : TopologicalSpace (Prevision X) :=
  TopologicalSpace.generateFrom
    { S | ∃ (h : LowerSemicontinuous X) (r : NNReal), S = subbasic h r }

/-- Every subbasic set `subbasic h r` is open in the weak topology on `Prevision X`. -/
theorem isOpen_subbasic (h : LowerSemicontinuous X) (r : NNReal) : IsOpen (subbasic h r) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨h, r, rfl⟩

/-- Canonical forgetful map embedding `Prevision X` into `ContinuationFunctional X`. -/
@[expose] def toContinuation : C(Prevision X, ContinuationFunctional X) where
  toFun F := ⟨F.toFun, F.scottContinuous'⟩
  continuous_toFun := by
    rw [continuous_generateFrom_iff]
    rintro _ ⟨h, r, rfl⟩
    exact isOpen_subbasic h r

/-- Definitional formula for `Prevision.toContinuation`. -/
theorem toContinuation_def (F : Prevision X) :
    toContinuation F = ⟨F.toFun, F.scottContinuous'⟩ :=
  rfl

/-- Evaluation of `Prevision.toContinuation F` at `h`. -/
@[simp, grind =]
theorem toContinuation_apply (F : Prevision X) (h : LowerSemicontinuous X) :
    toContinuation F h = F h :=
  rfl

/-- The forgetful inclusion `Prevision.toContinuation` is a topological embedding into
`ContinuationFunctional X`. -/
theorem isEmbedding_toContinuation :
    Topology.IsEmbedding (toContinuation : Prevision X → ContinuationFunctional X) := by
  refine ⟨⟨?_⟩, fun F₁ F₂ h ↦ ext fun f ↦ DFunLike.congr_fun h f⟩
  refine le_antisymm (continuous_iff_le_induced.mp toContinuation.continuous) ?_
  refine le_generateFrom_iff_subset_isOpen.mpr ?_
  rintro _ ⟨h, r, rfl⟩
  exact ⟨ContinuationFunctional.subbasic h r, ContinuationFunctional.isOpen_subbasic h r, rfl⟩

/-- **Specialization equals pointwise ordering**: in the weak topology on `Prevision X`,
`F₁ ⤳ F₂` if and only if `F₂ ≤ F₁` pointwise. -/
theorem specializes_iff_le {F₁ F₂ : Prevision X} : F₁ ⤳ F₂ ↔ F₂ ≤ F₁ := by
  rw [← (isEmbedding_toContinuation (X := X)).specializes_iff,
    ContinuationFunctional.specializes_iff_le]
  rfl

/-- The weak topology on `Prevision X` is $T_0$. -/
instance instT0Space : T0Space (Prevision X) :=
  (isEmbedding_toContinuation (X := X)).t0Space

/-- The Dirac prevision $\delta_x(h) = h(x)$ concentrated at $x \in X$. -/
@[expose] def dirac (x : X) : Prevision X where
  toFun h := h x
  scottContinuous' := (ContinuationFunctional.eval x).scottContinuous
  posHom' _ _ := rfl

/-- Definitional formula for `Prevision.dirac`. -/
theorem dirac_def (x : X) : ⇑(dirac x) = fun h : LowerSemicontinuous X ↦ h x :=
  rfl

/-- Evaluation of `Prevision.dirac x` at `h`. -/
@[simp, grind =]
theorem dirac_apply (x : X) (h : LowerSemicontinuous X) : dirac x h = h x :=
  rfl

/-- The Dirac embedding $x \mapsto \delta_x$ is continuous into the weak topology on
`Prevision X`. -/
theorem continuous_dirac : Continuous (dirac : X → Prevision X) := by
  rw [continuous_generateFrom_iff]
  rintro _ ⟨h, r, rfl⟩
  exact h.isOpen_preimage_Ioi r

end WeakTopology

section Map

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Continuous pushforward `C(Prevision X, Prevision Y)` sending `F` to `h ↦ F (h.comap f)`. -/
@[expose] def map (f : C(X, Y)) : C(Prevision X, Prevision Y) where
  toFun F :=
    { toFun := fun h ↦ F (h.comap f)
      scottContinuous' :=
        UpperScottContinuous.comp (LowerSemicontinuous.comap_scottContinuous f) F.scottContinuous
      posHom' := fun a h ↦ by
        rw [LowerSemicontinuous.comap_smul, F.posHom] }
  continuous_toFun := by
    rw [continuous_generateFrom_iff]
    rintro _ ⟨h, r, rfl⟩
    exact isOpen_subbasic (h.comap f) r

/-- Definitional formula for `Prevision.map`. -/
theorem map_def (f : C(X, Y)) (F : Prevision X) :
    ⇑(map f F) = fun h : LowerSemicontinuous Y ↦ F (h.comap f) :=
  rfl

/-- Evaluation of a pushforward prevision at `h`. -/
@[simp, grind =]
theorem map_apply (f : C(X, Y)) (F : Prevision X) (h : LowerSemicontinuous Y) :
    map f F h = F (h.comap f) :=
  rfl

/-- Preimage of a weak subbasic open set under `Prevision.map f`. -/
@[simp, grind =]
theorem preimage_map_subbasic (f : C(X, Y)) (h : LowerSemicontinuous Y) (r : NNReal) :
    map f ⁻¹' subbasic h r = subbasic (h.comap f) r :=
  rfl

/-- Pushforward along the identity map fixes every prevision. -/
@[grind =]
theorem map_id_apply (F : Prevision X) : map (ContinuousMap.id X) F = F :=
  ext fun _ ↦ rfl

/-- Functoriality of `Prevision.map` under composition of continuous maps. -/
@[simp, grind =]
theorem map_comp (g : C(Y, Z)) (f : C(X, Y)) :
    map (g.comp f) = (map g).comp (map f) :=
  ContinuousMap.ext fun _ ↦ ext fun _ ↦ rfl

/-- Pointwise functoriality of `Prevision.map` under composition of continuous maps. -/
@[grind =]
theorem map_comp_apply (g : C(Y, Z)) (f : C(X, Y)) (F : Prevision X) :
    map (g.comp f) F = map g (map f F) :=
  ext fun _ ↦ rfl

/-- Pushforward sends a Dirac prevision $\delta_x$ to $\delta_{f(x)}$. -/
@[simp, grind =]
theorem map_dirac (f : C(X, Y)) (x : X) : map f (dirac x) = dirac (f x) :=
  ext fun _ ↦ rfl

/-- Pushforward preserves the zero prevision. -/
@[simp, grind =]
theorem map_of_zero (f : C(X, Y)) : map f 0 = 0 :=
  ext fun _ ↦ rfl

/-- Pushforward is additive. -/
@[simp, grind =]
theorem map_add (f : C(X, Y)) (F₁ F₂ : Prevision X) :
    map f (F₁ + F₂) = map f F₁ + map f F₂ :=
  ext fun _ ↦ rfl

/-- Pushforward commutes with `NNReal` scalar multiplication. -/
@[simp, grind =]
theorem map_smul (f : C(X, Y)) (c : NNReal) (F : Prevision X) :
    map f (c • F) = c • map f F :=
  ext fun _ ↦ rfl

/-- Pushforward is monotone with respect to the pointwise order on previsions. -/
theorem map_mono (f : C(X, Y)) : Monotone (map f) :=
  fun _ _ hle h ↦ hle (h.comap f)

end Map

/-- Pushforward along the identity map is the identity continuous map. -/
@[simp, grind =]
theorem map_id (X : Type*) [TopologicalSpace X] :
    map (ContinuousMap.id X) = ContinuousMap.id (Prevision X) :=
  ContinuousMap.ext fun _ ↦ ext fun _ ↦ rfl

/-! ### 2. Subclasses, Normalization, and Unified Variants -/

section Subclasses

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A prevision $F$ is *linear* if $F(h_1 + h_2) = F(h_1) + F(h_2)$ for all
$h_1, h_2 \in \mathcal{L}(X)$. -/
@[expose] def IsLinear (F : Prevision X) : Prop :=
  ∀ h₁ h₂ : LowerSemicontinuous X, F (h₁ + h₂) = F h₁ + F h₂

/-- Explicit formula for `Prevision.IsLinear`. -/
theorem isLinear_def (F : Prevision X) :
    IsLinear F = (∀ h₁ h₂ : LowerSemicontinuous X, F (h₁ + h₂) = F h₁ + F h₂) :=
  rfl

/-- Unfolding equivalence for `Prevision.IsLinear`. -/
@[simp, grind =]
theorem isLinear_iff {F : Prevision X} :
    IsLinear F ↔ ∀ h₁ h₂ : LowerSemicontinuous X, F (h₁ + h₂) = F h₁ + F h₂ :=
  Iff.rfl

/-- A prevision $F$ is *sublinear* if $F(h_1 + h_2) \le F(h_1) + F(h_2)$ for all
$h_1, h_2 \in \mathcal{L}(X)$. -/
@[expose] def IsSublinear (F : Prevision X) : Prop :=
  ∀ h₁ h₂ : LowerSemicontinuous X, F (h₁ + h₂) ≤ F h₁ + F h₂

/-- Explicit formula for `Prevision.IsSublinear`. -/
theorem isSublinear_def (F : Prevision X) :
    IsSublinear F = (∀ h₁ h₂ : LowerSemicontinuous X, F (h₁ + h₂) ≤ F h₁ + F h₂) :=
  rfl

/-- Unfolding equivalence for `Prevision.IsSublinear`. -/
@[simp, grind =]
theorem isSublinear_iff {F : Prevision X} :
    IsSublinear F ↔ ∀ h₁ h₂ : LowerSemicontinuous X, F (h₁ + h₂) ≤ F h₁ + F h₂ :=
  Iff.rfl

/-- A prevision $F$ is *superlinear* if $F(h_1) + F(h_2) \le F(h_1 + h_2)$ for all
$h_1, h_2 \in \mathcal{L}(X)$. -/
@[expose] def IsSuperlinear (F : Prevision X) : Prop :=
  ∀ h₁ h₂ : LowerSemicontinuous X, F h₁ + F h₂ ≤ F (h₁ + h₂)

/-- Explicit formula for `Prevision.IsSuperlinear`. -/
theorem isSuperlinear_def (F : Prevision X) :
    IsSuperlinear F = (∀ h₁ h₂ : LowerSemicontinuous X, F h₁ + F h₂ ≤ F (h₁ + h₂)) :=
  rfl

/-- Unfolding equivalence for `Prevision.IsSuperlinear`. -/
@[simp, grind =]
theorem isSuperlinear_iff {F : Prevision X} :
    IsSuperlinear F ↔ ∀ h₁ h₂ : LowerSemicontinuous X, F h₁ + F h₂ ≤ F (h₁ + h₂) :=
  Iff.rfl

/-- A prevision $F$ is *subnormalized* if $F(\mathbf{1} + h) \le 1 + F(h)$ for all
$h \in \mathcal{L}(X)$. -/
@[expose] def IsSubnormalized (F : Prevision X) : Prop :=
  ∀ h : LowerSemicontinuous X, F (LowerSemicontinuous.one + h) ≤ 1 + F h

/-- Explicit formula for `Prevision.IsSubnormalized`. -/
theorem isSubnormalized_def (F : Prevision X) :
    IsSubnormalized F =
      (∀ h : LowerSemicontinuous X, F (LowerSemicontinuous.one + h) ≤ 1 + F h) :=
  rfl

/-- Unfolding equivalence for `Prevision.IsSubnormalized`. -/
@[simp, grind =]
theorem isSubnormalized_iff {F : Prevision X} :
    IsSubnormalized F ↔ ∀ h : LowerSemicontinuous X, F (LowerSemicontinuous.one + h) ≤ 1 + F h :=
  Iff.rfl

/-- A prevision $F$ is *normalized* if $F(\mathbf{1} + h) = 1 + F(h)$ for all
$h \in \mathcal{L}(X)$. -/
@[expose] def IsNormalized (F : Prevision X) : Prop :=
  ∀ h : LowerSemicontinuous X, F (LowerSemicontinuous.one + h) = 1 + F h

/-- Explicit formula for `Prevision.IsNormalized`. -/
theorem isNormalized_def (F : Prevision X) :
    IsNormalized F =
      (∀ h : LowerSemicontinuous X, F (LowerSemicontinuous.one + h) = 1 + F h) :=
  rfl

/-- Unfolding equivalence for `Prevision.IsNormalized`. -/
@[simp, grind =]
theorem isNormalized_iff {F : Prevision X} :
    IsNormalized F ↔ ∀ h : LowerSemicontinuous X, F (LowerSemicontinuous.one + h) = 1 + F h :=
  Iff.rfl

/-- Every linear prevision is sublinear. -/
theorem IsLinear.isSublinear {F : Prevision X} (hF : F.IsLinear) : F.IsSublinear :=
  fun h₁ h₂ ↦ le_of_eq (hF h₁ h₂)

/-- Every linear prevision is superlinear. -/
theorem IsLinear.isSuperlinear {F : Prevision X} (hF : F.IsLinear) : F.IsSuperlinear :=
  fun h₁ h₂ ↦ le_of_eq (hF h₁ h₂).symm

/-- A prevision is linear if and only if it is both sublinear and superlinear. -/
theorem isLinear_iff_isSublinear_and_isSuperlinear {F : Prevision X} :
    F.IsLinear ↔ F.IsSublinear ∧ F.IsSuperlinear :=
  ⟨fun h ↦ ⟨h.isSublinear, h.isSuperlinear⟩,
    fun ⟨hsub, hsup⟩ h₁ h₂ ↦ le_antisymm (hsub h₁ h₂) (hsup h₁ h₂)⟩

/-- Every normalized prevision is subnormalized. -/
theorem IsNormalized.isSubnormalized {F : Prevision X} (hF : F.IsNormalized) :
    F.IsSubnormalized :=
  fun h ↦ le_of_eq (hF h)

/-- The zero prevision is linear. -/
theorem isLinear_zero : (0 : Prevision X).IsLinear :=
  fun _ _ ↦ (add_zero 0).symm

/-- The zero prevision is sublinear. -/
theorem isSublinear_zero : (0 : Prevision X).IsSublinear :=
  isLinear_zero.isSublinear

/-- The zero prevision is superlinear. -/
theorem isSuperlinear_zero : (0 : Prevision X).IsSuperlinear :=
  isLinear_zero.isSuperlinear

/-- The zero prevision is subnormalized. -/
theorem isSubnormalized_zero : (0 : Prevision X).IsSubnormalized :=
  fun _ ↦ _root_.zero_le

/-- Pointwise maximum of two sublinear previsions is sublinear. -/
theorem IsSublinear.sup {F₁ F₂ : Prevision X} (h₁ : F₁.IsSublinear) (h₂ : F₂.IsSublinear) :
    (F₁ ⊔ F₂).IsSublinear := fun g₁ g₂ ↦ by
  simp only [sup_apply]
  refine _root_.sup_le ?_ ?_
  · exact (h₁ g₁ g₂).trans (add_le_add _root_.le_sup_left _root_.le_sup_left)
  · exact (h₂ g₁ g₂).trans (add_le_add _root_.le_sup_right _root_.le_sup_right)

/-- Pointwise minimum of two superlinear previsions is superlinear. -/
theorem IsSuperlinear.inf {F₁ F₂ : Prevision X} (h₁ : F₁.IsSuperlinear) (h₂ : F₂.IsSuperlinear) :
    (F₁ ⊓ F₂).IsSuperlinear := fun g₁ g₂ ↦ by
  simp only [inf_apply]
  refine _root_.le_inf ?_ ?_
  · exact (add_le_add _root_.inf_le_left _root_.inf_le_left).trans (h₁ g₁ g₂)
  · exact (add_le_add _root_.inf_le_right _root_.inf_le_right).trans (h₂ g₁ g₂)

/-- Pointwise maximum of two normalized previsions is normalized. -/
theorem IsNormalized.sup {F₁ F₂ : Prevision X} (h₁ : F₁.IsNormalized) (h₂ : F₂.IsNormalized) :
    (F₁ ⊔ F₂).IsNormalized := fun g ↦ by
  rw [sup_apply, sup_apply, h₁ g, h₂ g]
  rcases le_total (F₁ g) (F₂ g) with hle | hle
  · rw [sup_of_le_right (add_le_add le_rfl hle), sup_of_le_right hle]
  · rw [sup_of_le_left (add_le_add le_rfl hle), sup_of_le_left hle]

/-- Pointwise minimum of two normalized previsions is normalized. -/
theorem IsNormalized.inf {F₁ F₂ : Prevision X} (h₁ : F₁.IsNormalized) (h₂ : F₂.IsNormalized) :
    (F₁ ⊓ F₂).IsNormalized := fun g ↦ by
  rw [inf_apply, inf_apply, h₁ g, h₂ g]
  rcases le_total (F₁ g) (F₂ g) with hle | hle
  · rw [inf_of_le_left (add_le_add le_rfl hle), inf_of_le_left hle]
  · rw [inf_of_le_right (add_le_add le_rfl hle), inf_of_le_right hle]

/-- Pushforward preserves linear previsions. -/
theorem map_isLinear (f : C(X, Y)) {F : Prevision X} (hF : F.IsLinear) : (map f F).IsLinear :=
  fun h₁ h₂ ↦ by rw [map_apply, LowerSemicontinuous.comap_add, hF, map_apply, map_apply]

/-- Pushforward preserves sublinear previsions. -/
theorem map_isSublinear (f : C(X, Y)) {F : Prevision X} (hF : F.IsSublinear) :
    (map f F).IsSublinear :=
  fun h₁ h₂ ↦ by
    simpa only [map_apply, LowerSemicontinuous.comap_add] using hF (h₁.comap f) (h₂.comap f)

/-- Pushforward preserves superlinear previsions. -/
theorem map_isSuperlinear (f : C(X, Y)) {F : Prevision X} (hF : F.IsSuperlinear) :
    (map f F).IsSuperlinear :=
  fun h₁ h₂ ↦ by
    simpa only [map_apply, LowerSemicontinuous.comap_add] using hF (h₁.comap f) (h₂.comap f)

/-- Pushforward preserves subnormalized previsions. -/
theorem map_isSubnormalized (f : C(X, Y)) {F : Prevision X} (hF : F.IsSubnormalized) :
    (map f F).IsSubnormalized :=
  fun h ↦ by
    simpa only [map_apply, LowerSemicontinuous.comap_add, LowerSemicontinuous.comap_one] using
      hF (h.comap f)

/-- Pushforward preserves normalized previsions. -/
theorem map_isNormalized (f : C(X, Y)) {F : Prevision X} (hF : F.IsNormalized) :
    (map f F).IsNormalized :=
  fun h ↦ by
    simpa only [map_apply, LowerSemicontinuous.comap_add, LowerSemicontinuous.comap_one] using
      hF (h.comap f)

/-- Every Dirac prevision is linear. -/
theorem isLinear_dirac (x : X) : (dirac x).IsLinear :=
  fun _ _ ↦ rfl

/-- Every Dirac prevision is sublinear. -/
theorem isSublinear_dirac (x : X) : (dirac x).IsSublinear :=
  (isLinear_dirac x).isSublinear

/-- Every Dirac prevision is superlinear. -/
theorem isSuperlinear_dirac (x : X) : (dirac x).IsSuperlinear :=
  (isLinear_dirac x).isSuperlinear

/-- Every Dirac prevision is normalized. -/
theorem isNormalized_dirac (x : X) : (dirac x).IsNormalized :=
  fun _ ↦ rfl

/-- Every Dirac prevision is subnormalized. -/
theorem isSubnormalized_dirac (x : X) : (dirac x).IsSubnormalized :=
  (isNormalized_dirac x).isSubnormalized

/-- Mass constraint on a prevision indexed by `ValuationVariant`. -/
@[expose] def SatisfiesMass (F : Prevision X) (v : ValuationVariant) : Prop :=
  match v with
  | .unrestricted => True
  | .subprob => F.IsSubnormalized
  | .prob => F.IsNormalized

/-- Explicit formula for `Prevision.SatisfiesMass`. -/
theorem satisfiesMass_def (F : Prevision X) (v : ValuationVariant) :
    F.SatisfiesMass v =
      match v with
      | .unrestricted => True
      | .subprob => F.IsSubnormalized
      | .prob => F.IsNormalized :=
  rfl

/-- The unrestricted variant imposes no normalization constraint on previsions. -/
@[simp, grind =]
theorem satisfiesMass_unrestricted (F : Prevision X) :
    F.SatisfiesMass .unrestricted ↔ True :=
  Iff.rfl

/-- The subprobability variant selects subnormalized previsions. -/
@[simp, grind =]
theorem satisfiesMass_subprob (F : Prevision X) :
    F.SatisfiesMass .subprob ↔ F.IsSubnormalized :=
  Iff.rfl

/-- The probability variant selects normalized previsions. -/
@[simp, grind =]
theorem satisfiesMass_prob (F : Prevision X) :
    F.SatisfiesMass .prob ↔ F.IsNormalized :=
  Iff.rfl

/-- Pushforward preserves the mass predicate of every `ValuationVariant`. -/
theorem map_satisfiesMass (f : C(X, Y)) {F : Prevision X} {v : ValuationVariant}
    (h : F.SatisfiesMass v) : (map f F).SatisfiesMass v := by
  cases v with
  | unrestricted => trivial
  | subprob => exact map_isSubnormalized f h
  | prob => exact map_isNormalized f h

/-- Every Dirac prevision satisfies the mass constraint of every `ValuationVariant`. -/
theorem satisfiesMass_dirac (x : X) (v : ValuationVariant) : (dirac x).SatisfiesMass v := by
  cases v with
  | unrestricted => trivial
  | subprob => exact isSubnormalized_dirac x
  | prob => exact isNormalized_dirac x

end Subclasses

end Prevision

/-- Selector indexing the three linearity regimes for previsions: linear, sublinear, and
superlinear. -/
inductive PrevisionKind : Type
  | linear
  | sublinear
  | superlinear
  deriving DecidableEq

namespace PrevisionKind

/-- Predicate on `Prevision X` cut out by a `PrevisionKind`. -/
@[expose] def Satisfies (k : PrevisionKind) {X : Type*} [TopologicalSpace X]
    (F : Prevision X) : Prop :=
  match k with
  | .linear => F.IsLinear
  | .sublinear => F.IsSublinear
  | .superlinear => F.IsSuperlinear

/-- Explicit formula for `PrevisionKind.Satisfies`. -/
theorem satisfies_def (k : PrevisionKind) {X : Type*} [TopologicalSpace X] (F : Prevision X) :
    k.Satisfies F =
      match k with
      | .linear => F.IsLinear
      | .sublinear => F.IsSublinear
      | .superlinear => F.IsSuperlinear :=
  rfl

/-- The linear kind selects linear previsions. -/
@[simp, grind =]
theorem satisfies_linear {X : Type*} [TopologicalSpace X] (F : Prevision X) :
    PrevisionKind.linear.Satisfies F ↔ F.IsLinear :=
  Iff.rfl

/-- The sublinear kind selects sublinear previsions. -/
@[simp, grind =]
theorem satisfies_sublinear {X : Type*} [TopologicalSpace X] (F : Prevision X) :
    PrevisionKind.sublinear.Satisfies F ↔ F.IsSublinear :=
  Iff.rfl

/-- The superlinear kind selects superlinear previsions. -/
@[simp, grind =]
theorem satisfies_superlinear {X : Type*} [TopologicalSpace X] (F : Prevision X) :
    PrevisionKind.superlinear.Satisfies F ↔ F.IsSuperlinear :=
  Iff.rfl

/-- Pushforward preserves every `PrevisionKind` predicate. -/
theorem map_satisfies {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    {k : PrevisionKind} {F : Prevision X} (h : k.Satisfies F) :
    k.Satisfies (Prevision.map f F) := by
  cases k with
  | linear => exact Prevision.map_isLinear f h
  | sublinear => exact Prevision.map_isSublinear f h
  | superlinear => exact Prevision.map_isSuperlinear f h

/-- Every Dirac prevision satisfies every `PrevisionKind`. -/
theorem satisfies_dirac {X : Type*} [TopologicalSpace X] (k : PrevisionKind) (x : X) :
    k.Satisfies (Prevision.dirac x) := by
  cases k with
  | linear => exact Prevision.isLinear_dirac x
  | sublinear => exact Prevision.isSublinear_dirac x
  | superlinear => exact Prevision.isSuperlinear_dirac x

end PrevisionKind

/-- The subspace of previsions on `X` satisfying `k : PrevisionKind` and `v : ValuationVariant`. -/
abbrev PrevisionSpace (k : PrevisionKind) (v : ValuationVariant) (X : Type*) [TopologicalSpace X] :=
  { F : Prevision X // k.Satisfies F ∧ F.SatisfiesMass v }

/-- The subspace of linear previsions on `X`. -/
abbrev LinearPrevision (X : Type*) [TopologicalSpace X] :=
  { F : Prevision X // F.IsLinear }

/-- The subspace of sublinear previsions on `X`. -/
abbrev SublinearPrevision (X : Type*) [TopologicalSpace X] :=
  { F : Prevision X // F.IsSublinear }

/-- The subspace of superlinear previsions on `X`. -/
abbrev SuperlinearPrevision (X : Type*) [TopologicalSpace X] :=
  { F : Prevision X // F.IsSuperlinear }

/-- The subspace of linear previsions on `X` with mass constraint `v`. -/
abbrev LinearPrevisionSpace (v : ValuationVariant) (X : Type*) [TopologicalSpace X] :=
  PrevisionSpace .linear v X

/-- The subspace of sublinear previsions on `X` with mass constraint `v`. -/
abbrev SublinearPrevisionSpace (v : ValuationVariant) (X : Type*) [TopologicalSpace X] :=
  PrevisionSpace .sublinear v X

/-- The subspace of superlinear previsions on `X` with mass constraint `v`. -/
abbrev SuperlinearPrevisionSpace (v : ValuationVariant) (X : Type*) [TopologicalSpace X] :=
  PrevisionSpace .superlinear v X

/-! ### 3. Forks and Convex Hoare Hyperspaces -/

/-- A *fork* on a topological space $X$ is a pair $(F^-, F^+)$ consisting of a superlinear
prevision $F^-$ and a sublinear prevision $F^+$ satisfying Walley's condition
$F^-(h_1 + h_2) \le F^-(h_1) + F^+(h_2) \le F^+(h_1 + h_2)$. -/
structure Fork (X : Type*) [TopologicalSpace X] where
  /-- Lower (superlinear) prevision component $F^-$. -/
  lower : Prevision X
  /-- Upper (sublinear) prevision component $F^+$. -/
  upper : Prevision X
  /-- Superlinearity of the lower prevision. -/
  isSuperlinear_lower : lower.IsSuperlinear
  /-- Sublinearity of the upper prevision. -/
  isSublinear_upper : upper.IsSublinear
  /-- Left Walley coherence inequality: $F^-(h_1 + h_2) \le F^-(h_1) + F^+(h_2)$. -/
  walley_left : ∀ h₁ h₂ : LowerSemicontinuous X, lower (h₁ + h₂) ≤ lower h₁ + upper h₂
  /-- Right Walley coherence inequality: $F^-(h_1) + F^+(h_2) \le F^+(h_1 + h_2)$. -/
  walley_right : ∀ h₁ h₂ : LowerSemicontinuous X, lower h₁ + upper h₂ ≤ upper (h₁ + h₂)

namespace Fork

section Basic

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Two forks are equal if and only if their lower and upper previsions coincide. -/
@[ext]
theorem ext {p₁ p₂ : Fork X} (hl : p₁.lower = p₂.lower) (hu : p₁.upper = p₂.upper) : p₁ = p₂ := by
  cases p₁
  cases p₂
  congr

/-- For every fork $(F^-, F^+)$, one has $F^- \le F^+$ pointwise. -/
theorem lower_le_upper (p : Fork X) : p.lower ≤ p.upper := by
  intro h
  have h0 := p.walley_right h 0
  simpa using h0

/-- Product partial order on `Fork X`: `p₁ ≤ p₂` iff `p₁.lower ≤ p₂.lower ∧ p₁.upper ≤ p₂.upper`. -/
instance instPartialOrder : PartialOrder (Fork X) where
  le p₁ p₂ := p₁.lower ≤ p₂.lower ∧ p₁.upper ≤ p₂.upper
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩
  le_antisymm _ _ h₁ h₂ := ext (le_antisymm h₁.1 h₂.1) (le_antisymm h₁.2 h₂.2)

/-- Definitional unfolding of `≤` on `Fork X`. -/
theorem le_def (p₁ p₂ : Fork X) :
    (p₁ ≤ p₂) = (p₁.lower ≤ p₂.lower ∧ p₁.upper ≤ p₂.upper) :=
  rfl

/-- Characterization of `≤` on `Fork X`. -/
@[simp, grind =]
theorem le_iff {p₁ p₂ : Fork X} : p₁ ≤ p₂ ↔ p₁.lower ≤ p₂.lower ∧ p₁.upper ≤ p₂.upper :=
  Iff.rfl

/-- The weak topology on `Fork X`, induced by `p ↦ (p.lower, p.upper)` into
`Prevision X × Prevision X`. -/
instance instTopologicalSpace : TopologicalSpace (Fork X) :=
  TopologicalSpace.induced (fun p : Fork X ↦ (p.lower, p.upper)) inferInstance

/-- Lower subbasic open set $\{(F^-, F^+) \mid r < F^-(h)\}$ in `Fork X`. -/
@[expose] def subbasicLower (h : LowerSemicontinuous X) (r : NNReal) : Set (Fork X) :=
  { p | (r : ENNReal) < p.lower h }

/-- Explicit formula for `Fork.subbasicLower`. -/
theorem subbasicLower_def (h : LowerSemicontinuous X) (r : NNReal) :
    subbasicLower h r = { p | (r : ENNReal) < p.lower h } :=
  rfl

/-- Membership characterization for `Fork.subbasicLower`. -/
@[simp, grind =]
theorem mem_subbasicLower_iff {h : LowerSemicontinuous X} {r : NNReal} {p : Fork X} :
    p ∈ subbasicLower h r ↔ (r : ENNReal) < p.lower h :=
  Iff.rfl

/-- Upper subbasic open set $\{(F^-, F^+) \mid r < F^+(h)\}$ in `Fork X`. -/
@[expose] def subbasicUpper (h : LowerSemicontinuous X) (r : NNReal) : Set (Fork X) :=
  { p | (r : ENNReal) < p.upper h }

/-- Explicit formula for `Fork.subbasicUpper`. -/
theorem subbasicUpper_def (h : LowerSemicontinuous X) (r : NNReal) :
    subbasicUpper h r = { p | (r : ENNReal) < p.upper h } :=
  rfl

/-- Membership characterization for `Fork.subbasicUpper`. -/
@[simp, grind =]
theorem mem_subbasicUpper_iff {h : LowerSemicontinuous X} {r : NNReal} {p : Fork X} :
    p ∈ subbasicUpper h r ↔ (r : ENNReal) < p.upper h :=
  Iff.rfl

/-- Every lower subbasic set `subbasicLower h r` is open in `Fork X`. -/
theorem isOpen_subbasicLower (h : LowerSemicontinuous X) (r : NNReal) :
    IsOpen (subbasicLower h r) := by
  have hpre : (fun p : Fork X ↦ (p.lower, p.upper)) ⁻¹' (Prevision.subbasic h r ×ˢ Set.univ) =
      subbasicLower h r := by
    ext p
    simp
  rw [← hpre]
  exact isOpen_induced ((Prevision.isOpen_subbasic h r).prod isOpen_univ)

/-- Every upper subbasic set `subbasicUpper h r` is open in `Fork X`. -/
theorem isOpen_subbasicUpper (h : LowerSemicontinuous X) (r : NNReal) :
    IsOpen (subbasicUpper h r) := by
  have hpre : (fun p : Fork X ↦ (p.lower, p.upper)) ⁻¹' (Set.univ ×ˢ Prevision.subbasic h r) =
      subbasicUpper h r := by
    ext p
    simp
  rw [← hpre]
  exact isOpen_induced (isOpen_univ.prod (Prevision.isOpen_subbasic h r))

/-- The pair projection `p ↦ (p.lower, p.upper)` is a topological embedding into
`Prevision X × Prevision X`. -/
theorem isEmbedding_toPair :
    Topology.IsEmbedding (fun p : Fork X ↦ (p.lower, p.upper)) :=
  ⟨⟨rfl⟩, fun _ _ h ↦ ext (congrArg Prod.fst h) (congrArg Prod.snd h)⟩

/-- **Specialization equals product pointwise ordering** on `Fork X`: `p₁ ⤳ p₂` iff `p₂ ≤ p₁`. -/
theorem specializes_iff {p₁ p₂ : Fork X} : p₁ ⤳ p₂ ↔ p₂ ≤ p₁ := by
  rw [← (isEmbedding_toPair (X := X)).specializes_iff, le_iff]
  constructor
  · intro h
    exact ⟨Prevision.specializes_iff_le.mp (h.map continuous_fst),
      Prevision.specializes_iff_le.mp (h.map continuous_snd)⟩
  · rintro ⟨h₁, h₂⟩
    rw [← Prevision.specializes_iff_le] at h₁ h₂
    rw [specializes_iff_forall_open]
    intro S hS h₂S
    obtain ⟨U, V, hUo, hVo, hp₂U, hp₂V, hUVS⟩ := isOpen_prod_iff.mp hS _ _ h₂S
    exact hUVS ⟨h₁.mem_open hUo hp₂U, h₂.mem_open hVo hp₂V⟩

/-- The weak topology on `Fork X` is $T_0$. -/
instance instT0Space : T0Space (Fork X) :=
  (isEmbedding_toPair (X := X)).t0Space

/-- Mass constraint on a fork indexed by `ValuationVariant`: both components satisfy `v`. -/
@[expose] def SatisfiesMass (p : Fork X) (v : ValuationVariant) : Prop :=
  p.lower.SatisfiesMass v ∧ p.upper.SatisfiesMass v

/-- Explicit formula for `Fork.SatisfiesMass`. -/
theorem satisfiesMass_def (p : Fork X) (v : ValuationVariant) :
    p.SatisfiesMass v = (p.lower.SatisfiesMass v ∧ p.upper.SatisfiesMass v) :=
  rfl

/-- Unfolding equivalence for `Fork.SatisfiesMass`. -/
@[simp, grind =]
theorem satisfiesMass_iff {p : Fork X} {v : ValuationVariant} :
    p.SatisfiesMass v ↔ p.lower.SatisfiesMass v ∧ p.upper.SatisfiesMass v :=
  Iff.rfl

/-- The unrestricted variant imposes no mass constraint on forks. -/
@[grind =]
theorem satisfiesMass_unrestricted (p : Fork X) : p.SatisfiesMass .unrestricted ↔ True := by
  simp

/-- The subprobability variant requires both components of a fork to be subnormalized. -/
@[grind =]
theorem satisfiesMass_subprob (p : Fork X) :
    p.SatisfiesMass .subprob ↔ p.lower.IsSubnormalized ∧ p.upper.IsSubnormalized :=
  Iff.rfl

/-- The probability variant requires both components of a fork to be normalized. -/
@[grind =]
theorem satisfiesMass_prob (p : Fork X) :
    p.SatisfiesMass .prob ↔ p.lower.IsNormalized ∧ p.upper.IsNormalized :=
  Iff.rfl

/-- The Dirac fork $(\delta_x, \delta_x)$ concentrated at $x \in X$. -/
@[expose] def dirac (x : X) : Fork X where
  lower := Prevision.dirac x
  upper := Prevision.dirac x
  isSuperlinear_lower := Prevision.isSuperlinear_dirac x
  isSublinear_upper := Prevision.isSublinear_dirac x
  walley_left _ _ := le_rfl
  walley_right _ _ := le_rfl

/-- Definitional formula for `Fork.dirac`. -/
theorem dirac_def (x : X) :
    dirac x =
      ⟨Prevision.dirac x, Prevision.dirac x, Prevision.isSuperlinear_dirac x,
        Prevision.isSublinear_dirac x, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩ :=
  rfl

/-- Lower component of `Fork.dirac x`. -/
@[simp, grind =]
theorem lower_dirac (x : X) : (dirac x).lower = Prevision.dirac x :=
  rfl

/-- Upper component of `Fork.dirac x`. -/
@[simp, grind =]
theorem upper_dirac (x : X) : (dirac x).upper = Prevision.dirac x :=
  rfl

/-- The Dirac fork embedding $x \mapsto (\delta_x, \delta_x)$ is continuous. -/
theorem continuous_dirac : Continuous (dirac : X → Fork X) :=
  continuous_induced_rng.mpr (Prevision.continuous_dirac.prodMk Prevision.continuous_dirac)

/-- Every Dirac fork satisfies the mass constraint of every `ValuationVariant`. -/
theorem satisfiesMass_dirac (x : X) (v : ValuationVariant) : (dirac x).SatisfiesMass v :=
  ⟨Prevision.satisfiesMass_dirac x v, Prevision.satisfiesMass_dirac x v⟩

/-- Continuous pushforward `C(Fork X, Fork Y)` acting componentwise via `Prevision.map`. -/
@[expose] def map (f : C(X, Y)) : C(Fork X, Fork Y) where
  toFun p :=
    { lower := Prevision.map f p.lower
      upper := Prevision.map f p.upper
      isSuperlinear_lower := Prevision.map_isSuperlinear f p.isSuperlinear_lower
      isSublinear_upper := Prevision.map_isSublinear f p.isSublinear_upper
      walley_left := fun h₁ h₂ ↦ p.walley_left (h₁.comap f) (h₂.comap f)
      walley_right := fun h₁ h₂ ↦ p.walley_right (h₁.comap f) (h₂.comap f) }
  continuous_toFun := by
    refine continuous_induced_rng.mpr ?_
    have hpair : Continuous (fun p : Fork X ↦ (p.lower, p.upper)) := continuous_induced_dom
    exact ((Prevision.map f).continuous.comp (continuous_fst.comp hpair)).prodMk
      ((Prevision.map f).continuous.comp (continuous_snd.comp hpair))

/-- Definitional formula for `Fork.map`. -/
theorem map_def (f : C(X, Y)) (p : Fork X) :
    map f p =
      { lower := Prevision.map f p.lower
        upper := Prevision.map f p.upper
        isSuperlinear_lower := Prevision.map_isSuperlinear f p.isSuperlinear_lower
        isSublinear_upper := Prevision.map_isSublinear f p.isSublinear_upper
        walley_left := fun h₁ h₂ ↦ p.walley_left (h₁.comap f) (h₂.comap f)
        walley_right := fun h₁ h₂ ↦ p.walley_right (h₁.comap f) (h₂.comap f) } :=
  rfl

/-- Lower component of a pushforward fork. -/
@[simp, grind =]
theorem lower_map (f : C(X, Y)) (p : Fork X) : (map f p).lower = Prevision.map f p.lower :=
  rfl

/-- Upper component of a pushforward fork. -/
@[simp, grind =]
theorem upper_map (f : C(X, Y)) (p : Fork X) : (map f p).upper = Prevision.map f p.upper :=
  rfl

/-- Pushforward along the identity continuous map fixes every fork. -/
@[grind =]
theorem map_id_apply (p : Fork X) : map (ContinuousMap.id X) p = p :=
  ext (Prevision.map_id_apply p.lower) (Prevision.map_id_apply p.upper)

/-- Functoriality of `Fork.map` under composition of continuous maps. -/
@[simp, grind =]
theorem map_comp (g : C(Y, Z)) (f : C(X, Y)) : map (g.comp f) = (map g).comp (map f) :=
  ContinuousMap.ext fun _ ↦ ext (Prevision.map_comp_apply g f _) (Prevision.map_comp_apply g f _)

/-- Pointwise functoriality of `Fork.map` under composition of continuous maps. -/
@[grind =]
theorem map_comp_apply (g : C(Y, Z)) (f : C(X, Y)) (p : Fork X) :
    map (g.comp f) p = map g (map f p) :=
  ext (Prevision.map_comp_apply g f p.lower) (Prevision.map_comp_apply g f p.upper)

/-- Pushforward sends a Dirac fork $(\delta_x, \delta_x)$ to $(\delta_{f(x)}, \delta_{f(x)})$. -/
@[simp, grind =]
theorem map_dirac (f : C(X, Y)) (x : X) : map f (dirac x) = dirac (f x) :=
  ext (Prevision.map_dirac f x) (Prevision.map_dirac f x)

/-- Pushforward of forks preserves the mass constraint of every `ValuationVariant`. -/
theorem map_satisfiesMass (f : C(X, Y)) {p : Fork X} {v : ValuationVariant}
    (h : p.SatisfiesMass v) : (map f p).SatisfiesMass v :=
  ⟨Prevision.map_satisfiesMass f h.1, Prevision.map_satisfiesMass f h.2⟩

/-- Pushforward of forks is monotone with respect to the product pointwise order. -/
theorem map_mono (f : C(X, Y)) : Monotone (map f) :=
  fun _ _ h ↦ ⟨Prevision.map_mono f h.1, Prevision.map_mono f h.2⟩

end Basic

/-- Pushforward of forks along the identity continuous map is the identity. -/
@[simp, grind =]
theorem map_id (X : Type*) [TopologicalSpace X] :
    map (ContinuousMap.id X) = ContinuousMap.id (Fork X) :=
  ContinuousMap.ext fun _ ↦ ext (Prevision.map_id_apply _) (Prevision.map_id_apply _)

end Fork

/-- The subspace of forks on `X` satisfying the mass constraint `v : ValuationVariant`. -/
abbrev ForkSpace (v : ValuationVariant) (X : Type*) [TopologicalSpace X] :=
  { p : Fork X // p.SatisfiesMass v }

/-- The *convex Hoare hyperspace* of a topological $\mathbb{R}_{\ge 0}$-module $Z$, consisting of
nonempty closed cone-convex subsets of $Z$ with the lower Vietoris subspace topology. -/
abbrev HoareConvexHyperspace (Z : Type*) [TopologicalSpace Z] [AddCommMonoid Z]
    [Module NNReal Z] :=
  { C : HoareHyperspace Z // IsConeConvex C.carrier }

end TopologicalSpace

/-! ### 4. Endofunctors on `TopCat` and Subcontinuation Functors -/

namespace TopCat

open TopologicalSpace

universe u

/-- The prevision endofunctor $\mathbf{P} : \mathbf{Top} \to \mathbf{Top}$ sending $X$ to
`Prevision X` with the weak topology and $f$ to `Prevision.map f`. -/
@[expose] def previsionFunctor : TopCat.{u} ⥤ TopCat.{u} where
  obj X := TopCat.of (Prevision X)
  map f := TopCat.ofHom (Prevision.map f.hom)
  map_id X := TopCat.hom_ext (Prevision.map_id X)
  map_comp f g := TopCat.hom_ext (Prevision.map_comp g.hom f.hom)

/-- Object action of `TopCat.previsionFunctor`. -/
@[grind =]
theorem previsionFunctor_obj (X : TopCat.{u}) :
    previsionFunctor.obj X = TopCat.of (Prevision X) :=
  rfl

/-- Morphism evaluation of `TopCat.previsionFunctor`. -/
@[simp, grind =]
theorem previsionFunctor_map_apply {X Y : TopCat.{u}} (f : X ⟶ Y) (F : Prevision X) :
    previsionFunctor.map f F = Prevision.map f.hom F :=
  rfl

/-- Unified prevision endofunctor $\mathbf{P}_k^v : \mathbf{Top} \to \mathbf{Top}$ indexed by
`k : PrevisionKind` and `v : ValuationVariant`. -/
@[expose] def previsionVariantFunctor (k : PrevisionKind) (v : ValuationVariant) :
    TopCat.{u} ⥤ TopCat.{u} where
  obj X := TopCat.of (PrevisionSpace k v X)
  map f := TopCat.ofHom
    ⟨fun F ↦ ⟨Prevision.map f.hom F.val, k.map_satisfies f.hom F.property.1,
        Prevision.map_satisfiesMass f.hom F.property.2⟩,
      ((Prevision.map f.hom).continuous.comp continuous_subtypeVal).subtype_mk _⟩
  map_id _ := TopCat.ext fun F ↦ Subtype.ext (Prevision.map_id_apply F.val)
  map_comp f g := TopCat.ext fun F ↦ Subtype.ext (Prevision.map_comp_apply g.hom f.hom F.val)

/-- Object action of `TopCat.previsionVariantFunctor`. -/
@[grind =]
theorem previsionVariantFunctor_obj (k : PrevisionKind) (v : ValuationVariant) (X : TopCat.{u}) :
    (previsionVariantFunctor k v).obj X = TopCat.of (PrevisionSpace k v X) :=
  rfl

/-- Morphism evaluation of `TopCat.previsionVariantFunctor`. -/
@[simp, grind =]
theorem previsionVariantFunctor_map_apply (k : PrevisionKind) (v : ValuationVariant)
    {X Y : TopCat.{u}} (f : X ⟶ Y) (F : PrevisionSpace k v X) :
    ((previsionVariantFunctor k v).map f F).val = Prevision.map f.hom F.val :=
  rfl

/-- The linear prevision endofunctor $\mathbf{P}_{\diamond} : \mathbf{Top} \to \mathbf{Top}$
sending $X$ to `LinearPrevision X`. -/
@[expose] def linearPrevisionFunctor : TopCat.{u} ⥤ TopCat.{u} where
  obj X := TopCat.of (LinearPrevision X)
  map f := TopCat.ofHom
    ⟨fun F ↦ ⟨Prevision.map f.hom F.val, Prevision.map_isLinear f.hom F.property⟩,
      ((Prevision.map f.hom).continuous.comp continuous_subtypeVal).subtype_mk _⟩
  map_id _ := TopCat.ext fun F ↦ Subtype.ext (Prevision.map_id_apply F.val)
  map_comp f g := TopCat.ext fun F ↦ Subtype.ext (Prevision.map_comp_apply g.hom f.hom F.val)

/-- Object action of `TopCat.linearPrevisionFunctor`. -/
@[grind =]
theorem linearPrevisionFunctor_obj (X : TopCat.{u}) :
    linearPrevisionFunctor.obj X = TopCat.of (LinearPrevision X) :=
  rfl

/-- Morphism evaluation of `TopCat.linearPrevisionFunctor`. -/
@[simp, grind =]
theorem linearPrevisionFunctor_map_apply {X Y : TopCat.{u}} (f : X ⟶ Y)
    (F : LinearPrevision X) :
    (linearPrevisionFunctor.map f F).val = Prevision.map f.hom F.val :=
  rfl

/-- The sublinear prevision endofunctor $\mathbf{P}_{\triangle} : \mathbf{Top} \to \mathbf{Top}$
sending $X$ to `SublinearPrevision X`. -/
@[expose] def sublinearPrevisionFunctor : TopCat.{u} ⥤ TopCat.{u} where
  obj X := TopCat.of (SublinearPrevision X)
  map f := TopCat.ofHom
    ⟨fun F ↦ ⟨Prevision.map f.hom F.val, Prevision.map_isSublinear f.hom F.property⟩,
      ((Prevision.map f.hom).continuous.comp continuous_subtypeVal).subtype_mk _⟩
  map_id _ := TopCat.ext fun F ↦ Subtype.ext (Prevision.map_id_apply F.val)
  map_comp f g := TopCat.ext fun F ↦ Subtype.ext (Prevision.map_comp_apply g.hom f.hom F.val)

/-- Object action of `TopCat.sublinearPrevisionFunctor`. -/
@[grind =]
theorem sublinearPrevisionFunctor_obj (X : TopCat.{u}) :
    sublinearPrevisionFunctor.obj X = TopCat.of (SublinearPrevision X) :=
  rfl

/-- Morphism evaluation of `TopCat.sublinearPrevisionFunctor`. -/
@[simp, grind =]
theorem sublinearPrevisionFunctor_map_apply {X Y : TopCat.{u}} (f : X ⟶ Y)
    (F : SublinearPrevision X) :
    (sublinearPrevisionFunctor.map f F).val = Prevision.map f.hom F.val :=
  rfl

/-- The superlinear prevision endofunctor
$\mathbf{P}_{\nabla} : \mathbf{Top} \to \mathbf{Top}$ sending $X$ to
`SuperlinearPrevision X`. -/
@[expose] def superlinearPrevisionFunctor : TopCat.{u} ⥤ TopCat.{u} where
  obj X := TopCat.of (SuperlinearPrevision X)
  map f := TopCat.ofHom
    ⟨fun F ↦ ⟨Prevision.map f.hom F.val, Prevision.map_isSuperlinear f.hom F.property⟩,
      ((Prevision.map f.hom).continuous.comp continuous_subtypeVal).subtype_mk _⟩
  map_id _ := TopCat.ext fun F ↦ Subtype.ext (Prevision.map_id_apply F.val)
  map_comp f g := TopCat.ext fun F ↦ Subtype.ext (Prevision.map_comp_apply g.hom f.hom F.val)

/-- Object action of `TopCat.superlinearPrevisionFunctor`. -/
@[grind =]
theorem superlinearPrevisionFunctor_obj (X : TopCat.{u}) :
    superlinearPrevisionFunctor.obj X = TopCat.of (SuperlinearPrevision X) :=
  rfl

/-- Morphism evaluation of `TopCat.superlinearPrevisionFunctor`. -/
@[simp, grind =]
theorem superlinearPrevisionFunctor_map_apply {X Y : TopCat.{u}} (f : X ⟶ Y)
    (F : SuperlinearPrevision X) :
    (superlinearPrevisionFunctor.map f F).val = Prevision.map f.hom F.val :=
  rfl

/-- The fork endofunctor $\mathbf{P}_{\diamond\hspace{-0.4ex}\triangle}^v :
\mathbf{Top} \to \mathbf{Top}$ indexed by `v : ValuationVariant`. -/
@[expose] def forkFunctor (v : ValuationVariant) : TopCat.{u} ⥤ TopCat.{u} where
  obj X := TopCat.of (ForkSpace v X)
  map f := TopCat.ofHom
    ⟨fun p ↦ ⟨Fork.map f.hom p.val, Fork.map_satisfiesMass f.hom p.property⟩,
      ((Fork.map f.hom).continuous.comp continuous_subtypeVal).subtype_mk _⟩
  map_id _ := TopCat.ext fun p ↦ Subtype.ext (Fork.map_id_apply p.val)
  map_comp f g := TopCat.ext fun p ↦ Subtype.ext (Fork.map_comp_apply g.hom f.hom p.val)

/-- Object action of `TopCat.forkFunctor`. -/
@[grind =]
theorem forkFunctor_obj (v : ValuationVariant) (X : TopCat.{u}) :
    (forkFunctor v).obj X = TopCat.of (ForkSpace v X) :=
  rfl

/-- Morphism evaluation of `TopCat.forkFunctor`. -/
@[simp, grind =]
theorem forkFunctor_map_apply (v : ValuationVariant) {X Y : TopCat.{u}} (f : X ⟶ Y)
    (p : ForkSpace v X) :
    ((forkFunctor v).map f p).val = Fork.map f.hom p.val :=
  rfl

/-- `TopCat.previsionFunctor` is a subcontinuation functor via `Prevision.toContinuation`. -/
theorem isSubcontinuationFunctor_previsionFunctor :
    IsSubcontinuationFunctor previsionFunctor.{u} :=
  ⟨fun _ F ↦ F.toContinuation, fun _ ↦ Prevision.isEmbedding_toContinuation,
    fun _ _ ↦ ContinuationFunctional.ext fun _ ↦ rfl⟩

/-- Every `TopCat.previsionVariantFunctor k v` is a subcontinuation functor via the composition
of subtype inclusion with `Prevision.toContinuation`. -/
theorem isSubcontinuationFunctor_previsionVariantFunctor (k : PrevisionKind)
    (v : ValuationVariant) :
    IsSubcontinuationFunctor (previsionVariantFunctor.{u} k v) :=
  ⟨fun _ F ↦ F.val.toContinuation,
    fun _ ↦ Prevision.isEmbedding_toContinuation.comp Topology.IsEmbedding.subtypeVal,
    fun _ _ ↦ ContinuationFunctional.ext fun _ ↦ rfl⟩

/-- `TopCat.linearPrevisionFunctor` is a subcontinuation functor. -/
theorem isSubcontinuationFunctor_linearPrevisionFunctor :
    IsSubcontinuationFunctor linearPrevisionFunctor.{u} :=
  ⟨fun _ F ↦ F.val.toContinuation,
    fun _ ↦ Prevision.isEmbedding_toContinuation.comp Topology.IsEmbedding.subtypeVal,
    fun _ _ ↦ ContinuationFunctional.ext fun _ ↦ rfl⟩

/-- `TopCat.sublinearPrevisionFunctor` is a subcontinuation functor. -/
theorem isSubcontinuationFunctor_sublinearPrevisionFunctor :
    IsSubcontinuationFunctor sublinearPrevisionFunctor.{u} :=
  ⟨fun _ F ↦ F.val.toContinuation,
    fun _ ↦ Prevision.isEmbedding_toContinuation.comp Topology.IsEmbedding.subtypeVal,
    fun _ _ ↦ ContinuationFunctional.ext fun _ ↦ rfl⟩

/-- `TopCat.superlinearPrevisionFunctor` is a subcontinuation functor. -/
theorem isSubcontinuationFunctor_superlinearPrevisionFunctor :
    IsSubcontinuationFunctor superlinearPrevisionFunctor.{u} :=
  ⟨fun _ F ↦ F.val.toContinuation,
    fun _ ↦ Prevision.isEmbedding_toContinuation.comp Topology.IsEmbedding.subtypeVal,
    fun _ _ ↦ ContinuationFunctional.ext fun _ ↦ rfl⟩

end TopCat

/-! ### 5. Non-Degenerate Positive and Negative Witnesses on `Bool` -/

namespace TopologicalSpace

private lemma dirac_true_ne_dirac_false_bool :
    (Prevision.dirac true : Prevision Bool) ≠ Prevision.dirac false := by
  intro h
  let U : Opens Bool := ⟨{true}, isOpen_discrete _⟩
  have hU := DFunLike.congr_fun h (LowerSemicontinuous.indicator U)
  simp [U] at hU

/-- Non-degenerate positive witness: `Prevision Bool` is nontrivial. -/
theorem nontrivial_prevision_bool : Nontrivial (Prevision Bool) :=
  ⟨⟨Prevision.dirac true, Prevision.dirac false, dirac_true_ne_dirac_false_bool⟩⟩

/-- Non-degenerate positive witness: `LinearPrevisionSpace v Bool` is nontrivial for every
`v : ValuationVariant`. -/
theorem nontrivial_linearPrevisionSpace_bool (v : ValuationVariant) :
    Nontrivial (LinearPrevisionSpace v Bool) :=
  ⟨⟨⟨Prevision.dirac true, Prevision.isLinear_dirac true, Prevision.satisfiesMass_dirac true v⟩,
    ⟨Prevision.dirac false, Prevision.isLinear_dirac false, Prevision.satisfiesMass_dirac false v⟩,
    fun h ↦ dirac_true_ne_dirac_false_bool (congrArg Subtype.val h)⟩⟩

/-- Non-degenerate positive witness: `Fork Bool` is nontrivial. -/
theorem nontrivial_fork_bool : Nontrivial (Fork Bool) :=
  ⟨⟨Fork.dirac true, Fork.dirac false,
    fun h ↦ dirac_true_ne_dirac_false_bool (congrArg Fork.lower h)⟩⟩

/-- Non-degenerate positive witness: `ForkSpace v Bool` is nontrivial for every
`v : ValuationVariant`. -/
theorem nontrivial_forkSpace_bool (v : ValuationVariant) : Nontrivial (ForkSpace v Bool) :=
  ⟨⟨⟨Fork.dirac true, Fork.satisfiesMass_dirac true v⟩,
    ⟨Fork.dirac false, Fork.satisfiesMass_dirac false v⟩,
    fun h ↦ dirac_true_ne_dirac_false_bool (congrArg (fun p ↦ p.val.lower) h)⟩⟩

/-- Negative separating witness on `Bool`: the pointwise maximum `max (dirac true) (dirac false)`
is sublinear and normalized, yet not superlinear. -/
theorem exists_sublinear_normalized_not_superlinear_bool :
    ∃ F : Prevision Bool, F.IsSublinear ∧ F.IsNormalized ∧ ¬ F.IsSuperlinear := by
  let F : Prevision Bool := max (Prevision.dirac true) (Prevision.dirac false)
  refine ⟨F, ?_, ?_, ?_⟩
  · exact (Prevision.isLinear_dirac true).isSublinear.sup
      (Prevision.isLinear_dirac false).isSublinear
  · exact (Prevision.isNormalized_dirac true).sup (Prevision.isNormalized_dirac false)
  · intro hsup
    let h₁ : LowerSemicontinuous Bool :=
      LowerSemicontinuous.indicator ⟨{true}, isOpen_discrete _⟩
    let h₂ : LowerSemicontinuous Bool :=
      LowerSemicontinuous.indicator ⟨{false}, isOpen_discrete _⟩
    have hsum : h₁ + h₂ = LowerSemicontinuous.one := by
      ext b
      cases b <;> simp [h₁, h₂]
    have hF1 : F LowerSemicontinuous.one = 1 := by
      simp [F]
    have hFh₁ : F h₁ = 1 := by
      simp [F, h₁]
    have hFh₂ : F h₂ = 1 := by
      simp [F, h₂]
    have hineq := hsup h₁ h₂
    rw [hsum, hF1, hFh₁, hFh₂] at hineq
    exact (ENNReal.lt_add_right ENNReal.one_ne_top one_ne_zero).not_ge hineq

/-- Negative separating witness on `Bool`: the pointwise minimum `min (dirac true) (dirac false)`
is superlinear and normalized, yet not sublinear. -/
theorem exists_superlinear_normalized_not_sublinear_bool :
    ∃ F : Prevision Bool, F.IsSuperlinear ∧ F.IsNormalized ∧ ¬ F.IsSublinear := by
  let F : Prevision Bool := min (Prevision.dirac true) (Prevision.dirac false)
  refine ⟨F, ?_, ?_, ?_⟩
  · exact (Prevision.isLinear_dirac true).isSuperlinear.inf
      (Prevision.isLinear_dirac false).isSuperlinear
  · exact (Prevision.isNormalized_dirac true).inf (Prevision.isNormalized_dirac false)
  · intro hsub
    let h₁ : LowerSemicontinuous Bool :=
      LowerSemicontinuous.indicator ⟨{true}, isOpen_discrete _⟩
    let h₂ : LowerSemicontinuous Bool :=
      LowerSemicontinuous.indicator ⟨{false}, isOpen_discrete _⟩
    have hsum : h₁ + h₂ = LowerSemicontinuous.one := by
      ext b
      cases b <;> simp [h₁, h₂]
    have hF1 : F LowerSemicontinuous.one = 1 := by
      simp [F]
    have hFh₁ : F h₁ = 0 := by
      simp [F, h₁]
    have hFh₂ : F h₂ = 0 := by
      simp [F, h₂]
    have hineq := hsub h₁ h₂
    rw [hsum, hF1, hFh₁, hFh₂, add_zero] at hineq
    exact one_ne_zero (nonpos_iff_eq_zero.mp hineq)

end TopologicalSpace
