module

public import PaperLib.Algebra.LeftBrace.CycleSetBridge
public import PaperLib.Algebra.YangBaxter.SkewBrace
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Concrete

import Mathlib.Data.Fintype.Card

/-!
# Rump $q$-Cycle Sets, Yang--Baxter Correspondence, Retraction, and Skew Braces

This module formalizes Rump's **$q$-cycle sets** (`YangBaxter.QCycleSet`), regularity and
non-degeneracy (`YangBaxter.QCycleSet.IsRegular`, `YangBaxter.QCycleSet.IsNondegenerate`), Rump's
construction of bijective non-degenerate set-theoretic solutions of the Yang--Baxter equation
(`YangBaxter.QCycleSet.toYBE`, `YangBaxter.QCycleSet.isNondegenerateYBESolution_toYBE`),
sub-$q$-cycle sets, homomorphisms, isomorphisms, congruences, the retraction congruence
$\sim_{\mathrm{Ret}}$ and iterated retractions (`YangBaxter.QCycleSet.Ret`,
`YangBaxter.QCycleSet.iterRet`), indecomposability and permutation-group transitivity
(`YangBaxter.QCycleSet.IsIndecomposable`), dynamical pairs and dynamical extensions
(`YangBaxter.QCycleSet.DynamicalExt`, `YangBaxter.QCycleSet.exists_dynamicalExt_equiv`), and the
canonical non-degenerate $q$-cycle set structure on every Guarnieri--Vendramin skew left brace
(`SkewLeftBrace.instQCycleSet`).

## Main declarations

- `YangBaxter.QCycleSet`, `YangBaxter.QCycleSet.IsRegular`, `YangBaxter.QCycleSet.delta`,
  `YangBaxter.QCycleSet.sqMul`, `YangBaxter.QCycleSet.sqColon`,
  `YangBaxter.QCycleSet.IsNondegenerate`, `YangBaxter.CycleSet.toQCycleSet`,
  `YangBaxter.QCycleSet.toCycleSet`: $q$-cycle sets, regularity, non-degeneracy, and embedding of
  Rump cycle sets.
- `YangBaxter.QCycleSet.toYBE`, `YangBaxter.QCycleSet.toYBEInv`,
  `YangBaxter.QCycleSet.bijective_toYBE`, `YangBaxter.QCycleSet.isYBESolution_toYBE`,
  `YangBaxter.QCycleSet.isNondegenerateYBESolution_toYBE`: Rump's bijective non-degenerate
  set-theoretic Yang--Baxter solution associated to a non-degenerate $q$-cycle set.
- `YangBaxter.SubQCycleSet`, `YangBaxter.SubQCycleSet.closure`,
  `YangBaxter.SubQCycleSet.ofMulColonClosed`, `YangBaxter.QCycleSetHom`,
  `YangBaxter.QCycleSetEquiv`, `YangBaxter.QCycleSet.IsCongruence`,
  `YangBaxter.QCycleSet.IsCongruence.of_finite`,
  `YangBaxter.QCycleSet.instQCycleSetQuotient`: sub-$q$-cycle sets, morphisms, congruences, and
  quotients.
- `YangBaxter.QCycleSet.retractSetoid`, `YangBaxter.QCycleSet.Ret`, `YangBaxter.QCycleSet.retHom`,
  `YangBaxter.QCycleSet.iterRet`, `YangBaxter.QCycleSet.IsIrretractable`,
  `YangBaxter.QCycleSet.permGroup`, `YangBaxter.QCycleSet.IsIndecomposable`,
  `YangBaxter.QCycleSet.isIndecomposable_iff_pretransitive`: retraction congruence, iterated
  retractions, irretractability, and indecomposability.
- `YangBaxter.QCycleSet.IsDynamicalPair`, `YangBaxter.QCycleSet.DynamicalExt`,
  `YangBaxter.QCycleSet.exists_dynamicalExt_equiv`: dynamical extensions and covering theorem for
  epimorphisms out of indecomposable regular $q$-cycle sets.
- `SkewLeftBrace.sigmaPerm`, `SkewLeftBrace.deltaPerm`, `SkewLeftBrace.instQCycleSet`,
  `SkewLeftBrace.isNondegenerate_qCycleSet`, `LeftBrace.toQCycleSet_eq_instQCycleSet`,
  `YangBaxter.exists_nontrivial_qCycleSet_not_cycleSet`: canonical non-degenerate $q$-cycle set on a
  skew left brace and separation witness.

## References

* Marco Castelli, *One-generator skew braces and indecomposable set-theoretic solutions to the
  Yang-Baxter equation*, arXiv:2506.12503 (2025) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace YangBaxter

/-! ### 1. $q$-Cycle Sets, Regularity, Non-Degeneracy, and Cycle Set Bridge -/

/-- A **$q$-cycle set** (Rump 2019) is a type $X$ equipped with bijective left translations
$\sigma_x \in \mathrm{Sym}(X)$ ($x \cdot y = \sigma_x(y)$) and a second binary operation
$x : y = \mathrm{colon}\; x\; y$ satisfying the three braided-cycle identities
$(x \cdot y) \cdot (x \cdot z) = (y : x) \cdot (y \cdot z)$,
$(x : y) : (x : z) = (y \cdot x) : (y : z)$, and
$(x \cdot y) : (x \cdot z) = (y : x) \cdot (y : z)$ for all $x, y, z \in X$. -/
class QCycleSet (X : Type*) where
  /-- The bijective first left multiplication map $\sigma_x : X \simeq X$, $y \mapsto x \cdot y$. -/
  sigma : X → Equiv.Perm X
  /-- The second binary operation $(x, y) \mapsto x : y$. -/
  colon : X → X → X
  /-- First $q$-cycle set axiom: $(x \cdot y) \cdot (x \cdot z) = (y : x) \cdot (y \cdot z)$. -/
  cycle_mul_mul : ∀ x y z : X, sigma (sigma x y) (sigma x z) = sigma (colon y x) (sigma y z)
  /-- Second $q$-cycle set axiom: $(x : y) : (x : z) = (y \cdot x) : (y : z)$. -/
  cycle_colon_colon : ∀ x y z : X, colon (colon x y) (colon x z) = colon (sigma y x) (colon y z)
  /-- Third $q$-cycle set axiom: $(x \cdot y) : (x \cdot z) = (y : x) \cdot (y : z)$. -/
  cycle_mul_colon : ∀ x y z : X, colon (sigma x y) (sigma x z) = sigma (colon y x) (colon y z)

namespace QCycleSet

/-- Two `YangBaxter.QCycleSet` structures on $X$ coincide iff their operations agree. -/
@[ext] theorem ext {X : Type*} {c₁ c₂ : QCycleSet X}
    (hs : ∀ x y : X, @QCycleSet.sigma X c₁ x y = @QCycleSet.sigma X c₂ x y)
    (hc : ∀ x y : X, @QCycleSet.colon X c₁ x y = @QCycleSet.colon X c₂ x y) : c₁ = c₂ := by
  cases c₁
  cases c₂
  congr
  · exact funext fun x ↦ Equiv.ext (hs x)
  · exact funext fun x ↦ funext (hc x)

/-- A $q$-cycle set $X$ is **regular** if the second left translation $y \mapsto x : y$ is
bijective for every $x \in X$. -/
class IsRegular (X : Type*) [QCycleSet X] : Prop where
  /-- Bijectivity of $y \mapsto x : y$ for each $x \in X$. -/
  bijective_colon : ∀ x : X, Function.Bijective (fun y : X ↦ colon x y)

variable {X : Type*} [QCycleSet X]

/-- The second left translation permutation $\delta_x \in \mathrm{Sym}(X)$ of a regular
$q$-cycle set $X$, sending $y \mapsto x : y$. -/
noncomputable def delta [IsRegular X] (x : X) : Equiv.Perm X :=
  Equiv.ofBijective (fun y : X ↦ colon x y) (IsRegular.bijective_colon x)

@[simp, grind =]
theorem delta_apply [IsRegular X] (x y : X) : delta x y = colon x y := rfl

@[simp, grind =]
theorem colon_delta_symm [IsRegular X] (x y : X) : colon x ((delta x).symm y) = y :=
  (delta x).apply_symm_apply y

@[simp, grind =]
theorem delta_symm_colon [IsRegular X] (x y : X) : (delta x).symm (colon x y) = y :=
  (delta x).symm_apply_apply y

/-- The first squaring map $\mathfrak{q}(x) = x \cdot x$ of a $q$-cycle set. -/
def sqMul (x : X) : X := sigma x x

theorem sqMul_def (x : X) : sqMul x = sigma x x := rfl

/-- The second squaring map $\mathfrak{q}'(x) = x : x$ of a $q$-cycle set. -/
def sqColon (x : X) : X := colon x x

theorem sqColon_def (x : X) : sqColon x = colon x x := rfl

variable (X) in
/-- A $q$-cycle set $X$ is **non-degenerate** if it is regular and both squaring maps
$\mathfrak{q}(x) = x \cdot x$ and $\mathfrak{q}'(x) = x : x$ are bijective on $X$. -/
def IsNondegenerate : Prop :=
  IsRegular X ∧ Function.Bijective (sqMul : X → X) ∧ Function.Bijective (sqColon : X → X)

theorem isNondegenerate_def :
    IsNondegenerate X =
      (IsRegular X ∧ Function.Bijective (sqMul : X → X) ∧ Function.Bijective (sqColon : X → X)) :=
  rfl

@[simp, grind =]
theorem isNondegenerate_iff :
    IsNondegenerate X ↔
      IsRegular X ∧ Function.Bijective (sqMul : X → X) ∧ Function.Bijective (sqColon : X → X) :=
  Iff.rfl

/-- Convert a $q$-cycle set whose two operations coincide into a Rump `YangBaxter.CycleSet`. -/
@[instance_reducible]
def toCycleSet (h : ∀ x y : X, sigma x y = colon x y) : CycleSet X where
  sigma := sigma
  cycle_eq x y z := by
    have h1 := cycle_mul_mul x y z
    rw [← h y x] at h1
    exact h1

end QCycleSet

/-- Every Rump `YangBaxter.CycleSet` is canonically a `YangBaxter.QCycleSet` with
$x : y = x \cdot y$. -/
@[instance_reducible]
def CycleSet.toQCycleSet (X : Type*) [CycleSet X] : QCycleSet X where
  sigma := CycleSet.sigma
  colon x y := CycleSet.sigma x y
  cycle_mul_mul := CycleSet.cycle_eq
  cycle_colon_colon := CycleSet.cycle_eq
  cycle_mul_colon := CycleSet.cycle_eq

theorem CycleSet.isRegular_toQCycleSet (X : Type*) [CycleSet X] :
    @QCycleSet.IsRegular X (CycleSet.toQCycleSet X) :=
  @QCycleSet.IsRegular.mk X (CycleSet.toQCycleSet X) fun x ↦ (CycleSet.sigma x).bijective

theorem CycleSet.isNondegenerate_toQCycleSet_iff (X : Type*) [CycleSet X] :
    @QCycleSet.IsNondegenerate X (CycleSet.toQCycleSet X) ↔ CycleSet.IsNondegenerate X := by
  let instQ := CycleSet.toQCycleSet X
  rw [@QCycleSet.isNondegenerate_iff X instQ, CycleSet.isNondegenerate_iff]
  exact ⟨fun h ↦ h.2.1, fun h ↦ ⟨CycleSet.isRegular_toQCycleSet X, h, h⟩⟩

/-! ### 2. Rump's Correspondence with Bijective Non-Degenerate Yang--Baxter Solutions -/

namespace QCycleSet

section YBECorrespondence

variable (X : Type*) [QCycleSet X] [IsRegular X]

/-- The set-theoretic Yang--Baxter map $r(x, y) = (\sigma_x^{-1}(y), \delta_{\sigma_x^{-1}(y)}(x))$
associated to a regular $q$-cycle set $X$. -/
noncomputable def toYBE (p : X × X) : X × X :=
  ((sigma p.1).symm p.2, delta ((sigma p.1).symm p.2) p.1)

theorem toYBE_def (p : X × X) :
    toYBE X p = ((sigma p.1).symm p.2, delta ((sigma p.1).symm p.2) p.1) := rfl

@[simp, grind =]
theorem toYBE_apply (x y : X) :
    toYBE X (x, y) = ((sigma x).symm y, delta ((sigma x).symm y) x) := rfl

/-- The explicit two-sided inverse $r^{-1}(u, v) = (\delta_u^{-1}(v), \sigma_{\delta_u^{-1}(v)}(u))$
of `YangBaxter.QCycleSet.toYBE`. -/
noncomputable def toYBEInv (p : X × X) : X × X :=
  ((delta p.1).symm p.2, sigma ((delta p.1).symm p.2) p.1)

theorem toYBEInv_leftInverse : Function.LeftInverse (toYBEInv X) (toYBE X) := by
  rintro ⟨x, y⟩
  simp only [toYBE_apply, toYBEInv, Equiv.symm_apply_apply, Equiv.apply_symm_apply]

theorem toYBEInv_rightInverse : Function.RightInverse (toYBEInv X) (toYBE X) := by
  rintro ⟨u, v⟩
  simp only [toYBE_apply, toYBEInv, Equiv.symm_apply_apply, Equiv.apply_symm_apply]

/-- For every regular $q$-cycle set $X$, `YangBaxter.QCycleSet.toYBE X` is bijective. -/
theorem bijective_toYBE : Function.Bijective (toYBE X) :=
  ⟨(toYBEInv_leftInverse X).injective, (toYBEInv_rightInverse X).surjective⟩

/-- Every regular $q$-cycle set induces a set-theoretic solution of the Yang--Baxter equation. -/
theorem isYBESolution_toYBE : IsYBESolution (toYBE X) := by
  rw [isYBESolution_iff_forall]
  intro x y z
  let u : X := (sigma x).symm y
  let t : X := (sigma u).symm ((sigma (delta u x)).symm z)
  have hy : y = sigma x u := ((sigma x).apply_symm_apply y).symm
  have hz : z = sigma (delta u x) (sigma u t) := by simp only [t, Equiv.apply_symm_apply]
  rw [hy, hz]
  simp only [map12_apply, map23_apply, toYBE_apply, Equiv.symm_apply_apply]
  have hcol : delta (sigma u t) (delta u x) = delta (delta t u) (delta t x) :=
    (cycle_colon_colon t u x).symm
  have hmix : delta (sigma x t) (sigma x u) = sigma (delta t x) (delta t u) :=
    cycle_mul_colon x t u
  rw [hcol, show delta u x = colon u x from rfl, ← cycle_mul_mul x u t]
  simp only [Equiv.symm_apply_apply, hmix]

/-- Every non-degenerate $q$-cycle set induces a non-degenerate set-theoretic Yang--Baxter
solution. -/
theorem isNondegenerateYBESolution_toYBE (hnd : IsNondegenerate X) :
    IsNondegenerateYBESolution (toYBE X) := by
  refine ⟨isYBESolution_toYBE X, fun x ↦ (sigma x).symm.bijective, fun y ↦ ?_⟩
  obtain ⟨_, hsq, _⟩ := hnd
  let sqE : Equiv.Perm X := Equiv.ofBijective sqMul hsq
  let invR : X → X := fun z ↦
    let u := sqE.symm ((sigma z).symm (sqMul y))
    (delta u).symm z
  refine Function.bijective_iff_has_inverse.mpr ⟨invR, fun x ↦ ?_, fun z ↦ ?_⟩
  · dsimp only [invR]
    rw [ybeRight_apply, toYBE_apply]
    let u := (sigma x).symm y
    let z := delta u x
    change (delta (sqE.symm ((sigma z).symm (sqMul y)))).symm z = x
    have h1 := cycle_mul_mul x u u
    have hxu : sigma x u = y := (sigma x).apply_symm_apply y
    have hdz : colon u x = z := rfl
    rw [hxu, hdz, ← sqMul_def, ← sqMul_def] at h1
    have h2 : sqE u = (sigma z).symm (sqMul y) := by
      change sqMul u = (sigma z).symm (sqMul y)
      rw [h1, Equiv.symm_apply_apply]
    have hu : sqE.symm ((sigma z).symm (sqMul y)) = u := by
      rw [← h2, Equiv.symm_apply_apply]
    rw [hu, Equiv.symm_apply_apply]
  · dsimp only [invR]
    rw [ybeRight_apply, toYBE_apply]
    let u := sqE.symm ((sigma z).symm (sqMul y))
    let x := (delta u).symm z
    change delta ((sigma x).symm y) x = z
    have hux : colon u x = z := by
      change delta u ((delta u).symm z) = z
      exact (delta u).apply_symm_apply z
    have h1 := cycle_mul_mul x u u
    rw [hux, ← sqMul_def, ← sqMul_def] at h1
    have hsqu : sqMul u = (sigma z).symm (sqMul y) := by
      change sqE u = (sigma z).symm (sqMul y)
      exact sqE.apply_symm_apply _
    rw [hsqu, Equiv.apply_symm_apply] at h1
    have hxy : sigma x u = y := hsq.1 h1
    have hsig : (sigma x).symm y = u := by
      rw [← hxy, Equiv.symm_apply_apply]
    rw [hsig]
    exact hux

end YBECorrespondence

end QCycleSet

/-! ### 3. Sub-$q$-Cycle Sets, Morphisms, Congruences, and Quotients -/

/-- A **sub-$q$-cycle set** of a regular $q$-cycle set $X$ is a subset $S \subseteq X$ closed under
$x \cdot y$, $x : y$, $\sigma_x^{-1}(y)$, and $\delta_x^{-1}(y)$ for all $x, y \in S$. -/
structure SubQCycleSet (X : Type*) [QCycleSet X] [QCycleSet.IsRegular X] where
  /-- Underlying carrier subset of $X$. -/
  carrier : Set X
  /-- Closure under $x \cdot y = \sigma_x(y)$. -/
  sigma_mem' : ∀ {x y : X}, x ∈ carrier → y ∈ carrier → QCycleSet.sigma x y ∈ carrier
  /-- Closure under $x : y$. -/
  colon_mem' : ∀ {x y : X}, x ∈ carrier → y ∈ carrier → QCycleSet.colon x y ∈ carrier
  /-- Closure under $\sigma_x^{-1}(y)$. -/
  sigma_symm_mem' : ∀ {x y : X}, x ∈ carrier → y ∈ carrier → (QCycleSet.sigma x).symm y ∈ carrier
  /-- Closure under $\delta_x^{-1}(y)$. -/
  delta_symm_mem' : ∀ {x y : X}, x ∈ carrier → y ∈ carrier → (QCycleSet.delta x).symm y ∈ carrier

namespace SubQCycleSet

variable {X : Type*} [QCycleSet X] [QCycleSet.IsRegular X]

instance instSetLikeSubQCycleSet : SetLike (SubQCycleSet X) X where
  coe S := S.carrier
  coe_injective S T h := by cases S; cases T; congr

instance instPartialOrderSubQCycleSet : PartialOrder (SubQCycleSet X) :=
  PartialOrder.ofSetLike (SubQCycleSet X)

@[ext] theorem ext {S T : SubQCycleSet X} (h : ∀ x : X, x ∈ S ↔ x ∈ T) : S = T :=
  SetLike.ext h

theorem sigma_mem (S : SubQCycleSet X) {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    QCycleSet.sigma x y ∈ S :=
  S.sigma_mem' hx hy

theorem colon_mem (S : SubQCycleSet X) {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    QCycleSet.colon x y ∈ S :=
  S.colon_mem' hx hy

theorem sigma_symm_mem (S : SubQCycleSet X) {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    (QCycleSet.sigma x).symm y ∈ S :=
  S.sigma_symm_mem' hx hy

theorem delta_symm_mem (S : SubQCycleSet X) {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    (QCycleSet.delta x).symm y ∈ S :=
  S.delta_symm_mem' hx hy

instance instBotSubQCycleSet : Bot (SubQCycleSet X) where
  bot := ⟨∅, fun hx ↦ False.elim hx, fun hx ↦ False.elim hx,
    fun hx ↦ False.elim hx, fun hx ↦ False.elim hx⟩

instance instTopSubQCycleSet : Top (SubQCycleSet X) where
  top := ⟨Set.univ, fun _ _ ↦ Set.mem_univ _, fun _ _ ↦ Set.mem_univ _,
    fun _ _ ↦ Set.mem_univ _, fun _ _ ↦ Set.mem_univ _⟩

instance instInfSubQCycleSet : Min (SubQCycleSet X) where
  min S T := ⟨S ∩ T,
    fun hx hy ↦ ⟨S.sigma_mem' hx.1 hy.1, T.sigma_mem' hx.2 hy.2⟩,
    fun hx hy ↦ ⟨S.colon_mem' hx.1 hy.1, T.colon_mem' hx.2 hy.2⟩,
    fun hx hy ↦ ⟨S.sigma_symm_mem' hx.1 hy.1, T.sigma_symm_mem' hx.2 hy.2⟩,
    fun hx hy ↦ ⟨S.delta_symm_mem' hx.1 hy.1, T.delta_symm_mem' hx.2 hy.2⟩⟩

instance instInfSetSubQCycleSet : InfSet (SubQCycleSet X) where
  sInf 𝒮 :=
    { carrier := ⋂ S ∈ 𝒮, (S : Set X)
      sigma_mem' := fun hx hy ↦ Set.mem_iInter₂.mpr fun S hS ↦
        S.sigma_mem' (Set.mem_iInter₂.mp hx S hS) (Set.mem_iInter₂.mp hy S hS)
      colon_mem' := fun hx hy ↦ Set.mem_iInter₂.mpr fun S hS ↦
        S.colon_mem' (Set.mem_iInter₂.mp hx S hS) (Set.mem_iInter₂.mp hy S hS)
      sigma_symm_mem' := fun hx hy ↦ Set.mem_iInter₂.mpr fun S hS ↦
        S.sigma_symm_mem' (Set.mem_iInter₂.mp hx S hS) (Set.mem_iInter₂.mp hy S hS)
      delta_symm_mem' := fun hx hy ↦ Set.mem_iInter₂.mpr fun S hS ↦
        S.delta_symm_mem' (Set.mem_iInter₂.mp hx S hS) (Set.mem_iInter₂.mp hy S hS) }

instance instInhabitedSubQCycleSet : Inhabited (SubQCycleSet X) where default := ⊥

@[simp, grind =] theorem mem_bot {x : X} : x ∈ (⊥ : SubQCycleSet X) ↔ False := Iff.rfl

@[simp] theorem coe_bot : ((⊥ : SubQCycleSet X) : Set X) = ∅ := rfl

@[simp] theorem mem_top (x : X) : x ∈ (⊤ : SubQCycleSet X) := Set.mem_univ x

@[simp] theorem coe_top : ((⊤ : SubQCycleSet X) : Set X) = Set.univ := rfl

@[simp, grind =] theorem mem_inf {S T : SubQCycleSet X} {x : X} :
    x ∈ S ⊓ T ↔ x ∈ S ∧ x ∈ T := Iff.rfl

@[simp, grind =] theorem mem_sInf {𝒮 : Set (SubQCycleSet X)} {x : X} :
    x ∈ sInf 𝒮 ↔ ∀ S ∈ 𝒮, x ∈ S := Set.mem_iInter₂

instance instCompleteLatticeSubQCycleSet : CompleteLattice (SubQCycleSet X) :=
  { completeLatticeOfInf (SubQCycleSet X) fun _ ↦
      ⟨fun _ hS _ ha ↦ mem_sInf.mp ha _ hS, fun _ hT _ ha ↦ mem_sInf.mpr fun _ hS ↦ hT hS ha⟩ with
    bot := ⊥, bot_le := fun _ _ hx ↦ False.elim hx
    top := ⊤, le_top := fun _ _ _ ↦ Set.mem_univ _
    inf := (· ⊓ ·), le_inf := fun _ _ _ h1 h2 _ hx ↦ ⟨h1 hx, h2 hx⟩
    inf_le_left := fun _ _ _ hx ↦ hx.1, inf_le_right := fun _ _ _ hx ↦ hx.2 }

/-- The smallest sub-$q$-cycle set $\langle S \rangle$ containing a subset $S \subseteq X$. -/
def closure (S : Set X) : SubQCycleSet X := sInf {T : SubQCycleSet X | S ⊆ T}

theorem closure_def (S : Set X) : closure S = sInf {T : SubQCycleSet X | S ⊆ T} := rfl

theorem subset_closure {S : Set X} : S ⊆ closure S := fun _ hx ↦ mem_sInf.mpr fun _ hT ↦ hT hx

@[simp, grind =] theorem closure_le {S : Set X} {T : SubQCycleSet X} : closure S ≤ T ↔ S ⊆ T :=
  ⟨fun h ↦ subset_closure.trans h, fun h ↦ sInf_le (s := {U : SubQCycleSet X | S ⊆ U}) h⟩

theorem closure_mono {S T : Set X} (h : S ⊆ T) : closure S ≤ closure T :=
  closure_le.mpr (h.trans subset_closure)

/-- In a finite regular $q$-cycle set $X$, any subset closed under $\cdot$ and $:$ is already
closed under $\sigma_x^{-1}$ and $\delta_x^{-1}$, hence forms a `SubQCycleSet X`. -/
def ofMulColonClosed [Finite X] (S : Set X)
    (hmul : ∀ x ∈ S, ∀ y ∈ S, QCycleSet.sigma x y ∈ S)
    (hcol : ∀ x ∈ S, ∀ y ∈ S, QCycleSet.colon x y ∈ S) : SubQCycleSet X where
  carrier := S
  sigma_mem' hx hy := hmul _ hx _ hy
  colon_mem' hx hy := hcol _ hx _ hy
  sigma_symm_mem' {x y} hx hy := by
    let f : S → S := fun z ↦ ⟨QCycleSet.sigma x z.val, hmul x hx z.val z.property⟩
    have hinj : Function.Injective f := fun a b h ↦
      Subtype.ext ((QCycleSet.sigma x).injective (congr_arg Subtype.val h))
    obtain ⟨z, hz⟩ := (Finite.injective_iff_bijective.mp hinj).2 ⟨y, hy⟩
    have hval : QCycleSet.sigma x z.val = y := congr_arg Subtype.val hz
    rw [← hval, Equiv.symm_apply_apply]
    exact z.property
  delta_symm_mem' {x y} hx hy := by
    let f : S → S := fun z ↦ ⟨QCycleSet.delta x z.val, hcol x hx z.val z.property⟩
    have hinj : Function.Injective f := fun a b h ↦
      Subtype.ext ((QCycleSet.delta x).injective (congr_arg Subtype.val h))
    obtain ⟨z, hz⟩ := (Finite.injective_iff_bijective.mp hinj).2 ⟨y, hy⟩
    have hval : QCycleSet.delta x z.val = y := congr_arg Subtype.val hz
    rw [← hval, Equiv.symm_apply_apply]
    exact z.property

/-- Every sub-$q$-cycle set $S$ inherits a canonical `QCycleSet` structure on `↥S`. -/
instance instQCycleSetSubtype (S : SubQCycleSet X) : QCycleSet S where
  sigma x :=
    { toFun := fun y ↦ ⟨QCycleSet.sigma x.val y.val, S.sigma_mem x.property y.property⟩
      invFun := fun y ↦ ⟨(QCycleSet.sigma x.val).symm y.val, S.sigma_symm_mem x.property y.property⟩
      left_inv := fun y ↦ Subtype.ext ((QCycleSet.sigma x.val).symm_apply_apply y.val)
      right_inv := fun y ↦ Subtype.ext ((QCycleSet.sigma x.val).apply_symm_apply y.val) }
  colon x y := ⟨QCycleSet.colon x.val y.val, S.colon_mem x.property y.property⟩
  cycle_mul_mul x y z := Subtype.ext (QCycleSet.cycle_mul_mul x.val y.val z.val)
  cycle_colon_colon x y z := Subtype.ext (QCycleSet.cycle_colon_colon x.val y.val z.val)
  cycle_mul_colon x y z := Subtype.ext (QCycleSet.cycle_mul_colon x.val y.val z.val)

instance instIsRegularSubtype (S : SubQCycleSet X) : QCycleSet.IsRegular S where
  bijective_colon x :=
    Function.bijective_iff_has_inverse.mpr
      ⟨fun y ↦ ⟨(QCycleSet.delta x.val).symm y.val, S.delta_symm_mem x.property y.property⟩,
       fun y ↦ Subtype.ext (QCycleSet.delta_symm_colon x.val y.val),
       fun y ↦ Subtype.ext (QCycleSet.colon_delta_symm x.val y.val)⟩

end SubQCycleSet

/-- A homomorphism $f : X \to Y$ between $q$-cycle sets preserves both $\cdot$ and $:$. -/
structure QCycleSetHom (X Y : Type*) [QCycleSet X] [QCycleSet Y] where
  /-- Underlying function $X \to Y$. -/
  toFun : X → Y
  /-- Preservation of $\sigma_x(y) = x \cdot y$. -/
  map_sigma' : ∀ x y : X, toFun (QCycleSet.sigma x y) = QCycleSet.sigma (toFun x) (toFun y)
  /-- Preservation of $x : y$. -/
  map_colon' : ∀ x y : X, toFun (QCycleSet.colon x y) = QCycleSet.colon (toFun x) (toFun y)

namespace QCycleSetHom

instance instFunLike {X Y : Type*} [QCycleSet X] [QCycleSet Y] :
    FunLike (QCycleSetHom X Y) X Y where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext] theorem ext {X Y : Type*} [QCycleSet X] [QCycleSet Y] {f g : QCycleSetHom X Y}
    (h : ∀ x : X, f x = g x) : f = g := DFunLike.ext f g h

@[simp, grind =]
theorem map_sigma {X Y : Type*} [QCycleSet X] [QCycleSet Y] (f : QCycleSetHom X Y) (x y : X) :
    f (QCycleSet.sigma x y) = QCycleSet.sigma (f x) (f y) := f.map_sigma' x y

@[simp, grind =]
theorem map_colon {X Y : Type*} [QCycleSet X] [QCycleSet Y] (f : QCycleSetHom X Y) (x y : X) :
    f (QCycleSet.colon x y) = QCycleSet.colon (f x) (f y) := f.map_colon' x y

theorem map_sigma_symm {X Y : Type*} [QCycleSet X] [QCycleSet Y] (f : QCycleSetHom X Y) (x y : X) :
    f ((QCycleSet.sigma x).symm y) = (QCycleSet.sigma (f x)).symm (f y) := by
  apply (QCycleSet.sigma (f x)).injective
  rw [← map_sigma, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem map_delta_symm {X Y : Type*} [QCycleSet X] [QCycleSet.IsRegular X]
    [QCycleSet Y] [QCycleSet.IsRegular Y] (f : QCycleSetHom X Y) (x y : X) :
    f ((QCycleSet.delta x).symm y) = (QCycleSet.delta (f x)).symm (f y) := by
  apply (QCycleSet.delta (f x)).injective
  rw [QCycleSet.delta_apply, ← map_colon, ← QCycleSet.delta_apply, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]

/-- Identity homomorphism on a $q$-cycle set $X$. -/
def id (X : Type*) [QCycleSet X] : QCycleSetHom X X where
  toFun x := x
  map_sigma' _ _ := rfl
  map_colon' _ _ := rfl

@[simp] theorem id_apply {X : Type*} [QCycleSet X] (x : X) : id X x = x := rfl

/-- Composition of $q$-cycle set homomorphisms. -/
def comp {X Y Z : Type*} [QCycleSet X] [QCycleSet Y] [QCycleSet Z]
    (g : QCycleSetHom Y Z) (f : QCycleSetHom X Y) : QCycleSetHom X Z where
  toFun x := g (f x)
  map_sigma' x y := by rw [f.map_sigma, g.map_sigma]
  map_colon' x y := by rw [f.map_colon, g.map_colon]

@[simp] theorem comp_apply {X Y Z : Type*} [QCycleSet X] [QCycleSet Y] [QCycleSet Z]
    (g : QCycleSetHom Y Z) (f : QCycleSetHom X Y) (x : X) : g.comp f x = g (f x) := rfl

end QCycleSetHom

/-- A bundled isomorphism $X \simeq Y$ of $q$-cycle sets. -/
structure QCycleSetEquiv (X Y : Type*) [QCycleSet X] [QCycleSet Y] extends X ≃ Y where
  /-- Preservation of $\sigma_x(y) = x \cdot y$. -/
  map_sigma' : ∀ x y : X, toFun (QCycleSet.sigma x y) = QCycleSet.sigma (toFun x) (toFun y)
  /-- Preservation of $x : y$. -/
  map_colon' : ∀ x y : X, toFun (QCycleSet.colon x y) = QCycleSet.colon (toFun x) (toFun y)

namespace QCycleSetEquiv

instance instEquivLike {X Y : Type*} [QCycleSet X] [QCycleSet Y] :
    EquivLike (QCycleSetEquiv X Y) X Y where
  coe e := e.toEquiv
  inv e := e.toEquiv.symm
  left_inv e := e.toEquiv.left_inv
  right_inv e := e.toEquiv.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁; cases e₂; congr; exact DFunLike.coe_injective h₁

@[ext] theorem ext {X Y : Type*} [QCycleSet X] [QCycleSet Y] {e₁ e₂ : QCycleSetEquiv X Y}
    (h : ∀ x : X, e₁ x = e₂ x) : e₁ = e₂ := DFunLike.ext e₁ e₂ h

@[simp, grind =]
theorem map_sigma {X Y : Type*} [QCycleSet X] [QCycleSet Y] (e : QCycleSetEquiv X Y) (x y : X) :
    e (QCycleSet.sigma x y) = QCycleSet.sigma (e x) (e y) := e.map_sigma' x y

@[simp, grind =]
theorem map_colon {X Y : Type*} [QCycleSet X] [QCycleSet Y] (e : QCycleSetEquiv X Y) (x y : X) :
    e (QCycleSet.colon x y) = QCycleSet.colon (e x) (e y) := e.map_colon' x y

/-- Underlying `QCycleSetHom` of a `QCycleSetEquiv`. -/
def toQCycleSetHom {X Y : Type*} [QCycleSet X] [QCycleSet Y] (e : QCycleSetEquiv X Y) :
    QCycleSetHom X Y where
  toFun := e
  map_sigma' := e.map_sigma'
  map_colon' := e.map_colon'

/-- Reflexivity isomorphism of $q$-cycle sets. -/
def refl (X : Type*) [QCycleSet X] : QCycleSetEquiv X X where
  toEquiv := Equiv.refl X
  map_sigma' _ _ := rfl
  map_colon' _ _ := rfl

/-- Inverse of a $q$-cycle set isomorphism. -/
def symm {X Y : Type*} [QCycleSet X] [QCycleSet Y] (e : QCycleSetEquiv X Y) :
    QCycleSetEquiv Y X where
  toEquiv := e.toEquiv.symm
  map_sigma' x y := by
    apply e.injective
    have h1 := e.map_sigma (e.toEquiv.symm x) (e.toEquiv.symm y)
    change e.toEquiv (QCycleSet.sigma (e.toEquiv.symm x) (e.toEquiv.symm y)) =
      QCycleSet.sigma (e.toEquiv (e.toEquiv.symm x)) (e.toEquiv (e.toEquiv.symm y)) at h1
    rw [e.toEquiv.apply_symm_apply, e.toEquiv.apply_symm_apply] at h1
    exact (e.toEquiv.apply_symm_apply _).trans h1.symm
  map_colon' x y := by
    apply e.injective
    have h1 := e.map_colon (e.toEquiv.symm x) (e.toEquiv.symm y)
    change e.toEquiv (QCycleSet.colon (e.toEquiv.symm x) (e.toEquiv.symm y)) =
      QCycleSet.colon (e.toEquiv (e.toEquiv.symm x)) (e.toEquiv (e.toEquiv.symm y)) at h1
    rw [e.toEquiv.apply_symm_apply, e.toEquiv.apply_symm_apply] at h1
    exact (e.toEquiv.apply_symm_apply _).trans h1.symm

/-- Composition of $q$-cycle set isomorphisms. -/
def trans {X Y Z : Type*} [QCycleSet X] [QCycleSet Y] [QCycleSet Z]
    (e₁ : QCycleSetEquiv X Y) (e₂ : QCycleSetEquiv Y Z) : QCycleSetEquiv X Z where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_sigma' x y := by
    change e₂ (e₁ (QCycleSet.sigma x y)) = QCycleSet.sigma (e₂ (e₁ x)) (e₂ (e₁ y))
    rw [map_sigma, map_sigma]
  map_colon' x y := by
    change e₂ (e₁ (QCycleSet.colon x y)) = QCycleSet.colon (e₂ (e₁ x)) (e₂ (e₁ y))
    rw [map_colon, map_colon]

end QCycleSetEquiv

namespace QCycleSet

/-- A two-sided congruence on a regular $q$-cycle set $X$ is a `Setoid X` compatible with
$\sigma$, `:`, $\sigma^{-1}$, and $\delta^{-1}$. -/
class IsCongruence {X : Type*} [QCycleSet X] [IsRegular X] (c : Setoid X) : Prop where
  /-- Compatibility with $\sigma_x(y) = x \cdot y$. -/
  sigma_rel : ∀ {x y x' y' : X}, c x y → c x' y' → c (sigma x x') (sigma y y')
  /-- Compatibility with $x : y$. -/
  colon_rel : ∀ {x y x' y' : X}, c x y → c x' y' → c (colon x x') (colon y y')
  /-- Compatibility with $\sigma_x^{-1}(y)$. -/
  sigma_symm_rel : ∀ {x y x' y' : X}, c x y → c x' y' → c ((sigma x).symm x') ((sigma y).symm y')
  /-- Compatibility with $\delta_x^{-1}(y)$. -/
  delta_symm_rel : ∀ {x y x' y' : X}, c x y → c x' y' → c ((delta x).symm x') ((delta y).symm y')

/-- On a finite regular $q$-cycle set $X$, any equivalence relation compatible with $\sigma$ and
$:$ is automatically compatible with $\sigma^{-1}$ and $\delta^{-1}$. -/
theorem IsCongruence.of_finite {X : Type*} [QCycleSet X] [IsRegular X] [Finite X] (c : Setoid X)
    (hsigma : ∀ {x y x' y' : X}, c x y → c x' y' → c (sigma x x') (sigma y y'))
    (hcolon : ∀ {x y x' y' : X}, c x y → c x' y' → c (colon x x') (colon y y')) :
    IsCongruence c where
  sigma_rel := hsigma
  colon_rel := hcolon
  sigma_symm_rel {x y x' y'} hxy hx'y' := by
    let f : Quotient c → Quotient c :=
      Quotient.map (sigma x) fun _ _ h ↦ hsigma (c.refl x) h
    have hsurj : Function.Surjective f := fun q ↦ Quotient.inductionOn q fun z ↦
      ⟨Quotient.mk c ((sigma x).symm z),
        congr_arg (Quotient.mk c) ((sigma x).apply_symm_apply z)⟩
    have hinj : Function.Injective f := (Finite.surjective_iff_bijective.mp hsurj).1
    apply Quotient.exact
    apply hinj
    change Quotient.mk c (sigma x ((sigma x).symm x')) = Quotient.mk c (sigma x ((sigma y).symm y'))
    rw [(sigma x).apply_symm_apply]
    apply Quotient.sound
    calc
      c x' y' := hx'y'
      _ ≈ sigma y ((sigma y).symm y') := by rw [(sigma y).apply_symm_apply]
      _ ≈ sigma x ((sigma y).symm y') := hsigma (c.symm hxy) (c.refl _)
  delta_symm_rel {x y x' y'} hxy hx'y' := by
    let f : Quotient c → Quotient c :=
      Quotient.map (delta x) fun _ _ h ↦ hcolon (c.refl x) h
    have hsurj : Function.Surjective f := fun q ↦ Quotient.inductionOn q fun z ↦
      ⟨Quotient.mk c ((delta x).symm z),
        congr_arg (Quotient.mk c) ((delta x).apply_symm_apply z)⟩
    have hinj : Function.Injective f := (Finite.surjective_iff_bijective.mp hsurj).1
    apply Quotient.exact
    apply hinj
    change Quotient.mk c (delta x ((delta x).symm x')) = Quotient.mk c (delta x ((delta y).symm y'))
    rw [(delta x).apply_symm_apply]
    apply Quotient.sound
    calc
      c x' y' := hx'y'
      _ ≈ delta y ((delta y).symm y') := by rw [(delta y).apply_symm_apply]
      _ ≈ delta x ((delta y).symm y') := hcolon (c.symm hxy) (c.refl _)

section Quotient

variable {X : Type*} [QCycleSet X] [IsRegular X] (c : Setoid X) [IsCongruence c]

/-- Induced left translation permutation on `Quotient c`. -/
def quotSigmaPerm (q : Quotient c) : Equiv.Perm (Quotient c) :=
  Quotient.liftOn q
    (fun x ↦
      { toFun := Quotient.map (sigma x) fun _ _ h ↦ IsCongruence.sigma_rel (c.refl x) h
        invFun := Quotient.map (sigma x).symm fun _ _ h ↦ IsCongruence.sigma_symm_rel (c.refl x) h
        left_inv := fun z ↦ Quotient.inductionOn z fun y ↦
          congr_arg Quotient.mk'' ((sigma x).symm_apply_apply y)
        right_inv := fun z ↦ Quotient.inductionOn z fun y ↦
          congr_arg Quotient.mk'' ((sigma x).apply_symm_apply y) })
    (fun _ _ hxy ↦ Equiv.ext fun z ↦ Quotient.inductionOn z fun u ↦
      Quotient.sound (IsCongruence.sigma_rel hxy (c.refl u)))

/-- Canonical `QCycleSet` instance on `Quotient c` for a congruence `c`. -/
instance instQCycleSetQuotient : QCycleSet (Quotient c) where
  sigma := quotSigmaPerm c
  colon := Quotient.map₂ colon fun _ _ h1 _ _ h2 ↦ IsCongruence.colon_rel h1 h2
  cycle_mul_mul a b d := Quotient.inductionOn₃ a b d fun x y z ↦
    congr_arg Quotient.mk'' (cycle_mul_mul x y z)
  cycle_colon_colon a b d := Quotient.inductionOn₃ a b d fun x y z ↦
    congr_arg Quotient.mk'' (cycle_colon_colon x y z)
  cycle_mul_colon a b d := Quotient.inductionOn₃ a b d fun x y z ↦
    congr_arg Quotient.mk'' (cycle_mul_colon x y z)

instance instIsRegularQuotient : IsRegular (Quotient c) where
  bijective_colon q := Quotient.inductionOn q fun x ↦
    Function.bijective_iff_has_inverse.mpr
      ⟨Quotient.map (delta x).symm fun _ _ h ↦ IsCongruence.delta_symm_rel (c.refl x) h,
       fun z ↦ Quotient.inductionOn z fun y ↦ congr_arg Quotient.mk'' (delta_symm_colon x y),
       fun z ↦ Quotient.inductionOn z fun y ↦ congr_arg Quotient.mk'' (colon_delta_symm x y)⟩

/-- Canonical quotient homomorphism $X \to X / c$. -/
def quotientMk : QCycleSetHom X (Quotient c) where
  toFun := Quotient.mk c
  map_sigma' _ _ := rfl
  map_colon' _ _ := rfl

theorem quotientMk_surjective : Function.Surjective (quotientMk c) :=
  Quotient.mk_surjective

end Quotient

/-! ### 4. Retraction, Iterated Retractions, Indecomposability, and Dynamical Extensions -/

section Retraction

variable (X : Type*) [QCycleSet X] [IsRegular X]

/-- The retraction equivalence relation $x \sim_{\mathrm{Ret}} y \iff \sigma_x = \sigma_y \land
\delta_x = \delta_y$ on a regular $q$-cycle set $X$. -/
def retractSetoid : Setoid X where
  r x y := sigma x = sigma y ∧ delta x = delta y
  iseqv :=
    { refl := fun _ ↦ ⟨rfl, rfl⟩
      symm := fun h ↦ ⟨h.1.symm, h.2.symm⟩
      trans := fun h1 h2 ↦ ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩ }

theorem retractSetoid_rel (x y : X) :
    retractSetoid X x y ↔ sigma x = sigma y ∧ delta x = delta y := Iff.rfl

private lemma retract_sigma_rel {x y x' y' : X}
    (h1 : retractSetoid X x y) (h2 : retractSetoid X x' y') :
    retractSetoid X (sigma x x') (sigma y y') := by
  rw [retractSetoid_rel] at h1 h2 ⊢
  refine ⟨Equiv.ext fun z ↦ ?_, Equiv.ext fun z ↦ ?_⟩
  · let w := (sigma x).symm z
    have hxw : sigma x w = z := (sigma x).apply_symm_apply z
    have hyw : sigma y w = z := by
      dsimp only [w]
      rw [← h1.1, Equiv.apply_symm_apply]
    have hd : colon x' x = colon y' x := by
      rw [← delta_apply, ← delta_apply, h2.2]
    calc
      sigma (sigma x x') z = sigma (sigma x x') (sigma x w) := by rw [hxw]
      _ = sigma (colon x' x) (sigma x' w) := cycle_mul_mul x x' w
      _ = sigma (colon y' x) (sigma y' w) := by rw [hd, h2.1]
      _ = sigma (sigma x y') (sigma x w) := (cycle_mul_mul x y' w).symm
      _ = sigma (sigma y y') (sigma y w) := by rw [h1.1]
      _ = sigma (sigma y y') z := by rw [hyw]
  · let w := (sigma x).symm z
    have hxw : sigma x w = z := (sigma x).apply_symm_apply z
    have hyw : sigma y w = z := by
      dsimp only [w]
      rw [← h1.1, Equiv.apply_symm_apply]
    have hd : colon x' x = colon y' x := by
      rw [← delta_apply, ← delta_apply, h2.2]
    have hc : colon x' w = colon y' w := by
      rw [← delta_apply, ← delta_apply, h2.2]
    calc
      delta (sigma x x') z = colon (sigma x x') (sigma x w) := by rw [delta_apply, hxw]
      _ = sigma (colon x' x) (colon x' w) := cycle_mul_colon x x' w
      _ = sigma (colon y' x) (colon y' w) := by rw [hd, hc]
      _ = colon (sigma x y') (sigma x w) := (cycle_mul_colon x y' w).symm
      _ = colon (sigma y y') (sigma y w) := by rw [h1.1]
      _ = delta (sigma y y') z := by rw [delta_apply, hyw]

private lemma retract_colon_rel {x y x' y' : X}
    (h1 : retractSetoid X x y) (h2 : retractSetoid X x' y') :
    retractSetoid X (colon x x') (colon y y') := by
  have hmul := retract_sigma_rel (X := X) h2 h1
  rw [retractSetoid_rel] at h1 h2 hmul ⊢
  refine ⟨Equiv.ext fun z ↦ ?_, Equiv.ext fun z ↦ ?_⟩
  · let w := (delta x).symm z
    have hxw : colon x w = z := (delta x).apply_symm_apply z
    have hyw : colon y w = z := by
      dsimp only [w]
      rw [← delta_apply, ← h1.2, Equiv.apply_symm_apply]
    calc
      sigma (colon x x') z = sigma (colon x x') (colon x w) := by rw [hxw]
      _ = colon (sigma x' x) (sigma x' w) := (cycle_mul_colon x' x w).symm
      _ = delta (sigma x' x) (sigma x' w) := rfl
      _ = delta (sigma y' y) (sigma y' w) := by rw [hmul.2, h2.1]
      _ = colon (sigma y' y) (sigma y' w) := rfl
      _ = sigma (colon y y') (colon y w) := cycle_mul_colon y' y w
      _ = sigma (colon y y') z := by rw [hyw]
  · let w := (delta x).symm z
    have hxw : colon x w = z := (delta x).apply_symm_apply z
    have hyw : colon y w = z := by
      dsimp only [w]
      rw [← delta_apply, ← h1.2, Equiv.apply_symm_apply]
    calc
      delta (colon x x') z = colon (colon x x') (colon x w) := by rw [delta_apply, hxw]
      _ = colon (sigma x' x) (colon x' w) := cycle_colon_colon x x' w
      _ = delta (sigma x' x) (delta x' w) := rfl
      _ = delta (sigma y' y) (delta y' w) := by rw [hmul.2, h2.2]
      _ = colon (sigma y' y) (colon y' w) := rfl
      _ = colon (colon y y') (colon y w) := (cycle_colon_colon y y' w).symm
      _ = delta (colon y y') z := by rw [delta_apply, hyw]

instance instIsCongruenceRetract [Finite X] : IsCongruence (retractSetoid X) :=
  IsCongruence.of_finite (retractSetoid X) (@retract_sigma_rel X _ _) (@retract_colon_rel X _ _)

/-- The retraction quotient $\mathrm{Ret}(X)$ of a regular $q$-cycle set $X$. -/
def Ret : Type _ := Quotient (retractSetoid X)

instance instQCycleSetRet [Finite X] : QCycleSet (Ret X) := instQCycleSetQuotient (retractSetoid X)

instance instIsRegularRet [Finite X] : IsRegular (Ret X) := instIsRegularQuotient (retractSetoid X)

instance instFiniteRet [Finite X] : Finite (Ret X) := Quotient.finite (retractSetoid X)

/-- Canonical projection $X \to \mathrm{Ret}(X)$. -/
def retMk (x : X) : Ret X := Quotient.mk (retractSetoid X) x

/-- Canonical retraction epimorphism $\mathrm{Ret} : X \to \mathrm{Ret}(X)$. -/
def retHom [Finite X] : QCycleSetHom X (Ret X) := quotientMk (retractSetoid X)

theorem retHom_surjective [Finite X] : Function.Surjective (retHom X) :=
  Quotient.mk_surjective

/-- If $X$ is finite and non-degenerate, then $\mathrm{Ret}(X)$ is also non-degenerate. -/
theorem isNondegenerate_ret [Finite X] (hnd : IsNondegenerate X) : IsNondegenerate (Ret X) := by
  refine ⟨instIsRegularRet X,
    Finite.surjective_iff_bijective.mp fun q ↦ Quotient.inductionOn q fun x ↦ ?_,
    Finite.surjective_iff_bijective.mp fun q ↦ Quotient.inductionOn q fun x ↦ ?_⟩
  · obtain ⟨y, hy⟩ := hnd.2.1.2 x
    exact ⟨retMk X y, congr_arg (retMk X) hy⟩
  · obtain ⟨y, hy⟩ := hnd.2.2.2 x
    exact ⟨retMk X y, congr_arg (retMk X) hy⟩

/-- Bundled carrier, regularity, and finiteness for the $n$-th iterated retraction
$\mathrm{Ret}^n(X)$ of a finite regular $q$-cycle set $X$. -/
def iterRetData [Finite X] :
    ℕ → Σ' (Y : Type _) (instQ : QCycleSet Y), @IsRegular Y instQ ∧ Finite Y
  | 0 => ⟨X, inferInstance, ⟨inferInstance, inferInstance⟩⟩
  | n + 1 =>
    let prev := iterRetData n
    ⟨@Ret prev.1 prev.2.1 prev.2.2.1,
      @instQCycleSetRet prev.1 prev.2.1 prev.2.2.1 prev.2.2.2,
      ⟨@instIsRegularRet prev.1 prev.2.1 prev.2.2.1 prev.2.2.2,
       @instFiniteRet prev.1 prev.2.1 prev.2.2.1 prev.2.2.2⟩⟩

/-- The $n$-th iterated retraction $\mathrm{Ret}^n(X)$ of a finite regular $q$-cycle set $X$. -/
def iterRet [Finite X] (n : ℕ) : Type _ := (iterRetData X n).1

instance instQCycleSetIterRet [Finite X] (n : ℕ) : QCycleSet (iterRet X n) :=
  (iterRetData X n).2.1

instance instIsRegularIterRet [Finite X] (n : ℕ) : IsRegular (iterRet X n) :=
  (iterRetData X n).2.2.1

instance instFiniteIterRet [Finite X] (n : ℕ) : Finite (iterRet X n) :=
  (iterRetData X n).2.2.2

/-- Canonical epimorphism $\mathrm{Ret}^n(X) \to \mathrm{Ret}^{n+1}(X)$. -/
def iterRetStep [Finite X] (n : ℕ) : QCycleSetHom (iterRet X n) (iterRet X (n + 1)) :=
  @retHom (iterRet X n) (instQCycleSetIterRet X n) (instIsRegularIterRet X n)
    (instFiniteIterRet X n)

theorem iterRetStep_surjective [Finite X] (n : ℕ) : Function.Surjective (iterRetStep X n) :=
  @retHom_surjective (iterRet X n) (instQCycleSetIterRet X n) (instIsRegularIterRet X n)
    (instFiniteIterRet X n)

/-- A finite regular $q$-cycle set $X$ is **irretractable** if
$\mathrm{Ret} : X \to \mathrm{Ret}(X)$ is bijective. -/
def IsIrretractable [Finite X] : Prop := Function.Bijective (retHom X)

theorem isIrretractable_def [Finite X] :
    IsIrretractable X = Function.Bijective (retHom X) := rfl

@[simp, grind =]
theorem isIrretractable_iff [Finite X] :
    IsIrretractable X ↔ Function.Bijective (retHom X) := Iff.rfl

/-- The permutation group $\mathcal{G}(X) = \langle \sigma_x, \delta_x \mid x \in X \rangle \le
\mathrm{Sym}(X)$ of a regular $q$-cycle set $X$. -/
noncomputable def permGroup : Subgroup (Equiv.Perm X) :=
  Subgroup.closure (Set.range sigma ∪ Set.range delta)

theorem sigma_mem_permGroup (x : X) : sigma x ∈ permGroup X :=
  Subgroup.subset_closure (Or.inl ⟨x, rfl⟩)

theorem delta_mem_permGroup (x : X) : delta x ∈ permGroup X :=
  Subgroup.subset_closure (Or.inr ⟨x, rfl⟩)

/-- A regular $q$-cycle set $X$ is **indecomposable** if $X$ is non-empty and cannot be
partitioned into two disjoint non-empty sub-$q$-cycle sets. -/
def IsIndecomposable : Prop :=
  Nonempty X ∧
    ∀ Y Z : SubQCycleSet X,
      (Y : Set X) ∪ (Z : Set X) = Set.univ →
      Disjoint (Y : Set X) (Z : Set X) →
      (Y : Set X) = ∅ ∨ (Z : Set X) = ∅

theorem isIndecomposable_def :
    IsIndecomposable X =
      (Nonempty X ∧
        ∀ Y Z : SubQCycleSet X,
          (Y : Set X) ∪ (Z : Set X) = Set.univ →
          Disjoint (Y : Set X) (Z : Set X) →
          (Y : Set X) = ∅ ∨ (Z : Set X) = ∅) := rfl

/-- For a non-empty regular $q$-cycle set $X$, indecomposability is equivalent to transitivity of
`permGroup X` on $X$. -/
theorem isIndecomposable_iff_pretransitive [Nonempty X] :
    IsIndecomposable X ↔ MulAction.IsPretransitive (permGroup X) X := by
  constructor
  · intro hind
    rw [MulAction.isPretransitive_iff]
    intro x y
    let O : Set X := MulAction.orbit (permGroup X) x
    have hO_inv : ∀ g : permGroup X, ∀ z ∈ O, g • z ∈ O := by
      rintro g _ ⟨h, rfl⟩
      exact ⟨g * h, mul_smul g h x⟩
    let hO_sub : SubQCycleSet X :=
      { carrier := O
        sigma_mem' := fun {a _} _ hz ↦ hO_inv ⟨sigma a, sigma_mem_permGroup X a⟩ _ hz
        colon_mem' := fun {a _} _ hz ↦ hO_inv ⟨delta a, delta_mem_permGroup X a⟩ _ hz
        sigma_symm_mem' := fun {a _} _ hz ↦
          hO_inv ⟨(sigma a)⁻¹, inv_mem (sigma_mem_permGroup X a)⟩ _ hz
        delta_symm_mem' := fun {a _} _ hz ↦
          hO_inv ⟨(delta a)⁻¹, inv_mem (delta_mem_permGroup X a)⟩ _ hz }
    let hOc_sub : SubQCycleSet X :=
      { carrier := Oᶜ
        sigma_mem' := fun {a b} _ hz hmem ↦ hz (by
          have h := hO_inv ⟨(sigma a)⁻¹, inv_mem (sigma_mem_permGroup X a)⟩ _ hmem
          simpa only [Subgroup.mk_smul, Equiv.Perm.smul_def, Equiv.Perm.inv_def,
            Equiv.symm_apply_apply] using h)
        colon_mem' := fun {a b} _ hz hmem ↦ hz (by
          have h := hO_inv ⟨(delta a)⁻¹, inv_mem (delta_mem_permGroup X a)⟩ _ hmem
          simpa only [Subgroup.mk_smul, Equiv.Perm.smul_def, Equiv.Perm.inv_def,
            delta_symm_colon] using h)
        sigma_symm_mem' := fun {a b} _ hz hmem ↦ hz (by
          have h := hO_inv ⟨sigma a, sigma_mem_permGroup X a⟩ _ hmem
          simpa only [Subgroup.mk_smul, Equiv.Perm.smul_def, Equiv.apply_symm_apply] using h)
        delta_symm_mem' := fun {a b} _ hz hmem ↦ hz (by
          have h := hO_inv ⟨delta a, delta_mem_permGroup X a⟩ _ hmem
          simpa only [Subgroup.mk_smul, Equiv.Perm.smul_def, Equiv.apply_symm_apply] using h) }
    have hunionO : (hO_sub : Set X) ∪ (hOc_sub : Set X) = Set.univ :=
      Set.union_compl_self O
    have hdisjO : Disjoint (hO_sub : Set X) (hOc_sub : Set X) :=
      disjoint_compl_right
    rcases hind.2 hO_sub hOc_sub hunionO hdisjO with h1 | h2
    · exact False.elim (Set.ne_empty_iff_nonempty.mpr ⟨x, MulAction.mem_orbit_self x⟩ h1)
    · have hy : y ∈ (hO_sub : Set X) ∪ (hOc_sub : Set X) := hunionO.symm ▸ Set.mem_univ y
      rw [h2, Set.union_empty] at hy
      exact hy
  · intro htrans
    refine ⟨inferInstance, fun Y Z hunion hdisj ↦ ?_⟩
    by_cases hY : (Y : Set X) = ∅
    · exact Or.inl hY
    · right
      obtain ⟨x, hx⟩ := Set.ne_empty_iff_nonempty.mp hY
      have mem_of_not_Z : ∀ w : X, w ∉ Z → w ∈ Y := fun w hwZ ↦
        ((Set.mem_union _ _ _).mp (hunion.symm ▸ Set.mem_univ w)).resolve_right hwZ
      have not_Z_of_Y : ∀ w : X, w ∈ Y → w ∉ Z := fun w hwY hwZ ↦
        Set.disjoint_left.mp hdisj hwY hwZ
      have hY_closed : ∀ g ∈ permGroup X, ∀ y ∈ Y, g y ∈ Y ∧ g.symm y ∈ Y := by
        intro g hg
        refine Subgroup.closure_induction ?_ (fun y hy ↦ ⟨hy, hy⟩)
          (fun a b _ _ iha ihb y hy ↦
            ⟨(iha _ (ihb y hy).1).1, (ihb _ (iha y hy).2).2⟩)
          (fun a _ iha y hy ↦ ⟨(iha y hy).2, (iha y hy).1⟩) hg
        rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩) y hy
        · refine ⟨?_, ?_⟩
          · by_cases haY : a ∈ Y
            · exact Y.sigma_mem haY hy
            · have haZ : a ∈ Z :=
                ((Set.mem_union _ _ _).mp (hunion.symm ▸ Set.mem_univ a)).resolve_left haY
              refine mem_of_not_Z _ fun hmem ↦ not_Z_of_Y y hy ?_
              have hsz := Z.sigma_symm_mem haZ hmem
              rw [Equiv.symm_apply_apply] at hsz
              exact hsz
          · by_cases haY : a ∈ Y
            · exact Y.sigma_symm_mem haY hy
            · have haZ : a ∈ Z :=
                ((Set.mem_union _ _ _).mp (hunion.symm ▸ Set.mem_univ a)).resolve_left haY
              refine mem_of_not_Z _ fun hmem ↦ not_Z_of_Y y hy ?_
              have hsz := Z.sigma_mem haZ hmem
              rw [Equiv.apply_symm_apply] at hsz
              exact hsz
        · refine ⟨?_, ?_⟩
          · by_cases haY : a ∈ Y
            · exact Y.colon_mem haY hy
            · have haZ : a ∈ Z :=
                ((Set.mem_union _ _ _).mp (hunion.symm ▸ Set.mem_univ a)).resolve_left haY
              refine mem_of_not_Z _ fun hmem ↦ not_Z_of_Y y hy ?_
              have hdz := Z.delta_symm_mem haZ hmem
              change (delta a).symm (delta a y) ∈ Z at hdz
              rw [Equiv.symm_apply_apply] at hdz
              exact hdz
          · by_cases haY : a ∈ Y
            · exact Y.delta_symm_mem haY hy
            · have haZ : a ∈ Z :=
                ((Set.mem_union _ _ _).mp (hunion.symm ▸ Set.mem_univ a)).resolve_left haY
              refine mem_of_not_Z _ fun hmem ↦ not_Z_of_Y y hy ?_
              have hdz : delta a ((delta a).symm y) ∈ Z := Z.colon_mem haZ hmem
              rw [Equiv.apply_symm_apply] at hdz
              exact hdz
      ext z
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hzZ
      obtain ⟨g, hg⟩ := (MulAction.isPretransitive_iff (permGroup X) X).mp htrans x z
      have hzY : z ∈ Y := hg ▸ (hY_closed g.val g.property x hx).1
      exact not_Z_of_Y z hzY hzZ

end Retraction

/-! ### 5. Dynamical Pairs, Dynamical Extensions, and Epimorphism Covering -/

section Dynamical

/-- A pair of maps $\alpha : X \times X \times S \to \mathrm{Sym}(S)$ and
$\alpha' : X \times X \times S \to S^S$ is a **dynamical pair** over a $q$-cycle set $X$ if the
three coupled cocycle identities hold for all $x, y, z \in X$ and $s, t, u \in S$. -/
def IsDynamicalPair (X S : Type*) [QCycleSet X]
    (α : X → X → S → Equiv.Perm S) (α' : X → X → S → S → S) : Prop :=
  (∀ x y z : X, ∀ s t u : S,
    α (QCycleSet.sigma x y) (QCycleSet.sigma x z) (α x y s t) (α x z s u) =
      α (QCycleSet.colon y x) (QCycleSet.sigma y z) (α' y x t s) (α y z t u)) ∧
  (∀ x y z : X, ∀ s t u : S,
    α' (QCycleSet.colon x y) (QCycleSet.colon x z) (α' x y s t) (α' x z s u) =
      α' (QCycleSet.sigma y x) (QCycleSet.colon y z) (α y x t s) (α' y z t u)) ∧
  (∀ x y z : X, ∀ s t u : S,
    α' (QCycleSet.sigma x y) (QCycleSet.sigma x z) (α x y s t) (α x z s u) =
      α (QCycleSet.colon y x) (QCycleSet.colon y z) (α' y x t s) (α' y z t u))

/-- Carrier type $X \times_{\alpha, \alpha'} S$ of a dynamical extension of a $q$-cycle set $X$ by a
dynamical pair $(\alpha, \alpha')$. -/
def DynamicalExt (X S : Type*) (_α : X → X → S → Equiv.Perm S) (_α' : X → X → S → S → S) :
    Type _ :=
  X × S

/-- Canonical `QCycleSet` instance on `DynamicalExt X S α α'` when `(α, α')` is a dynamical pair. -/
@[instance_reducible]
def DynamicalExt.instQCycleSet {X S : Type*} [QCycleSet X]
    {α : X → X → S → Equiv.Perm S} {α' : X → X → S → S → S}
    (hdp : IsDynamicalPair X S α α') : QCycleSet (DynamicalExt X S α α') where
  sigma p :=
    { toFun := fun q ↦ (QCycleSet.sigma p.1 q.1, α p.1 q.1 p.2 q.2)
      invFun := fun q ↦
        ((QCycleSet.sigma p.1).symm q.1, (α p.1 ((QCycleSet.sigma p.1).symm q.1) p.2).symm q.2)
      left_inv := fun q ↦ Prod.ext ((QCycleSet.sigma p.1).symm_apply_apply q.1)
        (by dsimp only; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply])
      right_inv := fun q ↦ Prod.ext ((QCycleSet.sigma p.1).apply_symm_apply q.1)
        (by dsimp only; exact (α p.1 ((QCycleSet.sigma p.1).symm q.1) p.2).apply_symm_apply q.2) }
  colon p q := (QCycleSet.colon p.1 q.1, α' p.1 q.1 p.2 q.2)
  cycle_mul_mul p q r := Prod.ext (QCycleSet.cycle_mul_mul p.1 q.1 r.1)
    (hdp.1 p.1 q.1 r.1 p.2 q.2 r.2)
  cycle_colon_colon p q r := Prod.ext (QCycleSet.cycle_colon_colon p.1 q.1 r.1)
    (hdp.2.1 p.1 q.1 r.1 p.2 q.2 r.2)
  cycle_mul_colon p q r := Prod.ext (QCycleSet.cycle_mul_colon p.1 q.1 r.1)
    (hdp.2.2 p.1 q.1 r.1 p.2 q.2 r.2)

private lemma permGroup_hom_lift {X Y : Type*} [QCycleSet X] [QCycleSet.IsRegular X]
    [QCycleSet Y] [QCycleSet.IsRegular Y] (p : QCycleSetHom X Y) :
    ∀ g ∈ QCycleSet.permGroup X, ∃ h ∈ QCycleSet.permGroup Y, ∀ x : X, p (g x) = h (p x) := by
  intro g hg
  refine Subgroup.closure_induction ?_ ⟨1, one_mem _, fun _ ↦ rfl⟩ ?_ ?_ hg
  · rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · exact ⟨QCycleSet.sigma (p a), QCycleSet.sigma_mem_permGroup Y (p a),
        fun x ↦ p.map_sigma a x⟩
    · exact ⟨QCycleSet.delta (p a), QCycleSet.delta_mem_permGroup Y (p a),
        fun x ↦ p.map_colon a x⟩
  · rintro a b _ _ ⟨ha, haY, iha⟩ ⟨hb, hbY, ihb⟩
    exact ⟨ha * hb, mul_mem haY hbY, fun x ↦ by
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, ihb, iha]⟩
  · rintro a _ ⟨ha, haY, iha⟩
    refine ⟨ha⁻¹, inv_mem haY, fun x ↦ ?_⟩
    apply ha.injective
    have h1 : ha (ha⁻¹ (p x)) = p x := ha.apply_symm_apply (p x)
    have h2 : p (a (a⁻¹ x)) = ha (p (a⁻¹ x)) := iha (a⁻¹ x)
    rw [Equiv.Perm.inv_def, a.apply_symm_apply] at h2
    exact h2.symm.trans h1.symm

universe uQCS vQCS

/-- Castelli--Mazzotta--Stefanelli covering theorem: every surjective homomorphism $p : X \to Y$
out of an indecomposable regular $q$-cycle set $X$ onto a regular $q$-cycle set $Y$ realizes $X$ as
a dynamical extension $Y \times_{\alpha, \alpha'} S$ with $p$ corresponding to first projection. -/
theorem exists_dynamicalExt_equiv {X : Type uQCS} {Y : Type vQCS}
    [QCycleSet X] [QCycleSet.IsRegular X] [QCycleSet Y] [QCycleSet.IsRegular Y]
    (hX : QCycleSet.IsIndecomposable X) (p : QCycleSetHom X Y) (hp : Function.Surjective p) :
    ∃ (S : Type uQCS) (α : Y → Y → S → Equiv.Perm S) (α' : Y → Y → S → S → S)
      (hdp : IsDynamicalPair Y S α α')
      (e : @QCycleSetEquiv (DynamicalExt Y S α α') X
        (DynamicalExt.instQCycleSet hdp) ‹QCycleSet X›),
      ∀ (y : Y) (s : S), p (e (y, s)) = y := by
  have : Nonempty X := hX.1
  let x₀ : X := Classical.arbitrary X
  let y₀ : Y := p x₀
  let S : Type uQCS := {x : X // p x = y₀}
  have hfib : ∀ y : Y, Nonempty (S ≃ {x : X // p x = y}) := by
    intro y
    obtain ⟨x₁, hx₁⟩ := hp y
    have htrans := (QCycleSet.isIndecomposable_iff_pretransitive X).mp hX
    obtain ⟨g, hg⟩ := (MulAction.isPretransitive_iff (QCycleSet.permGroup X) X).mp htrans x₀ x₁
    obtain ⟨h, _, hpgh⟩ := permGroup_hom_lift p g.val g.property
    have hhy : h y₀ = y := by
      calc
        h y₀ = h (p x₀) := rfl
        _ = p (g.val x₀) := (hpgh x₀).symm
        _ = p x₁ := congr_arg p hg
        _ = y := hx₁
    refine ⟨{
      toFun := fun s ↦ ⟨g.val s.val, by rw [hpgh, s.property, hhy]⟩
      invFun := fun z ↦ ⟨g.val⁻¹ z.val, by
        apply h.injective
        change h (p (g.val.symm z.val)) = h y₀
        have hz : g.val (g.val.symm z.val) = z.val := g.val.apply_symm_apply z.val
        calc
          h (p (g.val.symm z.val)) = p (g.val (g.val.symm z.val)) := (hpgh (g.val.symm z.val)).symm
          _ = p z.val := congr_arg p hz
          _ = y := z.property
          _ = h y₀ := hhy.symm⟩
      left_inv := fun s ↦ Subtype.ext (g.val.symm_apply_apply s.val)
      right_inv := fun z ↦ Subtype.ext (g.val.apply_symm_apply z.val)
    }⟩
  let β : ∀ y : Y, S ≃ {x : X // p x = y} := fun y ↦ Classical.choice (hfib y)
  let α : Y → Y → S → Equiv.Perm S := fun y₁ y₂ s₁ ↦
    { toFun := fun s₂ ↦ (β (QCycleSet.sigma y₁ y₂)).symm
        ⟨QCycleSet.sigma (β y₁ s₁).val (β y₂ s₂).val, by
          rw [p.map_sigma, (β y₁ s₁).property, (β y₂ s₂).property]⟩
      invFun := fun s₃ ↦ (β y₂).symm
        ⟨(QCycleSet.sigma (β y₁ s₁).val).symm (β (QCycleSet.sigma y₁ y₂) s₃).val, by
          rw [p.map_sigma_symm, (β y₁ s₁).property, (β (QCycleSet.sigma y₁ y₂) s₃).property,
            Equiv.symm_apply_apply]⟩
      left_inv := fun s₂ ↦ by
        apply (β y₂).injective
        apply Subtype.ext
        simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
      right_inv := fun s₃ ↦ by
        apply (β (QCycleSet.sigma y₁ y₂)).injective
        apply Subtype.ext
        simp only [Equiv.apply_symm_apply] }
  let α' : Y → Y → S → S → S := fun y₁ y₂ s₁ s₂ ↦
    (β (QCycleSet.colon y₁ y₂)).symm
      ⟨QCycleSet.colon (β y₁ s₁).val (β y₂ s₂).val, by
        rw [p.map_colon, (β y₁ s₁).property, (β y₂ s₂).property]⟩
  have hβ_mul : ∀ y₁ y₂ s₁ s₂,
      (β (QCycleSet.sigma y₁ y₂) (α y₁ y₂ s₁ s₂)).val =
        QCycleSet.sigma (β y₁ s₁).val (β y₂ s₂).val := fun y₁ y₂ s₁ s₂ ↦
    congr_arg Subtype.val ((β (QCycleSet.sigma y₁ y₂)).apply_symm_apply _)
  have hβ_col : ∀ y₁ y₂ s₁ s₂,
      (β (QCycleSet.colon y₁ y₂) (α' y₁ y₂ s₁ s₂)).val =
        QCycleSet.colon (β y₁ s₁).val (β y₂ s₂).val := fun y₁ y₂ s₁ s₂ ↦
    congr_arg Subtype.val ((β (QCycleSet.colon y₁ y₂)).apply_symm_apply _)
  have hβ_inj : ∀ (y : Y) {s₁ s₂ : S}, (β y s₁).val = (β y s₂).val → s₁ = s₂ := fun y {s₁ s₂} h ↦
    (β y).injective (Subtype.ext h)
  have hβ_cancel : ∀ (y : Y) (x : X) (hx : p x = y),
      (β y ((β (p x)).symm ⟨x, rfl⟩)).val = x := by
    intro y x hx
    cases hx
    exact congr_arg Subtype.val ((β (p x)).apply_symm_apply ⟨x, rfl⟩)
  have hdp : IsDynamicalPair Y S α α' := by
    refine ⟨fun y₁ y₂ y₃ s₁ s₂ s₃ ↦
        hβ_inj (QCycleSet.sigma (QCycleSet.sigma y₁ y₂) (QCycleSet.sigma y₁ y₃)) ?_,
      fun y₁ y₂ y₃ s₁ s₂ s₃ ↦
        hβ_inj (QCycleSet.colon (QCycleSet.colon y₁ y₂) (QCycleSet.colon y₁ y₃)) ?_,
      fun y₁ y₂ y₃ s₁ s₂ s₃ ↦
        hβ_inj (QCycleSet.colon (QCycleSet.sigma y₁ y₂) (QCycleSet.sigma y₁ y₃)) ?_⟩
    · conv_rhs => rw [QCycleSet.cycle_mul_mul]
      rw [hβ_mul, hβ_mul, hβ_mul, hβ_mul, hβ_col, hβ_mul]
      exact QCycleSet.cycle_mul_mul (β y₁ s₁).val (β y₂ s₂).val (β y₃ s₃).val
    · conv_rhs => rw [QCycleSet.cycle_colon_colon]
      rw [hβ_col, hβ_col, hβ_col, hβ_col, hβ_mul, hβ_col]
      exact QCycleSet.cycle_colon_colon (β y₁ s₁).val (β y₂ s₂).val (β y₃ s₃).val
    · conv_rhs => rw [QCycleSet.cycle_mul_colon]
      rw [hβ_col, hβ_mul, hβ_mul, hβ_mul, hβ_col, hβ_col]
      exact QCycleSet.cycle_mul_colon (β y₁ s₁).val (β y₂ s₂).val (β y₃ s₃).val
  let instDyn := DynamicalExt.instQCycleSet hdp
  let e : @QCycleSetEquiv (DynamicalExt Y S α α') X instDyn ‹QCycleSet X› :=
    { toFun := fun q ↦ (β q.1 q.2).val
      invFun := fun x ↦ (p x, (β (p x)).symm ⟨x, rfl⟩)
      left_inv := fun ⟨y, s⟩ ↦ by
        refine Prod.ext (β y s).property ?_
        apply hβ_inj y
        exact hβ_cancel y (β y s).val (β y s).property
      right_inv := fun x ↦ congr_arg Subtype.val ((β (p x)).apply_symm_apply ⟨x, rfl⟩)
      map_sigma' := fun q₁ q₂ ↦ hβ_mul q₁.1 q₂.1 q₁.2 q₂.2
      map_colon' := fun q₁ q₂ ↦ hβ_col q₁.1 q₂.1 q₁.2 q₂.2 }
  exact ⟨S, α, α', hdp, e, fun y s ↦ (β y s).property⟩

end Dynamical

end QCycleSet

end YangBaxter

/-! ### 6. Canonical Non-Degenerate $q$-Cycle Set of a Skew Left Brace -/

namespace SkewLeftBrace

variable {A : Type*} [SkewLeftBrace A]

/-- First $q$-cycle set left translation
$\sigma_a(b) = \lambda_{a^{-1}}(b) = -a^{-1} + a^{-1} \cdot b$ on a skew left brace $A$. -/
def sigmaPerm (a : A) : Equiv.Perm A := (lambdaAddAut a).symm.toEquiv

theorem sigmaPerm_def (a : A) : sigmaPerm a = (lambdaAddAut a).symm.toEquiv := rfl

@[simp, grind =]
theorem sigmaPerm_apply (a b : A) : sigmaPerm a b = lambdaFun a⁻¹ b := rfl

@[simp, grind =]
theorem sigmaPerm_symm_apply (a b : A) : (sigmaPerm a).symm b = lambdaFun a b := rfl

/-- Second $q$-cycle set left translation $\delta_a(b) = a^{-1} \cdot b - a^{-1}$ on a skew left
brace $A$. -/
def deltaPerm (a : A) : Equiv.Perm A where
  toFun b := a⁻¹ * b - a⁻¹
  invFun b := a * (b + a⁻¹)
  left_inv b := by dsimp only; rw [sub_add_cancel, mul_inv_cancel_left]
  right_inv b := by dsimp only; rw [inv_mul_cancel_left, add_sub_cancel_right]

theorem deltaPerm_def (a : A) :
    deltaPerm a =
      { toFun := fun b ↦ a⁻¹ * b - a⁻¹
        invFun := fun b ↦ a * (b + a⁻¹)
        left_inv := fun b ↦ by dsimp only; rw [sub_add_cancel, mul_inv_cancel_left]
        right_inv := fun b ↦ by dsimp only; rw [inv_mul_cancel_left, add_sub_cancel_right] } := rfl

@[simp, grind =]
theorem deltaPerm_apply (a b : A) : deltaPerm a b = a⁻¹ * b - a⁻¹ := rfl

@[simp, grind =]
theorem deltaPerm_symm_apply (a b : A) : (deltaPerm a).symm b = a * (b + a⁻¹) := rfl

private theorem mul_sigmaPerm (a b : A) : a * sigmaPerm a b = a + b := by
  rw [sigmaPerm_apply, lambdaFun_apply, mul_add, mul_neg, mul_inv_cancel, one_eq_zero,
    mul_inv_cancel_left, sub_zero, add_sub_cancel_right]

private theorem mul_deltaPerm (a b : A) : a * deltaPerm a b = b + a := by
  rw [deltaPerm_apply, mul_sub, mul_inv_cancel_left, mul_inv_cancel, one_eq_zero, sub_zero]

private theorem sigmaPerm_sigmaPerm (a b c : A) :
    sigmaPerm a (sigmaPerm b c) = sigmaPerm (b * a) c := by
  rw [sigmaPerm_apply, sigmaPerm_apply, sigmaPerm_apply, ← lambdaFun_mul, mul_inv_rev]

private theorem deltaPerm_deltaPerm (a b c : A) :
    deltaPerm a (deltaPerm b c) = deltaPerm (b * a) c := by
  rw [deltaPerm_apply, deltaPerm_apply, deltaPerm_apply, mul_sub, add_sub_cancel_right,
    mul_inv_rev, mul_assoc]

section QCycleSetInstance

variable (A)

/-- Every skew left brace $A$ carries a canonical `YangBaxter.QCycleSet` structure given by
$a \cdot b = \lambda_{a^{-1}}(b)$ and $a : b = a^{-1} \cdot b - a^{-1}$. -/
instance instQCycleSet : YangBaxter.QCycleSet A where
  sigma := sigmaPerm
  colon a b := deltaPerm a b
  cycle_mul_mul a b c := by
    rw [sigmaPerm_sigmaPerm, sigmaPerm_sigmaPerm, mul_sigmaPerm, mul_deltaPerm]
  cycle_colon_colon a b c := by
    rw [deltaPerm_deltaPerm, deltaPerm_deltaPerm, mul_deltaPerm, mul_sigmaPerm]
  cycle_mul_colon a b c := by
    rw [deltaPerm_apply, deltaPerm_apply, sigmaPerm_apply, sigmaPerm_apply, sigmaPerm_apply]
    let u := sigmaPerm a b
    let x := deltaPerm b a
    have hux : a * u = b * x := (mul_sigmaPerm a b).trans (mul_deltaPerm b a).symm
    let w := (a * u)⁻¹
    have hwinv : w⁻¹ = a + b := by
      dsimp only [w]
      rw [inv_inv]
      exact mul_sigmaPerm a b
    have huinv : u⁻¹ = w * a := by
      dsimp only [w]
      rw [mul_inv_rev, inv_mul_cancel_right]
    have hxinv : x⁻¹ = w * b := by
      dsimp only [w]
      rw [hux, mul_inv_rev, inv_mul_cancel_right]
    have hux_inv : u⁻¹ * a⁻¹ = w := by
      dsimp only [w]
      rw [← mul_inv_rev]
    have hbx_inv : x⁻¹ * b⁻¹ = w := by
      dsimp only [w]
      rw [hux, ← mul_inv_rev]
    have hsum : x⁻¹ + u⁻¹ = w := by
      apply mul_left_cancel (a := w⁻¹)
      rw [mul_add, hxinv, huinv, inv_mul_cancel_left, inv_mul_cancel_left, inv_mul_cancel,
        one_eq_zero, hwinv, sub_eq_add_neg, neg_add_rev, ← add_assoc]
      simp only [add_neg_cancel, zero_add, neg_add_cancel]
    have h1 : u⁻¹ - w = -x⁻¹ := by
      rw [← hsum, sub_eq_add_neg, neg_add_rev, add_neg_cancel_left]
    have h2 : -u⁻¹ = -w + x⁻¹ := by
      rw [← hsum, neg_add_rev, neg_add_cancel_right]
    calc
      u⁻¹ * lambdaFun a⁻¹ c - u⁻¹
          = u⁻¹ * (-a⁻¹ + a⁻¹ * c) - u⁻¹ := rfl
      _ = (u⁻¹ - u⁻¹ * a⁻¹) + u⁻¹ * (a⁻¹ * c) - u⁻¹ := by
          rw [mul_add, mul_neg, add_sub_cancel_right]
      _ = (u⁻¹ - w) + w * c + (-u⁻¹) := by
          rw [← mul_assoc, hux_inv, sub_eq_add_neg]
      _ = -x⁻¹ + (w * c + (-w + x⁻¹)) := by
          rw [h1, h2, add_assoc]
      _ = -x⁻¹ + x⁻¹ * (b⁻¹ * c - b⁻¹) := by
          rw [mul_sub, ← mul_assoc, hbx_inv, sub_eq_add_neg, add_assoc]
      _ = lambdaFun x⁻¹ (b⁻¹ * c - b⁻¹) := rfl

instance instIsRegular : YangBaxter.QCycleSet.IsRegular A :=
  ⟨fun a ↦ (deltaPerm a).bijective⟩

/-- The canonical $q$-cycle set of any skew left brace is non-degenerate, with squaring maps
$\mathfrak{q}(a) = \mathfrak{q}'(a) = -a^{-1}$. -/
theorem isNondegenerate_qCycleSet :
    YangBaxter.QCycleSet.IsNondegenerate A := by
  refine ⟨instIsRegular A, ?_, ?_⟩
  · have hsq : @YangBaxter.QCycleSet.sqMul A (instQCycleSet A) = fun a ↦ -a⁻¹ := by
      ext a
      change lambdaFun a⁻¹ a = -a⁻¹
      rw [lambdaFun_apply, inv_mul_cancel, one_eq_zero, add_zero]
    rw [hsq]
    exact Function.bijective_iff_has_inverse.mpr
      ⟨fun a ↦ (-a)⁻¹, fun a ↦ by simp, fun a ↦ by simp⟩
  · have hsq : @YangBaxter.QCycleSet.sqColon A (instQCycleSet A) = fun a ↦ -a⁻¹ := by
      ext a
      change a⁻¹ * a - a⁻¹ = -a⁻¹
      rw [inv_mul_cancel, one_eq_zero, zero_sub]
    rw [hsq]
    exact Function.bijective_iff_has_inverse.mpr
      ⟨fun a ↦ (-a)⁻¹, fun a ↦ by simp, fun a ↦ by simp⟩

end QCycleSetInstance

end SkewLeftBrace

namespace LeftBrace

/-- On a left brace $A$ (abelian additive group), `CycleSet.toQCycleSet` coincides with
`SkewLeftBrace.instQCycleSet`. -/
theorem toQCycleSet_eq_instQCycleSet (A : Type*) [LeftBrace A] :
    @YangBaxter.CycleSet.toQCycleSet A LeftBrace.instCycleSet = SkewLeftBrace.instQCycleSet A := by
  refine YangBaxter.QCycleSet.ext (fun a b ↦ rfl) (fun a b ↦ ?_)
  change LeftBrace.lambdaFun a⁻¹ b = a⁻¹ * b - a⁻¹
  rw [LeftBrace.lambdaFun_apply, sub_eq_add_neg, add_comm]

end LeftBrace

namespace YangBaxter

/-- Concrete nontrivial witness of a non-degenerate $q$-cycle set (arising from the trivial skew
left brace on the symmetric group $S_3$) whose two binary operations do not coincide. -/
theorem exists_nontrivial_qCycleSet_not_cycleSet :
    ∃ (X : Type) (inst : QCycleSet X),
      Nontrivial X ∧ @QCycleSet.IsNondegenerate X inst ∧
        ∃ x y : X, @QCycleSet.sigma X inst x y ≠ @QCycleSet.colon X inst x y := by
  refine ⟨TrivialSkewLeftBrace (Additive (Equiv.Perm (Fin 3))),
    SkewLeftBrace.instQCycleSet _, inferInstance,
    SkewLeftBrace.isNondegenerate_qCycleSet _,
    TrivialSkewLeftBrace.ofAdd (Additive.ofMul (Equiv.swap 0 1)),
    TrivialSkewLeftBrace.ofAdd (Additive.ofMul (Equiv.swap 1 2)), ?_⟩
  intro h
  have hval := congr_arg TrivialSkewLeftBrace.toAdd h
  revert hval
  decide

end YangBaxter
