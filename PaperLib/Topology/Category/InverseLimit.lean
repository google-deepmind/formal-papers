module

public import PaperLib.Topology.Category.InverseSeq
public import Mathlib.Topology.Category.TopCat.Limits.Basic

import TauCeti.Topology.Compactness.InverseSystem

/-!
# Sequential Inverse Limits and Categorical Limit Cones

This module formalizes concrete sequential inverse limits $\varprojlim C$ of countable inverse
sequences $C = (C_n, f_n)_{n \in \mathbb{N}}$, coordinate projections, universal cone lifts,
explicit categorical limit cones in `Type u` and `TopCat.{u}`, canonical equivalences and
homeomorphisms with sections, categorical limits, and constant towers, and Hausdorff, compactness,
and nonemptiness theorems for sequential inverse limits of compact Hausdorff spaces and finite
types.

## Main declarations

* `Topology.InverseLimit`: the sequential inverse limit $\varprojlim C$ of coherent threads
  $x \in \prod_{n \in \mathbb{N}} C_n$ satisfying $f_n(x_{n+1}) = x_n$ for all $n \in \mathbb{N}$.
* `Topology.InverseLimit.proj`, `Topology.InverseLimit.bond_proj`,
  `Topology.InverseLimit.bondingMap_proj`, and
  `Topology.InverseLimit.forall_bond_eq_iff_forall_bondingMap_eq`: coordinate projections and the
  equivalence between single-step coherence and multi-step coherence over $(\mathbb{N}, \le)$.
* `Topology.InverseLimit.lift`, `Topology.InverseLimit.lift_unique`, and
  `Topology.InverseLimit.existsUnique_lift`: universal cone lifts into `Topology.InverseLimit` and
  their existence and uniqueness.
* `Topology.InverseLimit.equivSections`, `Topology.InverseLimit.typeCone`,
  `Topology.InverseLimit.isLimitTypeCone`, `Topology.InverseLimit.equivOfIsLimit`, and
  `Topology.InverseLimit.equivTypeLimit`: canonical bijections with `C.typeDiagram.sections` and
  categorical limits of `C.typeDiagram` in `Type u`.
* `Topology.InverseLimit.instTopologicalSpace`, `Topology.InverseLimit.isInducing_val`,
  `Topology.InverseLimit.isEmbedding_val`, `Topology.InverseLimit.continuous_proj`,
  `Topology.InverseLimit.continuous_lift_iff`, `Topology.InverseLimit.continuous_lift`, and
  `Topology.InverseLimit.homeomorphSections`: subspace topology, embedding into the countable
  product, universal continuity property, and homeomorphism with sections of `C.typeDiagram`.
* `Topology.InverseLimit.topCone`, `Topology.InverseLimit.isLimitTopCone`,
  `Topology.InverseLimit.homeomorphOfIsLimit`, and `Topology.InverseLimit.homeomorphTopLimit`:
  explicit categorical limit cone in `TopCat.{u}` and canonical homeomorphisms with categorical
  limits of `C.topDiagram hC`.
* `Topology.InverseLimit.equivConst`, `Topology.InverseLimit.instNontrivialConst`, and
  `Topology.InverseLimit.homeomorphConst`: canonical bijection, nontriviality witness, and
  homeomorphism for constant inverse sequences `Topology.InverseSeq.const X`.
* `Topology.InverseLimit.instT2Space`, `Topology.InverseLimit.isClosed_setOf_forall_bond_eq`,
  `Topology.InverseLimit.compactSpace_of_compact_t2`,
  `Topology.InverseLimit.nonempty_of_compact_t2`, and `Topology.InverseLimit.nonempty_of_finite`:
  Hausdorffness, closedness in the product, compactness, and Kőnig-type nonemptiness of sequential
  inverse limits.
-/

@[expose] public section

open CategoryTheory Opposite

namespace Topology

universe u v

/-- The sequential inverse limit $\varprojlim C$ of an inverse sequence
$C = (C_n, f_n)_{n \in \mathbb{N}}$, realized as the subtype of coherent threads
$x \in \prod_{n \in \mathbb{N}} C_n$ satisfying $f_n(x_{n+1}) = x_n$ for all $n \in \mathbb{N}$. -/
def InverseLimit (C : InverseSeq.{u}) : Type u :=
  { x : ∀ n : ℕ, C.obj n // ∀ n : ℕ, C.bond n (x (n + 1)) = x n }

/-- Definitional unfolding of `Topology.InverseLimit`. -/
lemma inverseLimit_def (C : InverseSeq.{u}) :
    InverseLimit C = { x : ∀ n : ℕ, C.obj n // ∀ n : ℕ, C.bond n (x (n + 1)) = x n } := rfl

namespace InverseLimit

section SetLimit

variable {C : InverseSeq.{u}}

/-- Coercion from `Topology.InverseLimit C` to the product $\prod_{n \in \mathbb{N}} C_n$. -/
instance instCoeFun : CoeFun (InverseLimit C) (fun _ ↦ ∀ n : ℕ, C.obj n) :=
  ⟨Subtype.val⟩

/-- Two threads in `Topology.InverseLimit C` are equal if and only if all of their coordinates are
equal. -/
@[ext]
lemma ext {x y : InverseLimit C} (h : ∀ n : ℕ, x n = y n) : x = y :=
  Subtype.ext (funext h)

variable (C) in
/-- The $n$-th coordinate projection $p_n \colon \varprojlim C \to C_n$. -/
def proj (n : ℕ) (x : InverseLimit C) : C.obj n :=
  x n

variable (C) in
/-- Definitional unfolding of `Topology.InverseLimit.proj`. -/
lemma proj_def (n : ℕ) : proj C n = fun x : InverseLimit C ↦ x n := rfl

@[simp, grind =]
lemma proj_apply (n : ℕ) (x : InverseLimit C) : proj C n x = x n := rfl

/-- Single-step coherence $f_n(x_{n+1}) = x_n$ for $x \in \varprojlim C$. -/
@[simp, grind =]
lemma bond_proj (x : InverseLimit C) (n : ℕ) : C.bond n (x (n + 1)) = x n :=
  x.property n

/-- Multi-step coherence $f_{n,m}(x_m) = x_n$ for $x \in \varprojlim C$ and $n \le m$. -/
@[simp, grind =]
lemma bondingMap_proj (x : InverseLimit C) {n m : ℕ} (h : n ≤ m) :
    C.bondingMap n m h (x m) = x n := by
  induction h with
  | refl => simp
  | @step l hnl ih =>
    rw [C.bondingMap_succ_right hnl, bond_proj, ih]

/-- A tuple $x \in \prod_{n \in \mathbb{N}} C_n$ satisfies single-step coherence
$f_n(x_{n+1}) = x_n$ for all $n \in \mathbb{N}$ if and only if it satisfies multi-step coherence
$f_{n,m}(x_m) = x_n$ for all $n \le m$ in $\mathbb{N}$. -/
theorem forall_bond_eq_iff_forall_bondingMap_eq {x : ∀ n : ℕ, C.obj n} :
    (∀ n : ℕ, C.bond n (x (n + 1)) = x n) ↔
      ∀ ⦃n m : ℕ⦄ (h : n ≤ m), C.bondingMap n m h (x m) = x n := by
  refine ⟨fun hx _ _ h ↦ bondingMap_proj ⟨x, hx⟩ h, fun hx n ↦ ?_⟩
  rw [← C.bondingMap_succ n]
  exact hx (Nat.le_succ n)

variable (C) in
/-- Universal cone lift $\ell \colon Y \to \varprojlim C$ induced by a family of maps
$f_n \colon Y \to C_n$ satisfying $f_n(y) = \mathrm{bond}_n(f_{n+1}(y))$ for all $n \in \mathbb{N}$
and $y \in Y$. -/
def lift {Y : Type v} (f : ∀ n : ℕ, Y → C.obj n)
    (hf : ∀ (n : ℕ) (y : Y), C.bond n (f (n + 1) y) = f n y) (y : Y) : InverseLimit C :=
  ⟨fun n ↦ f n y, fun n ↦ hf n y⟩

variable (C) in
/-- Definitional unfolding of `Topology.InverseLimit.lift`. -/
lemma lift_def {Y : Type v} (f : ∀ n : ℕ, Y → C.obj n)
    (hf : ∀ (n : ℕ) (y : Y), C.bond n (f (n + 1) y) = f n y) :
    lift C f hf = fun y ↦ ⟨fun n ↦ f n y, fun n ↦ hf n y⟩ := rfl

@[simp, grind =]
lemma lift_apply {Y : Type v} (f : ∀ n : ℕ, Y → C.obj n)
    (hf : ∀ (n : ℕ) (y : Y), C.bond n (f (n + 1) y) = f n y) (y : Y) (n : ℕ) :
    lift C f hf y n = f n y := rfl

/-- Postcomposing `Topology.InverseLimit.lift` with `Topology.InverseLimit.proj` recovers each
stage map $f_n$. -/
@[simp, grind =]
lemma proj_comp_lift {Y : Type v} (f : ∀ n : ℕ, Y → C.obj n)
    (hf : ∀ (n : ℕ) (y : Y), C.bond n (f (n + 1) y) = f n y) (n : ℕ) :
    proj C n ∘ lift C f hf = f n := rfl

/-- Uniqueness of the universal cone lift into `Topology.InverseLimit C`: any map
$g \colon Y \to \varprojlim C$ whose coordinate projections agree with $f_n$ equals
`lift C f hf`. -/
theorem lift_unique {Y : Type v} (f : ∀ n : ℕ, Y → C.obj n)
    (hf : ∀ (n : ℕ) (y : Y), C.bond n (f (n + 1) y) = f n y) {g : Y → InverseLimit C}
    (hg : ∀ (n : ℕ) (y : Y), proj C n (g y) = f n y) : g = lift C f hf :=
  funext fun y ↦ ext fun n ↦ hg n y

/-- Universal property of `Topology.InverseLimit C` in `Type`: every compatible family of maps
$f_n \colon Y \to C_n$ factors uniquely through the coordinate projections `proj C n`. -/
theorem existsUnique_lift {Y : Type v} (f : ∀ n : ℕ, Y → C.obj n)
    (hf : ∀ (n : ℕ) (y : Y), C.bond n (f (n + 1) y) = f n y) :
    ∃! g : Y → InverseLimit C, ∀ n : ℕ, proj C n ∘ g = f n :=
  ⟨lift C f hf, fun _ ↦ rfl, fun _ hg ↦ lift_unique f hf fun n y ↦ congrFun (hg n) y⟩

variable (C) in
/-- Canonical bijection between `Topology.InverseLimit C` and the sections of the cofiltered
diagram `C.typeDiagram : ℕᵒᵖ ⥤ Type u`. -/
def equivSections : InverseLimit C ≃ C.typeDiagram.sections where
  toFun x :=
    ⟨fun k ↦ x k.unop, fun φ ↦ bondingMap_proj x (leOfHom φ.unop)⟩
  invFun s :=
    ⟨fun n ↦ s.val (op n), fun n ↦
      (C.bondingMap_succ n (s.val (op (n + 1)))).symm.trans
        (s.property (homOfLE (Nat.le_succ n)).op)⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (C) in
/-- Definitional unfolding of `Topology.InverseLimit.equivSections`. -/
lemma equivSections_def :
    equivSections C =
      { toFun := fun x ↦
          ⟨fun k ↦ x k.unop, fun φ ↦ bondingMap_proj x (leOfHom φ.unop)⟩
        invFun := fun s ↦
          ⟨fun n ↦ s.val (op n), fun n ↦
            (C.bondingMap_succ n (s.val (op (n + 1)))).symm.trans
              (s.property (homOfLE (Nat.le_succ n)).op)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl } := rfl

@[simp, grind =]
lemma equivSections_apply (x : InverseLimit C) (k : ℕᵒᵖ) :
    (equivSections C x).val k = x k.unop := rfl

@[simp, grind =]
lemma equivSections_symm_apply (s : C.typeDiagram.sections) (n : ℕ) :
    (equivSections C).symm s n = s.val (op n) := rfl

variable (C) in
/-- The canonical cone over `C.typeDiagram` in `Type u` with apex `InverseLimit C` and leg maps
`proj C k.unop`. -/
def typeCone : Limits.Cone C.typeDiagram where
  pt := InverseLimit C
  π :=
    { app k := TypeCat.ofHom (proj C k.unop)
      naturality _ _ φ := by
        ext x
        exact (bondingMap_proj x (leOfHom φ.unop)).symm }

variable (C) in
/-- Definitional unfolding of `Topology.InverseLimit.typeCone`. -/
lemma typeCone_def :
    typeCone C =
      { pt := InverseLimit C
        π :=
          { app := fun k ↦ TypeCat.ofHom (proj C k.unop)
            naturality := fun _ _ φ ↦ by
              ext x
              exact (bondingMap_proj x (leOfHom φ.unop)).symm } } := rfl

variable (C) in
@[simp, grind =]
lemma typeCone_pt : (typeCone C).pt = InverseLimit C := rfl

variable (C) in
@[simp, grind =]
lemma typeCone_π_app (k : ℕᵒᵖ) :
    (typeCone C).π.app k = TypeCat.ofHom (proj C k.unop) := rfl

variable (C) in
/-- `Topology.InverseLimit.typeCone C` is a categorical limit cone for `C.typeDiagram` in
`Type u`. -/
def isLimitTypeCone : Limits.IsLimit (typeCone C) where
  lift s := TypeCat.ofHom <|
    lift C (fun n ↦ s.π.app (op n)) fun n y ↦
      (C.bondingMap_succ n (s.π.app (op (n + 1)) y)).symm.trans
        (ConcreteCategory.congr_hom (s.w (homOfLE (Nat.le_succ n)).op) y)
  fac _ _ := rfl
  uniq s m hm := by
    ext y
    exact ext fun n ↦ ConcreteCategory.congr_hom (hm (op n)) y

variable (C) in
/-- Canonical bijection between `Topology.InverseLimit C` and the apex of any categorical limit cone
`c` of `C.typeDiagram` in `Type u`. -/
noncomputable def equivOfIsLimit {c : Limits.Cone C.typeDiagram} (hc : Limits.IsLimit c) :
    InverseLimit C ≃ c.pt :=
  ((isLimitTypeCone C).conePointUniqueUpToIso hc).toEquiv

@[simp, grind =]
lemma equivOfIsLimit_proj {c : Limits.Cone C.typeDiagram} (hc : Limits.IsLimit c)
    (x : InverseLimit C) (n : ℕ) :
    dsimp% c.π.app (op n) (equivOfIsLimit C hc x) = x n := by
  have h := (isLimitTypeCone C).conePointUniqueUpToIso_hom_comp hc (op n)
  exact ConcreteCategory.congr_hom h x

@[simp, grind =]
lemma equivOfIsLimit_symm_apply {c : Limits.Cone C.typeDiagram} (hc : Limits.IsLimit c)
    (y : c.pt) (n : ℕ) :
    (equivOfIsLimit C hc).symm y n = c.π.app (op n) y := by
  have h := (isLimitTypeCone C).conePointUniqueUpToIso_inv_comp hc (op n)
  exact ConcreteCategory.congr_hom h y

variable (C) in
/-- Canonical bijection between `Topology.InverseLimit C` and the categorical limit
`Limits.limit C.typeDiagram` in `Type u`. -/
noncomputable def equivTypeLimit : InverseLimit C ≃ (Limits.limit C.typeDiagram : Type u) :=
  equivOfIsLimit C (Limits.limit.isLimit C.typeDiagram)

@[simp, grind =]
lemma equivTypeLimit_proj (x : InverseLimit C) (n : ℕ) :
    dsimp% Limits.limit.π C.typeDiagram (op n) (equivTypeLimit C x) = x n :=
  equivOfIsLimit_proj (Limits.limit.isLimit C.typeDiagram) x n

@[simp, grind =]
lemma equivTypeLimit_symm_apply (y : (Limits.limit C.typeDiagram : Type u)) (n : ℕ) :
    (equivTypeLimit C).symm y n = Limits.limit.π C.typeDiagram (op n) y :=
  equivOfIsLimit_symm_apply (Limits.limit.isLimit C.typeDiagram) y n

end SetLimit

section TopLimit

variable {C : InverseSeq.{u}} [∀ n, TopologicalSpace (C.obj n)]

/-- Subspace topology on `Topology.InverseLimit C` inherited from the product topology on
$\prod_{n \in \mathbb{N}} C_n$. -/
instance instTopologicalSpace : TopologicalSpace (InverseLimit C) :=
  inferInstanceAs (TopologicalSpace { x : ∀ n : ℕ, C.obj n // ∀ n, C.bond n (x (n + 1)) = x n })

/-- The canonical coercion from `Topology.InverseLimit C` into $\prod_{n \in \mathbb{N}} C_n$ is
topologically inducing. -/
lemma isInducing_val : Topology.IsInducing (Subtype.val : InverseLimit C → ∀ n : ℕ, C.obj n) :=
  ⟨rfl⟩

/-- The canonical coercion from `Topology.InverseLimit C` into $\prod_{n \in \mathbb{N}} C_n$ is a
topological embedding. -/
lemma isEmbedding_val : Topology.IsEmbedding (Subtype.val : InverseLimit C → ∀ n : ℕ, C.obj n) :=
  ⟨isInducing_val, Subtype.val_injective⟩

/-- Every coordinate projection `proj C n : InverseLimit C → C.obj n` is continuous. -/
@[fun_prop]
lemma continuous_proj (n : ℕ) : Continuous (proj C n) :=
  (continuous_apply n).comp continuous_subtypeVal

/-- The universal cone lift `lift C f hf : Y → InverseLimit C` is continuous if and only if every
coordinate map $f_n \colon Y \to C_n$ ($n \in \mathbb{N}$) is continuous. -/
theorem continuous_lift_iff {Y : Type v} [TopologicalSpace Y] (f : ∀ n : ℕ, Y → C.obj n)
    (hf : ∀ (n : ℕ) (y : Y), C.bond n (f (n + 1) y) = f n y) :
    Continuous (lift C f hf) ↔ ∀ n : ℕ, Continuous (f n) := by
  refine ⟨fun hcont n ↦ ?_, fun hcont ↦ (continuous_pi hcont).subtype_mk _⟩
  rw [← proj_comp_lift f hf n]
  exact (continuous_proj n).comp hcont

/-- If every coordinate map $f_n \colon Y \to C_n$ is continuous, then the universal cone lift
`lift C f hf` is continuous. -/
@[fun_prop]
theorem continuous_lift {Y : Type v} [TopologicalSpace Y] (f : ∀ n : ℕ, Y → C.obj n)
    (hf : ∀ (n : ℕ) (y : Y), C.bond n (f (n + 1) y) = f n y)
    (hcont : ∀ n : ℕ, Continuous (f n)) : Continuous (lift C f hf) :=
  (continuous_lift_iff f hf).mpr hcont

/-- Topological space structure on `(C.typeDiagram).obj k` inherited from `C.obj k.unop`. -/
instance instTopologicalSpaceTypeDiagramObj (k : ℕᵒᵖ) :
    TopologicalSpace (C.typeDiagram.obj k) :=
  inferInstanceAs (TopologicalSpace (C.obj k.unop))

variable (C) in
/-- Canonical homeomorphism between `Topology.InverseLimit C` and `C.typeDiagram.sections` endowed
with the subspace topology from $\prod_{k \in \mathbb{N}^{\mathrm{op}}} C_{k.\mathrm{unop}}$. -/
def homeomorphSections : InverseLimit C ≃ₜ C.typeDiagram.sections where
  toEquiv := equivSections C
  continuous_toFun := (continuous_pi fun k ↦ continuous_proj k.unop).subtype_mk _
  continuous_invFun :=
    continuous_lift (fun n (s : C.typeDiagram.sections) ↦ s.val (op n))
      (fun n s ↦
        (C.bondingMap_succ n (s.val (op (n + 1)))).symm.trans
          (s.property (homOfLE (Nat.le_succ n)).op))
      fun n ↦ (continuous_apply (op n)).comp continuous_subtypeVal

variable (C) in
/-- Definitional unfolding of `Topology.InverseLimit.homeomorphSections`. -/
lemma homeomorphSections_def :
    homeomorphSections C =
      { toEquiv := equivSections C
        continuous_toFun := (continuous_pi fun k ↦ continuous_proj k.unop).subtype_mk _
        continuous_invFun :=
          continuous_lift (fun n (s : C.typeDiagram.sections) ↦ s.val (op n))
            (fun n s ↦
              (C.bondingMap_succ n (s.val (op (n + 1)))).symm.trans
                (s.property (homOfLE (Nat.le_succ n)).op))
            fun n ↦ (continuous_apply (op n)).comp continuous_subtypeVal } := rfl

@[simp, grind =]
lemma homeomorphSections_apply (x : InverseLimit C) (k : ℕᵒᵖ) :
    (homeomorphSections C x).val k = x k.unop := rfl

@[simp, grind =]
lemma homeomorphSections_symm_apply (s : C.typeDiagram.sections) (n : ℕ) :
    (homeomorphSections C).symm s n = s.val (op n) := rfl

variable (C) in
/-- The canonical cone over `C.topDiagram hC` in `TopCat.{u}` with apex
`TopCat.of (InverseLimit C)` and continuous coordinate projections. -/
def topCone (hC : ∀ n, Continuous (C.bond n)) : Limits.Cone (C.topDiagram hC) where
  pt := TopCat.of (InverseLimit C)
  π :=
    { app k := TopCat.ofHom ⟨proj C k.unop, continuous_proj k.unop⟩
      naturality _ _ φ := by
        ext x
        exact (bondingMap_proj x (leOfHom φ.unop)).symm }

variable (C) in
/-- Definitional unfolding of `Topology.InverseLimit.topCone`. -/
lemma topCone_def (hC : ∀ n, Continuous (C.bond n)) :
    topCone C hC =
      { pt := TopCat.of (InverseLimit C)
        π :=
          { app := fun k ↦ TopCat.ofHom ⟨proj C k.unop, continuous_proj k.unop⟩
            naturality := fun _ _ φ ↦ by
              ext x
              exact (bondingMap_proj x (leOfHom φ.unop)).symm } } := rfl

variable (C) in
@[simp, grind =]
lemma topCone_pt (hC : ∀ n, Continuous (C.bond n)) :
    (topCone C hC).pt = TopCat.of (InverseLimit C) := rfl

variable (C) in
@[simp, grind =]
lemma topCone_π_app (hC : ∀ n, Continuous (C.bond n)) (k : ℕᵒᵖ) :
    (topCone C hC).π.app k = TopCat.ofHom ⟨proj C k.unop, continuous_proj k.unop⟩ := rfl

variable (C) in
/-- `Topology.InverseLimit.topCone C hC` is a categorical limit cone for `C.topDiagram hC` in
`TopCat.{u}`. -/
def isLimitTopCone (hC : ∀ n, Continuous (C.bond n)) : Limits.IsLimit (topCone C hC) where
  lift s := TopCat.ofHom
    ⟨lift C (fun n ↦ s.π.app (op n))
      (fun n y ↦
        (C.bondingMap_succ n (s.π.app (op (n + 1)) y)).symm.trans
          (ConcreteCategory.congr_hom (s.w (homOfLE (Nat.le_succ n)).op) y)),
      continuous_lift _ _ fun n ↦ (s.π.app (op n)).hom.continuous⟩
  fac _ _ := rfl
  uniq s m hm := by
    ext y
    exact ext fun n ↦ ConcreteCategory.congr_hom (hm (op n)) y

variable (C) in
/-- Canonical homeomorphism between `Topology.InverseLimit C` and the apex of any categorical limit
cone `c` of `C.topDiagram hC` in `TopCat.{u}`. -/
noncomputable def homeomorphOfIsLimit (hC : ∀ n, Continuous (C.bond n))
    {c : Limits.Cone (C.topDiagram hC)} (hc : Limits.IsLimit c) : InverseLimit C ≃ₜ c.pt :=
  TopCat.homeoOfIso ((isLimitTopCone C hC).conePointUniqueUpToIso hc)

@[simp, grind =]
lemma homeomorphOfIsLimit_proj (hC : ∀ n, Continuous (C.bond n))
    {c : Limits.Cone (C.topDiagram hC)} (hc : Limits.IsLimit c) (x : InverseLimit C) (n : ℕ) :
    dsimp% c.π.app (op n) (homeomorphOfIsLimit C hC hc x) = x n := by
  have h := (isLimitTopCone C hC).conePointUniqueUpToIso_hom_comp hc (op n)
  exact ConcreteCategory.congr_hom h x

@[simp, grind =]
lemma homeomorphOfIsLimit_symm_apply (hC : ∀ n, Continuous (C.bond n))
    {c : Limits.Cone (C.topDiagram hC)} (hc : Limits.IsLimit c) (y : c.pt) (n : ℕ) :
    (homeomorphOfIsLimit C hC hc).symm y n = c.π.app (op n) y := by
  have h := (isLimitTopCone C hC).conePointUniqueUpToIso_inv_comp hc (op n)
  exact ConcreteCategory.congr_hom h y

variable (C) in
/-- Canonical homeomorphism between `Topology.InverseLimit C` and the categorical limit
`Limits.limit (C.topDiagram hC)` in `TopCat.{u}`. -/
noncomputable def homeomorphTopLimit (hC : ∀ n, Continuous (C.bond n)) :
    InverseLimit C ≃ₜ (Limits.limit (C.topDiagram hC) : TopCat.{u}) :=
  homeomorphOfIsLimit C hC (Limits.limit.isLimit (C.topDiagram hC))

@[simp, grind =]
lemma homeomorphTopLimit_proj (hC : ∀ n, Continuous (C.bond n)) (x : InverseLimit C) (n : ℕ) :
    dsimp% Limits.limit.π (C.topDiagram hC) (op n) (homeomorphTopLimit C hC x) = x n :=
  homeomorphOfIsLimit_proj hC (Limits.limit.isLimit (C.topDiagram hC)) x n

@[simp, grind =]
lemma homeomorphTopLimit_symm_apply (hC : ∀ n, Continuous (C.bond n))
    (y : (Limits.limit (C.topDiagram hC) : TopCat.{u})) (n : ℕ) :
    (homeomorphTopLimit C hC).symm y n = Limits.limit.π (C.topDiagram hC) (op n) y :=
  homeomorphOfIsLimit_symm_apply hC (Limits.limit.isLimit (C.topDiagram hC)) y n

end TopLimit

section Const

/-- Canonical bijection between the sequential inverse limit of the constant inverse sequence
`Topology.InverseSeq.const X` and `X`, given by evaluation at index `0` and constant threads. -/
def equivConst (X : Type u) : InverseLimit (InverseSeq.const X) ≃ X where
  toFun x := x 0
  invFun a := ⟨fun _ ↦ a, fun _ ↦ rfl⟩
  left_inv x := ext fun n ↦
    ((InverseSeq.const_bondingMap X (Nat.zero_le n) (x n)).symm.trans
      (bondingMap_proj x (Nat.zero_le n))).symm
  right_inv _ := rfl

/-- Definitional unfolding of `Topology.InverseLimit.equivConst`. -/
lemma equivConst_def (X : Type u) :
    equivConst X =
      { toFun := fun x ↦ x 0
        invFun := fun a ↦ ⟨fun _ ↦ a, fun _ ↦ rfl⟩
        left_inv := fun x ↦ ext fun n ↦
          ((InverseSeq.const_bondingMap X (Nat.zero_le n) (x n)).symm.trans
            (bondingMap_proj x (Nat.zero_le n))).symm
        right_inv := fun _ ↦ rfl } := rfl

@[simp, grind =]
lemma equivConst_apply (X : Type u) (x : InverseLimit (InverseSeq.const X)) :
    equivConst X x = x 0 := rfl

@[simp, grind =]
lemma equivConst_symm_apply (X : Type u) (a : X) (n : ℕ) :
    (equivConst X).symm a n = a := rfl

/-- The sequential inverse limit of a constant sequence on a nontrivial type is nontrivial. -/
instance instNontrivialConst (X : Type u) [Nontrivial X] :
    Nontrivial (InverseLimit (InverseSeq.const X)) :=
  (equivConst X).nontrivial

/-- Canonical homeomorphism between the sequential inverse limit of the constant inverse sequence
`Topology.InverseSeq.const X` on a topological space `X` and `X` itself. -/
def homeomorphConst (X : Type u) [TopologicalSpace X] :
    InverseLimit (InverseSeq.const X) ≃ₜ X where
  toEquiv := equivConst X
  continuous_toFun := continuous_proj 0
  continuous_invFun := (continuous_pi fun _ ↦ continuous_id).subtype_mk _

/-- Definitional unfolding of `Topology.InverseLimit.homeomorphConst`. -/
lemma homeomorphConst_def (X : Type u) [TopologicalSpace X] :
    homeomorphConst X =
      { toEquiv := equivConst X
        continuous_toFun := continuous_proj 0
        continuous_invFun := (continuous_pi fun _ ↦ continuous_id).subtype_mk _ } := rfl

@[simp, grind =]
lemma homeomorphConst_apply (X : Type u) [TopologicalSpace X]
    (x : InverseLimit (InverseSeq.const X)) :
    homeomorphConst X x = x 0 := rfl

@[simp, grind =]
lemma homeomorphConst_symm_apply (X : Type u) [TopologicalSpace X] (a : X) (n : ℕ) :
    (homeomorphConst X).symm a n = a := rfl

end Const

section CompactHausdorff

variable {C : InverseSeq.{u}}

/-- The sequential inverse limit of a sequence of Hausdorff spaces is Hausdorff. -/
instance instT2Space [∀ n, TopologicalSpace (C.obj n)] [∀ n, T2Space (C.obj n)] :
    T2Space (InverseLimit C) :=
  inferInstanceAs (T2Space { x : ∀ n : ℕ, C.obj n // ∀ n, C.bond n (x (n + 1)) = x n })

/-- In a continuous inverse sequence of Hausdorff spaces, the set of coherent threads is closed in
the product space $\prod_{n \in \mathbb{N}} C_n$. -/
lemma isClosed_setOf_forall_bond_eq [∀ n, TopologicalSpace (C.obj n)] [∀ n, T2Space (C.obj n)]
    (hC : ∀ n, Continuous (C.bond n)) :
    IsClosed { x : ∀ n : ℕ, C.obj n | ∀ n : ℕ, C.bond n (x (n + 1)) = x n } := by
  have heq : { x : ∀ n : ℕ, C.obj n | ∀ n : ℕ, C.bond n (x (n + 1)) = x n } =
      ⋂ n : ℕ, { x : ∀ n : ℕ, C.obj n | C.bond n (x (n + 1)) = x n } := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
  rw [heq]
  exact isClosed_iInter fun n ↦
    isClosed_eq ((hC n).comp (continuous_apply (n + 1))) (continuous_apply n)

/-- The sequential inverse limit of a continuous inverse sequence of compact Hausdorff spaces is
compact. -/
theorem compactSpace_of_compact_t2 [∀ n, TopologicalSpace (C.obj n)]
    [∀ n, CompactSpace (C.obj n)] [∀ n, T2Space (C.obj n)]
    (hC : ∀ n, Continuous (C.bond n)) : CompactSpace (InverseLimit C) :=
  isCompact_iff_compactSpace.mp (isClosed_setOf_forall_bond_eq hC).isCompact

/-- The sequential inverse limit of a continuous inverse sequence of nonempty compact Hausdorff
spaces is nonempty. -/
theorem nonempty_of_compact_t2 [∀ n, TopologicalSpace (C.obj n)]
    [∀ n, CompactSpace (C.obj n)] [∀ n, T2Space (C.obj n)] [∀ n, Nonempty (C.obj n)]
    (hC : ∀ n, Continuous (C.bond n)) : Nonempty (InverseLimit C) := by
  obtain ⟨x, hx⟩ := TauCeti.exists_forall_map_succ_eq_of_compact_t2 C.bond hC
  exact ⟨⟨x, hx⟩⟩

/-- Kőnig's lemma for `Topology.InverseLimit`: the sequential inverse limit of an inverse sequence
of nonempty finite types is nonempty. -/
theorem nonempty_of_finite [∀ n, Finite (C.obj n)] [∀ n, Nonempty (C.obj n)] :
    Nonempty (InverseLimit C) := by
  obtain ⟨x, hx⟩ := TauCeti.exists_forall_map_succ_eq_of_finite C.bond
  exact ⟨⟨x, hx⟩⟩

end CompactHausdorff

end InverseLimit

end Topology
