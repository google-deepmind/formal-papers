module

public import PaperLib.Algebra.LeftBrace.YangBaxter
public import PaperLib.Algebra.Quandle.Basic
public import Mathlib.Order.Lattice

import PaperLib.Algebra.YangBaxter.StrongSemilatticeExt

/-!
# Płonka Sums of Shelves and Strong Semilattices of Yang--Baxter Solutions

This module formalizes Płonka sums of left shelves over meet-semilattices, the three-equation
component characterization for set-theoretic solutions of the braid (Yang--Baxter) equation, and
strong semilattices of set-theoretic Yang--Baxter solutions, together with nontrivial witnesses
whose left multiplications or solution maps fail to be bijective.

## Main declarations

- `Shelf.leftMul`, `Shelf.leftMul_def`, `Shelf.leftMul_apply`, `Shelf.leftMul_comp_leftMul`: left
  multiplication operators on a shelf and left self-distributivity in operator form.
- `Shelf.PlonkaBundle`, `Shelf.PlonkaBundle.const`, `Shelf.PlonkaSum`, `Shelf.PlonkaSum.instShelf`,
  `Shelf.PlonkaSum.proj`, `Shelf.PlonkaSum.proj_act`, `Shelf.PlonkaSum.fiberHom`,
  `Shelf.PlonkaSum.fiberHom_injective`, `Shelf.exists_nontrivial_plonkaSum_not_bijective_leftMul`:
  functorial bundles of shelf homomorphisms over a meet-semilattice, Płonka sums of shelves, index
  projection, canonical fiber shelf embeddings, and a nontrivial Płonka sum with non-bijective left
  multiplication.
- `YangBaxter.isYBESolution_iff_y1_y2_y3`: three-equation characterization `(Y1)`, `(Y2)`, `(Y3)`
  of set-theoretic Yang--Baxter solutions in terms of `ybeLeft` and `ybeRight`.
- `YangBaxter.StrongSemilatticeSolBundle`, `YangBaxter.StrongSemilatticeSolBundle.const`,
  `YangBaxter.StrongSemilatticeSol`, `YangBaxter.StrongSemilatticeSol.sol`,
  `YangBaxter.StrongSemilatticeSol.ybeLeft_sol`, `YangBaxter.StrongSemilatticeSol.ybeRight_sol`,
  `YangBaxter.StrongSemilatticeSol.fiberMap`, `YangBaxter.StrongSemilatticeSol.isYBESolution`,
  `YangBaxter.exists_nontrivial_strongSemilatticeSol_not_bijective`: strong semilattices of
  set-theoretic Yang--Baxter solutions over a meet-semilattice, verification of the Yang--Baxter
  equation on the total space, and a nontrivial non-bijective strong-semilattice solution witness.

## References

* Marzia Mazzotta, Paola Stefanelli, Magdalena Wiertel, *Quasi racks, quasi bijective and quasi
  non-degenerate set-theoretic solutions of the Yang-Baxter equation*, arXiv:2512.04215 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open scoped Quandles

/-! ### 1. Left Multiplication and Płonka Sums of Shelves -/

namespace Shelf

section LeftMul
variable {X : Type*} [Shelf X]

/-- Left multiplication map $L_x : X \to X$, $y \mapsto x \triangleright y$, of a shelf $X$. -/
@[expose] def leftMul (x : X) : X → X := Shelf.act x

lemma leftMul_def (x : X) : leftMul x = Shelf.act x := rfl

@[simp, grind =]
lemma leftMul_apply (x y : X) : leftMul x y = x ◃ y := rfl

/-- Left self-distributivity in operator form:
$L_x \circ L_y = L_{x \triangleright y} \circ L_x$. -/
theorem leftMul_comp_leftMul (x y : X) :
    leftMul x ∘ leftMul y = leftMul (x ◃ y) ∘ leftMul x :=
  funext fun _ ↦ Shelf.self_distrib

end LeftMul

/-- A functorial system of shelf homomorphisms $\phi_{\alpha,\beta} : X_\alpha \to_\triangleright
X_\beta$ ($\beta \le \alpha$) over a meet-semilattice $Y$, defining a Płonka sum of shelves. -/
structure PlonkaBundle (Y : Type*) [SemilatticeInf Y] (X : Y → Type*) [∀ α, Shelf (X α)] where
  /-- Connecting shelf homomorphism $\phi_{\alpha,\beta} : X_\alpha \to_\triangleright X_\beta$. -/
  map : ∀ ⦃α β : Y⦄, β ≤ α → (X α →◃ X β)
  /-- Identity law $\phi_{\alpha,\alpha}(x) = x$. -/
  map_refl : ∀ (α : Y) (x : X α), map le_rfl x = x
  /-- Functoriality $\phi_{\beta,\gamma}(\phi_{\alpha,\beta}(x)) = \phi_{\alpha,\gamma}(x)$. -/
  map_comp : ∀ ⦃α β γ : Y⦄ (h₁ : β ≤ α) (h₂ : γ ≤ β) (x : X α),
    map h₂ (map h₁ x) = map (h₂.trans h₁) x

attribute [simp, grind =] PlonkaBundle.map_refl PlonkaBundle.map_comp

namespace PlonkaBundle

/-- Constant Płonka bundle over $Y$ with fixed shelf fiber $S$ and identity connecting maps. -/
@[expose] def const (Y S : Type*) [SemilatticeInf Y] [Shelf S] : PlonkaBundle Y (fun _ ↦ S) where
  map _ _ _ := ShelfHom.id S
  map_refl _ _ := rfl
  map_comp _ _ _ _ _ _ := rfl

@[simp, grind =]
lemma const_map_apply {Y S : Type*} [SemilatticeInf Y] [Shelf S] {α β : Y} (h : β ≤ α) (x : S) :
    (const Y S).map h x = x := rfl

end PlonkaBundle

/-- The Płonka sum $\bigsqcup_{\alpha \in Y} X_\alpha$ of a `Shelf.PlonkaBundle`. -/
@[ext] structure PlonkaSum {Y : Type*} [SemilatticeInf Y] {X : Y → Type*} [∀ α, Shelf (X α)]
    (B : PlonkaBundle Y X) where
  /-- The semilattice index $\alpha \in Y$. -/
  idx : Y
  /-- The fiber element in $X_\alpha$. -/
  val : X idx

namespace PlonkaSum

private lemma act_heq {Y : Type*} {X : Y → Type*} [∀ α, Shelf (X α)]
    {α β : Y} (h : α = β) {a₁ a₂ : X α} {b₁ b₂ : X β}
    (h₁ : HEq a₁ b₁) (h₂ : HEq a₂ b₂) : HEq (a₁ ◃ a₂) (b₁ ◃ b₂) := by
  subst h; cases h₁; cases h₂; rfl

section ShelfStructure
variable {Y : Type*} [SemilatticeInf Y] {X : Y → Type*} [∀ α, Shelf (X α)]
variable {B : PlonkaBundle Y X}

private lemma map_heq {α β γ : Y} (h₁ : β ≤ α) (h₂ : γ ≤ α) (h : β = γ) (x : X α) :
    HEq (B.map h₁ x) (B.map h₂ x) := by subst h; rfl

/-- Same-fiber elements of `Shelf.PlonkaSum B` are equal iff their fiber values coincide. -/
theorem mk_inj_iff {α : Y} {a b : X α} :
    (⟨α, a⟩ : PlonkaSum B) = ⟨α, b⟩ ↔ a = b :=
  ⟨fun h ↦ by injection h, fun h ↦ congrArg (mk α) h⟩

/-- Left shelf structure on the Płonka sum `Shelf.PlonkaSum B`. -/
instance instShelf : Shelf (PlonkaSum B) where
  act a b := ⟨a.idx ⊓ b.idx, B.map inf_le_left a.val ◃ B.map inf_le_right b.val⟩
  self_distrib {a b c} := by
    have hidx : a.idx ⊓ (b.idx ⊓ c.idx) = (a.idx ⊓ b.idx) ⊓ (a.idx ⊓ c.idx) := by
      refine le_antisymm ?_ ?_
      · exact le_inf (le_inf inf_le_left (inf_le_right.trans inf_le_left))
          (le_inf inf_le_left (inf_le_right.trans inf_le_right))
      · exact le_inf (inf_le_left.trans inf_le_left)
          (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right))
    refine PlonkaSum.ext hidx ?_
    change HEq
      (B.map inf_le_left a.val ◃
        B.map inf_le_right (B.map inf_le_left b.val ◃ B.map inf_le_right c.val))
      (B.map inf_le_left (B.map inf_le_left a.val ◃ B.map inf_le_right b.val) ◃
        B.map inf_le_right (B.map inf_le_left a.val ◃ B.map inf_le_right c.val))
    simp only [ShelfHom.map_act, B.map_comp]
    rw [Shelf.self_distrib]
    exact act_heq hidx
      (act_heq hidx (map_heq _ _ hidx a.val) (map_heq _ _ hidx b.val))
      (act_heq hidx (map_heq _ _ hidx a.val) (map_heq _ _ hidx c.val))

@[simp, grind =]
lemma act_idx (a b : PlonkaSum B) : (a ◃ b).idx = a.idx ⊓ b.idx := rfl

@[simp, grind =]
lemma act_val (a b : PlonkaSum B) :
    (a ◃ b).val = B.map inf_le_left a.val ◃ B.map inf_le_right b.val := rfl

/-- Shelf action in `Shelf.PlonkaSum B` when $\beta \le \alpha$. -/
theorem act_of_le {α β : Y} (h : β ≤ α) (x : X α) (y : X β) :
    (⟨α, x⟩ : PlonkaSum B) ◃ ⟨β, y⟩ = ⟨β, B.map h x ◃ y⟩ := by
  have hidx : α ⊓ β = β := inf_eq_right.mpr h
  refine PlonkaSum.ext hidx ?_
  have hy : HEq (B.map (inf_le_right (a := α) (b := β)) y) y := by
    simpa only [B.map_refl] using map_heq (B := B) (inf_le_right (a := α) (b := β)) le_rfl hidx y
  exact act_heq hidx (map_heq (inf_le_left (a := α) (b := β)) h hidx x) hy

/-- Shelf action in `Shelf.PlonkaSum B` when $\alpha \le \beta$. -/
theorem act_of_ge {α β : Y} (h : α ≤ β) (x : X α) (y : X β) :
    (⟨α, x⟩ : PlonkaSum B) ◃ ⟨β, y⟩ = ⟨α, x ◃ B.map h y⟩ := by
  have hidx : α ⊓ β = α := inf_eq_left.mpr h
  refine PlonkaSum.ext hidx ?_
  have hx : HEq (B.map (inf_le_left (a := α) (b := β)) x) x := by
    simpa only [B.map_refl] using map_heq (B := B) (inf_le_left (a := α) (b := β)) le_rfl hidx x
  exact act_heq hidx hx (map_heq (inf_le_right (a := α) (b := β)) h hidx y)

/-- Shelf action on two elements in the same fiber of `Shelf.PlonkaSum B`. -/
@[simp, grind =]
theorem mk_act_mk {α : Y} (x y : X α) :
    (⟨α, x⟩ : PlonkaSum B) ◃ ⟨α, y⟩ = ⟨α, x ◃ y⟩ := by
  simpa only [B.map_refl] using act_of_le (B := B) le_rfl x y

/-- Index projection $\mathrm{proj} : \bigsqcup_{\alpha \in Y} X_\alpha \to Y$ sending each element
of a Płonka sum to its semilattice index. -/
@[expose] def proj : PlonkaSum B → Y := PlonkaSum.idx

lemma proj_def : (proj : PlonkaSum B → Y) = PlonkaSum.idx := rfl

lemma proj_apply (a : PlonkaSum B) : proj a = a.idx := rfl

/-- The index projection carries the shelf operation to the semilattice meet:
`(a ◃ b).idx = a.idx ⊓ b.idx`. -/
@[simp, grind =]
lemma proj_act (a b : PlonkaSum B) : proj (a ◃ b) = proj a ⊓ proj b := rfl

/-- Canonical shelf homomorphism $X_\alpha \to_\triangleright \bigsqcup_{\beta \in Y} X_\beta$
embedding the $\alpha$-fiber into `Shelf.PlonkaSum B`. -/
@[expose] def fiberHom (B : PlonkaBundle Y X) (α : Y) : X α →◃ PlonkaSum B where
  toFun x := ⟨α, x⟩
  map_act' {x y} := (mk_act_mk x y).symm

lemma fiberHom_def (B : PlonkaBundle Y X) (α : Y) :
    fiberHom B α = ⟨fun x ↦ ⟨α, x⟩, fun {x y} ↦ (mk_act_mk x y).symm⟩ := rfl

@[simp, grind =]
lemma fiberHom_apply (B : PlonkaBundle Y X) (α : Y) (x : X α) :
    fiberHom B α x = ⟨α, x⟩ := rfl

/-- The canonical fiber shelf homomorphism `Shelf.PlonkaSum.fiberHom B α` is injective. -/
theorem fiberHom_injective (B : PlonkaBundle Y X) (α : Y) :
    Function.Injective (fiberHom B α) :=
  fun _ _ h ↦ mk_inj_iff.mp h

end ShelfStructure

end PlonkaSum

section PlonkaWitness

private def dihedralTrivialFiber : Bool → Type
  | true => Quandle.Dihedral 3
  | false => Shelf.Trivial Unit

private instance instShelfDihedralTrivialFiber : ∀ b : Bool, Shelf (dihedralTrivialFiber b)
  | true => inferInstanceAs (Shelf (Quandle.Dihedral 3))
  | false => inferInstanceAs (Shelf (Shelf.Trivial Unit))

private def dihedralTrivialBundle : PlonkaBundle Bool dihedralTrivialFiber where
  map {α β} h := match α, β, h with
    | true, true, _ => ShelfHom.id (Quandle.Dihedral 3)
    | false, false, _ => ShelfHom.id (Shelf.Trivial Unit)
    | true, false, _ => ⟨fun _ ↦ Shelf.Trivial.ofVal (), rfl⟩
  map_refl α _ := by cases α <;> rfl
  map_comp {α β γ} _ h₂ _ := by
    cases α <;> cases β <;> cases γ <;>
      first | rfl | exact absurd (h₂ rfl) Bool.noConfusion

/-- There exists a nontrivial Płonka sum of shelves (collapsing `Quandle.Dihedral 3` over `true` to
`Shelf.Trivial Unit` over `false` on `Bool`) in which left multiplication is not bijective. -/
theorem exists_nontrivial_plonkaSum_not_bijective_leftMul :
    ∃ (Y : Type) (_ : SemilatticeInf Y) (X : Y → Type) (_ : ∀ α, Shelf (X α))
      (B : PlonkaBundle Y X),
      Nontrivial (PlonkaSum B) ∧ ∃ a : PlonkaSum B, ¬ Function.Bijective (leftMul a) := by
  refine ⟨Bool, inferInstance, dihedralTrivialFiber, inferInstance, dihedralTrivialBundle, ?_, ?_⟩
  · refine ⟨⟨⟨true, Quandle.Dihedral.ofZMod 0⟩, ⟨false, Shelf.Trivial.ofVal ()⟩, fun h ↦ ?_⟩⟩
    exact Bool.noConfusion (congrArg PlonkaSum.idx h)
  · refine ⟨⟨false, Shelf.Trivial.ofVal ()⟩, fun hbij ↦ ?_⟩
    have hact :
        leftMul (⟨false, Shelf.Trivial.ofVal ()⟩ : PlonkaSum dihedralTrivialBundle)
          ⟨true, Quandle.Dihedral.ofZMod 0⟩ =
        leftMul ⟨false, Shelf.Trivial.ofVal ()⟩ ⟨true, Quandle.Dihedral.ofZMod 1⟩ := rfl
    have hEq := hbij.1 hact
    have hval : Quandle.Dihedral.ofZMod (n := 3) 0 = Quandle.Dihedral.ofZMod 1 := by
      injection hEq with _ hheq
    have h01 : (0 : ZMod 3) = 1 := by
      simpa only [Quandle.Dihedral.toZMod_ofZMod] using
        congrArg Quandle.Dihedral.toZMod hval
    revert h01; decide

end PlonkaWitness

end Shelf

/-! ### 2. Three-Equation YBE Characterization and Left/Right Non-Degeneracy -/

namespace YangBaxter

section ThreeEqAndNondegeneracy
variable {X : Type*}

/-- Three-equation characterization `(Y1)`, `(Y2)`, `(Y3)` of set-theoretic solutions of the
Yang--Baxter (braid) equation in terms of `ybeLeft` ($\lambda$) and `ybeRight` ($\rho$). -/
theorem isYBESolution_iff_y1_y2_y3 (r : X × X → X × X) :
    IsYBESolution r ↔
      (∀ x y z : X,
        ybeLeft r x (ybeLeft r y z) =
          ybeLeft r (ybeLeft r x y) (ybeLeft r (ybeRight r y x) z)) ∧
      (∀ x y z : X,
        ybeLeft r (ybeRight r (ybeLeft r y z) x) (ybeRight r z y) =
          ybeRight r (ybeLeft r (ybeRight r y x) z) (ybeLeft r x y)) ∧
      (∀ x y z : X,
        ybeRight r z (ybeRight r y x) =
          ybeRight r (ybeRight r z y) (ybeRight r (ybeLeft r y z) x)) := by
  rw [isYBESolution_iff_forall]
  constructor
  · intro h
    refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩ <;>
      have hx := h x y z <;>
      simp only [map12_apply, map23_apply, Prod.mk.injEq] at hx
    · exact hx.1.symm
    · exact hx.2.1.symm
    · exact hx.2.2
  · rintro ⟨h1, h2, h3⟩ x y z
    simp only [map12_apply, map23_apply, Prod.mk.injEq]
    exact ⟨(h1 x y z).symm, (h2 x y z).symm, h3 x y z⟩

end ThreeEqAndNondegeneracy

/-! ### 3. Strong Semilattices of Set-Theoretic Yang--Baxter Solutions -/

/-- Functorial bundle of set-theoretic YBE solutions $(X_\alpha, r_\alpha)$ over a meet-semilattice
$Y$, with connecting solution homomorphisms $\phi_{\alpha,\beta} : X_\alpha \to X_\beta$
($\beta \le \alpha$). -/
structure StrongSemilatticeSolBundle (Y : Type*) [SemilatticeInf Y] (X : Y → Type*)
    (r : ∀ α : Y, X α × X α → X α × X α) where
  /-- Each fiber map $r_\alpha$ is a set-theoretic YBE solution. -/
  isSol : ∀ α : Y, IsYBESolution (r α)
  /-- Connecting map $\phi_{\alpha,\beta} : X_\alpha \to X_\beta$ for $\beta \le \alpha$. -/
  map : ∀ ⦃α β : Y⦄, β ≤ α → X α → X β
  /-- Each connecting map is a homomorphism of YBE solutions. -/
  map_sol : ∀ ⦃α β : Y⦄ (h : β ≤ α) (x y : X α),
    r β (map h x, map h y) = (map h (r α (x, y)).1, map h (r α (x, y)).2)
  /-- Identity law $\phi_{\alpha,\alpha}(x) = x$. -/
  map_refl : ∀ (α : Y) (x : X α), map le_rfl x = x
  /-- Functoriality $\phi_{\beta,\gamma}(\phi_{\alpha,\beta}(x)) = \phi_{\alpha,\gamma}(x)$. -/
  map_comp : ∀ ⦃α β γ : Y⦄ (h₁ : β ≤ α) (h₂ : γ ≤ β) (x : X α),
    map h₂ (map h₁ x) = map (h₂.trans h₁) x

attribute [simp, grind =] StrongSemilatticeSolBundle.map_refl StrongSemilatticeSolBundle.map_comp

namespace StrongSemilatticeSolBundle

/-- Constant strong semilattice bundle of YBE solutions over $Y$ with fixed solution $(X, r_0)$ and
identity connecting maps. -/
@[expose] def const (Y : Type*) [SemilatticeInf Y] {X : Type*} {r₀ : X × X → X × X}
    (hr₀ : IsYBESolution r₀) : StrongSemilatticeSolBundle Y (fun _ ↦ X) (fun _ ↦ r₀) where
  isSol _ := hr₀
  map _ _ _ := id
  map_sol _ _ _ _ _ := Prod.eta _
  map_refl _ _ := rfl
  map_comp _ _ _ _ _ _ := rfl

@[simp, grind =]
lemma const_map_apply {Y : Type*} [SemilatticeInf Y] {X : Type*} {r₀ : X × X → X × X}
    (hr₀ : IsYBESolution r₀) {α β : Y} (h : β ≤ α) (x : X) :
    (const Y hr₀).map h x = x := rfl

private def toSolutionBundle {Y : Type*} [SemilatticeInf Y] {X : Y → Type*}
    {r : ∀ α : Y, X α × X α → X α × X α} (B : StrongSemilatticeSolBundle Y X r) :
    SolutionBundle Y X r where
  map := B.map
  map_refl := B.map_refl
  map_comp := B.map_comp
  isSolHom _ _ h x y := B.map_sol h x y

end StrongSemilatticeSolBundle

/-- Total space of a strong semilattice of set-theoretic YBE solutions. -/
@[ext] structure StrongSemilatticeSol {Y : Type*} [SemilatticeInf Y] {X : Y → Type*}
    {r : ∀ α : Y, X α × X α → X α × X α} (B : StrongSemilatticeSolBundle Y X r) where
  /-- The semilattice index $\alpha \in Y$. -/
  idx : Y
  /-- The fiber element in $X_\alpha$. -/
  val : X idx

namespace StrongSemilatticeSol

section SolStructure
variable {Y : Type*} [SemilatticeInf Y] {X : Y → Type*}
variable {r : ∀ α : Y, X α × X α → X α × X α}
variable {B : StrongSemilatticeSolBundle Y X r}

/-- Same-fiber elements of `StrongSemilatticeSol B` are equal iff their fiber values coincide. -/
theorem mk_inj_iff {α : Y} {x y : X α} :
    (⟨α, x⟩ : StrongSemilatticeSol B) = ⟨α, y⟩ ↔ x = y :=
  ⟨fun h ↦ by injection h, fun h ↦ congrArg (mk α) h⟩

/-- Index projection sending an element of `StrongSemilatticeSol B` to its semilattice index. -/
@[expose] def proj : StrongSemilatticeSol B → Y := StrongSemilatticeSol.idx

lemma proj_def : (proj : StrongSemilatticeSol B → Y) = StrongSemilatticeSol.idx := rfl

@[simp, grind =]
lemma proj_apply (a : StrongSemilatticeSol B) : proj a = a.idx := rfl

/-- The strong semilattice solution map on `StrongSemilatticeSol B × StrongSemilatticeSol B`. -/
@[expose] def sol (B : StrongSemilatticeSolBundle Y X r)
    (p : StrongSemilatticeSol B × StrongSemilatticeSol B) :
    StrongSemilatticeSol B × StrongSemilatticeSol B :=
  let γ := p.1.idx ⊓ p.2.idx
  let u := r γ (B.map inf_le_left p.1.val, B.map inf_le_right p.2.val)
  (⟨γ, u.1⟩, ⟨γ, u.2⟩)

lemma sol_def (B : StrongSemilatticeSolBundle Y X r)
    (p : StrongSemilatticeSol B × StrongSemilatticeSol B) :
    sol B p =
      (⟨p.1.idx ⊓ p.2.idx, (r (p.1.idx ⊓ p.2.idx)
          (B.map inf_le_left p.1.val, B.map inf_le_right p.2.val)).1⟩,
       ⟨p.1.idx ⊓ p.2.idx, (r (p.1.idx ⊓ p.2.idx)
          (B.map inf_le_left p.1.val, B.map inf_le_right p.2.val)).2⟩) := rfl

@[simp, grind =]
lemma sol_apply (a b : StrongSemilatticeSol B) :
    sol B (a, b) =
      (⟨a.idx ⊓ b.idx, (r (a.idx ⊓ b.idx)
          (B.map inf_le_left a.val, B.map inf_le_right b.val)).1⟩,
       ⟨a.idx ⊓ b.idx, (r (a.idx ⊓ b.idx)
          (B.map inf_le_left a.val, B.map inf_le_right b.val)).2⟩) := rfl

/-- Left component map $\lambda_a(b)$ of `StrongSemilatticeSol.sol B`. -/
@[simp, grind =]
theorem ybeLeft_sol (a b : StrongSemilatticeSol B) :
    ybeLeft (sol B) a b =
      ⟨a.idx ⊓ b.idx,
        ybeLeft (r (a.idx ⊓ b.idx)) (B.map inf_le_left a.val) (B.map inf_le_right b.val)⟩ := rfl

/-- Right component map $\rho_b(a)$ of `StrongSemilatticeSol.sol B`. -/
@[simp, grind =]
theorem ybeRight_sol (b a : StrongSemilatticeSol B) :
    ybeRight (sol B) b a =
      ⟨a.idx ⊓ b.idx,
        ybeRight (r (a.idx ⊓ b.idx)) (B.map inf_le_right b.val) (B.map inf_le_left a.val)⟩ := rfl

/-- Canonical embedding $x \mapsto \langle \alpha, x \rangle$ of the $\alpha$-fiber into
`StrongSemilatticeSol B`. -/
@[expose] def fiberMap (B : StrongSemilatticeSolBundle Y X r) (α : Y) (x : X α) :
    StrongSemilatticeSol B :=
  ⟨α, x⟩

@[simp, grind =]
lemma fiberMap_apply (B : StrongSemilatticeSolBundle Y X r) (α : Y) (x : X α) :
    fiberMap B α x = ⟨α, x⟩ := rfl

/-- The canonical fiber map `StrongSemilatticeSol.fiberMap B α` is injective. -/
theorem fiberMap_injective (B : StrongSemilatticeSolBundle Y X r) (α : Y) :
    Function.Injective (fiberMap B α) :=
  fun _ _ h ↦ mk_inj_iff.mp h

private def toSigmaEquiv (B : StrongSemilatticeSolBundle Y X r) :
    SolEquiv (sol B) (StrongSemilatticeSolution B.toSolutionBundle) where
  toFun a := ⟨a.idx, a.val⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_sol _ _ := rfl

/-- Each fiber map `StrongSemilatticeSol.fiberMap B α` intertwines $r_\alpha$ and
`StrongSemilatticeSol.sol B`. -/
theorem fiberMap_sol (B : StrongSemilatticeSolBundle Y X r) (α : Y) (x y : X α) :
    sol B (fiberMap B α x, fiberMap B α y) =
      (fiberMap B α (r α (x, y)).1, fiberMap B α (r α (x, y)).2) := by
  have h := StrongSemilatticeSolution.mk_same B.toSolutionBundle x y
  exact Prod.ext
    (congr_arg (fun q ↦ (⟨q.1.1, q.1.2⟩ : StrongSemilatticeSol B)) h)
    (congr_arg (fun q ↦ (⟨q.2.1, q.2.2⟩ : StrongSemilatticeSol B)) h)

/-- Every strong semilattice of set-theoretic YBE solutions is a set-theoretic YBE solution. -/
theorem isYBESolution (B : StrongSemilatticeSolBundle Y X r) : IsYBESolution (sol B) :=
  (toSigmaEquiv B).isYBESolution_iff.mpr
    (StrongSemilatticeSolution.isYBESolution B.toSolutionBundle B.isSol)

end SolStructure

end StrongSemilatticeSol

section StrongSemilatticeWitness

private def swapCollapseFiber : Bool → Type
  | true => Bool
  | false => Unit

private def swapCollapseFiberSol : ∀ α : Bool, swapCollapseFiber α × swapCollapseFiber α →
    swapCollapseFiber α × swapCollapseFiber α
  | true => Prod.swap
  | false => Prod.swap

private def swapCollapseBundle :
    StrongSemilatticeSolBundle Bool swapCollapseFiber swapCollapseFiberSol where
  isSol α := by cases α <;> exact isYBESolution_swap
  map {α β} h := match α, β, h with
    | true, true, _ => id
    | false, false, _ => id
    | true, false, _ => fun _ ↦ ()
  map_sol {α β} h _ _ := match α, β, h with
    | true, true, _ => rfl
    | false, false, _ => rfl
    | true, false, _ => rfl
  map_refl α _ := by cases α <;> rfl
  map_comp {α β γ} _ h₂ _ := by
    cases α <;> cases β <;> cases γ <;>
      first | rfl | exact absurd (h₂ rfl) Bool.noConfusion

/-- There exists a nontrivial strong semilattice of set-theoretic YBE solutions (collapsing
`Prod.swap` on `Bool` over `true` to `Prod.swap` on `Unit` over `false`) whose induced YBE solution
`StrongSemilatticeSol.sol B` is neither bijective nor left or right non-degenerate. -/
theorem exists_nontrivial_strongSemilatticeSol_not_bijective :
    ∃ (Y : Type) (_ : SemilatticeInf Y) (X : Y → Type) (r : ∀ α : Y, X α × X α → X α × X α)
      (B : StrongSemilatticeSolBundle Y X r),
      Nontrivial (StrongSemilatticeSol B) ∧
        IsYBESolution (StrongSemilatticeSol.sol B) ∧
        ¬ Function.Bijective (StrongSemilatticeSol.sol B) ∧
        ¬ (∀ x, Function.Bijective (ybeLeft (StrongSemilatticeSol.sol B) x)) ∧
        ¬ (∀ y, Function.Bijective (ybeRight (StrongSemilatticeSol.sol B) y)) := by
  refine ⟨Bool, inferInstance, swapCollapseFiber, swapCollapseFiberSol, swapCollapseBundle,
    ?_, StrongSemilatticeSol.isYBESolution swapCollapseBundle, ?_, ?_, ?_⟩
  · refine ⟨⟨⟨true, false⟩, ⟨false, ()⟩, fun h ↦ ?_⟩⟩
    exact Bool.noConfusion (congrArg StrongSemilatticeSol.idx h)
  · intro hbij
    have hsol :
        StrongSemilatticeSol.sol swapCollapseBundle (⟨false, ()⟩, ⟨true, false⟩) =
          StrongSemilatticeSol.sol swapCollapseBundle (⟨false, ()⟩, ⟨true, true⟩) := rfl
    have hEq := hbij.1 hsol
    have hpair : (⟨true, false⟩ : StrongSemilatticeSol swapCollapseBundle) = ⟨true, true⟩ :=
      (Prod.mk.inj hEq).2
    have hval : false = true := by injection hpair with _ hheq
    exact Bool.noConfusion hval
  · intro hL
    have hl :
        ybeLeft (StrongSemilatticeSol.sol swapCollapseBundle) ⟨false, ()⟩ ⟨true, false⟩ =
          ybeLeft (StrongSemilatticeSol.sol swapCollapseBundle) ⟨false, ()⟩ ⟨true, true⟩ := rfl
    have hEq := (hL ⟨false, ()⟩).1 hl
    have hval : false = true := by injection hEq with _ hheq
    exact Bool.noConfusion hval
  · intro hR
    have hr :
        ybeRight (StrongSemilatticeSol.sol swapCollapseBundle) ⟨false, ()⟩ ⟨true, false⟩ =
          ybeRight (StrongSemilatticeSol.sol swapCollapseBundle) ⟨false, ()⟩ ⟨true, true⟩ := rfl
    have hEq := (hR ⟨false, ()⟩).1 hr
    have hval : false = true := by injection hEq with _ hheq
    exact Bool.noConfusion hval

end StrongSemilatticeWitness

end YangBaxter
