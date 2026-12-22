module

public import PaperLib.Algebra.SkewBrace.Subbrace
public import PaperLib.GroupTheory.Finite.PiNilpotent

import TauCeti.GroupTheory.Commutator.Basic
import TauCeti.GroupTheory.Commutator.Map
import TauCeti.GroupTheory.Commutator.Product
import TauCeti.GroupTheory.Commutator.Subgroup

/-!
# Lateral, Socle, and Ascending Central Series of Skew Left Braces

This module develops relative and global left, right, additive commutator, and extended lateral
series, the socle, center, and ascending socle and central series, together with the extended
right-series adjunction and `[Nontrivial]` witnesses for skew left braces.

## Main declarations

- `SkewLeftBrace.leftSeries`, `SkewLeftBrace.rightSeries`, `SkewLeftBrace.addCommSubgroup`,
  `SkewLeftBrace.extLeftSeries`, `SkewLeftBrace.extRightSeries`.
- `SkewLeftBrace.leftPower`, `SkewLeftBrace.rightPower`, `SkewLeftBrace.IsLeftNilpotent`,
  `SkewLeftBrace.IsRightNilpotent`.
- `SkewLeftBrace.socle`, `SkewLeftBrace.center`, `SkewLeftBrace.IsAbelian`,
  `SkewLeftBrace.upperSocleSeries`, `SkewLeftBrace.upperCentralSeries`,
  `SkewLeftBrace.IsSocleNilpotent`, `SkewLeftBrace.IsCentrallyNilpotent`.
- `SkewLeftBrace.extRightSeries_succ_le_upperSocleSeries_iff`,
  `SkewLeftBrace.extRightSeries_le_upperSocleSeries_iff`,
  `SkewLeftBrace.extRightSeries_eq_bot_iff_subset_upperSocleSeries`,
  `SkewLeftBrace.isSocleNilpotent_iff_extRightSeries`.
- `SkewLeftBrace.exists_nontrivial_isAbelian`,
  `SkewLeftBrace.exists_nontrivial_isCentrallyNilpotent_not_isAbelian`.

## References

* Nishant, *Extensions and Well's type exact sequence of skew braces*, arXiv:2112.10343 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise commutatorElement

namespace SkewLeftBrace

open PaperLib
open PaperLib.SkewLeftBrace

/-! ### 1. Relative Left, Right, Additive Commutator, and Extended Lateral Series -/

section LateralSeries

variable {A B : Type*} [SkewLeftBrace A] [SkewLeftBrace B]

/-- The **relative left star series** $L^n(X, Y)$ of additive subgroups of $(A, +)$, defined by
$L^0(X, Y) = \langle Y \rangle_+$ and $L^{n+1}(X, Y) = X \ast L^n(X, Y)$. -/
def leftSeries (X Y : Set A) : ℕ → AddSubgroup A
  | 0 => AddSubgroup.closure Y
  | n + 1 => starSubgroup X (leftSeries X Y n : Set A)

/-- Definitional expansion of `SkewLeftBrace.leftSeries`. -/
theorem leftSeries_def (X Y : Set A) (n : ℕ) :
    leftSeries X Y n = Nat.rec (AddSubgroup.closure Y)
      (fun _ H ↦ starSubgroup X (H : Set A)) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun H : AddSubgroup A ↦ starSubgroup X (H : Set A)) ih

@[simp, grind =] theorem leftSeries_zero (X Y : Set A) :
    leftSeries X Y 0 = AddSubgroup.closure Y := rfl

@[simp, grind =] theorem leftSeries_succ (X Y : Set A) (n : ℕ) :
    leftSeries X Y (n + 1) = starSubgroup X (leftSeries X Y n : Set A) := rfl

/-- `SkewLeftBrace.leftSeries` is monotone in its first subset argument. -/
theorem leftSeries_mono_left {X₁ X₂ : Set A} (hX : X₁ ⊆ X₂) (Y : Set A) (n : ℕ) :
    leftSeries X₁ Y n ≤ leftSeries X₂ Y n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact starSubgroup_mono hX ih

/-- `SkewLeftBrace.leftSeries` is monotone in its second subset argument. -/
theorem leftSeries_mono_right (X : Set A) {Y₁ Y₂ : Set A} (hY : Y₁ ⊆ Y₂) (n : ℕ) :
    leftSeries X Y₁ n ≤ leftSeries X Y₂ n := by
  induction n with
  | zero => exact AddSubgroup.closure_mono hY
  | succ n ih => exact starSubgroup_mono Set.Subset.rfl ih

/-- Every `SkewLeftBraceHom` transports `SkewLeftBrace.leftSeries`. -/
theorem map_leftSeries (f : SkewLeftBraceHom A B) (X Y : Set A) (n : ℕ) :
    (leftSeries X Y n).map f.toAddMonoidHom = leftSeries (f '' X) (f '' Y) n := by
  induction n with
  | zero => exact f.toAddMonoidHom.map_closure Y
  | succ n ih =>
    rw [leftSeries_succ, leftSeries_succ, f.map_starSubgroup, ← ih]
    rfl

/-- Under a surjective `SkewLeftBraceHom`, `leftSeries Set.univ Y n` maps to
`leftSeries Set.univ (f '' Y) n`. -/
theorem map_leftSeries_univ {f : SkewLeftBraceHom A B} (hf : Function.Surjective f)
    (Y : Set A) (n : ℕ) :
    (leftSeries Set.univ Y n).map f.toAddMonoidHom = leftSeries Set.univ (f '' Y) n := by
  rw [map_leftSeries, Set.image_univ_of_surjective hf]

/-- The **relative right star series** $R^n(X, Y)$ of additive subgroups of $(A, +)$, defined by
$R^0(X, Y) = \langle X \rangle_+$ and $R^{n+1}(X, Y) = R^n(X, Y) \ast Y$. -/
def rightSeries (X Y : Set A) : ℕ → AddSubgroup A
  | 0 => AddSubgroup.closure X
  | n + 1 => starSubgroup (rightSeries X Y n : Set A) Y

/-- Definitional expansion of `SkewLeftBrace.rightSeries`. -/
theorem rightSeries_def (X Y : Set A) (n : ℕ) :
    rightSeries X Y n = Nat.rec (AddSubgroup.closure X)
      (fun _ H ↦ starSubgroup (H : Set A) Y) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun H : AddSubgroup A ↦ starSubgroup (H : Set A) Y) ih

@[simp, grind =] theorem rightSeries_zero (X Y : Set A) :
    rightSeries X Y 0 = AddSubgroup.closure X := rfl

@[simp, grind =] theorem rightSeries_succ (X Y : Set A) (n : ℕ) :
    rightSeries X Y (n + 1) = starSubgroup (rightSeries X Y n : Set A) Y := rfl

/-- `SkewLeftBrace.rightSeries` is monotone in its first subset argument. -/
theorem rightSeries_mono_left {X₁ X₂ : Set A} (hX : X₁ ⊆ X₂) (Y : Set A) (n : ℕ) :
    rightSeries X₁ Y n ≤ rightSeries X₂ Y n := by
  induction n with
  | zero => exact AddSubgroup.closure_mono hX
  | succ n ih => exact starSubgroup_mono ih Set.Subset.rfl

/-- `SkewLeftBrace.rightSeries` is monotone in its second subset argument. -/
theorem rightSeries_mono_right (X : Set A) {Y₁ Y₂ : Set A} (hY : Y₁ ⊆ Y₂) (n : ℕ) :
    rightSeries X Y₁ n ≤ rightSeries X Y₂ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact starSubgroup_mono ih hY

/-- Every `SkewLeftBraceHom` transports `SkewLeftBrace.rightSeries`. -/
theorem map_rightSeries (f : SkewLeftBraceHom A B) (X Y : Set A) (n : ℕ) :
    (rightSeries X Y n).map f.toAddMonoidHom = rightSeries (f '' X) (f '' Y) n := by
  induction n with
  | zero => exact f.toAddMonoidHom.map_closure X
  | succ n ih =>
    rw [rightSeries_succ, rightSeries_succ, f.map_starSubgroup, ← ih]
    rfl

/-- Under a surjective `SkewLeftBraceHom`, `rightSeries X Set.univ n` maps to
`rightSeries (f '' X) Set.univ n`. -/
theorem map_rightSeries_univ {f : SkewLeftBraceHom A B} (hf : Function.Surjective f)
    (X : Set A) (n : ℕ) :
    (rightSeries X Set.univ n).map f.toAddMonoidHom = rightSeries (f '' X) Set.univ n := by
  rw [map_rightSeries, Set.image_univ_of_surjective hf]

/-- The **additive commutator subgroup** $[X, Y]_+$ of two subsets $X, Y \subseteq A$, defined as
the commutator of their subgroup closures in `Multiplicative A` converted to an `AddSubgroup A`. -/
def addCommSubgroup {G : Type*} [AddGroup G] (X Y : Set G) : AddSubgroup G :=
  Subgroup.toAddSubgroup'
    ⁅Subgroup.closure (Multiplicative.toAdd ⁻¹' X),
      Subgroup.closure (Multiplicative.toAdd ⁻¹' Y)⁆

/-- Definitional expansion of `SkewLeftBrace.addCommSubgroup`. -/
theorem addCommSubgroup_def {G : Type*} [AddGroup G] (X Y : Set G) :
    addCommSubgroup X Y =
      Subgroup.toAddSubgroup'
        ⁅Subgroup.closure (Multiplicative.toAdd ⁻¹' X),
          Subgroup.closure (Multiplicative.toAdd ⁻¹' Y)⁆ :=
  rfl

/-- Underlying `Multiplicative` subgroup of `addCommSubgroup X Y`. -/
@[simp, grind =]
theorem toSubgroup_addCommSubgroup {G : Type*} [AddGroup G] (X Y : Set G) :
    (addCommSubgroup X Y).toSubgroup =
      ⁅Subgroup.closure (Multiplicative.toAdd ⁻¹' X),
        Subgroup.closure (Multiplicative.toAdd ⁻¹' Y)⁆ :=
  rfl

/-- Every additive commutator $x + y - x - y$ with $x \in X$ and $y \in Y$ belongs to
`addCommSubgroup X Y`. -/
theorem addComm_mem_addCommSubgroup {G : Type*} [AddGroup G] {X Y : Set G} {x y : G}
    (hx : x ∈ X) (hy : y ∈ Y) :
    x + y - x - y ∈ addCommSubgroup X Y := by
  change Multiplicative.ofAdd (x + y - x - y) ∈
    ⁅Subgroup.closure (Multiplicative.toAdd ⁻¹' X),
      Subgroup.closure (Multiplicative.toAdd ⁻¹' Y)⁆
  have heq : Multiplicative.ofAdd (x + y - x - y) =
      ⁅Multiplicative.ofAdd x, Multiplicative.ofAdd y⁆ := by
    simp [commutatorElement_def, sub_eq_add_neg, ofAdd_add]
  rw [heq]
  exact Subgroup.commutator_mem_commutator (Subgroup.subset_closure hx) (Subgroup.subset_closure hy)

/-- Symmetry of `addCommSubgroup`: $[X, Y]_+ = [Y, X]_+$. -/
theorem addCommSubgroup_symm {G : Type*} [AddGroup G] (X Y : Set G) :
    addCommSubgroup X Y = addCommSubgroup Y X := by
  apply AddSubgroup.toSubgroup.injective
  exact Subgroup.commutator_comm _ _

/-- `addCommSubgroup` is monotone in both arguments. -/
theorem addCommSubgroup_mono {G : Type*} [AddGroup G] {X₁ X₂ Y₁ Y₂ : Set G}
    (hX : X₁ ⊆ X₂) (hY : Y₁ ⊆ Y₂) :
    addCommSubgroup X₁ Y₁ ≤ addCommSubgroup X₂ Y₂ :=
  Subgroup.toAddSubgroup'.monotone <|
    Subgroup.commutator_mono
      (Subgroup.closure_mono (Set.preimage_mono hX))
      (Subgroup.closure_mono (Set.preimage_mono hY))

@[simp, grind =] theorem addCommSubgroup_empty_left {G : Type*} [AddGroup G] (Y : Set G) :
    addCommSubgroup (∅ : Set G) Y = ⊥ := by
  apply AddSubgroup.toSubgroup.injective
  simp

@[simp, grind =] theorem addCommSubgroup_empty_right {G : Type*} [AddGroup G] (X : Set G) :
    addCommSubgroup X (∅ : Set G) = ⊥ := by
  rw [addCommSubgroup_symm, addCommSubgroup_empty_left]

/-- For an additively normal target subgroup $N \trianglelefteq (G, +)$, `[X, Y]_+ ≤ N` if and only
if $x + y - x - y \in N$ for all $x \in X$ and $y \in Y$. -/
@[simp, grind =]
theorem addCommSubgroup_le_iff {G : Type*} [AddGroup G] {X Y : Set G}
    {N : AddSubgroup G} [hN : N.Normal] :
    addCommSubgroup X Y ≤ N ↔ ∀ x ∈ X, ∀ y ∈ Y, x + y - x - y ∈ N := by
  have hN' : N.toSubgroup.Normal :=
    ⟨fun n hn g ↦ by
      change g.toAdd + n.toAdd + -g.toAdd ∈ N
      exact hN.conj_mem n.toAdd hn g.toAdd⟩
  constructor
  · intro h x hx y hy
    exact h (addComm_mem_addCommSubgroup hx hy)
  · intro h
    change ⁅Subgroup.closure (Multiplicative.toAdd ⁻¹' X),
        Subgroup.closure (Multiplicative.toAdd ⁻¹' Y)⁆ ≤ N.toSubgroup
    refine TauCeti.commutator_closure_closure_le
      Subgroup.le_normalizer_of_normal Subgroup.le_normalizer_of_normal fun x hx y hy ↦ ?_
    change (x * y * x⁻¹ * y⁻¹).toAdd ∈ N
    simpa [sub_eq_add_neg, add_assoc] using h x.toAdd hx y.toAdd hy

/-- When $X$ and $Y$ are underlying sets of additive subgroups $H, K \le (G, +)$, `[H, K]_+ ≤ L`
if and only if $x + y - x - y \in L$ for all $x \in H$ and $y \in K$. -/
theorem addCommSubgroup_coe_le_iff {G : Type*} [AddGroup G] (H K L : AddSubgroup G) :
    addCommSubgroup (H : Set G) (K : Set G) ≤ L ↔
      ∀ x ∈ H, ∀ y ∈ K, x + y - x - y ∈ L := by
  change ⁅Subgroup.closure (H.toSubgroup : Set (Multiplicative G)),
      Subgroup.closure (K.toSubgroup : Set (Multiplicative G))⁆ ≤ L.toSubgroup ↔ _
  rw [Subgroup.closure_eq, Subgroup.closure_eq, Subgroup.commutator_le]
  constructor
  · intro h x hx y hy
    have hm := h (Multiplicative.ofAdd x) hx (Multiplicative.ofAdd y) hy
    change (Multiplicative.ofAdd x * Multiplicative.ofAdd y *
      (Multiplicative.ofAdd x)⁻¹ * (Multiplicative.ofAdd y)⁻¹).toAdd ∈ L at hm
    simpa [sub_eq_add_neg, add_assoc] using hm
  · intro h x hx y hy
    change (x * y * x⁻¹ * y⁻¹).toAdd ∈ L
    simpa [sub_eq_add_neg, add_assoc] using h x.toAdd hx y.toAdd hy

/-- Additive normality of `[G, Y]_+` (`addCommSubgroup Set.univ Y`) in $(G, +)$. -/
instance instNormalAddCommSubgroupUnivLeft {G : Type*} [AddGroup G] (Y : Set G) :
    (addCommSubgroup (Set.univ : Set G) Y).Normal := by
  have htop : Subgroup.closure (Multiplicative.toAdd ⁻¹' (Set.univ : Set G)) = ⊤ := by
    rw [Set.preimage_univ, Subgroup.closure_univ]
  have hnorm : ⁅Subgroup.closure (Multiplicative.toAdd ⁻¹' (Set.univ : Set G)),
      Subgroup.closure (Multiplicative.toAdd ⁻¹' Y)⁆.Normal := by
    rw [htop]
    exact Subgroup.normalizer_eq_top_iff.mp
      (top_le_iff.mp (Subgroup.normalizer_commutator_ge_left ⊤ _))
  exact ⟨fun n hn g ↦ by
    have hm : Multiplicative.ofAdd (g + n + -g) ∈
        ⁅Subgroup.closure (Multiplicative.toAdd ⁻¹' (Set.univ : Set G)),
          Subgroup.closure (Multiplicative.toAdd ⁻¹' Y)⁆ := by
      simpa [ofAdd_add] using
        hnorm.conj_mem (Multiplicative.ofAdd n) hn (Multiplicative.ofAdd g)
    exact hm⟩

/-- Additive normality of `[X, G]_+` (`addCommSubgroup X Set.univ`) in $(G, +)$. -/
instance instNormalAddCommSubgroupUnivRight {G : Type*} [AddGroup G] (X : Set G) :
    (addCommSubgroup X (Set.univ : Set G)).Normal := by
  rw [addCommSubgroup_symm]
  infer_instance

/-- Additive group homomorphisms transport `addCommSubgroup`:
$f([X, Y]_+) = [f(X), f(Y)]_+$. -/
theorem map_addCommSubgroup {G₁ G₂ : Type*} [AddGroup G₁] [AddGroup G₂]
    (f : G₁ →+ G₂) (X Y : Set G₁) :
    (addCommSubgroup X Y).map f = addCommSubgroup (f '' X) (f '' Y) := by
  let fm : Multiplicative G₁ →* Multiplicative G₂ :=
    { toFun := fun x ↦ Multiplicative.ofAdd (f x.toAdd)
      map_one' := by change Multiplicative.ofAdd (f 0) = 1; rw [map_zero]; rfl
      map_mul' := fun x y ↦ by
        change Multiplicative.ofAdd (f (x.toAdd + y.toAdd)) = _
        rw [map_add, ofAdd_add] }
  have hmap_sub : ∀ H : Subgroup (Multiplicative G₁),
      (Subgroup.toAddSubgroup' H).map f = Subgroup.toAddSubgroup' (H.map fm) := by
    intro H
    ext z
    simp only [AddSubgroup.mem_map, Subgroup.mem_toAddSubgroup', Subgroup.mem_map]
    exact ⟨fun ⟨x, hx, hfx⟩ ↦ ⟨Multiplicative.ofAdd x, hx, hfx ▸ rfl⟩,
      fun ⟨x, hx, hfx⟩ ↦ ⟨x.toAdd, hx, congrArg Multiplicative.toAdd hfx⟩⟩
  have himg : ∀ S : Set G₁, fm '' (Multiplicative.toAdd ⁻¹' S) =
      Multiplicative.toAdd ⁻¹' (f '' S) := by
    intro S
    ext z
    simp only [Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨x, hx, hfx⟩ ↦ ⟨x.toAdd, hx, congrArg Multiplicative.toAdd hfx⟩,
      fun ⟨x, hx, hfx⟩ ↦ ⟨Multiplicative.ofAdd x, hx, hfx ▸ rfl⟩⟩
  rw [addCommSubgroup_def, hmap_sub, Subgroup.map_commutator, fm.map_closure, fm.map_closure,
    himg, himg, ← addCommSubgroup_def]

/-- Skew left brace homomorphisms transport `addCommSubgroup`. -/
theorem _root_.SkewLeftBraceHom.map_addCommSubgroup (f : SkewLeftBraceHom A B) (X Y : Set A) :
    (addCommSubgroup X Y).map f.toAddMonoidHom = addCommSubgroup (f '' X) (f '' Y) :=
  SkewLeftBrace.map_addCommSubgroup f.toAddMonoidHom X Y

/-- The **extended relative left series** $L_s^n(X, Y)$ of additive subgroups of $(A, +)$, defined
by $L_s^0(X, Y) = \langle Y \rangle_+$ and
$L_s^{n+1}(X, Y) = (X \ast L_s^n(X, Y)) \sqcup [X, L_s^n(X, Y)]_+$. -/
def extLeftSeries (X Y : Set A) : ℕ → AddSubgroup A
  | 0 => AddSubgroup.closure Y
  | n + 1 => starSubgroup X (extLeftSeries X Y n : Set A) ⊔
      addCommSubgroup X (extLeftSeries X Y n : Set A)

/-- Definitional expansion of `SkewLeftBrace.extLeftSeries`. -/
theorem extLeftSeries_def (X Y : Set A) (n : ℕ) :
    extLeftSeries X Y n = Nat.rec (AddSubgroup.closure Y)
      (fun _ H ↦ starSubgroup X (H : Set A) ⊔ addCommSubgroup X (H : Set A)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact congrArg (fun H : AddSubgroup A ↦
      starSubgroup X (H : Set A) ⊔ addCommSubgroup X (H : Set A)) ih

@[simp, grind =] theorem extLeftSeries_zero (X Y : Set A) :
    extLeftSeries X Y 0 = AddSubgroup.closure Y := rfl

@[simp, grind =] theorem extLeftSeries_succ (X Y : Set A) (n : ℕ) :
    extLeftSeries X Y (n + 1) =
      starSubgroup X (extLeftSeries X Y n : Set A) ⊔
        addCommSubgroup X (extLeftSeries X Y n : Set A) := rfl

/-- `extLeftSeries` is monotone in its first subset argument. -/
theorem extLeftSeries_mono_left {X₁ X₂ : Set A} (hX : X₁ ⊆ X₂) (Y : Set A) (n : ℕ) :
    extLeftSeries X₁ Y n ≤ extLeftSeries X₂ Y n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact sup_le_sup (starSubgroup_mono hX ih) (addCommSubgroup_mono hX ih)

/-- `extLeftSeries` is monotone in its second subset argument. -/
theorem extLeftSeries_mono_right (X : Set A) {Y₁ Y₂ : Set A} (hY : Y₁ ⊆ Y₂) (n : ℕ) :
    extLeftSeries X Y₁ n ≤ extLeftSeries X Y₂ n := by
  induction n with
  | zero => exact AddSubgroup.closure_mono hY
  | succ n ih =>
    exact sup_le_sup (starSubgroup_mono Set.Subset.rfl ih)
      (addCommSubgroup_mono Set.Subset.rfl ih)

/-- For all $X, Y \subseteq A$ and $n \in \mathbb{N}$, $L^n(X, Y) \le L_s^n(X, Y)$. -/
theorem leftSeries_le_extLeftSeries (X Y : Set A) (n : ℕ) :
    leftSeries X Y n ≤ extLeftSeries X Y n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [leftSeries_succ, extLeftSeries_succ]
    exact (starSubgroup_mono Set.Subset.rfl ih).trans le_sup_left

/-- Every `SkewLeftBraceHom` transports `extLeftSeries`. -/
theorem map_extLeftSeries (f : SkewLeftBraceHom A B) (X Y : Set A) (n : ℕ) :
    (extLeftSeries X Y n).map f.toAddMonoidHom = extLeftSeries (f '' X) (f '' Y) n := by
  induction n with
  | zero => exact f.toAddMonoidHom.map_closure Y
  | succ n ih =>
    rw [extLeftSeries_succ, extLeftSeries_succ, AddSubgroup.map_sup, f.map_starSubgroup,
      _root_.SkewLeftBraceHom.map_addCommSubgroup f X (extLeftSeries X Y n : Set A), ← ih]
    rfl

/-- Under a surjective `SkewLeftBraceHom`, `extLeftSeries Set.univ Y n` maps to
`extLeftSeries Set.univ (f '' Y) n`. -/
theorem map_extLeftSeries_univ {f : SkewLeftBraceHom A B} (hf : Function.Surjective f)
    (Y : Set A) (n : ℕ) :
    (extLeftSeries Set.univ Y n).map f.toAddMonoidHom = extLeftSeries Set.univ (f '' Y) n := by
  rw [map_extLeftSeries, Set.image_univ_of_surjective hf]

/-- If $L_s^n(A, Y) = \bot$, then $\langle Y \rangle_+ \le Z_n(A, +)$
(`AddSubgroup.upperCentralSeries A n`). -/
theorem closure_le_addUpperCentralSeries_of_extLeftSeries_univ_eq_bot {Y : Set A} {n : ℕ}
    (hn : extLeftSeries (Set.univ : Set A) Y n = ⊥) :
    AddSubgroup.closure Y ≤ AddSubgroup.upperCentralSeries A n := by
  suffices h : ∀ k ≤ n,
      extLeftSeries (Set.univ : Set A) Y (n - k) ≤ AddSubgroup.upperCentralSeries A k by
    simpa using h n le_rfl
  intro k hk
  induction k with
  | zero =>
    rw [Nat.sub_zero, hn, AddSubgroup.upperCentralSeries_zero]
  | succ k ih =>
    have hk_le : k ≤ n := Nat.le_of_succ_le hk
    have hsub : n - (k + 1) + 1 = n - k := by omega
    intro x hx
    rw [AddSubgroup.mem_upperCentralSeries_succ_iff]
    intro y
    apply ih hk_le
    rw [← hsub, extLeftSeries_succ]
    apply AddSubgroup.mem_sup_right
    have hm := addComm_mem_addCommSubgroup (X := (Set.univ : Set A))
      (Y := (extLeftSeries Set.univ Y (n - (k + 1)) : Set A)) (Set.mem_univ y) hx
    have hcomm_eq : x + y + -x + -y = -(y + x - y - x) := by
      simp only [sub_eq_add_neg, neg_add_rev, neg_neg, add_assoc]
    change (x + y + -x + -y) ∈ _
    rw [hcomm_eq]
    exact (addCommSubgroup Set.univ _).neg_mem hm

/-- Iterating $z \mapsto -z + \lambda_q(z)$ $n$ times on any $y \in \langle Y \rangle_+$ lands in
$L^n(Q, Y)$ for every $q \in Q$. -/
theorem iterate_neg_add_lambdaFun_mem_leftSeries {Q Y : Set A} {q : A} (hq : q ∈ Q) :
    ∀ (n : ℕ) {y : A}, y ∈ AddSubgroup.closure Y →
      (fun z ↦ -z + lambdaFun q z)^[n] y ∈ leftSeries Q Y n
  | 0, _, hy => hy
  | n + 1, y, hy => by
    rw [Function.iterate_succ_apply', leftSeries_succ]
    set w := (fun z ↦ -z + lambdaFun q z)^[n] y
    have hw : w ∈ leftSeries Q Y n := iterate_neg_add_lambdaFun_mem_leftSeries hq n hy
    have hneg : (-w) ∈ leftSeries Q Y n := (leftSeries Q Y n).neg_mem hw
    have hid : -w + lambdaFun q w = -(star q (-w)) := by
      rw [star_eq_lambdaFun_sub, lambdaFun_neg, sub_eq_add_neg, neg_neg, neg_add_rev, neg_neg]
    rw [hid]
    exact (starSubgroup Q _).neg_mem (star_mem_starSubgroup hq hneg)

/-- The **extended relative right series** $R_s^n(X, Y)$ of additive subgroups of $(A, +)$, defined
by $R_s^0(X, Y) = \langle X \rangle_+$ and
$R_s^{n+1}(X, Y) = (R_s^n(X, Y) \ast Y) \sqcup [R_s^n(X, Y), Y]_+$. -/
def extRightSeries (X Y : Set A) : ℕ → AddSubgroup A
  | 0 => AddSubgroup.closure X
  | n + 1 => starSubgroup (extRightSeries X Y n : Set A) Y ⊔
      addCommSubgroup (extRightSeries X Y n : Set A) Y

/-- Definitional expansion of `SkewLeftBrace.extRightSeries`. -/
theorem extRightSeries_def (X Y : Set A) (n : ℕ) :
    extRightSeries X Y n = Nat.rec (AddSubgroup.closure X)
      (fun _ H ↦ starSubgroup (H : Set A) Y ⊔ addCommSubgroup (H : Set A) Y) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact congrArg (fun H : AddSubgroup A ↦
      starSubgroup (H : Set A) Y ⊔ addCommSubgroup (H : Set A) Y) ih

@[simp, grind =] theorem extRightSeries_zero (X Y : Set A) :
    extRightSeries X Y 0 = AddSubgroup.closure X := rfl

@[simp, grind =] theorem extRightSeries_succ (X Y : Set A) (n : ℕ) :
    extRightSeries X Y (n + 1) =
      starSubgroup (extRightSeries X Y n : Set A) Y ⊔
        addCommSubgroup (extRightSeries X Y n : Set A) Y := rfl

/-- `extRightSeries` is monotone in its first subset argument. -/
theorem extRightSeries_mono_left {X₁ X₂ : Set A} (hX : X₁ ⊆ X₂) (Y : Set A) (n : ℕ) :
    extRightSeries X₁ Y n ≤ extRightSeries X₂ Y n := by
  induction n with
  | zero => exact AddSubgroup.closure_mono hX
  | succ n ih =>
    exact sup_le_sup (starSubgroup_mono ih Set.Subset.rfl)
      (addCommSubgroup_mono ih Set.Subset.rfl)

/-- `extRightSeries` is monotone in its second subset argument. -/
theorem extRightSeries_mono_right (X : Set A) {Y₁ Y₂ : Set A} (hY : Y₁ ⊆ Y₂) (n : ℕ) :
    extRightSeries X Y₁ n ≤ extRightSeries X Y₂ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact sup_le_sup (starSubgroup_mono ih hY) (addCommSubgroup_mono ih hY)

/-- For all $X, Y \subseteq A$ and $n \in \mathbb{N}$, $R^n(X, Y) \le R_s^n(X, Y)$. -/
theorem rightSeries_le_extRightSeries (X Y : Set A) (n : ℕ) :
    rightSeries X Y n ≤ extRightSeries X Y n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [rightSeries_succ, extRightSeries_succ]
    exact (starSubgroup_mono ih Set.Subset.rfl).trans le_sup_left

/-- Every `SkewLeftBraceHom` transports `extRightSeries`. -/
theorem map_extRightSeries (f : SkewLeftBraceHom A B) (X Y : Set A) (n : ℕ) :
    (extRightSeries X Y n).map f.toAddMonoidHom = extRightSeries (f '' X) (f '' Y) n := by
  induction n with
  | zero => exact f.toAddMonoidHom.map_closure X
  | succ n ih =>
    rw [extRightSeries_succ, extRightSeries_succ, AddSubgroup.map_sup, f.map_starSubgroup,
      _root_.SkewLeftBraceHom.map_addCommSubgroup f (extRightSeries X Y n : Set A) Y, ← ih]
    rfl

/-- Under a surjective `SkewLeftBraceHom`, `extRightSeries X Set.univ n` maps to
`extRightSeries (f '' X) Set.univ n`. -/
theorem map_extRightSeries_univ {f : SkewLeftBraceHom A B} (hf : Function.Surjective f)
    (X : Set A) (n : ℕ) :
    (extRightSeries X Set.univ n).map f.toAddMonoidHom = extRightSeries (f '' X) Set.univ n := by
  rw [map_extRightSeries, Set.image_univ_of_surjective hf]

end LateralSeries

/-! ### 2. Global Left and Right Series ($A^{n+1}$, $A^{(n+1)}$) and Lateral Nilpotency -/

section GlobalPowers

variable {A B : Type*} [SkewLeftBrace A] [SkewLeftBrace B]

/-- Every term $L^n(A, A)$ of the global left series is $\lambda$-invariant, hence forms a left
ideal of $A$. -/
theorem lambdaFun_mem_leftSeries_univ (n : ℕ) (a : A) {x : A}
    (hx : x ∈ leftSeries (Set.univ : Set A) Set.univ n) :
    lambdaFun a x ∈ leftSeries (Set.univ : Set A) Set.univ n := by
  cases n with
  | zero =>
    rw [leftSeries_zero, AddSubgroup.closure_univ]
    exact AddSubgroup.mem_top _
  | succ n =>
    rw [leftSeries_succ] at hx ⊢
    set S := leftSeries (Set.univ : Set A) Set.univ n
    let L : AddSubgroup A :=
      { carrier := {m : A | lambdaFun a m ∈ starSubgroup (Set.univ : Set A) (S : Set A)}
        zero_mem' := by rw [Set.mem_ofPred_eq, lambdaFun_zero_right]; exact zero_mem _
        add_mem' := fun {u v} hu hv ↦ by
          rw [Set.mem_ofPred_eq, lambdaFun_add]; exact add_mem hu hv
        neg_mem' := fun {u} hu ↦ by
          rw [Set.mem_ofPred_eq, lambdaFun_neg]; exact neg_mem hu }
    refine (starSubgroup_le_iff (H := L).mpr fun b _ y hy ↦ ?_) hx
    change lambdaFun a (star b y) ∈ starSubgroup (Set.univ : Set A) (S : Set A)
    have hlam : lambdaFun a (star b y) = star (a * b) y - star a y := by
      rw [lambdaFun_eq_star_add, mul_star a b y]
      simp only [sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]
    rw [hlam]
    exact sub_mem (star_mem_starSubgroup (Set.mem_univ (a * b)) hy)
      (star_mem_starSubgroup (Set.mem_univ a) hy)

variable (A) in
/-- The **left series** `leftPower A n : Subbrace A` ($A^{n+1} = L^n(A, A)$) of a skew left brace
$A$, bundled as a left-ideal subbrace with `leftPower A 0 = ⊤` and
`leftPower A (n + 1) = A * leftPower A n`. -/
def leftPower (n : ℕ) : Subbrace A :=
  Subbrace.ofLambdaInvariant (leftSeries (Set.univ : Set A) Set.univ n)
    (lambdaFun_mem_leftSeries_univ n)

variable (A) in
/-- Definitional expansion of `SkewLeftBrace.leftPower`. -/
theorem leftPower_def (n : ℕ) :
    leftPower A n = Subbrace.ofLambdaInvariant (leftSeries (Set.univ : Set A) Set.univ n)
      (lambdaFun_mem_leftSeries_univ n) := rfl

@[simp, grind =] theorem mem_leftPower_iff {n : ℕ} {x : A} :
    x ∈ leftPower A n ↔ x ∈ leftSeries (Set.univ : Set A) Set.univ n := Iff.rfl

@[simp, grind =] theorem toAddSubgroup_leftPower (n : ℕ) :
    (leftPower A n).toAddSubgroup = leftSeries (Set.univ : Set A) Set.univ n := rfl

/-- Every term `leftPower A n` is a left ideal of $A$. -/
theorem isLeftIdeal_leftPower (n : ℕ) : (leftPower A n).IsLeftIdeal :=
  Subbrace.isLeftIdeal_ofLambdaInvariant _ _

@[simp, grind =] theorem leftPower_zero : leftPower A 0 = ⊤ := by
  ext x
  simp [leftSeries_zero, AddSubgroup.closure_univ]

theorem toAddSubgroup_leftPower_succ (n : ℕ) :
    (leftPower A (n + 1)).toAddSubgroup = starSubgroup (Set.univ : Set A) (leftPower A n) := rfl

/-- Antitonicity of `leftPower`: $A^{n+2} \le A^{n+1}$, and $m \le n \implies A^{n+1} \le A^{m+1}$.
-/
theorem leftPower_antitone : Antitone (leftPower A) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  change (leftPower A (n + 1)).toAddSubgroup ≤ (leftPower A n).toAddSubgroup
  rw [toAddSubgroup_leftPower_succ]
  exact (Subbrace.isLeftIdeal_iff_starSubgroup_le (leftPower A n)).mp (isLeftIdeal_leftPower n)

/-- For any ideal $I$ of $A$, $I \ast A$ (`starSubgroup (I : Set A) Set.univ`) is
$\lambda$-invariant. -/
theorem lambdaFun_mem_starSubgroup_ideal (I : Ideal A) (a : A) {x : A}
    (hx : x ∈ starSubgroup (I : Set A) Set.univ) :
    lambdaFun a x ∈ starSubgroup (I : Set A) Set.univ := by
  let L : AddSubgroup A :=
    { carrier := {m : A | lambdaFun a m ∈ starSubgroup (I : Set A) Set.univ}
      zero_mem' := by rw [Set.mem_ofPred_eq, lambdaFun_zero_right]; exact zero_mem _
      add_mem' := fun {u v} hu hv ↦ by rw [Set.mem_ofPred_eq, lambdaFun_add]; exact add_mem hu hv
      neg_mem' := fun {u} hu ↦ by rw [Set.mem_ofPred_eq, lambdaFun_neg]; exact neg_mem hu }
  refine (starSubgroup_le_iff (H := L).mpr fun u hu b _ ↦ ?_) hx
  change lambdaFun a (star u b) ∈ starSubgroup (I : Set A) Set.univ
  have hrel : lambdaFun a (star u b) = star (a * u * a⁻¹) (lambdaFun a b) := by
    rw [star_eq_lambdaFun_sub (a * u * a⁻¹), ← lambdaFun_mul, mul_assoc (a * u),
      inv_mul_cancel, mul_one, lambdaFun_mul, ← lambdaFun_sub, ← star_eq_lambdaFun_sub]
  rw [hrel]
  exact star_mem_starSubgroup (I.mul_conj_mem hu a) (Set.mem_univ _)

variable (A) in
/-- The **right series** `rightPower A n : Ideal A` ($A^{(n+1)} = R^n(A, A)$) of a skew left brace
$A$, bundled as a two-sided ideal with `rightPower A 0 = ⊤` and
`rightPower A (n + 1) = rightPower A n * A`. -/
def rightPower : ℕ → Ideal A
  | 0 => ⊤
  | n + 1 =>
    let I := rightPower n
    let H : AddSubgroup A := starSubgroup (I : Set A) Set.univ
    have hHI : H ≤ I.toAddSubgroup :=
      starSubgroup_le_iff.mpr fun _ hu a _ ↦ I.star_mem_right hu a
    Ideal.ofSubbrace (Subbrace.ofLambdaInvariant H (lambdaFun_mem_starSubgroup_ideal I))
      ((Subbrace.isIdeal_iff_starSubgroup_both _).mpr
        ⟨normal_starSubgroup_univ (I : Set A),
          (Subbrace.isLeftIdeal_iff_starSubgroup_le _).mp
            (Subbrace.isLeftIdeal_ofLambdaInvariant H (lambdaFun_mem_starSubgroup_ideal I)),
          starSubgroup_mono hHI Set.Subset.rfl⟩)

variable (A) in
/-- Definitional expansion of `SkewLeftBrace.rightPower` at $0$. -/
@[simp, grind =] theorem rightPower_zero : rightPower A 0 = ⊤ := rfl

theorem toAddSubgroup_rightPower_succ (n : ℕ) :
    (rightPower A (n + 1)).toAddSubgroup = starSubgroup (rightPower A n : Set A) Set.univ := rfl

@[simp, grind =] theorem toAddSubgroup_rightPower (n : ℕ) :
    (rightPower A n).toAddSubgroup = rightSeries (Set.univ : Set A) Set.univ n := by
  induction n with
  | zero =>
    rw [rightPower_zero, Ideal.toAddSubgroup_top, rightSeries_zero, AddSubgroup.closure_univ]
  | succ n ih =>
    rw [toAddSubgroup_rightPower_succ, rightSeries_succ, ← ih]
    rfl

@[simp, grind =] theorem mem_rightPower_iff {n : ℕ} {x : A} :
    x ∈ rightPower A n ↔ x ∈ rightSeries (Set.univ : Set A) Set.univ n := by
  rw [← Ideal.mem_toAddSubgroup, toAddSubgroup_rightPower]

/-- Antitonicity of `rightPower`: $m \le n \implies A^{(n+1)} \le A^{(m+1)}$. -/
theorem rightPower_antitone : Antitone (rightPower A) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  change (rightPower A (n + 1)).toAddSubgroup ≤ (rightPower A n).toAddSubgroup
  rw [toAddSubgroup_rightPower_succ]
  exact starSubgroup_le_iff.mpr fun _ hu a _ ↦ (rightPower A n).star_mem_right hu a

variable (A) in
/-- A skew left brace $A$ is **left nilpotent** (`SkewLeftBrace.IsLeftNilpotent A`) if some term
$A^{n+1}$ (`leftPower A n`) of its left series vanishes. -/
class IsLeftNilpotent : Prop where
  /-- Vanishing of some term of the left series. -/
  exists_leftPower_eq_bot : ∃ n : ℕ, leftPower A n = ⊥

variable (A) in
/-- Characterization of `SkewLeftBrace.IsLeftNilpotent`. -/
@[simp, grind =] theorem isLeftNilpotent_iff :
    IsLeftNilpotent A ↔ ∃ n : ℕ, leftPower A n = ⊥ :=
  ⟨fun h ↦ h.exists_leftPower_eq_bot, fun h ↦ ⟨h⟩⟩

/-- Equivalence of `IsLeftNilpotent A` with vanishing of `leftSeries Set.univ Set.univ n`. -/
theorem isLeftNilpotent_iff_leftSeries :
    IsLeftNilpotent A ↔ ∃ n : ℕ, leftSeries (Set.univ : Set A) Set.univ n = ⊥ := by
  simp_rw [isLeftNilpotent_iff, ← Subbrace.toAddSubgroup_injective.eq_iff,
    toAddSubgroup_leftPower, Subbrace.toAddSubgroup_bot]

/-- Surjective skew left brace homomorphisms preserve left nilpotency. -/
theorem IsLeftNilpotent.of_surjective [hA : IsLeftNilpotent A] (f : SkewLeftBraceHom A B)
    (hf : Function.Surjective f) : IsLeftNilpotent B := by
  obtain ⟨n, hn⟩ := isLeftNilpotent_iff_leftSeries.mp hA
  refine isLeftNilpotent_iff_leftSeries.mpr ⟨n, ?_⟩
  have hm := map_leftSeries f (Set.univ : Set A) Set.univ n
  rwa [Set.image_univ_of_surjective hf, hn, AddSubgroup.map_bot, eq_comm] at hm

/-- Every quotient of a left nilpotent skew left brace is left nilpotent. -/
instance instIsLeftNilpotentQuotient [IsLeftNilpotent A] (I : Ideal A) :
    IsLeftNilpotent (A ⧸ I.toAddSubgroup) :=
  IsLeftNilpotent.of_surjective (Ideal.Quotient.mk I) (Ideal.Quotient.mk_surjective I)

/-- Skew left brace isomorphisms preserve left nilpotency. -/
theorem isLeftNilpotent_congr (e : SkewLeftBraceEquiv A B) :
    IsLeftNilpotent A ↔ IsLeftNilpotent B :=
  ⟨fun _ ↦ IsLeftNilpotent.of_surjective e.toSkewLeftBraceHom e.surjective,
   fun _ ↦ IsLeftNilpotent.of_surjective e.symm.toSkewLeftBraceHom e.symm.surjective⟩

/-- Every subbrace of a left nilpotent skew left brace is left nilpotent. -/
instance instIsLeftNilpotentSubtype [hA : IsLeftNilpotent A] (S : Subbrace A) :
    IsLeftNilpotent S := by
  obtain ⟨n, hn⟩ := isLeftNilpotent_iff_leftSeries.mp hA
  refine isLeftNilpotent_iff_leftSeries.mpr ⟨n, ?_⟩
  rw [eq_bot_iff]
  intro x hx
  have hmap :
      S.subtype x ∈ (leftSeries (Set.univ : Set S) Set.univ n).map S.subtype.toAddMonoidHom :=
    AddSubgroup.mem_map_of_mem _ hx
  rw [map_leftSeries] at hmap
  have hle : leftSeries (S.subtype '' Set.univ) (S.subtype '' Set.univ) n ≤
      leftSeries (Set.univ : Set A) Set.univ n :=
    (leftSeries_mono_left (Set.subset_univ _) _ n).trans
      (leftSeries_mono_right _ (Set.subset_univ _) n)
  have h0 : S.subtype x = 0 := AddSubgroup.mem_bot.mp (hn ▸ hle hmap)
  exact AddSubgroup.mem_bot.mpr (S.subtype_injective h0)

variable (A) in
/-- A skew left brace $A$ is **right nilpotent** (`SkewLeftBrace.IsRightNilpotent A`) if some term
$A^{(n+1)}$ (`rightPower A n`) of its right series vanishes. -/
class IsRightNilpotent : Prop where
  /-- Vanishing of some term of the right series. -/
  exists_rightPower_eq_bot : ∃ n : ℕ, rightPower A n = ⊥

variable (A) in
/-- Characterization of `SkewLeftBrace.IsRightNilpotent`. -/
@[simp, grind =] theorem isRightNilpotent_iff :
    IsRightNilpotent A ↔ ∃ n : ℕ, rightPower A n = ⊥ :=
  ⟨fun h ↦ h.exists_rightPower_eq_bot, fun h ↦ ⟨h⟩⟩

/-- Equivalence of `IsRightNilpotent A` with vanishing of `rightSeries Set.univ Set.univ n`. -/
theorem isRightNilpotent_iff_rightSeries :
    IsRightNilpotent A ↔ ∃ n : ℕ, rightSeries (Set.univ : Set A) Set.univ n = ⊥ := by
  simp_rw [isRightNilpotent_iff, ← Ideal.toAddSubgroup_inj,
    toAddSubgroup_rightPower, Ideal.toAddSubgroup_bot]

/-- Surjective skew left brace homomorphisms preserve right nilpotency. -/
theorem IsRightNilpotent.of_surjective [hA : IsRightNilpotent A] (f : SkewLeftBraceHom A B)
    (hf : Function.Surjective f) : IsRightNilpotent B := by
  obtain ⟨n, hn⟩ := isRightNilpotent_iff_rightSeries.mp hA
  refine isRightNilpotent_iff_rightSeries.mpr ⟨n, ?_⟩
  have hm := map_rightSeries f (Set.univ : Set A) Set.univ n
  rwa [Set.image_univ_of_surjective hf, hn, AddSubgroup.map_bot, eq_comm] at hm

/-- Every quotient of a right nilpotent skew left brace is right nilpotent. -/
instance instIsRightNilpotentQuotient [IsRightNilpotent A] (I : Ideal A) :
    IsRightNilpotent (A ⧸ I.toAddSubgroup) :=
  IsRightNilpotent.of_surjective (Ideal.Quotient.mk I) (Ideal.Quotient.mk_surjective I)

/-- Skew left brace isomorphisms preserve right nilpotency. -/
theorem isRightNilpotent_congr (e : SkewLeftBraceEquiv A B) :
    IsRightNilpotent A ↔ IsRightNilpotent B :=
  ⟨fun _ ↦ IsRightNilpotent.of_surjective e.toSkewLeftBraceHom e.surjective,
   fun _ ↦ IsRightNilpotent.of_surjective e.symm.toSkewLeftBraceHom e.symm.surjective⟩

/-- Every subbrace of a right nilpotent skew left brace is right nilpotent. -/
instance instIsRightNilpotentSubtype [hA : IsRightNilpotent A] (S : Subbrace A) :
    IsRightNilpotent S := by
  obtain ⟨n, hn⟩ := isRightNilpotent_iff_rightSeries.mp hA
  refine isRightNilpotent_iff_rightSeries.mpr ⟨n, ?_⟩
  rw [eq_bot_iff]
  intro x hx
  have hmap :
      S.subtype x ∈ (rightSeries (Set.univ : Set S) Set.univ n).map S.subtype.toAddMonoidHom :=
    AddSubgroup.mem_map_of_mem _ hx
  rw [map_rightSeries] at hmap
  have hle : rightSeries (S.subtype '' Set.univ) (S.subtype '' Set.univ) n ≤
      rightSeries (Set.univ : Set A) Set.univ n :=
    (rightSeries_mono_left (Set.subset_univ _) _ n).trans
      (rightSeries_mono_right _ (Set.subset_univ _) n)
  have h0 : S.subtype x = 0 := AddSubgroup.mem_bot.mp (hn ▸ hle hmap)
  exact AddSubgroup.mem_bot.mpr (S.subtype_injective h0)

/-- Every trivial skew left brace is left nilpotent. -/
theorem IsTrivial.isLeftNilpotent (h : IsTrivial A) : IsLeftNilpotent A :=
  isLeftNilpotent_iff_leftSeries.mpr ⟨1, by
    rw [leftSeries_succ, leftSeries_zero, AddSubgroup.closure_univ]
    exact isTrivial_iff_starSubgroup_univ_eq_bot.mp h⟩

/-- Every trivial skew left brace is right nilpotent. -/
theorem IsTrivial.isRightNilpotent (h : IsTrivial A) : IsRightNilpotent A :=
  isRightNilpotent_iff_rightSeries.mpr ⟨1, by
    rw [rightSeries_succ, rightSeries_zero, AddSubgroup.closure_univ]
    exact isTrivial_iff_starSubgroup_univ_eq_bot.mp h⟩

end GlobalPowers

/-! ### 3. Socle, Center, Ascending Series, and Extended Right Adjunction -/

section SocleAndCenter

variable {A B : Type*} [SkewLeftBrace A] [SkewLeftBrace B]

variable (A) in
/-- The **socle** $\mathrm{Soc}(A) = \ker(\lambda) \cap Z(A, +)$ of a skew left brace $A$, bundled
as a two-sided ideal. -/
def socle : Ideal A where
  carrier := {a : A | (∀ b : A, lambdaFun a b = b) ∧ ∀ b : A, a + b = b + a}
  zero_mem' := ⟨fun b ↦ lambdaFun_zero b, fun b ↦ by rw [zero_add, add_zero]⟩
  add_mem' {x y} hx hy := ⟨fun b ↦ by
      have hy' : lambdaFun x⁻¹ y = y := by
        have h := congrArg (lambdaFun x⁻¹) (hx.1 y); rw [lambdaFun_inv_self] at h; exact h.symm
      rw [add_eq_mul_lambdaFun_inv, lambdaFun_mul, hy', hy.1, hx.1],
    fun b ↦ by rw [add_assoc, hy.2 b, ← add_assoc, hx.2 b, add_assoc]⟩
  neg_mem' {x} hx :=
    have hinvx : ∀ b : A, lambdaFun x⁻¹ b = b := fun b ↦ by
      have h := congrArg (lambdaFun x⁻¹) (hx.1 b); rw [lambdaFun_inv_self] at h; exact h.symm
    have hinv : x⁻¹ = -x := by rw [inv_eq_lambdaFun_inv_neg, hinvx]
    ⟨fun b ↦ hinv ▸ hinvx b, fun b ↦ add_left_cancel (a := x) (by
      rw [← add_assoc, add_neg_cancel, zero_add, ← add_assoc, hx.2 b, add_assoc, add_neg_cancel,
        add_zero])⟩
  mul_mem' {x y} hx hy := ⟨fun b ↦ by rw [lambdaFun_mul, hy.1, hx.1],
    fun b ↦ by
      rw [mul_eq_add_lambdaFun, hx.1, add_assoc, hy.2 b, ← add_assoc, hx.2 b, add_assoc]⟩
  inv_mem' {x} hx :=
    have hinvx : ∀ b : A, lambdaFun x⁻¹ b = b := fun b ↦ by
      have h := congrArg (lambdaFun x⁻¹) (hx.1 b); rw [lambdaFun_inv_self] at h; exact h.symm
    have hinv : x⁻¹ = -x := by rw [inv_eq_lambdaFun_inv_neg, hinvx]
    ⟨hinvx, fun b ↦ hinv ▸ add_left_cancel (a := x) (by
      rw [← add_assoc, add_neg_cancel, zero_add, ← add_assoc, hx.2 b, add_assoc, add_neg_cancel,
        add_zero])⟩
  add_normal' n hn g := by
    have heq : g + n + -g = n := by rw [← hn.2 g, add_assoc, add_neg_cancel, add_zero]
    rwa [heq]
  lambda_mem' x a ha := by
    have hcomm : ∀ c : A, lambdaFun x a + c = c + lambdaFun x a := fun c ↦
      (lambdaAddAut x).symm.injective (by
        change lambdaFun x⁻¹ (lambdaFun x a + c) = lambdaFun x⁻¹ (c + lambdaFun x a)
        rw [lambdaFun_add, lambdaFun_add, lambdaFun_inv_self, ha.2])
    have hconj : x * a * x⁻¹ = lambdaFun x a := by
      rw [conj_eq_add_lambdaFun_add_star, star_eq_lambdaFun_sub, ha.1, sub_self, add_zero,
        ← hcomm x, sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]
    exact ⟨fun b ↦ by rw [← hconj, lambdaFun_mul, lambdaFun_mul, ha.1, lambdaFun_self_inv], hcomm⟩
  star_right_mem' u hu a := by
    rw [star_eq_lambdaFun_sub, hu.1, sub_self]
    exact ⟨fun b ↦ lambdaFun_zero b, fun b ↦ by rw [zero_add, add_zero]⟩

@[simp, grind =] theorem mem_socle_iff {a : A} :
    a ∈ socle A ↔ (∀ b : A, lambdaFun a b = b) ∧ ∀ b : A, a + b = b + a :=
  Iff.rfl

/-- Characterization of `socle A` via $a \cdot b = a + b$ and $a + b = b + a$. -/
theorem mem_socle_iff_mul_eq_add {a : A} :
    a ∈ socle A ↔ ∀ b : A, a * b = a + b ∧ a + b = b + a := by
  rw [mem_socle_iff]
  refine ⟨fun ⟨h1, h2⟩ b ↦ ⟨by rw [mul_eq_add_lambdaFun, h1], h2 b⟩,
    fun h ↦ ⟨fun b ↦ add_left_cancel (by rw [← mul_eq_add_lambdaFun, (h b).1]), fun b ↦ (h b).2⟩⟩

/-- Characterization of `socle A` via star products and additive commutators. -/
theorem mem_socle_iff_star_eq_zero {a : A} :
    a ∈ socle A ↔ (∀ b : A, star a b = 0) ∧ ∀ b : A, a + b - a - b = 0 := by
  rw [mem_socle_iff]
  refine and_congr ⟨fun h b ↦ by rw [star_eq_lambdaFun_sub, h, sub_self],
      fun h b ↦ sub_eq_zero.mp (star_eq_lambdaFun_sub a b ▸ h b)⟩
    ⟨fun h b ↦ by rw [h b]; simp [sub_eq_add_neg, add_assoc],
      fun h b ↦ by
        have h1 : a + b - a = b := sub_eq_zero.mp (h b)
        exact (sub_add_cancel (a + b) a).symm.trans (congrArg (· + a) h1)⟩

/-- Surjective skew left brace homomorphisms map the socle into the socle:
$f(\mathrm{Soc}(A)) \le \mathrm{Soc}(B)$. -/
theorem map_socle_le {f : SkewLeftBraceHom A B} (hf : Function.Surjective f) :
    (socle A).map hf ≤ socle B := by
  rintro _ ⟨a, ha, rfl⟩
  have ha' : a ∈ socle A := ha
  rw [mem_socle_iff] at ha' ⊢
  refine ⟨fun b ↦ ?_, fun b ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := hf b; rw [← f.map_lambdaFun, ha'.1]
  · obtain ⟨x, rfl⟩ := hf b; rw [← f.map_add, ← f.map_add, ha'.2]

variable (A) in
/-- The **center** $\zeta(A) = \mathrm{Soc}(A) \cap Z(A, \cdot)$ of a skew left brace $A$, bundled
as a two-sided ideal. -/
def center : Ideal A where
  carrier := {a : A |
    (∀ b : A, lambdaFun a b = b) ∧ (∀ b : A, a + b = b + a) ∧ ∀ b : A, a * b = b * a}
  zero_mem' := ⟨fun b ↦ lambdaFun_zero b, fun b ↦ by rw [zero_add, add_zero],
    fun b ↦ by rw [zero_mul, mul_zero]⟩
  add_mem' {x y} hx hy :=
    have hsoc : x + y ∈ socle A :=
      add_mem (mem_socle_iff.mpr ⟨hx.1, hx.2.1⟩) (mem_socle_iff.mpr ⟨hy.1, hy.2.1⟩)
    ⟨(mem_socle_iff.mp hsoc).1, (mem_socle_iff.mp hsoc).2, fun b ↦ by
      have hxy : x + y = x * y := by rw [mul_eq_add_lambdaFun, hx.1]
      rw [hxy, mul_assoc, hy.2.2 b, ← mul_assoc, hx.2.2 b, mul_assoc]⟩
  neg_mem' {x} hx :=
    have hsoc : -x ∈ socle A := neg_mem (mem_socle_iff.mpr ⟨hx.1, hx.2.1⟩)
    have hinvx : lambdaFun x⁻¹ (-x) = -x := by
      have h := congrArg (lambdaFun x⁻¹) (hx.1 (-x)); rw [lambdaFun_inv_self] at h; exact h.symm
    have hinv : x⁻¹ = -x := by rw [inv_eq_lambdaFun_inv_neg, hinvx]
    ⟨(mem_socle_iff.mp hsoc).1, (mem_socle_iff.mp hsoc).2,
      fun b ↦ hinv ▸ (Commute.inv_left (hx.2.2 b)).eq⟩
  mul_mem' {x y} hx hy :=
    have hsoc : x * y ∈ socle A :=
      mul_mem (mem_socle_iff.mpr ⟨hx.1, hx.2.1⟩) (mem_socle_iff.mpr ⟨hy.1, hy.2.1⟩)
    ⟨(mem_socle_iff.mp hsoc).1, (mem_socle_iff.mp hsoc).2,
      fun b ↦ by rw [mul_assoc, hy.2.2 b, ← mul_assoc, hx.2.2 b, mul_assoc]⟩
  inv_mem' {x} hx :=
    have hsoc : x⁻¹ ∈ socle A := inv_mem (mem_socle_iff.mpr ⟨hx.1, hx.2.1⟩)
    ⟨(mem_socle_iff.mp hsoc).1, (mem_socle_iff.mp hsoc).2,
      fun b ↦ (Commute.inv_left (hx.2.2 b)).eq⟩
  add_normal' n hn g := by
    have heq : g + n + -g = n := by rw [← hn.2.1 g, add_assoc, add_neg_cancel, add_zero]
    rwa [heq]
  lambda_mem' x a ha := by
    have hlam : lambdaFun x a = a := by
      rw [lambdaFun_apply, ← ha.2.2 x, mul_eq_add_lambdaFun, ha.1 x, ha.2.1 x,
        neg_add_cancel_left]
    rwa [hlam]
  star_right_mem' u hu a := by
    rw [star_eq_lambdaFun_sub, hu.1, sub_self]
    exact ⟨fun b ↦ lambdaFun_zero b, fun b ↦ by rw [zero_add, add_zero],
      fun b ↦ by rw [zero_mul, mul_zero]⟩

@[simp, grind =] theorem mem_center_iff {a : A} :
    a ∈ center A ↔
      (∀ b : A, lambdaFun a b = b) ∧ (∀ b : A, a + b = b + a) ∧ ∀ b : A, a * b = b * a :=
  Iff.rfl

/-- Characterization of `center A` via $a \cdot b = a + b = b + a = b \cdot a$. -/
theorem mem_center_iff_eq {a : A} :
    a ∈ center A ↔ ∀ b : A, a * b = a + b ∧ a + b = b + a ∧ a * b = b * a := by
  rw [mem_center_iff]
  refine ⟨fun ⟨h1, h2, h3⟩ b ↦ ⟨by rw [mul_eq_add_lambdaFun, h1], h2 b, h3 b⟩,
    fun h ↦ ⟨fun b ↦ add_left_cancel (by rw [← mul_eq_add_lambdaFun, (h b).1]),
      fun b ↦ (h b).2.1, fun b ↦ (h b).2.2⟩⟩

/-- Characterization of `center A` via star products and additive commutators:
$a \in \zeta(A) \iff \forall b \in A,\; a \ast b = 0 \land b \ast a = 0 \land [a, b]_+ = 0$. -/
theorem mem_center_iff_star_eq_zero {a : A} :
    a ∈ center A ↔
      (∀ b : A, star a b = 0) ∧ (∀ b : A, star b a = 0) ∧ ∀ b : A, a + b - a - b = 0 := by
  rw [mem_center_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hs := mem_socle_iff_star_eq_zero.mp (mem_socle_iff.mpr ⟨h1, h2⟩)
    refine ⟨hs.1, fun b ↦ ?_, hs.2⟩
    rw [star_apply, ← h3 b, mul_eq_add_lambdaFun, h1 b, h2 b, neg_add_cancel_left, sub_self]
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨hl, hc⟩ := mem_socle_iff.mp (mem_socle_iff_star_eq_zero.mpr ⟨h1, h3⟩)
    refine ⟨hl, hc, fun b ↦ ?_⟩
    rw [mul_eq_add_lambdaFun, hl b, hc b, mul_eq_add_star_add b a, h2 b, add_zero]

/-- The center is contained in the socle: $\zeta(A) \le \mathrm{Soc}(A)$. -/
theorem center_le_socle : center A ≤ socle A := fun _ ha ↦
  mem_socle_iff.mpr ⟨(mem_center_iff.mp ha).1, (mem_center_iff.mp ha).2.1⟩

/-- Surjective skew left brace homomorphisms map the center into the center:
$f(\zeta(A)) \le \zeta(B)$. -/
theorem map_center_le {f : SkewLeftBraceHom A B} (hf : Function.Surjective f) :
    (center A).map hf ≤ center B := by
  rintro _ ⟨a, ha, rfl⟩
  have ha' : a ∈ center A := ha
  rw [mem_center_iff] at ha' ⊢
  refine ⟨fun b ↦ ?_, fun b ↦ ?_, fun b ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := hf b; rw [← f.map_lambdaFun, ha'.1]
  · obtain ⟨x, rfl⟩ := hf b; rw [← f.map_add, ← f.map_add, ha'.2.1]
  · obtain ⟨x, rfl⟩ := hf b; rw [← f.map_mul, ← f.map_mul, ha'.2.2]

variable (A) in
/-- A skew left brace $A$ is **abelian** (`SkewLeftBrace.IsAbelian A`) if $\zeta(A) = \top$
(equivalently $\mathrm{Soc}(A) = \top$, i.e. $A$ is trivial and $(A, +)$ is abelian). -/
def IsAbelian : Prop := center A = ⊤

variable (A) in
/-- Definitional expansion of `SkewLeftBrace.IsAbelian`. -/
theorem isAbelian_def : IsAbelian A = (center A = ⊤) := rfl

@[simp, grind =] theorem isAbelian_iff : IsAbelian A ↔ center A = ⊤ := Iff.rfl

/-- A skew left brace is abelian if and only if its socle is the whole brace. -/
theorem isAbelian_iff_socle_eq_top : IsAbelian A ↔ socle A = ⊤ := by
  rw [isAbelian_iff]
  refine ⟨fun h ↦ top_le_iff.mp (h ▸ center_le_socle), fun h ↦ ?_⟩
  rw [eq_top_iff]
  intro a _
  obtain ⟨ha1, ha2⟩ := mem_socle_iff.mp (h ▸ Ideal.mem_top a)
  refine mem_center_iff.mpr ⟨ha1, ha2, fun b ↦ ?_⟩
  obtain ⟨hb1, _⟩ := mem_socle_iff.mp (h ▸ Ideal.mem_top b)
  rw [mul_eq_add_lambdaFun, ha1, mul_eq_add_lambdaFun b a, hb1, ha2]

variable (A) in
/-- The **ascending socle series** $\mathrm{Soc}_n(A)$ (`upperSocleSeries A n : Ideal A`), defined
by $\mathrm{Soc}_0(A) = \bot$ and
$\mathrm{Soc}_{n+1}(A) / \mathrm{Soc}_n(A) = \mathrm{Soc}(A / \mathrm{Soc}_n(A))$. -/
def upperSocleSeries : ℕ → Ideal A
  | 0 => ⊥
  | n + 1 =>
    (Ideal.quotientOrderIso (upperSocleSeries n)
      (socle (A ⧸ (upperSocleSeries n).toAddSubgroup))).val

@[simp, grind =] theorem upperSocleSeries_zero : upperSocleSeries A 0 = ⊥ := rfl

theorem upperSocleSeries_succ (n : ℕ) :
    upperSocleSeries A (n + 1) =
      (socle (A ⧸ (upperSocleSeries A n).toAddSubgroup)).comap
        (Ideal.Quotient.mk (upperSocleSeries A n)) := rfl

/-- Step monotonicity $\mathrm{Soc}_n(A) \le \mathrm{Soc}_{n+1}(A)$. -/
theorem le_upperSocleSeries_succ (n : ℕ) : upperSocleSeries A n ≤ upperSocleSeries A (n + 1) :=
  (Ideal.quotientOrderIso (upperSocleSeries A n)
    (socle (A ⧸ (upperSocleSeries A n).toAddSubgroup))).property

/-- `upperSocleSeries A` is monotone. -/
theorem upperSocleSeries_mono : Monotone (upperSocleSeries A) :=
  monotone_nat_of_le_succ le_upperSocleSeries_succ

@[simp, grind =] theorem map_upperSocleSeries_succ (n : ℕ) :
    (upperSocleSeries A (n + 1)).map (Ideal.Quotient.mk_surjective (upperSocleSeries A n)) =
      socle (A ⧸ (upperSocleSeries A n).toAddSubgroup) :=
  (Ideal.quotientOrderIso (upperSocleSeries A n)).symm_apply_apply _

/-- Elementwise characterization of `upperSocleSeries A (n + 1)`. -/
theorem mem_upperSocleSeries_succ_iff {n : ℕ} {a : A} :
    a ∈ upperSocleSeries A (n + 1) ↔
      (∀ b : A, star a b ∈ upperSocleSeries A n) ∧
        ∀ b : A, a + b - a - b ∈ upperSocleSeries A n := by
  let q := Ideal.Quotient.mk (upperSocleSeries A n)
  change q a ∈ socle (A ⧸ (upperSocleSeries A n).toAddSubgroup) ↔ _
  rw [mem_socle_iff_star_eq_zero]
  refine and_congr
    ⟨fun h b ↦ (Ideal.Quotient.mk_eq_zero_iff _).mp (by rw [q.map_star]; exact h (q b)),
     fun h y ↦ by
       obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective (upperSocleSeries A n) y
       rw [← q.map_star]; exact (Ideal.Quotient.mk_eq_zero_iff _).mpr (h b)⟩
    ⟨fun h b ↦ (Ideal.Quotient.mk_eq_zero_iff _).mp (by
       rw [q.map_sub, q.map_sub, q.map_add]; exact h (q b)),
     fun h y ↦ by
       obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective (upperSocleSeries A n) y
       rw [← q.map_add, ← q.map_sub, ← q.map_sub]
       exact (Ideal.Quotient.mk_eq_zero_iff _).mpr (h b)⟩

@[simp, grind =] theorem upperSocleSeries_one : upperSocleSeries A 1 = socle A := by
  ext a
  rw [mem_upperSocleSeries_succ_iff, mem_socle_iff_star_eq_zero]
  simp

variable (A) in
/-- The **ascending central series** $\zeta_n(A)$ (`upperCentralSeries A n : Ideal A`), defined by
$\zeta_0(A) = \bot$ and $\zeta_{n+1}(A) / \zeta_n(A) = \zeta(A / \zeta_n(A))$. -/
def upperCentralSeries : ℕ → Ideal A
  | 0 => ⊥
  | n + 1 =>
    (Ideal.quotientOrderIso (upperCentralSeries n)
      (center (A ⧸ (upperCentralSeries n).toAddSubgroup))).val

@[simp, grind =] theorem upperCentralSeries_zero : upperCentralSeries A 0 = ⊥ := rfl

theorem upperCentralSeries_succ (n : ℕ) :
    upperCentralSeries A (n + 1) =
      (center (A ⧸ (upperCentralSeries A n).toAddSubgroup)).comap
        (Ideal.Quotient.mk (upperCentralSeries A n)) := rfl

/-- Step monotonicity $\zeta_n(A) \le \zeta_{n+1}(A)$. -/
theorem le_upperCentralSeries_succ (n : ℕ) :
    upperCentralSeries A n ≤ upperCentralSeries A (n + 1) :=
  (Ideal.quotientOrderIso (upperCentralSeries A n)
    (center (A ⧸ (upperCentralSeries A n).toAddSubgroup))).property

/-- `upperCentralSeries A` is monotone. -/
theorem upperCentralSeries_mono : Monotone (upperCentralSeries A) :=
  monotone_nat_of_le_succ le_upperCentralSeries_succ

@[simp, grind =] theorem map_upperCentralSeries_succ (n : ℕ) :
    (upperCentralSeries A (n + 1)).map (Ideal.Quotient.mk_surjective (upperCentralSeries A n)) =
      center (A ⧸ (upperCentralSeries A n).toAddSubgroup) :=
  (Ideal.quotientOrderIso (upperCentralSeries A n)).symm_apply_apply _

/-- Elementwise characterization of `upperCentralSeries A (n + 1)`. -/
theorem mem_upperCentralSeries_succ_iff {n : ℕ} {a : A} :
    a ∈ upperCentralSeries A (n + 1) ↔
      (∀ b : A, star a b ∈ upperCentralSeries A n) ∧
        (∀ b : A, star b a ∈ upperCentralSeries A n) ∧
          ∀ b : A, a + b - a - b ∈ upperCentralSeries A n := by
  let q := Ideal.Quotient.mk (upperCentralSeries A n)
  change q a ∈ center (A ⧸ (upperCentralSeries A n).toAddSubgroup) ↔ _
  rw [mem_center_iff_star_eq_zero]
  refine and_congr
    ⟨fun h b ↦ (Ideal.Quotient.mk_eq_zero_iff _).mp (by rw [q.map_star]; exact h (q b)),
     fun h y ↦ by
       obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective (upperCentralSeries A n) y
       rw [← q.map_star]; exact (Ideal.Quotient.mk_eq_zero_iff _).mpr (h b)⟩
    (and_congr
      ⟨fun h b ↦ (Ideal.Quotient.mk_eq_zero_iff _).mp (by rw [q.map_star]; exact h (q b)),
       fun h y ↦ by
         obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective (upperCentralSeries A n) y
         rw [← q.map_star]; exact (Ideal.Quotient.mk_eq_zero_iff _).mpr (h b)⟩
      ⟨fun h b ↦ (Ideal.Quotient.mk_eq_zero_iff _).mp (by
         rw [q.map_sub, q.map_sub, q.map_add]; exact h (q b)),
       fun h y ↦ by
         obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective (upperCentralSeries A n) y
         rw [← q.map_add, ← q.map_sub, ← q.map_sub]
         exact (Ideal.Quotient.mk_eq_zero_iff _).mpr (h b)⟩)

@[simp, grind =] theorem upperCentralSeries_one : upperCentralSeries A 1 = center A := by
  ext a
  rw [mem_upperCentralSeries_succ_iff, mem_center_iff_star_eq_zero]
  simp

/-- For every $n \in \mathbb{N}$, $\zeta_n(A) \le \mathrm{Soc}_n(A)$. -/
theorem upperCentralSeries_le_upperSocleSeries (n : ℕ) :
    upperCentralSeries A n ≤ upperSocleSeries A n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    intro a ha
    rw [mem_upperCentralSeries_succ_iff] at ha
    rw [mem_upperSocleSeries_succ_iff]
    exact ⟨fun b ↦ ih (ha.1 b), fun b ↦ ih (ha.2.2 b)⟩

/-- Surjective skew left brace homomorphisms transport `upperSocleSeries` forward:
$f(\mathrm{Soc}_n(A)) \le \mathrm{Soc}_n(B)$. -/
theorem map_upperSocleSeries_le {f : SkewLeftBraceHom A B} (hf : Function.Surjective f) (n : ℕ) :
    (upperSocleSeries A n).map hf ≤ upperSocleSeries B n := by
  induction n with
  | zero =>
    rintro _ ⟨a, ha, rfl⟩
    have ha' : a = 0 := Ideal.mem_bot.mp ha
    rw [ha', f.map_zero]
    exact zero_mem _
  | succ n ih =>
    rintro _ ⟨a, ha, rfl⟩
    have ha' : a ∈ upperSocleSeries A (n + 1) := ha
    rw [mem_upperSocleSeries_succ_iff] at ha' ⊢
    refine ⟨fun b ↦ ?_, fun b ↦ ?_⟩
    · obtain ⟨x, rfl⟩ := hf b; rw [← f.map_star]; exact ih ⟨star a x, ha'.1 x, rfl⟩
    · obtain ⟨x, rfl⟩ := hf b
      rw [← f.map_add, ← f.map_sub, ← f.map_sub]
      exact ih ⟨a + x - a - x, ha'.2 x, rfl⟩

/-- Surjective skew left brace homomorphisms transport `upperCentralSeries` forward:
$f(\zeta_n(A)) \le \zeta_n(B)$. -/
theorem map_upperCentralSeries_le {f : SkewLeftBraceHom A B} (hf : Function.Surjective f) (n : ℕ) :
    (upperCentralSeries A n).map hf ≤ upperCentralSeries B n := by
  induction n with
  | zero =>
    rintro _ ⟨a, ha, rfl⟩
    have ha' : a = 0 := Ideal.mem_bot.mp ha
    rw [ha', f.map_zero]
    exact zero_mem _
  | succ n ih =>
    rintro _ ⟨a, ha, rfl⟩
    have ha' : a ∈ upperCentralSeries A (n + 1) := ha
    rw [mem_upperCentralSeries_succ_iff] at ha' ⊢
    refine ⟨fun b ↦ ?_, fun b ↦ ?_, fun b ↦ ?_⟩
    · obtain ⟨x, rfl⟩ := hf b; rw [← f.map_star]; exact ih ⟨_, ha'.1 x, rfl⟩
    · obtain ⟨x, rfl⟩ := hf b; rw [← f.map_star]; exact ih ⟨_, ha'.2.1 x, rfl⟩
    · obtain ⟨x, rfl⟩ := hf b
      rw [← f.map_add, ← f.map_sub, ← f.map_sub]
      exact ih ⟨_, ha'.2.2 x, rfl⟩

/-- **Extended right series and socle adjunction** (step form):
$R_s^{n+1}(X, A) \le \mathrm{Soc}_m(A) \iff R_s^n(X, A) \le \mathrm{Soc}_{m+1}(A)$. -/
theorem extRightSeries_succ_le_upperSocleSeries_iff (X : Set A) (n m : ℕ) :
    extRightSeries X Set.univ (n + 1) ≤ (upperSocleSeries A m).toAddSubgroup ↔
      extRightSeries X Set.univ n ≤ (upperSocleSeries A (m + 1)).toAddSubgroup := by
  rw [extRightSeries_succ, sup_le_iff, starSubgroup_le_iff, addCommSubgroup_le_iff]
  constructor
  · rintro ⟨hstar, hcomm⟩ x hx
    rw [Ideal.mem_toAddSubgroup, mem_upperSocleSeries_succ_iff]
    exact ⟨fun b ↦ hstar x hx b (Set.mem_univ b), fun b ↦ hcomm x hx b (Set.mem_univ b)⟩
  · intro h
    refine ⟨fun x hx b _ ↦ ?_, fun x hx b _ ↦ ?_⟩
    · exact (mem_upperSocleSeries_succ_iff.mp (h hx)).1 b
    · exact (mem_upperSocleSeries_succ_iff.mp (h hx)).2 b

/-- **Extended right series and socle adjunction** (iterated form):
$R_s^n(X, A) \le \mathrm{Soc}_m(A) \iff \langle X \rangle_+ \le \mathrm{Soc}_{m + n}(A)$. -/
theorem extRightSeries_le_upperSocleSeries_iff (X : Set A) (n m : ℕ) :
    extRightSeries X Set.univ n ≤ (upperSocleSeries A m).toAddSubgroup ↔
      AddSubgroup.closure X ≤ (upperSocleSeries A (m + n)).toAddSubgroup := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    rw [extRightSeries_succ_le_upperSocleSeries_iff, ih, Nat.add_right_comm m 1 n, Nat.add_assoc]

/-- Vanishing of $R_s^n(X, A)$ is equivalent to $X \subseteq \mathrm{Soc}_n(A)$. -/
theorem extRightSeries_eq_bot_iff_subset_upperSocleSeries (X : Set A) (n : ℕ) :
    extRightSeries X Set.univ n = ⊥ ↔ X ⊆ upperSocleSeries A n := by
  rw [← le_bot_iff, ← Ideal.toAddSubgroup_bot, ← upperSocleSeries_zero (A := A),
    extRightSeries_le_upperSocleSeries_iff, Nat.zero_add, AddSubgroup.closure_le]
  rfl

variable (A) in
/-- A skew left brace $A$ is **socle nilpotent** (`SkewLeftBrace.IsSocleNilpotent A`) if
$\mathrm{Soc}_n(A) = \top$ for some $n \in \mathbb{N}$. -/
class IsSocleNilpotent : Prop where
  /-- Termination of the ascending socle series at `⊤`. -/
  exists_upperSocleSeries_eq_top : ∃ n : ℕ, upperSocleSeries A n = ⊤

variable (A) in
/-- Characterization of `SkewLeftBrace.IsSocleNilpotent`. -/
@[simp, grind =] theorem isSocleNilpotent_iff :
    IsSocleNilpotent A ↔ ∃ n : ℕ, upperSocleSeries A n = ⊤ :=
  ⟨fun h ↦ h.exists_upperSocleSeries_eq_top, fun h ↦ ⟨h⟩⟩

/-- $A$ is socle nilpotent if and only if $R_s^n(A, A) = \bot$ for some $n \in \mathbb{N}$. -/
theorem isSocleNilpotent_iff_extRightSeries :
    IsSocleNilpotent A ↔ ∃ n : ℕ, extRightSeries (Set.univ : Set A) Set.univ n = ⊥ := by
  rw [isSocleNilpotent_iff]
  refine exists_congr fun n ↦ ?_
  rw [extRightSeries_eq_bot_iff_subset_upperSocleSeries, eq_top_iff]
  exact ⟨fun h x _ ↦ h (Set.mem_univ x), fun h x _ ↦ h (Ideal.mem_top x)⟩

/-- Surjective skew left brace homomorphisms preserve socle nilpotency. -/
theorem IsSocleNilpotent.of_surjective [hA : IsSocleNilpotent A] (f : SkewLeftBraceHom A B)
    (hf : Function.Surjective f) : IsSocleNilpotent B := by
  obtain ⟨n, hn⟩ := (isSocleNilpotent_iff A).mp hA
  refine (isSocleNilpotent_iff B).mpr ⟨n, top_le_iff.mp ?_⟩
  refine le_trans ?_ (map_upperSocleSeries_le hf n)
  intro b _
  obtain ⟨a, rfl⟩ := hf b
  exact ⟨a, hn ▸ Ideal.mem_top a, rfl⟩

/-- Every quotient of a socle nilpotent skew left brace is socle nilpotent. -/
instance instIsSocleNilpotentQuotient [IsSocleNilpotent A] (I : Ideal A) :
    IsSocleNilpotent (A ⧸ I.toAddSubgroup) :=
  IsSocleNilpotent.of_surjective (Ideal.Quotient.mk I) (Ideal.Quotient.mk_surjective I)

/-- Skew left brace isomorphisms preserve socle nilpotency. -/
theorem isSocleNilpotent_congr (e : SkewLeftBraceEquiv A B) :
    IsSocleNilpotent A ↔ IsSocleNilpotent B :=
  ⟨fun _ ↦ IsSocleNilpotent.of_surjective e.toSkewLeftBraceHom e.surjective,
   fun _ ↦ IsSocleNilpotent.of_surjective e.symm.toSkewLeftBraceHom e.symm.surjective⟩

/-- Every subbrace of a socle nilpotent skew left brace is socle nilpotent. -/
instance instIsSocleNilpotentSubtype [hA : IsSocleNilpotent A] (S : Subbrace A) :
    IsSocleNilpotent S := by
  obtain ⟨n, hn⟩ := isSocleNilpotent_iff_extRightSeries.mp hA
  refine isSocleNilpotent_iff_extRightSeries.mpr ⟨n, eq_bot_iff.mpr fun x hx ↦ ?_⟩
  have hmap : S.subtype x ∈
      (extRightSeries (Set.univ : Set S) Set.univ n).map S.subtype.toAddMonoidHom :=
    AddSubgroup.mem_map_of_mem _ hx
  rw [map_extRightSeries] at hmap
  have hle : extRightSeries (S.subtype '' Set.univ) (S.subtype '' Set.univ) n ≤
      extRightSeries (Set.univ : Set A) Set.univ n :=
    (extRightSeries_mono_left (Set.subset_univ _) _ n).trans
      (extRightSeries_mono_right _ (Set.subset_univ _) n)
  exact AddSubgroup.mem_bot.mpr (S.subtype_injective (AddSubgroup.mem_bot.mp (hn ▸ hle hmap)))

variable (A) in
/-- A skew left brace $A$ is **centrally nilpotent** (`SkewLeftBrace.IsCentrallyNilpotent A`) if
$\zeta_n(A) = \top$ for some $n \in \mathbb{N}$. -/
class IsCentrallyNilpotent : Prop where
  /-- Termination of the ascending central series at `⊤`. -/
  exists_upperCentralSeries_eq_top : ∃ n : ℕ, upperCentralSeries A n = ⊤

variable (A) in
/-- Characterization of `SkewLeftBrace.IsCentrallyNilpotent`. -/
@[simp, grind =] theorem isCentrallyNilpotent_iff :
    IsCentrallyNilpotent A ↔ ∃ n : ℕ, upperCentralSeries A n = ⊤ :=
  ⟨fun h ↦ h.exists_upperCentralSeries_eq_top, fun h ↦ ⟨h⟩⟩

/-- Every centrally nilpotent skew left brace is socle nilpotent. -/
instance IsCentrallyNilpotent.toIsSocleNilpotent [hA : IsCentrallyNilpotent A] :
    IsSocleNilpotent A := by
  obtain ⟨n, hn⟩ := (isCentrallyNilpotent_iff A).mp hA
  exact ⟨n, top_le_iff.mp (hn ▸ upperCentralSeries_le_upperSocleSeries n)⟩

/-- Every abelian skew left brace is centrally nilpotent. -/
theorem IsAbelian.isCentrallyNilpotent (h : IsAbelian A) :
    IsCentrallyNilpotent A :=
  ⟨1, by rw [upperCentralSeries_one, isAbelian_iff.mp h]⟩

/-- Surjective skew left brace homomorphisms preserve central nilpotency. -/
theorem IsCentrallyNilpotent.of_surjective [hA : IsCentrallyNilpotent A]
    (f : SkewLeftBraceHom A B) (hf : Function.Surjective f) : IsCentrallyNilpotent B := by
  obtain ⟨n, hn⟩ := (isCentrallyNilpotent_iff A).mp hA
  refine (isCentrallyNilpotent_iff B).mpr ⟨n, top_le_iff.mp ?_⟩
  refine le_trans ?_ (map_upperCentralSeries_le hf n)
  intro b _
  obtain ⟨a, rfl⟩ := hf b
  exact ⟨a, hn ▸ Ideal.mem_top a, rfl⟩

/-- Every quotient of a centrally nilpotent skew left brace is centrally nilpotent. -/
instance instIsCentrallyNilpotentQuotient [IsCentrallyNilpotent A] (I : Ideal A) :
    IsCentrallyNilpotent (A ⧸ I.toAddSubgroup) :=
  IsCentrallyNilpotent.of_surjective (Ideal.Quotient.mk I) (Ideal.Quotient.mk_surjective I)

/-- Skew left brace isomorphisms preserve central nilpotency. -/
theorem isCentrallyNilpotent_congr (e : SkewLeftBraceEquiv A B) :
    IsCentrallyNilpotent A ↔ IsCentrallyNilpotent B :=
  ⟨fun _ ↦ IsCentrallyNilpotent.of_surjective e.toSkewLeftBraceHom e.surjective,
   fun _ ↦ IsCentrallyNilpotent.of_surjective e.symm.toSkewLeftBraceHom e.symm.surjective⟩

end SocleAndCenter

/-! ### 4. Nontrivial Witnesses -/

section Witnesses

/-- **Positive witness**: `TrivialLeftBrace (ZMod 2)` is a nontrivial abelian (hence centrally,
socle, left, and right nilpotent) skew left brace. -/
theorem exists_nontrivial_isAbelian :
    ∃ (A : Type) (_ : SkewLeftBrace A),
      Nontrivial A ∧ IsAbelian A ∧ IsCentrallyNilpotent A ∧ IsSocleNilpotent A ∧
        IsLeftNilpotent A ∧ IsRightNilpotent A := by
  have hab : IsAbelian (TrivialLeftBrace (ZMod 2)) := by
    rw [isAbelian_iff_socle_eq_top, eq_top_iff]
    intro a _
    refine mem_socle_iff.mpr ⟨fun b ↦ ?_, add_comm a⟩
    rw [lambdaFun_apply, TrivialLeftBrace.isTrivial a b, neg_add_cancel_left]
  have hcent : IsCentrallyNilpotent (TrivialLeftBrace (ZMod 2)) := hab.isCentrallyNilpotent
  have htriv : IsTrivial (TrivialLeftBrace (ZMod 2)) := TrivialLeftBrace.isTrivial
  exact ⟨TrivialLeftBrace (ZMod 2), inferInstance, inferInstance, hab, hcent,
    inferInstance, htriv.isLeftNilpotent, htriv.isRightNilpotent⟩

/-- **Separation witness (`IsCentrallyNilpotent` vs. `IsAbelian`)**: `ZMod4LeftBrace` is a
nontrivial centrally nilpotent (class $2$), left nilpotent, and right nilpotent skew left brace
that is not abelian ($\zeta(A) \ne \top$). -/
theorem exists_nontrivial_isCentrallyNilpotent_not_isAbelian :
    ∃ (A : Type) (_ : SkewLeftBrace A),
      Nontrivial A ∧ IsCentrallyNilpotent A ∧ IsLeftNilpotent A ∧ IsRightNilpotent A ∧
        ¬ IsAbelian A := by
  have hstar2 : ∀ x y z : ZMod4LeftBrace,
      star x (star y z) = 0 ∧ star (star x y) z = 0 := by
    rintro ⟨x⟩ ⟨y⟩ ⟨z⟩
    constructor <;> (ext; revert x y z; decide)
  have hcomm_zero : ∀ u v : ZMod4LeftBrace, u + v - u - v = 0 := fun u v ↦ by
    rw [add_comm u v, add_sub_cancel_right, sub_self]
  have hcent : IsCentrallyNilpotent ZMod4LeftBrace := by
    refine ⟨2, eq_top_iff.mpr fun a _ ↦ ?_⟩
    rw [mem_upperCentralSeries_succ_iff]
    refine ⟨fun b ↦ ?_, fun b ↦ ?_, fun b ↦ ?_⟩
    · rw [mem_upperCentralSeries_succ_iff, upperCentralSeries_zero]
      exact ⟨fun c ↦ Ideal.mem_bot.mpr (hstar2 a b c).2,
        fun c ↦ Ideal.mem_bot.mpr (hstar2 c a b).1,
        fun c ↦ Ideal.mem_bot.mpr (hcomm_zero (star a b) c)⟩
    · rw [mem_upperCentralSeries_succ_iff, upperCentralSeries_zero]
      exact ⟨fun c ↦ Ideal.mem_bot.mpr (hstar2 b a c).2,
        fun c ↦ Ideal.mem_bot.mpr (hstar2 c b a).1,
        fun c ↦ Ideal.mem_bot.mpr (hcomm_zero (star b a) c)⟩
    · rw [hcomm_zero a b]
      exact zero_mem _
  have hleft : IsLeftNilpotent ZMod4LeftBrace := by
    refine isLeftNilpotent_iff_leftSeries.mpr ⟨2, eq_bot_iff.mpr ?_⟩
    rw [leftSeries_succ, starSubgroup_le_iff]
    intro x _ y hy
    have hL : starSubgroup (Set.univ : Set ZMod4LeftBrace)
        (AddSubgroup.closure (Set.univ : Set ZMod4LeftBrace)) ≤
        { carrier := {w : ZMod4LeftBrace | star x w = 0}
          zero_mem' := by rw [Set.mem_ofPred_eq, star_zero_right]
          add_mem' := fun {u v} hu hv ↦ by
            rw [Set.mem_ofPred_eq, star_add, hu, hv, zero_add, add_zero, sub_self]
          neg_mem' := fun {u} hu ↦ by
            rw [Set.mem_ofPred_eq, star_neg, hu, sub_zero, neg_add_cancel] } :=
      starSubgroup_le_iff.mpr fun a _ b _ ↦ (hstar2 x a b).1
    exact AddSubgroup.mem_bot.mpr (hL hy)
  have hright : IsRightNilpotent ZMod4LeftBrace := by
    refine isRightNilpotent_iff_rightSeries.mpr ⟨2, eq_bot_iff.mpr ?_⟩
    rw [rightSeries_succ, starSubgroup_le_iff]
    intro x hx y _
    have hR : starSubgroup (AddSubgroup.closure (Set.univ : Set ZMod4LeftBrace))
        (Set.univ : Set ZMod4LeftBrace) ≤
        { carrier := {w : ZMod4LeftBrace | star w y = 0}
          zero_mem' := by rw [Set.mem_ofPred_eq, star_zero_left]
          add_mem' := fun {u v} hu hv ↦ by
            have huv : u + v = u * lambdaFun u⁻¹ v := add_eq_mul_lambdaFun_inv u v
            have hlu : star (lambdaFun u⁻¹ v) y = 0 := by
              rcases u with ⟨u⟩; rcases v with ⟨v⟩; rcases y with ⟨y⟩
              ext; revert u v y; decide
            rw [Set.mem_ofPred_eq, huv, mul_star, hlu, star_zero_right, hu, add_zero, add_zero]
          neg_mem' := fun {u} hu ↦ by
            rcases u with ⟨u⟩; rcases y with ⟨y⟩
            change star (-ZMod4LeftBrace.mk u) (ZMod4LeftBrace.mk y) = 0
            have hu' : star (ZMod4LeftBrace.mk u) (ZMod4LeftBrace.mk y) = 0 := hu
            revert u y hu'; decide } :=
      starSubgroup_le_iff.mpr fun a _ b _ ↦ (hstar2 a b y).2
    exact AddSubgroup.mem_bot.mpr (hR hx)
  have hnotab : ¬ IsAbelian ZMod4LeftBrace := by
    rw [isAbelian_iff_socle_eq_top]
    intro htop
    have hm := mem_socle_iff.mp (htop ▸ Ideal.mem_top (ZMod4LeftBrace.mk 1))
    exact ZMod4LeftBrace.lambda_mk1_mk1_ne (hm.1 (ZMod4LeftBrace.mk 1))
  exact ⟨ZMod4LeftBrace, inferInstance, inferInstance, hcent, hleft, hright, hnotab⟩

end Witnesses

end SkewLeftBrace
