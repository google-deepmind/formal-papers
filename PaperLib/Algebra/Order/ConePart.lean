module

public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Geometry.Convex.Cone.Pointed

/-!
# Cone Dominance and Birkhoff–Thompson Part Decomposition of Pointed Cones

Even when a pointed cone $C \subseteq E$ lacks a global order unit, each element $y \in E$
generates a relative absorption zone $\{x \in E \mid \exists r \ge 0,\; r \cdot y - x \in C\}$, and
mutual positive-scalar comparability partitions $C$ into intrinsic *Birkhoff–Thompson parts*
(also called *Archimedean components* of $C$).

This module develops cone dominance (`PaperLib.PointedCone.Dominates`), the Birkhoff–Thompson
part relation (`PaperLib.PointedCone.SamePart`), the induced setoid
(`PaperLib.PointedCone.partSetoid`) and quotient of parts (`PaperLib.PointedCone.Part`,
`PaperLib.PointedCone.toPart`), lineality apex characterizations, subcone and order-convexity
geometry (`PaperLib.PointedCone.partConvexCone`, `PaperLib.PointedCone.convex_setOf_samePart`),
open-ray coarsening (`PaperLib.PointedCone.SamePart.of_sameRay`), positive linear map functoriality
(`PaperLib.PointedCone.Part.map`), and concrete positive and negative separation witnesses over
$\mathbb{Q}$.

## Main declarations

- `PaperLib.PointedCone.Dominates`: relative cone-dominance preorder relation (`Dominates C y x`
  meaning $\exists r \ge 0,\; r \cdot y - x \in C$).
- `PaperLib.PointedCone.dominates_refl`, `PaperLib.PointedCone.Dominates.trans`,
  `PaperLib.PointedCone.dominates_zero_left_iff`, `PaperLib.PointedCone.dominates_zero_right`,
  `PaperLib.PointedCone.dominates_of_sub_mem`, `PaperLib.PointedCone.Dominates.add_right`,
  `PaperLib.PointedCone.Dominates.smul_right`, `PaperLib.PointedCone.Dominates.map`,
  `PaperLib.PointedCone.dominates_map_equiv_iff`, `PaperLib.PointedCone.Dominates.of_prod`,
  `PaperLib.PointedCone.dominates_prod_iff_of_mem`: preorder laws, zero dominance, conical closure,
  linear functoriality, and product characterizations of cone dominance.
- `PaperLib.PointedCone.exists_dominates_fst_and_snd_not_dominates_prod`: counterexample showing
  necessity of cone membership for converse product dominance on $\mathbb{Q} \times \mathbb{Q}$.
- `PaperLib.PointedCone.SamePart`: Birkhoff–Thompson mutual positive-scalar part relation on $C$.
- `PaperLib.PointedCone.partSetoid`, `PaperLib.PointedCone.Part`, `PaperLib.PointedCone.toPart`,
  `PaperLib.PointedCone.Part.ind`: bundled setoid on $C$, quotient type of Birkhoff–Thompson parts,
  canonical surjection $C \to \mathrm{Part}(C)$, and quotient induction principle.
- `PaperLib.PointedCone.samePart_zero_right_iff_mem_lineal`,
  `PaperLib.PointedCone.samePart_zero_left_iff_mem_lineal`,
  `PaperLib.PointedCone.samePart_zero_right_iff_eq_zero`: characterization of the part of $0$ as
  the lineality space $\mathrm{lineal}(C) = C \cap (-C)$ (and $\{0\}$ when $C$ is salient).
- `PaperLib.PointedCone.SamePart.add_left`, `PaperLib.PointedCone.SamePart.add_right`,
  `PaperLib.PointedCone.SamePart.units_smul_left`,
  `PaperLib.PointedCone.SamePart.of_sub_mem_of_sub_mem`, `PaperLib.PointedCone.SamePart.smul_left`,
  `PaperLib.PointedCone.SamePart.smul_right`, `PaperLib.PointedCone.partConvexCone`,
  `PaperLib.PointedCone.convex_setOf_samePart`: additive, unit-scaling, order-convexity, and
  convex-subcone geometry of Birkhoff–Thompson parts.
- `PaperLib.PointedCone.SamePart.of_sameRay`,
  `PaperLib.PointedCone.sub_smul_and_smul_sub_mem_of_map_le`, `PaperLib.PointedCone.SamePart.map`,
  `PaperLib.PointedCone.samePart_map_equiv_iff`, `PaperLib.PointedCone.Part.map`: open-ray
  coarsening and functoriality of parts along cone-preserving linear maps.
- `PaperLib.PointedCone.samePart_one_one_two_three_prod_positive`,
  `PaperLib.PointedCone.not_samePart_one_zero_one_one_prod_positive`: concrete non-degeneracy
  witnesses on the standard quadrant cone in $\mathbb{Q} \times \mathbb{Q}$.
-/

public section

namespace PaperLib.PointedCone

section Dominates

variable {R E : Type*} [Ring R] [PartialOrder R] [IsOrderedRing R] [AddCommGroup E] [Module R E]

/-- Over an ordered ring $R$, an element $y \in E$ *cone-dominates* $x \in E$ relative to a pointed
cone $C \subseteq E$ (`Dominates C y x`) if there exists $r \in R$ with $0 \le r$ such that
$r \cdot y - x \in C$. -/
@[expose]
def Dominates (C : _root_.PointedCone R E) (y x : E) : Prop :=
  ∃ r : R, 0 ≤ r ∧ r • y - x ∈ C

/-- Definitional equality for `PaperLib.PointedCone.Dominates`. -/
theorem dominates_def (C : _root_.PointedCone R E) (y x : E) :
    Dominates C y x = (∃ r : R, 0 ≤ r ∧ r • y - x ∈ C) :=
  rfl

/-- Logical characterization of `PaperLib.PointedCone.Dominates` by the existence of a nonnegative
scalar $r \ge 0$ with $r \cdot y - x \in C$. -/
@[grind =]
theorem dominates_iff (C : _root_.PointedCone R E) (y x : E) :
    Dominates C y x ↔ ∃ r : R, 0 ≤ r ∧ r • y - x ∈ C :=
  Iff.rfl

/-- Every vector cone-dominates itself relative to any pointed cone $C$ (taking $r = 1 \ge 0$). -/
@[refl]
theorem dominates_refl (C : _root_.PointedCone R E) (x : E) : Dominates C x x :=
  ⟨1, zero_le_one, by simp⟩

/-- Cone dominance is transitive: if $z$ cone-dominates $y$ and $y$ cone-dominates $x$ relative to
$C$, then $z$ cone-dominates $x$ relative to $C$. -/
theorem Dominates.trans {C : _root_.PointedCone R E} {z y x : E}
    (hzy : Dominates C z y) (hyx : Dominates C y x) : Dominates C z x := by
  obtain ⟨r₂, hr₂, h₂⟩ := hzy
  obtain ⟨r₁, hr₁, h₁⟩ := hyx
  refine ⟨r₁ * r₂, mul_nonneg hr₁ hr₂, ?_⟩
  have hmem : r₁ • (r₂ • z - y) + (r₁ • y - x) ∈ C :=
    C.add_mem (C.smul_mem hr₁ h₂) h₁
  rwa [smul_sub, ← mul_smul, sub_add_sub_cancel] at hmem

/-- The zero vector cone-dominates $x$ relative to $C$ if and only if $-x \in C$. -/
@[simp]
theorem dominates_zero_left_iff (C : _root_.PointedCone R E) (x : E) :
    Dominates C 0 x ↔ -x ∈ C :=
  ⟨fun ⟨_, _, h⟩ ↦ by simpa using h, fun hx ↦ ⟨0, le_rfl, by simpa using hx⟩⟩

/-- Every vector cone-dominates $0$ relative to any pointed cone $C$ (taking $r = 0$). -/
@[simp]
theorem dominates_zero_right (C : _root_.PointedCone R E) (y : E) :
    Dominates C y 0 :=
  ⟨0, le_rfl, by simp⟩

/-- Cone order compatibility: if $y - x \in C$, then $y$ cone-dominates $x$ relative to $C$. -/
theorem dominates_of_sub_mem {C : _root_.PointedCone R E} {y x : E} (h : y - x ∈ C) :
    Dominates C y x :=
  ⟨1, zero_le_one, by simpa using h⟩

/-- Conical additivity in the dominated variable: if $y$ cone-dominates both $x_1$ and $x_2$
relative to $C$, then $y$ cone-dominates $x_1 + x_2$. -/
theorem Dominates.add_right {C : _root_.PointedCone R E} {y x₁ x₂ : E}
    (h₁ : Dominates C y x₁) (h₂ : Dominates C y x₂) :
    Dominates C y (x₁ + x₂) := by
  obtain ⟨r₁, hr₁, hx₁⟩ := h₁
  obtain ⟨r₂, hr₂, hx₂⟩ := h₂
  refine ⟨r₁ + r₂, add_nonneg hr₁ hr₂, ?_⟩
  have hmem : (r₁ • y - x₁) + (r₂ • y - x₂) ∈ C := C.add_mem hx₁ hx₂
  rwa [← add_sub_add_comm, ← add_smul] at hmem

/-- Nonnegative scalar closure in the dominated variable: if $y$ cone-dominates $x$ relative to $C$
and $0 \le s$, then $y$ cone-dominates $s \cdot x$. -/
theorem Dominates.smul_right {C : _root_.PointedCone R E} {y x : E}
    (h : Dominates C y x) {s : R} (hs : 0 ≤ s) :
    Dominates C y (s • x) := by
  obtain ⟨r, hr, hmem⟩ := h
  refine ⟨s * r, mul_nonneg hs hr, ?_⟩
  have hs_mem : s • (r • y - x) ∈ C := C.smul_mem hs hmem
  rwa [smul_sub, ← mul_smul] at hs_mem

end Dominates

section DominatesMapsAndProd

variable {R E F : Type*} [Ring R] [PartialOrder R] [IsOrderedRing R]
  [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]

/-- Linear maps carrying a pointed cone $C \subseteq E$ into $D \subseteq F$ preserve two-sided
scalar cone-sandwich inequalities: if $x - a \cdot y \in C$ and $b \cdot y - x \in C$, then
$f(x) - a \cdot f(y) \in D$ and $b \cdot f(y) - f(x) \in D$. -/
theorem sub_smul_and_smul_sub_mem_of_map_le {C : _root_.PointedCone R E}
    {D : _root_.PointedCone R F} {f : E →ₗ[R] F} (hf : C.map f ≤ D) {x y : E} {a b : R}
    (ha : x - a • y ∈ C) (hb : b • y - x ∈ C) :
    f x - a • f y ∈ D ∧ b • f y - f x ∈ D := by
  refine ⟨?_, ?_⟩
  · have h₁ : f (x - a • y) ∈ D := hf (_root_.PointedCone.mem_map.mpr ⟨x - a • y, ha, rfl⟩)
    rwa [map_sub, map_smul] at h₁
  · have h₂ : f (b • y - x) ∈ D := hf (_root_.PointedCone.mem_map.mpr ⟨b • y - x, hb, rfl⟩)
    rwa [map_sub, map_smul] at h₂

/-- Linear pushforward of cone dominance: if $f : E \to F$ is $R$-linear with $f(C) \subseteq D$
and $y$ cone-dominates $x$ relative to $C$, then $f(y)$ cone-dominates $f(x)$ relative to $D$. -/
theorem Dominates.map {C : _root_.PointedCone R E} {D : _root_.PointedCone R F}
    {f : E →ₗ[R] F} {y x : E} (h : Dominates C y x) (hf : C.map f ≤ D) :
    Dominates D (f y) (f x) := by
  obtain ⟨r, hr, hmem⟩ := h
  refine ⟨r, hr, ?_⟩
  have hf_mem : f (r • y - x) ∈ D := hf (_root_.PointedCone.mem_map.mpr ⟨r • y - x, hmem, rfl⟩)
  rwa [map_sub, map_smul] at hf_mem

/-- $R$-linear equivalences preserve and reflect cone dominance along the image pointed cone. -/
@[simp]
theorem dominates_map_equiv_iff (C : _root_.PointedCone R E) (e : E ≃ₗ[R] F) (y x : E) :
    Dominates (C.map (e : E →ₗ[R] F)) (e y) (e x) ↔ Dominates C y x := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map le_rfl⟩
  have hle : (C.map (e : E →ₗ[R] F)).map (e.symm : F →ₗ[R] E) ≤ C := by
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    simpa using hu
  simpa using h.map hle

/-- Coordinate projection of cone dominance on a product pointed cone $C \times D$. -/
theorem Dominates.of_prod {C : _root_.PointedCone R E} {D : _root_.PointedCone R F}
    {y x : E × F} (h : Dominates (C.prod D) y x) :
    Dominates C y.1 x.1 ∧ Dominates D y.2 x.2 := by
  obtain ⟨r, hr, h₁, h₂⟩ := h
  exact ⟨⟨r, hr, h₁⟩, ⟨r, hr, h₂⟩⟩

/-- Product characterization of cone dominance: when $y \in C \times D$, $y$ cone-dominates $x$
relative to $C \times D$ if and only if $y_1$ cone-dominates $x_1$ relative to $C$ and $y_2$
cone-dominates $x_2$ relative to $D$. -/
theorem dominates_prod_iff_of_mem {C : _root_.PointedCone R E} {D : _root_.PointedCone R F}
    {y x : E × F} (hy : y ∈ C.prod D) :
    Dominates (C.prod D) y x ↔ Dominates C y.1 x.1 ∧ Dominates D y.2 x.2 := by
  refine ⟨Dominates.of_prod, fun ⟨⟨r₁, hr₁, h₁⟩, ⟨r₂, hr₂, h₂⟩⟩ ↦ ?_⟩
  refine ⟨r₁ + r₂, add_nonneg hr₁ hr₂, ?_, ?_⟩
  · have hmem : (r₁ • y.1 - x.1) + r₂ • y.1 ∈ C :=
      C.add_mem h₁ (C.smul_mem hr₂ hy.1)
    rwa [sub_add_eq_add_sub, ← add_smul] at hmem
  · have hmem : r₁ • y.2 + (r₂ • y.2 - x.2) ∈ D :=
      D.add_mem (D.smul_mem hr₁ hy.2) h₂
    rwa [← add_sub_assoc, ← add_smul] at hmem

end DominatesMapsAndProd

section ProductDominanceCounterexample

/-- Necessity of cone membership in `PaperLib.PointedCone.dominates_prod_iff_of_mem`: on
$\mathbb{Q} \times \mathbb{Q}$ with $C = \mathbb{Q}_{\ge 0}$, the pair $y = (-1, 1)$ and
$x = (0, 1)$ satisfies coordinatewise dominance yet $y$ does not cone-dominate $x$ relative to
$C \times C$. -/
theorem exists_dominates_fst_and_snd_not_dominates_prod :
    ∃ y x : ℚ × ℚ,
      Dominates (_root_.PointedCone.positive ℚ ℚ) y.1 x.1 ∧
        Dominates (_root_.PointedCone.positive ℚ ℚ) y.2 x.2 ∧
        ¬ Dominates ((_root_.PointedCone.positive ℚ ℚ).prod (_root_.PointedCone.positive ℚ ℚ))
            y x := by
  refine ⟨(-1, 1), (0, 1), dominates_zero_right _ (-1), dominates_refl _ 1, ?_⟩
  rintro ⟨r, _, h₁, h₂⟩
  change 0 ≤ r • (-1 : ℚ) - 0 at h₁
  change 0 ≤ r • (1 : ℚ) - 1 at h₂
  simp only [smul_eq_mul, mul_neg, mul_one, sub_zero, Left.nonneg_neg_iff, sub_nonneg] at h₁ h₂
  exact not_le_of_gt zero_lt_one (h₂.trans h₁)

end ProductDominanceCounterexample

section SamePart

variable {R E : Type*} [Ring R] [PartialOrder R] [IsStrictOrderedRing R]
  [AddCommGroup E] [Module R E]

/-- Over a strictly ordered ring $R$, elements $x, y \in E$ lie in the *same Birkhoff–Thompson
part* of a pointed cone $C \subseteq E$ (`SamePart C x y`) if $x \in C$, $y \in C$, and there exist
strictly positive scalars $a, b \in R$ ($0 < a$, $0 < b$) such that $b \cdot x - y \in C$ and
$a \cdot y - x \in C$. -/
@[expose]
def SamePart (C : _root_.PointedCone R E) (x y : E) : Prop :=
  x ∈ C ∧ y ∈ C ∧ ∃ a b : R, 0 < a ∧ 0 < b ∧ b • x - y ∈ C ∧ a • y - x ∈ C

/-- Definitional equality for `PaperLib.PointedCone.SamePart`. -/
theorem samePart_def (C : _root_.PointedCone R E) (x y : E) :
    SamePart C x y =
      (x ∈ C ∧ y ∈ C ∧ ∃ a b : R, 0 < a ∧ 0 < b ∧ b • x - y ∈ C ∧ a • y - x ∈ C) :=
  rfl

/-- Logical characterization of `PaperLib.PointedCone.SamePart` by cone membership and mutual
positive scalar comparability. -/
@[grind =]
theorem samePart_iff (C : _root_.PointedCone R E) (x y : E) :
    SamePart C x y ↔
      x ∈ C ∧ y ∈ C ∧ ∃ a b : R, 0 < a ∧ 0 < b ∧ b • x - y ∈ C ∧ a • y - x ∈ C :=
  Iff.rfl

/-- If `SamePart C x y`, then $x \in C$. -/
theorem SamePart.left_mem {C : _root_.PointedCone R E} {x y : E} (h : SamePart C x y) : x ∈ C :=
  h.1

/-- If `SamePart C x y`, then $y \in C$. -/
theorem SamePart.right_mem {C : _root_.PointedCone R E} {x y : E} (h : SamePart C x y) : y ∈ C :=
  h.2.1

/-- If `SamePart C x y`, then $x$ cone-dominates $y$ relative to $C$. -/
theorem SamePart.dominates {C : _root_.PointedCone R E} {x y : E} (h : SamePart C x y) :
    Dominates C x y := by
  obtain ⟨_, _, _, b, _, hb, hbx, _⟩ := h
  exact ⟨b, hb.le, hbx⟩

/-- If `SamePart C x y`, then $y$ cone-dominates $x$ relative to $C$. -/
theorem SamePart.dominates_symm {C : _root_.PointedCone R E} {x y : E} (h : SamePart C x y) :
    Dominates C y x := by
  obtain ⟨_, _, a, _, ha, _, _, hay⟩ := h
  exact ⟨a, ha.le, hay⟩

/-- Symmetry of the Birkhoff–Thompson part relation `PaperLib.PointedCone.SamePart`. -/
@[symm]
theorem SamePart.symm {C : _root_.PointedCone R E} {x y : E} (h : SamePart C x y) :
    SamePart C y x := by
  obtain ⟨hx, hy, a, b, ha, hb, hbx, hay⟩ := h
  exact ⟨hy, hx, b, a, hb, ha, hay, hbx⟩

/-- Commutativity equivalence for `PaperLib.PointedCone.SamePart`. -/
theorem samePart_comm {C : _root_.PointedCone R E} {x y : E} :
    SamePart C x y ↔ SamePart C y x :=
  ⟨SamePart.symm, SamePart.symm⟩

/-- Transitivity of the Birkhoff–Thompson part relation `PaperLib.PointedCone.SamePart`. -/
theorem SamePart.trans {C : _root_.PointedCone R E} {x y z : E}
    (hxy : SamePart C x y) (hyz : SamePart C y z) : SamePart C x z := by
  obtain ⟨hx, _, a₁, b₁, ha₁, hb₁, hbx, hay⟩ := hxy
  obtain ⟨_, hz, a₂, b₂, ha₂, hb₂, hby, haz⟩ := hyz
  refine ⟨hx, hz, a₁ * a₂, b₂ * b₁, mul_pos ha₁ ha₂, mul_pos hb₂ hb₁, ?_, ?_⟩
  · have h₁ : b₂ • (b₁ • x - y) + (b₂ • y - z) ∈ C :=
      C.add_mem (C.smul_mem hb₂.le hbx) hby
    rwa [smul_sub, ← mul_smul, sub_add_sub_cancel] at h₁
  · have h₂ : a₁ • (a₂ • z - y) + (a₁ • y - x) ∈ C :=
      C.add_mem (C.smul_mem ha₁.le haz) hay
    rwa [smul_sub, ← mul_smul, sub_add_sub_cancel] at h₂

/-- Over a strictly ordered ring $R$, every element $x \in C$ lies in the same Birkhoff–Thompson
part of $C$ as itself. -/
theorem SamePart.refl {C : _root_.PointedCone R E} {x : E} (hx : x ∈ C) : SamePart C x x :=
  ⟨hx, hx, 1, 1, zero_lt_one, zero_lt_one, by simp, by simp⟩

/-- Over a strictly ordered ring $R$, an element $x \in E$ lies in the same Birkhoff–Thompson part
of $C$ as itself if and only if $x \in C$. -/
@[simp]
theorem samePart_self_iff (C : _root_.PointedCone R E) (x : E) :
    SamePart C x x ↔ x ∈ C :=
  ⟨SamePart.left_mem, SamePart.refl⟩

/-- When $C$ is salient, an element $x \in E$ lies in the same Birkhoff–Thompson part of $C$ as $0$
if and only if $x = 0$. -/
theorem samePart_zero_right_iff_eq_zero {C : _root_.PointedCone R E}
    (hC : (C : ConvexCone R E).Salient) {x : E} :
    SamePart C x 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨hx, _, _, _, _, _, _, hay⟩ := h
    have hnx : -x ∈ C := by simpa using hay
    by_contra hx0
    exact hC x hx hx0 hnx
  · rintro rfl
    exact SamePart.refl C.zero_mem

/-- Symmetric form of `PaperLib.PointedCone.samePart_zero_right_iff_eq_zero` when $C$ is salient. -/
theorem samePart_zero_left_iff_eq_zero {C : _root_.PointedCone R E}
    (hC : (C : ConvexCone R E).Salient) {x : E} :
    SamePart C 0 x ↔ x = 0 :=
  samePart_comm.trans (samePart_zero_right_iff_eq_zero hC)

/-- The Birkhoff–Thompson equivalence relation bundled as a `Setoid` on the subtype $C$. -/
@[expose]
def partSetoid (C : _root_.PointedCone R E) : Setoid C where
  r x y := SamePart C x.val y.val
  iseqv := {
    refl := fun x ↦ SamePart.refl x.property
    symm := fun h ↦ h.symm
    trans := fun h₁ h₂ ↦ h₁.trans h₂
  }

/-- Characterization of the setoid relation `PaperLib.PointedCone.partSetoid` on $C$. -/
@[simp, grind =]
theorem partSetoid_r_iff (C : _root_.PointedCone R E) (x y : C) :
    (partSetoid C).r x y ↔ SamePart C x.val y.val :=
  Iff.rfl

/-- The quotient type $\mathrm{Part}(C)$ of Birkhoff–Thompson parts (Archimedean components) of a
pointed cone $C$. -/
@[expose]
def Part (C : _root_.PointedCone R E) : Type _ :=
  Quotient (partSetoid C)

/-- Canonical quotient projection $\pi_C : C \to \mathrm{Part}(C)$ sending a cone element to its
Birkhoff–Thompson part. -/
@[expose]
def toPart (C : _root_.PointedCone R E) (x : C) : Part C :=
  Quotient.mk (partSetoid C) x

/-- Definitional equality for `PaperLib.PointedCone.toPart`. -/
theorem toPart_def (C : _root_.PointedCone R E) (x : C) :
    toPart C x = Quotient.mk (partSetoid C) x :=
  rfl

/-- The canonical projection `PaperLib.PointedCone.toPart` onto $\mathrm{Part}(C)$ is surjective. -/
theorem toPart_surjective (C : _root_.PointedCone R E) :
    Function.Surjective (toPart C) :=
  Quotient.mk_surjective

/-- Two elements of $C$ project to the same Birkhoff–Thompson part in $\mathrm{Part}(C)$ if and
only if they satisfy `PaperLib.PointedCone.SamePart`. -/
@[simp, grind =]
theorem toPart_eq_iff {C : _root_.PointedCone R E} {x y : C} :
    toPart C x = toPart C y ↔ SamePart C (x : E) (y : E) :=
  Quotient.eq

/-- Induction principle for `PaperLib.PointedCone.Part`: to prove a property for every part in
`Part C`, it suffices to prove it for `toPart C x` for every `x : C`. -/
@[elab_as_elim]
theorem Part.ind {C : _root_.PointedCone R E} {motive : Part C → Prop}
    (toPart : ∀ x : C, motive (PaperLib.PointedCone.toPart C x)) (p : Part C) : motive p :=
  Quotient.ind toPart p

/-- Every pointed cone has at least one Birkhoff–Thompson part (represented by the apex $0 \in C$).
-/
instance instNonemptyPart (C : _root_.PointedCone R E) : Nonempty (Part C) :=
  ⟨toPart C ⟨0, C.zero_mem⟩⟩

/-- Additive closure of each Birkhoff–Thompson part on the left: if $y_1$ and $y_2$ lie in the same
part of $C$ as $x$, then $y_1 + y_2$ lies in the same part of $C$ as $x$. -/
theorem SamePart.add_left {C : _root_.PointedCone R E} {y₁ y₂ x : E}
    (h₁ : SamePart C y₁ x) (h₂ : SamePart C y₂ x) :
    SamePart C (y₁ + y₂) x := by
  obtain ⟨hy₁, hx, a₁, b₁, ha₁, hb₁, hby₁, hay₁⟩ := h₁
  obtain ⟨hy₂, _, a₂, b₂, ha₂, hb₂, _, hay₂⟩ := h₂
  have hy₁₂ : y₁ + y₂ ∈ C := C.add_mem hy₁ hy₂
  refine ⟨hy₁₂, hx, a₁ + a₂, b₁ + b₂, add_pos ha₁ ha₂, add_pos hb₁ hb₂, ?_, ?_⟩
  · have hmem : (b₁ • y₁ - x) + (b₁ • y₂ + b₂ • (y₁ + y₂)) ∈ C :=
      C.add_mem hby₁ (C.add_mem (C.smul_mem hb₁.le hy₂) (C.smul_mem hb₂.le hy₁₂))
    have heq : (b₁ • y₁ - x) + (b₁ • y₂ + b₂ • (y₁ + y₂)) = (b₁ + b₂) • (y₁ + y₂) - x := by
      rw [add_smul, smul_add, smul_add, sub_add_eq_add_sub, ← add_assoc]
    rwa [heq] at hmem
  · have hmem : (a₁ • x - y₁) + (a₂ • x - y₂) ∈ C := C.add_mem hay₁ hay₂
    rwa [← add_sub_add_comm, ← add_smul] at hmem

/-- Additive closure of each Birkhoff–Thompson part on the right: if $x$ lies in the same part of
$C$ as both $y_1$ and $y_2$, then $x$ lies in the same part of $C$ as $y_1 + y_2$. -/
theorem SamePart.add_right {C : _root_.PointedCone R E} {x y₁ y₂ : E}
    (h₁ : SamePart C x y₁) (h₂ : SamePart C x y₂) :
    SamePart C x (y₁ + y₂) :=
  (h₁.symm.add_left h₂.symm).symm

/-- Positive unit-scaling closure of each Birkhoff–Thompson part: if $y$ lies in the same part of
$C$ as $x$ and $u \in R^\times$ satisfies $0 < u$ and $0 < u^{-1}$ in $R$, then $u \cdot y$ lies
in the same part of $C$ as $x$. -/
theorem SamePart.units_smul_left {C : _root_.PointedCone R E} {y x : E}
    (h : SamePart C y x) {u : Rˣ} (hu : 0 < (u : R)) (hu_inv : 0 < ((u⁻¹ : Rˣ) : R)) :
    SamePart C (u • y) x := by
  obtain ⟨hy, hx, a, b, ha, hb, hby, hax⟩ := h
  refine ⟨C.smul_mem hu.le hy, hx, (u : R) * a, b * ((u⁻¹ : Rˣ) : R),
    mul_pos hu ha, mul_pos hb hu_inv, ?_, ?_⟩
  · have heq : (b * ((u⁻¹ : Rˣ) : R)) • (u • y) - x = b • y - x := by
      rw [Units.smul_def, smul_smul, mul_assoc, Units.inv_mul, mul_one]
    rwa [heq]
  · have hmem : (u : R) • (a • x - y) ∈ C := C.smul_mem hu.le hax
    rwa [smul_sub, ← mul_smul, ← Units.smul_def] at hmem

/-- Order-convexity of Birkhoff–Thompson parts relative to $C$: if $y_1$ and $y_2$ lie in the same
part of $C$ as $x$, and $z \in E$ satisfies $z - y_1 \in C$ and $y_2 - z \in C$, then $z$ lies in
the same part of $C$ as $x$. -/
theorem SamePart.of_sub_mem_of_sub_mem {C : _root_.PointedCone R E} {y₁ y₂ z x : E}
    (hy₁ : SamePart C y₁ x) (hy₂ : SamePart C y₂ x)
    (hz₁ : z - y₁ ∈ C) (hz₂ : y₂ - z ∈ C) :
    SamePart C z x := by
  obtain ⟨hy₁_mem, hx, _, b₁, _, hb₁, hby₁, _⟩ := hy₁
  obtain ⟨_, _, a₂, _, ha₂, _, _, hay₂⟩ := hy₂
  have hz_mem : z ∈ C := by
    simpa [sub_add_cancel] using C.add_mem hz₁ hy₁_mem
  refine ⟨hz_mem, hx, a₂, b₁, ha₂, hb₁, ?_, ?_⟩
  · have hmem : b₁ • (z - y₁) + (b₁ • y₁ - x) ∈ C :=
      C.add_mem (C.smul_mem hb₁.le hz₁) hby₁
    rwa [smul_sub, sub_add_sub_cancel] at hmem
  · have hmem : (a₂ • x - y₂) + (y₂ - z) ∈ C := C.add_mem hay₂ hz₂
    rwa [sub_add_sub_cancel] at hmem

end SamePart

section SamePartMaps

variable {R E F : Type*} [Ring R] [PartialOrder R] [IsStrictOrderedRing R]
  [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]

/-- Linear maps carrying a pointed cone $C \subseteq E$ into $D \subseteq F$ preserve the
Birkhoff–Thompson part relation. -/
theorem SamePart.map {C : _root_.PointedCone R E} {D : _root_.PointedCone R F}
    {f : E →ₗ[R] F} {x y : E} (h : SamePart C x y) (hf : C.map f ≤ D) :
    SamePart D (f x) (f y) := by
  obtain ⟨hx, hy, a, b, ha, hb, hbx, hay⟩ := h
  refine ⟨hf (_root_.PointedCone.mem_map.mpr ⟨x, hx, rfl⟩),
    hf (_root_.PointedCone.mem_map.mpr ⟨y, hy, rfl⟩), a, b, ha, hb, ?_, ?_⟩
  · have h₁ : f (b • x - y) ∈ D := hf (_root_.PointedCone.mem_map.mpr ⟨b • x - y, hbx, rfl⟩)
    rwa [map_sub, map_smul] at h₁
  · have h₂ : f (a • y - x) ∈ D := hf (_root_.PointedCone.mem_map.mpr ⟨a • y - x, hay, rfl⟩)
    rwa [map_sub, map_smul] at h₂

/-- $R$-linear equivalences preserve and reflect the Birkhoff–Thompson part relation along the
image pointed cone. -/
@[simp]
theorem samePart_map_equiv_iff (C : _root_.PointedCone R E) (e : E ≃ₗ[R] F) (x y : E) :
    SamePart (C.map (e : E →ₗ[R] F)) (e x) (e y) ↔ SamePart C x y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map le_rfl⟩
  have hle : (C.map (e : E →ₗ[R] F)).map (e.symm : F →ₗ[R] E) ≤ C := by
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    simpa using hu
  simpa using h.map hle

/-- Functorial pushforward $\mathrm{Part}(f) : \mathrm{Part}(C) \to \mathrm{Part}(D)$ induced by an
$R$-linear map $f : E \to F$ satisfying $f(C) \subseteq D$. -/
@[expose]
def Part.map {C : _root_.PointedCone R E} {D : _root_.PointedCone R F} (f : E →ₗ[R] F)
    (hf : C.map f ≤ D) : Part C → Part D :=
  Quotient.map' (fun x : C ↦ ⟨f x.val, hf (_root_.PointedCone.mem_map.mpr ⟨x.val, x.property,
    rfl⟩)⟩)
    fun _ _ hxy ↦ hxy.map hf

/-- Definitional equality for `PaperLib.PointedCone.Part.map`. -/
theorem Part.map_def {C : _root_.PointedCone R E} {D : _root_.PointedCone R F} (f : E →ₗ[R] F)
    (hf : C.map f ≤ D) :
    Part.map f hf =
      (Quotient.map' (fun x : C ↦ ⟨f x.val, hf (_root_.PointedCone.mem_map.mpr ⟨x.val, x.property,
        rfl⟩)⟩)
        (fun _ _ hxy ↦ hxy.map hf) : Part C → Part D) :=
  rfl

/-- Evaluation of `PaperLib.PointedCone.Part.map` on a representative `toPart C x`. -/
@[simp, grind =]
theorem Part.map_toPart {C : _root_.PointedCone R E} {D : _root_.PointedCone R F} (f : E →ₗ[R] F)
    (hf : C.map f ≤ D) (x : C) :
    Part.map f hf (toPart C x) =
      toPart D ⟨f x.val, hf (_root_.PointedCone.mem_map.mpr ⟨x.val, x.property, rfl⟩)⟩ :=
  rfl

/-- Identity functoriality of `PaperLib.PointedCone.Part.map`: $\mathrm{Part}(\mathrm{id}_E) =
\mathrm{id}_{\mathrm{Part}(C)}$. -/
@[simp]
theorem Part.map_id (C : _root_.PointedCone R E)
    {hC : C.map (LinearMap.id : E →ₗ[R] E) ≤ C} :
    Part.map (LinearMap.id : E →ₗ[R] E) hC = id := by
  ext p
  induction p using Part.ind
  rfl

/-- Composition functoriality of `PaperLib.PointedCone.Part.map`:
$\mathrm{Part}(g \circ f) = \mathrm{Part}(g) \circ \mathrm{Part}(f)$. -/
theorem Part.map_comp {G : Type*} [AddCommGroup G] [Module R G]
    {C : _root_.PointedCone R E} {D : _root_.PointedCone R F} {K : _root_.PointedCone R G}
    (g : F →ₗ[R] G) (f : E →ₗ[R] F)
    {hg : D.map g ≤ K} {hf : C.map f ≤ D} {hgf : C.map (g.comp f) ≤ K} :
    Part.map (g.comp f) hgf = Part.map g hg ∘ Part.map f hf := by
  ext p
  induction p using Part.ind
  rfl

end SamePartMaps

section LinealApex

variable {R E : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup E] [Module R E]

/-- Over a linearly ordered ring $R$, an element $x \in E$ lies in the same Birkhoff–Thompson part
of $C$ as $0$ if and only if $x \in \mathrm{lineal}(C) = C \cap (-C)$. -/
@[simp]
theorem samePart_zero_right_iff_mem_lineal (C : _root_.PointedCone R E) (x : E) :
    SamePart C x 0 ↔ x ∈ C.lineal := by
  rw [samePart_iff, _root_.PointedCone.mem_lineal]
  refine ⟨fun ⟨hx, _, _, _, _, _, _, hay⟩ ↦ ⟨hx, by simpa using hay⟩,
    fun ⟨hx, hnx⟩ ↦ ⟨hx, C.zero_mem, 1, 1, zero_lt_one, zero_lt_one,
      by simpa using hx, by simpa using hnx⟩⟩

/-- Symmetric form of `PaperLib.PointedCone.samePart_zero_right_iff_mem_lineal`: $0$ and $x$ lie in
the same part of $C$ if and only if $x \in \mathrm{lineal}(C)$. -/
@[simp]
theorem samePart_zero_left_iff_mem_lineal (C : _root_.PointedCone R E) (x : E) :
    SamePart C 0 x ↔ x ∈ C.lineal := by
  rw [samePart_comm, samePart_zero_right_iff_mem_lineal]

end LinealApex

section LinearOrderedFieldGeometry

variable {R E : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup E] [Module R E]

/-- Over a linearly ordered field $R$, each Birkhoff–Thompson part is closed under positive scalar
multiplication on the left: if $y$ lies in the same part of $C$ as $x$ and $0 < c$, then $c \cdot y$
lies in the same part of $C$ as $x$. -/
theorem SamePart.smul_left {C : _root_.PointedCone R E} {y x : E}
    (h : SamePart C y x) {c : R} (hc : 0 < c) :
    SamePart C (c • y) x := by
  simpa using h.units_smul_left (u := Units.mk0 c hc.ne') hc (by simpa using inv_pos.mpr hc)

/-- Over a linearly ordered field $R$, each Birkhoff–Thompson part is closed under positive scalar
multiplication on the right: if $x$ lies in the same part of $C$ as $y$ and $0 < c$, then $x$ lies
in the same part of $C$ as $c \cdot y$. -/
theorem SamePart.smul_right {C : _root_.PointedCone R E} {x y : E}
    (h : SamePart C x y) {c : R} (hc : 0 < c) :
    SamePart C x (c • y) :=
  (h.symm.smul_left hc).symm

/-- Over a linearly ordered field $R$, the Birkhoff–Thompson part
$P_C(x) = \{y \in E \mid \mathrm{SamePart}\; C\; x\; y\}$ bundled as a `ConvexCone R E`. -/
@[expose]
def partConvexCone (C : _root_.PointedCone R E) (x : E) : ConvexCone R E where
  carrier := {y : E | SamePart C x y}
  smul_mem' _ hc _ hy := hy.smul_right hc
  add_mem' _ hy₁ _ hy₂ := hy₁.add_right hy₂

/-- Membership in `PaperLib.PointedCone.partConvexCone` is given by
`PaperLib.PointedCone.SamePart`. -/
@[simp, grind =]
theorem mem_partConvexCone_iff {C : _root_.PointedCone R E} {x y : E} :
    y ∈ partConvexCone C x ↔ SamePart C x y :=
  Iff.rfl

/-- Carrier set of `PaperLib.PointedCone.partConvexCone`. -/
@[simp, norm_cast]
theorem coe_partConvexCone (C : _root_.PointedCone R E) (x : E) :
    (partConvexCone C x : Set E) = {y : E | SamePart C x y} :=
  rfl

/-- For every $x \in C$, the part subcone `partConvexCone C x` is nonempty (containing $x$). -/
theorem partConvexCone_nonempty {C : _root_.PointedCone R E} {x : E} (hx : x ∈ C) :
    (partConvexCone C x : Set E).Nonempty :=
  ⟨x, SamePart.refl hx⟩

/-- Over a linearly ordered field $R$, every Birkhoff–Thompson part
$\{y \in E \mid \mathrm{SamePart}\; C\; x\; y\}$ is convex in $E$. -/
theorem convex_setOf_samePart (C : _root_.PointedCone R E) (x : E) :
    Convex R {y : E | SamePart C x y} :=
  (partConvexCone C x).convex

/-- Open-ray coarsening over a linearly ordered field $R$: any two nonzero vectors $x, y$ on the
same ray in $E$ with $x \in C$ lie in the same Birkhoff–Thompson part of $C$. -/
theorem SamePart.of_sameRay {C : _root_.PointedCone R E} {x y : E}
    (hray : SameRay R x y) (hx : x ∈ C) (hx₀ : x ≠ 0) (hy₀ : y ≠ 0) :
    SamePart C x y := by
  obtain ⟨r, hr, rfl⟩ := hray.exists_pos_left hx₀ hy₀
  exact (SamePart.refl hx).smul_right hr

end LinearOrderedFieldGeometry

section QuadrantWitnesses

/-- Positive non-degeneracy witness on $\mathbb{Q} \times \mathbb{Q}$: for the standard quadrant
cone $\mathbb{Q}_{\ge 0} \times \mathbb{Q}_{\ge 0}$, the distinct interior vectors $(1, 1)$ and
$(2, 3)$ lie in the same Birkhoff–Thompson part (witnessed by $a = 1$ and $b = 3$). -/
theorem samePart_one_one_two_three_prod_positive :
    SamePart ((_root_.PointedCone.positive ℚ ℚ).prod (_root_.PointedCone.positive ℚ ℚ))
      ((1 : ℚ), (1 : ℚ)) ((2 : ℚ), (3 : ℚ)) := by
  rw [samePart_iff]
  refine ⟨by simp, by simp, 1, 3, zero_lt_one, by norm_num, ?_, ?_⟩
  · change 0 ≤ (3 : ℚ) * 1 - 2 ∧ 0 ≤ (3 : ℚ) * 1 - 3
    norm_num
  · change 0 ≤ (1 : ℚ) * 2 - 1 ∧ 0 ≤ (1 : ℚ) * 3 - 1
    norm_num

/-- Negative non-degeneracy witness on $\mathbb{Q} \times \mathbb{Q}$: for the standard quadrant
cone $\mathbb{Q}_{\ge 0} \times \mathbb{Q}_{\ge 0}$, the nonzero edge vector $(1, 0)$ and the
interior vector $(1, 1)$ both belong to the cone yet do not lie in the same Birkhoff–Thompson part.
-/
theorem not_samePart_one_zero_one_one_prod_positive :
    ((1 : ℚ), (0 : ℚ)) ∈
        (_root_.PointedCone.positive ℚ ℚ).prod (_root_.PointedCone.positive ℚ ℚ) ∧
      ((1 : ℚ), (1 : ℚ)) ∈
        (_root_.PointedCone.positive ℚ ℚ).prod (_root_.PointedCone.positive ℚ ℚ) ∧
      ((1 : ℚ), (0 : ℚ)) ≠ 0 ∧
      ((1 : ℚ), (1 : ℚ)) ≠ 0 ∧
      ¬ SamePart ((_root_.PointedCone.positive ℚ ℚ).prod (_root_.PointedCone.positive ℚ ℚ))
          ((1 : ℚ), (0 : ℚ)) ((1 : ℚ), (1 : ℚ)) := by
  refine ⟨by simp, by simp, by simp, by simp, ?_⟩
  rintro ⟨_, _, _, b, _, _, hbx, _⟩
  have h₂ : (0 : ℚ) ≤ b * 0 - 1 := hbx.2
  norm_num at h₂

end QuadrantWitnesses

end PaperLib.PointedCone
