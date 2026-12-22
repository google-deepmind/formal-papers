module

public import PaperLib.Algebra.Loop.Basic
public import PaperLib.Algebra.Loop.Medial
public import PaperLib.Algebra.TQuasigroup.Basic

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Abel

/-!
# Ward Quasigroups, Unipotent Quasigroups, and Paramedial Quasigroups

Foundational theory of unipotent, paramedial, left modular, and Ward quasigroups, building on
`PaperLib.Algebra.Loop.Basic`, `PaperLib.Algebra.Loop.Medial`, and
`PaperLib.Algebra.TQuasigroup.Basic`.

## Main declarations

- `Quasigroup.isMedial_iff_medial`: bridge between `Quasigroup.IsMedial` and `Quasigroup.Medial`.
- `Quasigroup.IsUnipotent`, `Quasigroup.isUnipotent_iff_diag_eq`, `Quasigroup.isUnipotent_prod`:
  unipotent magmas (`∃ q, ∀ x, x * x = q`) and products.
- `Quasigroup.IsParamedial`, `Quasigroup.isParamedial_prod`,
  `Quasigroup.isAffineOp_isParamedial_iff`, `TQuasigroup.isParamedial_tQuasigroup_iff`:
  paramedial magmas (`(x * y) * (z * u) = (u * y) * (z * x)`) and affine criterion `φ² = ψ²`.
- `Quasigroup.IsLeftModular`, `Quasigroup.IsWard`, `Quasigroup.IsWardCardoso`,
  `Quasigroup.isWard_iff_isWardCardoso`: left modular magmas, Polonijo's identity
  `(x * z) * (y * z) = x * y`, and equivalence with Cardoso--da Silva's axioms.
- `Quasigroup.wardNeutral`, `Quasigroup.wardGroup`, `Quasigroup.ward_eq_mul_inv`,
  `Quasigroup.WardOfGroup`: two-way Ward--Cardoso--da Silva correspondence between nonempty Ward
  quasigroups and groups via `x * y = x * y⁻¹`.
- `Quasigroup.IsWard.isMedial_iff_isLeftModular`, `Quasigroup.IsWard.isMedial_iff_comm`:
  subtractive (abelian Ward) quasigroup equivalence with mediality and left modularity, plus
  nontrivial medial and non-medial Ward quasigroup witnesses.

## References

* Wieslaw A. Dudek, Robert A. R. Monzo, *Biquasigroups linear over a group*, arXiv:2105.05505
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v

namespace Quasigroup

/-! ### Medial Bridge, Unipotence, Paramediality, and Left Modularity -/

/-- A quasigroup satisfies `Quasigroup.IsMedial Q` if and only if it satisfies
`Quasigroup.Medial Q`. -/
theorem isMedial_iff_medial {Q : Type*} [Quasigroup Q] : IsMedial Q ↔ Medial Q := by
  rw [isMedial_iff, medial_iff]

/-- A magma `(Q, *)` is **unipotent** if there exists a fixed `q : Q` such that `x * x = q` for
all `x : Q`. -/
def IsUnipotent (Q : Type*) [Mul Q] : Prop :=
  ∃ q : Q, ∀ x : Q, x * x = q

/-- Definitional unfolding of `Quasigroup.IsUnipotent`. -/
theorem isUnipotent_def (Q : Type*) [Mul Q] :
    IsUnipotent Q = (∃ q : Q, ∀ x : Q, x * x = q) :=
  rfl

/-- Equational characterization of `Quasigroup.IsUnipotent`. -/
@[simp, grind =]
theorem isUnipotent_iff {Q : Type*} [Mul Q] :
    IsUnipotent Q ↔ ∃ q : Q, ∀ x : Q, x * x = q :=
  Iff.rfl

/-- In a nonempty magma, unipotence is equivalent to constancy of the diagonal `x * x`. -/
theorem isUnipotent_iff_diag_eq {Q : Type*} [Mul Q] [Nonempty Q] :
    IsUnipotent Q ↔ ∀ x y : Q, x * x = y * y := by
  constructor
  · rintro ⟨q, hq⟩ x y
    rw [hq x, hq y]
  · intro h
    obtain ⟨x₀⟩ := ‹Nonempty Q›
    exact ⟨x₀ * x₀, fun x ↦ h x x₀⟩

/-- The direct product of two unipotent magmas is unipotent. -/
theorem isUnipotent_prod {Q₁ Q₂ : Type*} [Mul Q₁] [Mul Q₂]
    (h₁ : IsUnipotent Q₁) (h₂ : IsUnipotent Q₂) : IsUnipotent (Q₁ × Q₂) := by
  obtain ⟨q₁, hq₁⟩ := h₁
  obtain ⟨q₂, hq₂⟩ := h₂
  exact ⟨(q₁, q₂), fun x ↦ Prod.ext (hq₁ x.1) (hq₂ x.2)⟩

/-- A magma `(Q, *)` is **paramedial** if `(x * y) * (z * u) = (u * y) * (z * x)` for all
`x, y, z, u : Q`. -/
def IsParamedial (Q : Type*) [Mul Q] : Prop :=
  ∀ x y z u : Q, (x * y) * (z * u) = (u * y) * (z * x)

/-- Definitional unfolding of `Quasigroup.IsParamedial`. -/
theorem isParamedial_def (Q : Type*) [Mul Q] :
    IsParamedial Q = (∀ x y z u : Q, (x * y) * (z * u) = (u * y) * (z * x)) :=
  rfl

/-- Equational characterization of `Quasigroup.IsParamedial`. -/
@[simp, grind =]
theorem isParamedial_iff {Q : Type*} [Mul Q] :
    IsParamedial Q ↔ ∀ x y z u : Q, (x * y) * (z * u) = (u * y) * (z * x) :=
  Iff.rfl

/-- The direct product of two paramedial magmas is paramedial. -/
theorem isParamedial_prod {Q₁ Q₂ : Type*} [Mul Q₁] [Mul Q₂]
    (h₁ : IsParamedial Q₁) (h₂ : IsParamedial Q₂) : IsParamedial (Q₁ × Q₂) :=
  fun x y z u ↦ Prod.ext (h₁ x.1 y.1 z.1 u.1) (h₂ x.2 y.2 z.2 u.2)

/-- Paramediality criterion for an unbundled affine operation `x * y = φ x + ψ y + a` on an
additive commutative group: `(Q, *)` is paramedial if and only if `φ² = ψ²` pointwise. -/
theorem isAffineOp_isParamedial_iff {Q : Type*} [Mul Q] [AddCommGroup Q]
    {φ ψ : Q ≃+ Q} {a : Q} (h : IsAffineOp φ ψ a) :
    IsParamedial Q ↔ ∀ x : Q, φ (φ x) = ψ (ψ x) := by
  rw [isAffineOp_iff] at h
  rw [isParamedial_iff]
  constructor
  · intro hpara x
    have h0 := hpara x 0 0 0
    simp only [h, map_zero, add_zero, zero_add] at h0
    have h1 : φ (φ x) + (φ a + ψ a + a) = ψ (ψ x) + (φ a + ψ a + a) := by
      calc φ (φ x) + (φ a + ψ a + a) = φ (φ x + a) + ψ a + a := by rw [map_add]; abel
        _ = φ a + ψ (ψ x + a) + a := h0
        _ = ψ (ψ x) + (φ a + ψ a + a) := by rw [map_add]; abel
    exact add_right_cancel h1
  · intro hsq x y z u
    simp only [h, map_add]
    have hx := hsq x
    have hu := hsq u
    calc φ (φ x) + φ (ψ y) + φ a + (ψ (φ z) + ψ (ψ u) + ψ a) + a
        = ψ (ψ x) + φ (ψ y) + φ a + (ψ (φ z) + φ (φ u) + ψ a) + a := by rw [hx, hu]
      _ = φ (φ u) + φ (ψ y) + φ a + (ψ (φ z) + ψ (ψ x) + ψ a) + a := by abel

/-- A magma `(Q, *)` is **left modular** if `x * (y * z) = z * (y * x)` for all
`x, y, z : Q`. -/
def IsLeftModular (Q : Type*) [Mul Q] : Prop :=
  ∀ x y z : Q, x * (y * z) = z * (y * x)

/-- Definitional unfolding of `Quasigroup.IsLeftModular`. -/
theorem isLeftModular_def (Q : Type*) [Mul Q] :
    IsLeftModular Q = (∀ x y z : Q, x * (y * z) = z * (y * x)) :=
  rfl

/-- Equational characterization of `Quasigroup.IsLeftModular`. -/
@[simp, grind =]
theorem isLeftModular_iff {Q : Type*} [Mul Q] :
    IsLeftModular Q ↔ ∀ x y z : Q, x * (y * z) = z * (y * x) :=
  Iff.rfl

end Quasigroup

namespace TQuasigroup

/-- Paramediality criterion for the bundled `TQuasigroup φ ψ a`: paramediality holds if and
only if `φ² = ψ²` pointwise. -/
theorem isParamedial_tQuasigroup_iff {Q : Type*} [AddCommGroup Q] (φ ψ : Q ≃+ Q) (a : Q) :
    Quasigroup.IsParamedial (TQuasigroup φ ψ a) ↔ ∀ x : Q, φ (φ x) = ψ (ψ x) := by
  let _ : Mul Q := ⟨fun x y ↦ φ x + ψ y + a⟩
  have haff : Quasigroup.IsAffineOp φ ψ a := fun x y ↦ rfl
  have hiff : Quasigroup.IsParamedial (TQuasigroup φ ψ a) ↔ Quasigroup.IsParamedial Q := by
    rw [Quasigroup.isParamedial_iff, Quasigroup.isParamedial_iff]
    constructor
    · intro h x y z u
      exact congrArg TQuasigroup.val (h (of x) (of y) (of z) (of u))
    · intro h x y z u
      exact TQuasigroup.ext (h x.val y.val z.val u.val)
  exact hiff.trans (Quasigroup.isAffineOp_isParamedial_iff haff)

end TQuasigroup

namespace Quasigroup

/-! ### Ward Quasigroups and Cardoso--da Silva Correspondence -/

/-- A magma `(Q, *)` is a **Ward quasigroup** (Polonijo's single-identity characterization) if
`(x * z) * (y * z) = x * y` for all `x, y, z : Q`. -/
def IsWard (Q : Type*) [Mul Q] : Prop :=
  ∀ x y z : Q, (x * z) * (y * z) = x * y

/-- Definitional unfolding of `Quasigroup.IsWard`. -/
theorem isWard_def (Q : Type*) [Mul Q] :
    IsWard Q = (∀ x y z : Q, (x * z) * (y * z) = x * y) :=
  rfl

/-- Equational characterization of `Quasigroup.IsWard`. -/
@[simp, grind =]
theorem isWard_iff {Q : Type*} [Mul Q] :
    IsWard Q ↔ ∀ x y z : Q, (x * z) * (y * z) = x * y :=
  Iff.rfl

/-- Cardoso--da Silva's original axioms for a **Ward quasigroup**: there exists `e : Q` such that
`x * x = e` and `(x * y) * z = x * (z * (e * y))` for all `x, y, z : Q`. -/
def IsWardCardoso (Q : Type*) [Mul Q] : Prop :=
  ∃ e : Q, (∀ x : Q, x * x = e) ∧ ∀ x y z : Q, (x * y) * z = x * (z * (e * y))

/-- Definitional unfolding of `Quasigroup.IsWardCardoso`. -/
theorem isWardCardoso_def (Q : Type*) [Mul Q] :
    IsWardCardoso Q =
      (∃ e : Q, (∀ x : Q, x * x = e) ∧ ∀ x y z : Q, (x * y) * z = x * (z * (e * y))) :=
  rfl

/-- Equational characterization of `Quasigroup.IsWardCardoso`. -/
@[simp, grind =]
theorem isWardCardoso_iff {Q : Type*} [Mul Q] :
    IsWardCardoso Q ↔
      ∃ e : Q, (∀ x : Q, x * x = e) ∧ ∀ x y z : Q, (x * y) * z = x * (z * (e * y)) :=
  Iff.rfl

section WardQuasigroupTheory

variable {Q : Type*} [Quasigroup Q]

private lemma ward_diag_const (hW : IsWard Q) (x y : Q) : x * x = y * y := by
  let u := ldiv x y
  have hu : x * u = y := mul_ldiv_cancel x y
  calc x * x = (x * u) * (x * u) := (hW x x u).symm
    _ = y * y := by rw [hu]

/-- Every nonempty Ward quasigroup is unipotent. -/
theorem IsWard.isUnipotent [Nonempty Q] (hW : IsWard Q) : IsUnipotent Q :=
  isUnipotent_iff_diag_eq.mpr (ward_diag_const hW)

/-- The canonical neutral element `e = x * x` of a nonempty Ward quasigroup `Q`. -/
noncomputable def wardNeutral [Nonempty Q] (_hW : IsWard Q) : Q :=
  let x₀ := Classical.arbitrary Q
  x₀ * x₀

/-- Every diagonal product `x * x` equals `wardNeutral hW`. -/
theorem mul_self_eq_wardNeutral [Nonempty Q] (hW : IsWard Q) (x : Q) :
    x * x = wardNeutral hW :=
  ward_diag_const hW x (Classical.arbitrary Q)

/-- In a Ward quasigroup, `wardNeutral hW` is a right neutral element: `x * e = x`. -/
@[simp]
theorem mul_wardNeutral [Nonempty Q] (hW : IsWard Q) (x : Q) :
    x * wardNeutral hW = x := by
  let z := ldiv x x
  have hz : x * z = x := mul_ldiv_cancel x x
  have h1 := hW x z z
  rw [hz, mul_self_eq_wardNeutral hW z] at h1
  exact h1

/-- In a Ward quasigroup, `e * (e * x) = x`. -/
@[simp]
theorem wardNeutral_mul_wardNeutral_mul [Nonempty Q] (hW : IsWard Q) (x : Q) :
    wardNeutral hW * (wardNeutral hW * x) = x := by
  have h := hW x (wardNeutral hW) x
  rw [mul_self_eq_wardNeutral hW x, mul_wardNeutral hW] at h
  exact h

/-- In a Ward quasigroup, `e * (x * y) = y * x`. -/
theorem wardNeutral_mul_mul [Nonempty Q] (hW : IsWard Q) (x y : Q) :
    wardNeutral hW * (x * y) = y * x := by
  have h := hW y x y
  rwa [mul_self_eq_wardNeutral hW y] at h

/-- In a Ward quasigroup, `(x * y) * z = x * (z * (e * y))`. -/
theorem ward_mul_assoc_cardoso [Nonempty Q] (hW : IsWard Q) (x y z : Q) :
    (x * y) * z = x * (z * (wardNeutral hW * y)) := by
  let e := wardNeutral hW
  have hz : (z * (e * y)) * y = z := by
    calc (z * (e * y)) * y = (z * (e * y)) * (e * (e * y)) := by
          rw [wardNeutral_mul_wardNeutral_mul hW y]
      _ = z * e := hW z e (e * y)
      _ = z := mul_wardNeutral hW z
  calc (x * y) * z = (x * y) * ((z * (e * y)) * y) := by rw [hz]
    _ = x * (z * (e * y)) := hW x (z * (e * y)) y

/-- Polonijo's single identity `Quasigroup.IsWard` is equivalent to Cardoso--da Silva's axioms
`Quasigroup.IsWardCardoso` for any nonempty quasigroup. -/
theorem isWard_iff_isWardCardoso [Nonempty Q] : IsWard Q ↔ IsWardCardoso Q := by
  constructor
  · intro hW
    exact ⟨wardNeutral hW, mul_self_eq_wardNeutral hW, ward_mul_assoc_cardoso hW⟩
  · rintro ⟨e, hdiag, hassoc⟩
    have hinv : ∀ x : Q, e * (e * x) = x := fun x ↦ by
      have h1 := hassoc x x e
      rw [hdiag x, hdiag e] at h1
      exact mul_left_cancel ((hdiag x).trans h1).symm
    have hre : ∀ x : Q, x * e = x := fun x ↦ by
      obtain ⟨y, hy⟩ : ∃ y : Q, x = y * e := ⟨rdiv x e, (rdiv_mul_cancel x e).symm⟩
      have h1 := hassoc y e e
      rw [hinv e] at h1
      rw [hy, h1]
    intro x y z
    have hinner : (y * z) * (e * z) = y := by
      rw [hassoc y z (e * z), hdiag (e * z), hre y]
    rw [hassoc x z (y * z), hinner]

/-- The group structure `(Q, ·)` associated to a nonempty Ward quasigroup `(Q, *)`, with
multiplication `x · y = x * (e * y)`, identity `e = wardNeutral hW`, and inverse `x⁻¹ = e * x`. -/
@[instance_reducible]
noncomputable def wardGroup [Nonempty Q] (hW : IsWard Q) : Group Q where
  mul x y := x * (wardNeutral hW * y)
  mul_assoc x y z := by
    change (x * (wardNeutral hW * y)) * (wardNeutral hW * z) =
      x * (wardNeutral hW * (y * (wardNeutral hW * z)))
    have h1 := ward_mul_assoc_cardoso hW x (wardNeutral hW * y) (wardNeutral hW * z)
    rw [wardNeutral_mul_wardNeutral_mul hW y] at h1
    rw [h1, wardNeutral_mul_mul hW y (wardNeutral hW * z)]
  one := wardNeutral hW
  one_mul x := wardNeutral_mul_wardNeutral_mul hW x
  mul_one x := by
    change x * (wardNeutral hW * wardNeutral hW) = x
    rw [mul_self_eq_wardNeutral hW, mul_wardNeutral hW]
  inv x := wardNeutral hW * x
  inv_mul_cancel x := by
    change (wardNeutral hW * x) * (wardNeutral hW * x) = wardNeutral hW
    exact mul_self_eq_wardNeutral hW _

/-- Formula for multiplication in `wardGroup hW`. -/
@[simp]
theorem wardGroup_mul [Nonempty Q] (hW : IsWard Q) (x y : Q) :
    @HMul.hMul Q Q Q (@instHMul Q (wardGroup hW).toMul) x y = x * (wardNeutral hW * y) :=
  rfl

/-- Identity element in `wardGroup hW`. -/
@[simp]
theorem wardGroup_one [Nonempty Q] (hW : IsWard Q) :
    @OfNat.ofNat Q 1 (@One.toOfNat1 Q (wardGroup hW).toOne) = wardNeutral hW :=
  rfl

/-- Inverse in `wardGroup hW`. -/
@[simp]
theorem wardGroup_inv [Nonempty Q] (hW : IsWard Q) (x : Q) :
    @Inv.inv Q (wardGroup hW).toInv x = wardNeutral hW * x :=
  rfl

/-- Recovering the original Ward quasigroup operation from `wardGroup hW`:
`x * y = x · y⁻¹` in `wardGroup hW`. -/
theorem ward_eq_mul_inv [Nonempty Q] (hW : IsWard Q) (x y : Q) :
    x * y = @HMul.hMul Q Q Q (@instHMul Q (wardGroup hW).toMul) x
      (@Inv.inv Q (wardGroup hW).toInv y) := by
  simp only [wardGroup_mul, wardGroup_inv, wardNeutral_mul_wardNeutral_mul]

/-- A nonempty Ward quasigroup is medial if and only if its associated group `wardGroup hW` is
commutative (so `Q` is a subtractive quasigroup). -/
theorem IsWard.isMedial_iff_comm [Nonempty Q] (hW : IsWard Q) :
    IsMedial Q ↔ ∀ x y : Q, x * (wardNeutral hW * y) = y * (wardNeutral hW * x) := by
  let e := wardNeutral hW
  constructor
  · intro hmed x y
    have h := hmed e (e * x) (e * y) e
    rwa [wardNeutral_mul_wardNeutral_mul hW x, wardNeutral_mul_wardNeutral_mul hW y,
      mul_wardNeutral hW, mul_wardNeutral hW] at h
  · intro hcomm x y u v
    let g := wardGroup hW
    have hmul : ∀ a b : Q, a * b = g.mul a (g.inv b) := ward_eq_mul_inv hW
    have hcm : ∀ a b : Q, g.mul a b = g.mul b a := hcomm
    have hassoc : ∀ a b c : Q, g.mul (g.mul a b) c = g.mul a (g.mul b c) := g.mul_assoc
    have hinv_rev : ∀ a b : Q, g.inv (g.mul a b) = g.mul (g.inv b) (g.inv a) :=
      @mul_inv_rev Q g.toDivisionMonoid
    have hinv_inv : ∀ a : Q, g.inv (g.inv a) = a := wardNeutral_mul_wardNeutral_mul hW
    rw [hmul x y, hmul u v, hmul (g.mul x (g.inv y)) (g.mul u (g.inv v)),
      hmul x u, hmul y v, hmul (g.mul x (g.inv u)) (g.mul y (g.inv v))]
    rw [hinv_rev, hinv_rev, hinv_inv]
    simp only [hassoc]
    congr 1
    rw [← hassoc (g.inv y) v, hcm (g.inv y) v, hassoc v (g.inv y), hcm (g.inv y) (g.inv u),
      ← hassoc v (g.inv u), hcm v (g.inv u), hassoc]

/-- In a nonempty Ward quasigroup, mediality is equivalent to left modularity. -/
theorem IsWard.isMedial_iff_isLeftModular [Nonempty Q] (hW : IsWard Q) :
    IsMedial Q ↔ IsLeftModular Q := by
  rw [hW.isMedial_iff_comm]
  constructor
  · intro hcomm x y z
    let g := wardGroup hW
    have hmul : ∀ a b : Q, a * b = g.mul a (g.inv b) := ward_eq_mul_inv hW
    have hcm : ∀ a b : Q, g.mul a b = g.mul b a := hcomm
    have hassoc : ∀ a b c : Q, g.mul (g.mul a b) c = g.mul a (g.mul b c) := g.mul_assoc
    have hinv_rev : ∀ a b : Q, g.inv (g.mul a b) = g.mul (g.inv b) (g.inv a) :=
      @mul_inv_rev Q g.toDivisionMonoid
    have hinv_inv : ∀ a : Q, g.inv (g.inv a) = a := wardNeutral_mul_wardNeutral_mul hW
    rw [hmul y z, hmul x (g.mul y (g.inv z)), hmul y x, hmul z (g.mul y (g.inv x))]
    rw [hinv_rev, hinv_inv, hinv_rev, hinv_inv, ← hassoc, hcm x z, hassoc]
  · intro hmod x y
    exact hmod x (wardNeutral hW) y

end WardQuasigroupTheory

/-! ### Ward Quasigroup Constructed from a Group -/

/-- Wrapper equipping a group `G` with the Ward quasigroup operation `x * y = x * y⁻¹`. -/
@[ext]
structure WardOfGroup (G : Type*) where
  /-- Wraps an element of `G` into `Quasigroup.WardOfGroup G`. -/
  ofVal ::
  /-- Underlying element of `G`. -/
  val : G

namespace WardOfGroup

section Carrier

variable {G : Type*}

@[simp]
theorem val_ofVal (x : G) : (ofVal x : WardOfGroup G).val = x :=
  rfl

@[simp]
theorem ofVal_val (x : WardOfGroup G) : ofVal x.val = x :=
  rfl

/-- Canonical bijection between `Quasigroup.WardOfGroup G` and `G`. -/
def equiv (G : Type*) : WardOfGroup G ≃ G :=
  ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =]
theorem equiv_apply (x : WardOfGroup G) : equiv G x = x.val :=
  rfl

@[simp, grind =]
theorem equiv_symm_apply (x : G) : (equiv G).symm x = ofVal x :=
  rfl

instance instNonempty [Nonempty G] : Nonempty (WardOfGroup G) :=
  ⟨ofVal (Classical.arbitrary G)⟩

instance instInhabited [Inhabited G] : Inhabited (WardOfGroup G) :=
  ⟨ofVal default⟩

instance instNontrivial [Nontrivial G] : Nontrivial (WardOfGroup G) :=
  (equiv G).symm.injective.nontrivial

instance instFinite [Finite G] : Finite (WardOfGroup G) :=
  Finite.of_equiv G (equiv G).symm

instance instFintype [Fintype G] : Fintype (WardOfGroup G) :=
  Fintype.ofEquiv G (equiv G).symm

instance instDecidableEq [DecidableEq G] : DecidableEq (WardOfGroup G) :=
  (equiv G).decidableEq

end Carrier

section GroupOps

variable {G : Type*} [Group G]

/-- Canonical Ward quasigroup structure on `WardOfGroup G` with `x * y = x * y⁻¹`,
`ldiv x y = y⁻¹ * x`, and `rdiv x y = x * y`. -/
instance instQuasigroup : Quasigroup (WardOfGroup G) where
  mul x y := ofVal (x.val * y.val⁻¹)
  ldiv x y := ofVal (y.val⁻¹ * x.val)
  rdiv x y := ofVal (x.val * y.val)
  mul_ldiv_cancel x y := WardOfGroup.ext <| by
    change x.val * (y.val⁻¹ * x.val)⁻¹ = y.val
    simp
  ldiv_mul_cancel x y := WardOfGroup.ext <| by
    change (x.val * y.val⁻¹)⁻¹ * x.val = y.val
    simp
  rdiv_mul_cancel x y := WardOfGroup.ext <| by
    change (x.val * y.val) * y.val⁻¹ = x.val
    simp
  mul_rdiv_cancel x y := WardOfGroup.ext <| by
    change (x.val * y.val⁻¹) * y.val = x.val
    simp

@[simp, grind =]
theorem val_mul (x y : WardOfGroup G) : (x * y).val = x.val * y.val⁻¹ :=
  rfl

@[simp, grind =]
theorem val_ldiv (x y : WardOfGroup G) : (ldiv x y).val = y.val⁻¹ * x.val :=
  rfl

@[simp, grind =]
theorem val_rdiv (x y : WardOfGroup G) : (rdiv x y).val = x.val * y.val :=
  rfl

/-- Every `WardOfGroup G` satisfies Polonijo's Ward quasigroup identity
`(x * z) * (y * z) = x * y`. -/
theorem isWard : IsWard (WardOfGroup G) := by
  intro x y z
  apply WardOfGroup.ext
  simp [mul_assoc]

/-- `WardOfGroup G` is medial if and only if `G` is commutative. -/
theorem isMedial_iff_comm : IsMedial (WardOfGroup G) ↔ ∀ x y : G, x * y = y * x := by
  constructor
  · intro hmed x y
    have h := congrArg WardOfGroup.val (hmed (ofVal 1) (ofVal x⁻¹) (ofVal y⁻¹) (ofVal 1))
    simpa [val_mul] using h
  · intro hcomm x y u v
    apply WardOfGroup.ext
    simp only [val_mul, mul_inv_rev, inv_inv]
    rw [mul_assoc, ← mul_assoc y.val⁻¹ v.val, hcomm y.val⁻¹ v.val, mul_assoc v.val y.val⁻¹,
      hcomm y.val⁻¹ u.val⁻¹, ← mul_assoc v.val u.val⁻¹, hcomm v.val u.val⁻¹, mul_assoc, mul_assoc]

end GroupOps

end WardOfGroup

/-! ### `[Nontrivial]` Separating Witnesses -/

/-- Positive witness: `WardOfGroup (Equiv.Perm (Fin 3))` is a nontrivial non-medial Ward
quasigroup. -/
theorem exists_nontrivial_ward_nonMedial :
    ∃ (Q : Type) (_ : Quasigroup Q), Nontrivial Q ∧ IsWard Q ∧ ¬ IsMedial Q := by
  refine ⟨WardOfGroup (Equiv.Perm (Fin 3)), inferInstance, inferInstance,
    WardOfGroup.isWard, ?_⟩
  rw [WardOfGroup.isMedial_iff_comm]
  intro hcomm
  have h12 := hcomm (Equiv.swap 0 1) (Equiv.swap 1 2)
  have h0 := Equiv.congr_fun h12 0
  revert h0
  decide

/-- Positive witness: `WardOfGroup (Multiplicative (ZMod 3))` is a nontrivial medial
(subtractive) Ward quasigroup. -/
theorem exists_nontrivial_ward_medial :
    ∃ (Q : Type) (_ : Quasigroup Q),
      Nontrivial Q ∧ IsWard Q ∧ IsMedial Q ∧ IsLeftModular Q := by
  have hW : IsWard (WardOfGroup (Multiplicative (ZMod 3))) := WardOfGroup.isWard
  have hmed : IsMedial (WardOfGroup (Multiplicative (ZMod 3))) :=
    WardOfGroup.isMedial_iff_comm.mpr mul_comm
  exact ⟨WardOfGroup (Multiplicative (ZMod 3)), inferInstance, inferInstance, hW, hmed,
    (hW.isMedial_iff_isLeftModular).mp hmed⟩

end Quasigroup
