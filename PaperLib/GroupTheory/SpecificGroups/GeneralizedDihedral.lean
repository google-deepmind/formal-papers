module

public import PaperLib.GroupTheory.Holomorph.Basic
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import Mathlib.GroupTheory.IndexNormal

/-!
# Generalized Dihedral Groups

For any commutative group $G$, the **generalized dihedral group** $\mathrm{Dih}(G)$ is the
external semidirect product $G \rtimes_{\alpha} (\mathbb{Z}/2\mathbb{Z})$ in which the generator
of $\mathbb{Z}/2\mathbb{Z}$ acts on $G$ by inversion $x \mapsto x^{-1}$. Writing elements as
rotations `rot g = ⟨g, 1⟩` and reflections `refl g = ⟨g, ofAdd 1⟩` ($g \in G$), multiplication is
governed by
\[
  \mathrm{rot}(g)\mathrm{rot}(h) = \mathrm{rot}(gh), \quad
  \mathrm{rot}(g)\mathrm{refl}(h) = \mathrm{refl}(gh), \quad
  \mathrm{refl}(g)\mathrm{rot}(h) = \mathrm{refl}(gh^{-1}), \quad
  \mathrm{refl}(g)\mathrm{refl}(h) = \mathrm{rot}(gh^{-1}),
\]
with every reflection an involution of order $2$.

We establish:

1. **Construction and constructor calculus**: `GeneralizedDihedral.invAut`,
   `GeneralizedDihedral.action`, `GeneralizedDihedral`, `GeneralizedDihedral.rot`,
   `GeneralizedDihedral.refl`, and their multiplication, inversion, injectivity, dichotomy, and
   element-order laws.
2. **Parity homomorphism, rotation subgroup, and cardinality**: `GeneralizedDihedral.parityHom`,
   the normal index-$2$ rotation subgroup `GeneralizedDihedral.rotSubgroup`, its isomorphism
   `GeneralizedDihedral.rotSubgroupMulEquiv` with $G$, and the cardinality formulas
   `GeneralizedDihedral.natCard_eq_two_mul` and `GeneralizedDihedral.card_eq_two_mul`.
3. **Commutativity and center**: `GeneralizedDihedral.forall_mul_comm_iff` and
   `GeneralizedDihedral.isMulCommutative_iff` ($\mathrm{Dih}(G)$ is commutative iff $g^2 = 1$ for
   all $g \in G$), together with exact center membership criteria
   `GeneralizedDihedral.mem_center_rot_iff` and `GeneralizedDihedral.mem_center_refl_iff`.
4. **Classical dihedral specialization and index-$2$ recognition**: the explicit isomorphism
   `GeneralizedDihedral.mulEquivDihedralGroup` identifying
   `GeneralizedDihedral (Multiplicative (ZMod n))` with `DihedralGroup n` for all
   $n \in \mathbb{N}$, and the recognition isomorphism `GeneralizedDihedral.mulEquivOfIndexTwo`
   characterizing groups with an abelian subgroup of index $2$ inverted by an outside involution.
5. **Nontrivial witnesses**: `GeneralizedDihedral (Multiplicative (ZMod 3))` is nonabelian of
   order $6$, whereas `GeneralizedDihedral (Multiplicative (ZMod 2))` is abelian of order $4$.

## Main declarations

* `GeneralizedDihedral.invAut`, `GeneralizedDihedral.action`, `GeneralizedDihedral`: the
  inversion automorphism, $\mathbb{Z}/2\mathbb{Z}$-action, and generalized dihedral group
  $G \rtimes (\mathbb{Z}/2\mathbb{Z})$.
* `GeneralizedDihedral.rot`, `GeneralizedDihedral.refl`, `GeneralizedDihedral.eq_rot_or_refl`,
  `GeneralizedDihedral.orderOf_refl`: rotation and reflection constructors and their basic laws.
* `GeneralizedDihedral.parityHom`, `GeneralizedDihedral.rotSubgroup`,
  `GeneralizedDihedral.rotSubgroupMulEquiv`, `GeneralizedDihedral.index_rotSubgroup`,
  `GeneralizedDihedral.natCard_eq_two_mul`, `GeneralizedDihedral.card_eq_two_mul`: parity
  homomorphism, index-$2$ normal rotation subgroup, and cardinality formulas.
* `GeneralizedDihedral.forall_mul_comm_iff`, `GeneralizedDihedral.isMulCommutative_iff`,
  `GeneralizedDihedral.mem_center_rot_iff`, `GeneralizedDihedral.mem_center_refl_iff`:
  commutativity and center characterization.
* `GeneralizedDihedral.mulEquivDihedralGroup`, `GeneralizedDihedral.homOfIndexTwo`,
  `GeneralizedDihedral.mulEquivOfIndexTwo`, `GeneralizedDihedral.nonempty_mulEquiv_of_index_two`:
  isomorphism with `DihedralGroup n` and the index-$2$ recognition theorem.
* `GeneralizedDihedral.card_zmod_three`, `GeneralizedDihedral.exists_not_commute_zmod_three`,
  `GeneralizedDihedral.card_zmod_two`, `GeneralizedDihedral.forall_commute_zmod_two`:
  nonabelian order-$6$ and abelian order-$4$ witnesses.

## References

* Eric Swartz, James A. Davis, John Polhill, Ken W. Smith, *Combinatorial transfer: a new method
  for constructing infinite families of nonabelian difference sets, partial difference sets, and
  relative difference sets*, arXiv:2407.18385 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace GeneralizedDihedral

/-- The inversion automorphism `x ↦ x⁻¹` of a commutative group `G`. -/
def invAut (G : Type*) [CommGroup G] : MulAut G :=
  MulEquiv.inv G

/-- Unfolding equation for `GeneralizedDihedral.invAut`. -/
theorem invAut_def (G : Type*) [CommGroup G] : invAut G = MulEquiv.inv G := rfl

/-- Evaluating `GeneralizedDihedral.invAut G` at `x` yields `x⁻¹`. -/
@[simp, grind =]
theorem invAut_apply (G : Type*) [CommGroup G] (x : G) : invAut G x = x⁻¹ := rfl

/-- The action of `Multiplicative (ZMod 2)` on a commutative group `G` by group automorphisms,
sending `1 = ofAdd 0` to `1` and `ofAdd 1` to inversion `invAut G`. -/
def action (G : Type*) [CommGroup G] : Multiplicative (ZMod 2) →* MulAut G where
  toFun g := if Multiplicative.toAdd g = 0 then 1 else invAut G
  map_one' := rfl
  map_mul' a b := by
    fin_cases a <;> fin_cases b <;> try rfl
    ext x
    change (if ((1 : ZMod 2) + 1) = 0 then (1 : MulAut G) else invAut G) x =
      (invAut G * invAut G) x
    rw [ite_eq_left (by decide : ((1 : ZMod 2) + 1) = 0)]
    simp

/-- Unfolding equation for `GeneralizedDihedral.action`. -/
theorem action_def (G : Type*) [CommGroup G] (g : Multiplicative (ZMod 2)) :
    action G g = if Multiplicative.toAdd g = 0 then 1 else invAut G := rfl

/-- Evaluating `GeneralizedDihedral.action G` at `ofAdd 0` yields the identity automorphism. -/
@[grind =]
theorem action_ofAdd_zero (G : Type*) [CommGroup G] :
    action G (Multiplicative.ofAdd 0) = 1 := rfl

/-- Evaluating `GeneralizedDihedral.action G` at `ofAdd 1` yields `invAut G`. -/
@[simp, grind =]
theorem action_ofAdd_one (G : Type*) [CommGroup G] :
    action G (Multiplicative.ofAdd 1) = invAut G := rfl

/-- Evaluation formula for `GeneralizedDihedral.action G` on any element of
`Multiplicative (ZMod 2)` and `G`. -/
theorem action_apply (G : Type*) [CommGroup G] (g : Multiplicative (ZMod 2)) (x : G) :
    action G g x = if Multiplicative.toAdd g = 0 then x else x⁻¹ := by
  fin_cases g
  · rfl
  · change invAut G x = if (1 : ZMod 2) = 0 then x else x⁻¹
    rw [ite_eq_right (by decide : (1 : ZMod 2) ≠ 0)]
    rfl

end GeneralizedDihedral

/-- The **generalized dihedral group** $\mathrm{Dih}(G) = G \rtimes (\mathbb{Z}/2\mathbb{Z})$
attached to a commutative group `G`, where the non-identity element of `Multiplicative (ZMod 2)`
acts by inversion. -/
abbrev GeneralizedDihedral (G : Type*) [CommGroup G] : Type _ :=
  G ⋊[GeneralizedDihedral.action G] Multiplicative (ZMod 2)

namespace GeneralizedDihedral

section Constructors

variable {G : Type*} [CommGroup G]

/-- Rotation element `⟨g, 1⟩` in `GeneralizedDihedral G`. -/
def rot (g : G) : GeneralizedDihedral G :=
  SemidirectProduct.inl g

/-- Unfolding equation for `GeneralizedDihedral.rot`. -/
theorem rot_def (g : G) : rot g = SemidirectProduct.inl g := rfl

/-- Reflection element `⟨g, ofAdd 1⟩` in `GeneralizedDihedral G`. -/
def refl (g : G) : GeneralizedDihedral G :=
  ⟨g, Multiplicative.ofAdd 1⟩

/-- Unfolding equation for `GeneralizedDihedral.refl`. -/
theorem refl_def (g : G) : refl g = ⟨g, Multiplicative.ofAdd 1⟩ := rfl

/-- Left coordinate of `rot g`. -/
@[simp, grind =]
theorem left_rot (g : G) : (rot g).left = g := rfl

/-- Right coordinate of `rot g`. -/
@[simp, grind =]
theorem right_rot (g : G) : (rot g).right = 1 := rfl

/-- Left coordinate of `refl g`. -/
@[simp, grind =]
theorem left_refl (g : G) : (refl g).left = g := rfl

/-- Right coordinate of `refl g`. -/
@[simp, grind =]
theorem right_refl (g : G) : (refl g).right = Multiplicative.ofAdd 1 := rfl

/-- `rot 1` is the identity element of `GeneralizedDihedral G`. -/
@[simp, grind =]
theorem rot_one : (rot (1 : G) : GeneralizedDihedral G) = 1 := rfl

/-- Product of two rotations in `GeneralizedDihedral G`. -/
@[simp, grind =]
theorem rot_mul_rot (g h : G) : rot g * rot h = rot (g * h) :=
  SemidirectProduct.ext (by simp [rot]) (by simp [rot])

/-- `rot` preserves multiplication. -/
theorem rot_mul (g h : G) : rot (g * h) = rot g * rot h :=
  (rot_mul_rot g h).symm

/-- Inverse of a rotation in `GeneralizedDihedral G`. -/
@[simp, grind =]
theorem rot_inv (g : G) : (rot g)⁻¹ = rot g⁻¹ :=
  SemidirectProduct.ext (by simp [rot]) (by simp [rot])

/-- `rot : G → GeneralizedDihedral G` is injective. -/
theorem rot_injective : Function.Injective (rot : G → GeneralizedDihedral G) :=
  SemidirectProduct.inl_injective

/-- Injectivity equivalence for `rot`. -/
@[simp, grind =]
theorem rot_inj {g h : G} : rot g = rot h ↔ g = h :=
  rot_injective.eq_iff

/-- Product of a rotation and a reflection in `GeneralizedDihedral G`. -/
@[simp, grind =]
theorem rot_mul_refl (g h : G) : rot g * refl h = refl (g * h) :=
  SemidirectProduct.ext (by simp [rot, refl]) (by simp [rot, refl])

/-- Product of a reflection and a rotation in `GeneralizedDihedral G`. -/
@[simp, grind =]
theorem refl_mul_rot (g h : G) : refl g * rot h = refl (g * h⁻¹) :=
  SemidirectProduct.ext (by simp [rot, refl]) (by simp [rot, refl])

/-- Product of two reflections in `GeneralizedDihedral G`. -/
@[simp, grind =]
theorem refl_mul_refl (g h : G) : refl g * refl h = rot (g * h⁻¹) :=
  SemidirectProduct.ext (by simp [rot, refl]) (by
    change Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1 = 1
    rw [← ofAdd_add]
    decide)

/-- Every reflection in `GeneralizedDihedral G` squares to `1`. -/
@[simp, grind =]
theorem refl_sq (g : G) : refl g ^ 2 = 1 := by
  rw [sq, refl_mul_refl, mul_inv_cancel, rot_one]

/-- Every reflection in `GeneralizedDihedral G` is its own inverse. -/
@[simp, grind =]
theorem inv_refl (g : G) : (refl g)⁻¹ = refl g :=
  inv_eq_of_mul_eq_one_right (by rw [← sq, refl_sq])

/-- `refl : G → GeneralizedDihedral G` is injective. -/
theorem refl_injective : Function.Injective (refl : G → GeneralizedDihedral G) := fun _ _ h ↦
  congrArg SemidirectProduct.left h

/-- Injectivity equivalence for `refl`. -/
@[simp, grind =]
theorem refl_inj {g h : G} : refl g = refl h ↔ g = h :=
  refl_injective.eq_iff

/-- No rotation equals a reflection in `GeneralizedDihedral G`. -/
@[simp]
theorem rot_ne_refl (g h : G) : rot g ≠ refl h := fun h_eq ↦ by
  have hr := congrArg SemidirectProduct.right h_eq
  simp only [right_rot, right_refl] at hr
  exact absurd hr (by decide)

/-- No reflection equals a rotation in `GeneralizedDihedral G`. -/
@[simp]
theorem refl_ne_rot (g h : G) : refl g ≠ rot h :=
  (rot_ne_refl h g).symm

/-- Every element of `GeneralizedDihedral G` is either a rotation `rot g` or a reflection
`refl g`. -/
theorem eq_rot_or_refl (x : GeneralizedDihedral G) :
    (∃ g : G, x = rot g) ∨ (∃ g : G, x = refl g) := by
  rcases x with ⟨g, b⟩
  fin_cases b
  · exact Or.inl ⟨g, SemidirectProduct.ext rfl rfl⟩
  · exact Or.inr ⟨g, SemidirectProduct.ext rfl rfl⟩

/-- Natural-number powers of a rotation. -/
@[simp, grind =]
theorem rot_pow (g : G) (n : ℕ) : rot g ^ n = rot (g ^ n) :=
  ((SemidirectProduct.inl : G →* GeneralizedDihedral G).map_pow g n).symm

/-- Integer powers of a rotation. -/
@[simp, grind =]
theorem rot_zpow (g : G) (n : ℤ) : rot g ^ n = rot (g ^ n) :=
  ((SemidirectProduct.inl : G →* GeneralizedDihedral G).map_zpow g n).symm

/-- Every reflection `refl g` in `GeneralizedDihedral G` has order `2`. -/
@[simp]
theorem orderOf_refl (g : G) : orderOf (refl g) = 2 :=
  orderOf_eq_prime (refl_sq g) (fun h ↦ refl_ne_rot g 1 (h.trans rot_one.symm))

end Constructors

/-! ### 2. Parity Homomorphism, Rotation Subgroup, and Cardinality -/

section RotationSubgroup

variable {G : Type*} [CommGroup G]

/-- Reflection-parity homomorphism `GeneralizedDihedral G →* Multiplicative (ZMod 2)` sending
rotations to `1` and reflections to `ofAdd 1`. -/
def parityHom : GeneralizedDihedral G →* Multiplicative (ZMod 2) :=
  SemidirectProduct.rightHom

/-- Unfolding equation for `GeneralizedDihedral.parityHom`. -/
theorem parityHom_def : (parityHom : GeneralizedDihedral G →* Multiplicative (ZMod 2)) =
    SemidirectProduct.rightHom := rfl

/-- Evaluating `parityHom` on a rotation gives `1`. -/
@[simp, grind =]
theorem parityHom_rot (g : G) : parityHom (rot g) = 1 := rfl

/-- Evaluating `parityHom` on a reflection gives `ofAdd 1`. -/
@[simp, grind =]
theorem parityHom_refl (g : G) : parityHom (refl g) = Multiplicative.ofAdd 1 := rfl

/-- `GeneralizedDihedral.parityHom` is surjective. -/
theorem parityHom_surjective : Function.Surjective (parityHom (G := G)) :=
  SemidirectProduct.rightHom_surjective

/-- The rotation subgroup of `GeneralizedDihedral G`, defined as the range of
`SemidirectProduct.inl`. -/
def rotSubgroup : Subgroup (GeneralizedDihedral G) :=
  MonoidHom.range SemidirectProduct.inl

/-- Unfolding equation for `GeneralizedDihedral.rotSubgroup`. -/
theorem rotSubgroup_def :
    (rotSubgroup : Subgroup (GeneralizedDihedral G)) = MonoidHom.range SemidirectProduct.inl := rfl

/-- The rotation subgroup equals the kernel of `parityHom`. -/
theorem rotSubgroup_eq_ker_parityHom :
    (rotSubgroup : Subgroup (GeneralizedDihedral G)) = parityHom.ker :=
  SemidirectProduct.range_inl_eq_ker_rightHom

/-- `GeneralizedDihedral.rotSubgroup` is normal in `GeneralizedDihedral G`. -/
instance normal_rotSubgroup : (rotSubgroup (G := G)).Normal := by
  rw [rotSubgroup_eq_ker_parityHom]
  exact parityHom.normal_ker

/-- Membership characterization for `GeneralizedDihedral.rotSubgroup`. -/
theorem mem_rotSubgroup_iff {x : GeneralizedDihedral G} :
    x ∈ (rotSubgroup : Subgroup (GeneralizedDihedral G)) ↔ ∃ g : G, x = rot g := by
  simp only [rotSubgroup, MonoidHom.mem_range, rot_def, eq_comm]

/-- Every rotation lies in `GeneralizedDihedral.rotSubgroup`. -/
@[simp]
theorem rot_mem_rotSubgroup (g : G) : rot g ∈ (rotSubgroup : Subgroup (GeneralizedDihedral G)) :=
  ⟨g, rfl⟩

/-- No reflection lies in `GeneralizedDihedral.rotSubgroup`. -/
@[simp]
theorem refl_notMem_rotSubgroup (g : G) :
    refl g ∉ (rotSubgroup : Subgroup (GeneralizedDihedral G)) := by
  rw [mem_rotSubgroup_iff]
  rintro ⟨h, hh⟩
  exact rot_ne_refl h g hh.symm

/-- Explicit group isomorphism identifying `GeneralizedDihedral.rotSubgroup` with `G`. -/
def rotSubgroupMulEquiv : (rotSubgroup (G := G)) ≃* G where
  toFun x := x.val.left
  invFun g := ⟨rot g, rot_mem_rotSubgroup g⟩
  left_inv x := by
    obtain ⟨g, hg⟩ := mem_rotSubgroup_iff.mp x.property
    exact Subtype.ext (by simp [hg])
  right_inv g := rfl
  map_mul' x y := by
    obtain ⟨g, hg⟩ := mem_rotSubgroup_iff.mp x.property
    obtain ⟨h, hh⟩ := mem_rotSubgroup_iff.mp y.property
    change (x.val * y.val).left = x.val.left * y.val.left
    rw [hg, hh, rot_mul_rot, left_rot, left_rot, left_rot]

/-- Forward evaluation of `GeneralizedDihedral.rotSubgroupMulEquiv` on a rotation. -/
@[simp, grind =]
theorem rotSubgroupMulEquiv_apply_rot (g : G) :
    rotSubgroupMulEquiv ⟨rot g, rot_mem_rotSubgroup g⟩ = g := rfl

/-- Inverse evaluation of `GeneralizedDihedral.rotSubgroupMulEquiv`. -/
@[simp, grind =]
theorem rotSubgroupMulEquiv_symm_apply (g : G) :
    ((rotSubgroupMulEquiv.symm g : rotSubgroup (G := G)) : GeneralizedDihedral G) = rot g := rfl

/-- Natural-number cardinality of `GeneralizedDihedral G` equals `2 * Nat.card G` (with both
sides `0` when `G` is infinite). -/
theorem natCard_eq_two_mul : Nat.card (GeneralizedDihedral G) = 2 * Nat.card G := by
  rw [SemidirectProduct.card, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, mul_comm]

/-- For finite `G`, `Fintype.card (GeneralizedDihedral G) = 2 * Fintype.card G`. -/
theorem card_eq_two_mul [Fintype G] :
    Fintype.card (GeneralizedDihedral G) = 2 * Fintype.card G := by
  rw [SemidirectProduct.card_fintype, Fintype.card_congr Multiplicative.toAdd, ZMod.card, mul_comm]

/-- `GeneralizedDihedral.rotSubgroup` has index `2` in `GeneralizedDihedral G`. -/
theorem index_rotSubgroup : (rotSubgroup (G := G)).index = 2 := by
  rw [rotSubgroup_eq_ker_parityHom, Subgroup.index_ker,
    MonoidHom.range_eq_top.mpr parityHom_surjective,
    Nat.card_congr Subgroup.topEquiv.toEquiv,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

end RotationSubgroup

/-! ### 3. Commutativity and Center Characterization -/

section CommutativityAndCenter

variable {G : Type*} [CommGroup G]

/-- `GeneralizedDihedral G` is commutative if and only if every element of `G` has square `1`. -/
theorem forall_mul_comm_iff :
    (∀ x y : GeneralizedDihedral G, x * y = y * x) ↔ ∀ g : G, g ^ 2 = 1 := by
  constructor
  · intro hcomm g
    have h := hcomm (rot g) (refl 1)
    rw [rot_mul_refl, refl_mul_rot, mul_one, one_mul, refl_inj] at h
    rw [sq]
    conv_lhs => rhs; rw [h]
    exact mul_inv_cancel g
  · intro hsq x y
    have hinv : ∀ g : G, g⁻¹ = g := fun g ↦ inv_eq_of_mul_eq_one_right (by rw [← sq, hsq g])
    rcases eq_rot_or_refl x with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases eq_rot_or_refl y with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · rw [rot_mul_rot, rot_mul_rot, mul_comm]
    · rw [rot_mul_refl, refl_mul_rot, hinv, mul_comm]
    · rw [refl_mul_rot, rot_mul_refl, hinv, mul_comm]
    · rw [refl_mul_refl, refl_mul_refl, hinv, hinv, mul_comm]

/-- `IsMulCommutative (GeneralizedDihedral G)` holds if and only if `g ^ 2 = 1` for all
`g : G`. -/
theorem isMulCommutative_iff :
    IsMulCommutative (GeneralizedDihedral G) ↔ ∀ g : G, g ^ 2 = 1 :=
  ⟨fun h ↦ forall_mul_comm_iff.mp fun x y ↦ h.is_comm.comm x y,
    fun h ↦ ⟨⟨forall_mul_comm_iff.mpr h⟩⟩⟩

/-- A rotation `rot g` lies in the center of `GeneralizedDihedral G` if and only if `g ^ 2 = 1`. -/
theorem mem_center_rot_iff (g : G) :
    rot g ∈ Subgroup.center (GeneralizedDihedral G) ↔ g ^ 2 = 1 := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro hc
    have h := hc (refl 1)
    rw [refl_mul_rot, rot_mul_refl, one_mul, mul_one, refl_inj] at h
    rw [sq]
    conv_lhs => lhs; rw [← h]
    exact inv_mul_cancel g
  · intro hsq y
    have hinv : g⁻¹ = g := inv_eq_of_mul_eq_one_right (by rw [← sq, hsq])
    rcases eq_rot_or_refl y with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · rw [rot_mul_rot, rot_mul_rot, mul_comm]
    · rw [refl_mul_rot, rot_mul_refl, hinv, mul_comm]

/-- A reflection `refl g` lies in the center of `GeneralizedDihedral G` if and only if every
element of `G` has square `1`. -/
theorem mem_center_refl_iff (g : G) :
    refl g ∈ Subgroup.center (GeneralizedDihedral G) ↔ ∀ h : G, h ^ 2 = 1 := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro hc h
    have heq := hc (rot h)
    rw [rot_mul_refl, refl_mul_rot, refl_inj, mul_comm g h⁻¹, mul_left_inj] at heq
    rw [sq]
    conv_lhs => rhs; rw [heq]
    exact mul_inv_cancel h
  · intro hsq y
    exact forall_mul_comm_iff.mpr hsq y (refl g)

end CommutativityAndCenter

/-! ### 4. Isomorphism with `DihedralGroup n` and Recognition Theorem -/

section DihedralEquiv

/-- Explicit group isomorphism identifying `GeneralizedDihedral (Multiplicative (ZMod n))` with
`DihedralGroup n`, matching `rot (ofAdd i) ↔ r i` and `refl (ofAdd (-i)) ↔ sr i`. -/
def mulEquivDihedralGroup (n : ℕ) :
    GeneralizedDihedral (Multiplicative (ZMod n)) ≃* DihedralGroup n where
  toFun x :=
    if x.right = 1 then DihedralGroup.r (Multiplicative.toAdd x.left)
    else DihedralGroup.sr (-Multiplicative.toAdd x.left)
  invFun
    | .r i => rot (Multiplicative.ofAdd i)
    | .sr i => refl (Multiplicative.ofAdd (-i))
  left_inv x := by
    have hne : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
    rcases eq_rot_or_refl x with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · simp [rot]
    · simp [hne, refl]
  right_inv := by
    have hne : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
    rintro (i | i)
    · simp
    · simp [hne]
  map_mul' x y := by
    have hne : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
    rcases eq_rot_or_refl x with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
      rcases eq_rot_or_refl y with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · simp [DihedralGroup.r_mul_r]
    · simp only [right_rot, ↓reduceIte, right_refl, hne, left_rot, left_refl, rot_mul_refl,
        toAdd_mul, DihedralGroup.r_mul_sr]
      congr 1; ring
    · simp only [right_refl, hne, ↓reduceIte, right_rot, left_refl, left_rot, refl_mul_rot,
        toAdd_mul, toAdd_inv, DihedralGroup.sr_mul_r]
      congr 1; ring
    · simp only [right_refl, hne, ↓reduceIte, left_refl, refl_mul_refl, right_rot, left_rot,
        toAdd_mul, toAdd_inv, DihedralGroup.sr_mul_sr]
      congr 1; ring

/-- Unfolding equation for `GeneralizedDihedral.mulEquivDihedralGroup`. -/
theorem mulEquivDihedralGroup_def (n : ℕ)
    (x : GeneralizedDihedral (Multiplicative (ZMod n))) :
    mulEquivDihedralGroup n x =
      if x.right = 1 then DihedralGroup.r (Multiplicative.toAdd x.left)
      else DihedralGroup.sr (-Multiplicative.toAdd x.left) := rfl

/-- Evaluation of `GeneralizedDihedral.mulEquivDihedralGroup n` on a rotation `rot x`. -/
@[simp, grind =]
theorem mulEquivDihedralGroup_rot (n : ℕ) (x : Multiplicative (ZMod n)) :
    mulEquivDihedralGroup n (rot x) = DihedralGroup.r (Multiplicative.toAdd x) := rfl

/-- Evaluation of `GeneralizedDihedral.mulEquivDihedralGroup n` on a reflection `refl x`. -/
@[simp, grind =]
theorem mulEquivDihedralGroup_refl (n : ℕ) (x : Multiplicative (ZMod n)) :
    mulEquivDihedralGroup n (refl x) = DihedralGroup.sr (-Multiplicative.toAdd x) := rfl

/-- Inverse evaluation of `GeneralizedDihedral.mulEquivDihedralGroup n` on `DihedralGroup.r i`. -/
@[simp, grind =]
theorem mulEquivDihedralGroup_symm_r (n : ℕ) (i : ZMod n) :
    (mulEquivDihedralGroup n).symm (DihedralGroup.r i) = rot (Multiplicative.ofAdd i) := rfl

/-- Inverse evaluation of `GeneralizedDihedral.mulEquivDihedralGroup n` on `DihedralGroup.sr i`. -/
@[simp, grind =]
theorem mulEquivDihedralGroup_symm_sr (n : ℕ) (i : ZMod n) :
    (mulEquivDihedralGroup n).symm (DihedralGroup.sr i) = refl (Multiplicative.ofAdd (-i)) := rfl

end DihedralEquiv

section Recognition

/-- `CommGroup` structure on a subgroup `A ≤ M` whose multiplication is commutative. -/
abbrev subgroupCommGroup {M : Type*} [Group M] (A : Subgroup M)
    (hcomm : ∀ a b : A, a * b = b * a) : CommGroup A :=
  { (inferInstance : Group A) with mul_comm := hcomm }

/-- Homomorphism `GeneralizedDihedral A →* M` attached to a commutative subgroup `A ≤ M` and an
element `x : M` satisfying `x ^ 2 = 1` and `x * a * x⁻¹ = a⁻¹` for all `a ∈ A`, sending
`rot a ↦ a` and `refl a ↦ a * x`. -/
def homOfIndexTwo {M : Type*} [Group M] (A : Subgroup M) (hcomm : ∀ a b : A, a * b = b * a)
    {x : M} (hx2 : x ^ 2 = 1) (hconj : ∀ a ∈ A, x * a * x⁻¹ = a⁻¹) :
    @GeneralizedDihedral A (subgroupCommGroup A hcomm) →* M :=
  let _ : CommGroup A := subgroupCommGroup A hcomm
  { toFun := fun g ↦ if g.right = 1 then (g.left : M) else (g.left : M) * x
    map_one' := by simp
    map_mul' := fun g h ↦ by
      have hne : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
      have hx_inv : x⁻¹ = x := inv_eq_of_mul_eq_one_right (by rw [← sq, hx2])
      have hx_mul (a : A) : x * (a : M) = (a⁻¹ : A) * x := by
        have hc := hconj a a.property
        rw [hx_inv] at hc
        calc x * (a : M) = (x * (a : M) * x) * x := by
              rw [mul_assoc (x * (a : M)), mul_assoc x, ← sq, hx2, mul_one]
          _ = (a : M)⁻¹ * x := by rw [hc]
          _ = ((a⁻¹ : A) : M) * x := rfl
      rcases eq_rot_or_refl g with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
        rcases eq_rot_or_refl h with ⟨b, rfl⟩ | ⟨b, rfl⟩
      · simp
      · simp [hne, mul_assoc]
      · simp only [right_refl, hne, ↓reduceIte, right_rot, left_refl, left_rot, refl_mul_rot,
          Subgroup.coe_mul]
        rw [mul_assoc (a : M) x (b : M), hx_mul b, ← mul_assoc]
      · simp only [right_refl, hne, ↓reduceIte, left_refl, refl_mul_refl, right_rot, left_rot]
        rw [mul_assoc (a : M) x ((b : M) * x), ← mul_assoc x (b : M) x, hx_mul b, mul_assoc,
          ← sq, hx2, mul_one, Subgroup.coe_mul, Subgroup.coe_inv] }

/-- Evaluation of `GeneralizedDihedral.homOfIndexTwo` on a rotation. -/
@[simp, grind =]
theorem homOfIndexTwo_rot {M : Type*} [Group M] (A : Subgroup M)
    (hcomm : ∀ a b : A, a * b = b * a) {x : M} (hx2 : x ^ 2 = 1)
    (hconj : ∀ a ∈ A, x * a * x⁻¹ = a⁻¹) (a : A) :
    homOfIndexTwo A hcomm hx2 hconj (@rot A (subgroupCommGroup A hcomm) a) = (a : M) := by
  let _ : CommGroup A := subgroupCommGroup A hcomm
  simp [homOfIndexTwo]

/-- Evaluation of `GeneralizedDihedral.homOfIndexTwo` on a reflection. -/
@[simp, grind =]
theorem homOfIndexTwo_refl {M : Type*} [Group M] (A : Subgroup M)
    (hcomm : ∀ a b : A, a * b = b * a) {x : M} (hx2 : x ^ 2 = 1)
    (hconj : ∀ a ∈ A, x * a * x⁻¹ = a⁻¹) (a : A) :
    homOfIndexTwo A hcomm hx2 hconj (@refl A (subgroupCommGroup A hcomm) a) = (a : M) * x := by
  let _ : CommGroup A := subgroupCommGroup A hcomm
  have hne : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
  simp [homOfIndexTwo, hne]

/-- When `A` has index `2` in `M` and `x ∉ A`, `homOfIndexTwo` is bijective. -/
theorem homOfIndexTwo_bijective {M : Type*} [Group M] (A : Subgroup M)
    (hcomm : ∀ a b : A, a * b = b * a) (hA : A.index = 2) {x : M} (hx : x ∉ A)
    (hx2 : x ^ 2 = 1) (hconj : ∀ a ∈ A, x * a * x⁻¹ = a⁻¹) :
    Function.Bijective (homOfIndexTwo A hcomm hx2 hconj) := by
  let _ : CommGroup A := subgroupCommGroup A hcomm
  constructor
  · rw [injective_iff_map_eq_one]
    intro g hg
    rcases eq_rot_or_refl g with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · rw [homOfIndexTwo_rot] at hg
      have ha : a = 1 := Subtype.ext hg
      rw [ha, rot_one]
    · rw [homOfIndexTwo_refl] at hg
      exfalso
      have hx_mem : x ∈ A := by
        have hxa : x = ((a⁻¹ : A) : M) := by simpa using eq_inv_mul_of_mul_eq hg
        rw [hxa]
        exact a⁻¹.property
      exact hx hx_mem
  · intro m
    by_cases hm : m ∈ A
    · exact ⟨rot ⟨m, hm⟩, homOfIndexTwo_rot A hcomm hx2 hconj ⟨m, hm⟩⟩
    · have hmx : m * x⁻¹ ∈ A := by
        rw [Subgroup.mul_mem_iff_of_index_two hA, Subgroup.inv_mem_iff]
        exact iff_of_false hm hx
      refine ⟨refl ⟨m * x⁻¹, hmx⟩, ?_⟩
      rw [homOfIndexTwo_refl]
      exact inv_mul_cancel_right m x

/-- **Generalized dihedral recognition theorem**: if `M` has an abelian subgroup `A` of index `2`
and an element `x ∉ A` satisfying `x ^ 2 = 1` and `x * a * x⁻¹ = a⁻¹` for all `a ∈ A`, then
`M` is isomorphic to `GeneralizedDihedral A`. (Note that `A.index = 2` automatically implies
`A.Normal`.) -/
noncomputable def mulEquivOfIndexTwo {M : Type*} [Group M] (A : Subgroup M)
    (hcomm : ∀ a b : A, a * b = b * a) (hA : A.index = 2) {x : M} (hx : x ∉ A)
    (hx2 : x ^ 2 = 1) (hconj : ∀ a ∈ A, x * a * x⁻¹ = a⁻¹) :
    M ≃* @GeneralizedDihedral A (subgroupCommGroup A hcomm) :=
  let _ : CommGroup A := subgroupCommGroup A hcomm
  let φ := homOfIndexTwo A hcomm hx2 hconj
  have hbij := homOfIndexTwo_bijective A hcomm hA hx hx2 hconj
  { toFun := fun m ↦ by
      classical
      exact if hm : m ∈ A then rot ⟨m, hm⟩
        else refl ⟨m * x⁻¹, by
          rw [Subgroup.mul_mem_iff_of_index_two hA, Subgroup.inv_mem_iff]
          exact iff_of_false hm hx⟩
    invFun := φ
    left_inv := fun m ↦ by
      classical
      by_cases hm : m ∈ A <;> simp [φ, hm]
    right_inv := fun g ↦ by
      classical
      rcases eq_rot_or_refl g with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · simp [φ, a.property]
      · have hax : (a : M) * x ∉ A := fun hmem ↦
          hx (by simpa using A.mul_mem a⁻¹.property hmem)
        simp [φ, hax]
    map_mul' := fun m n ↦ by
      classical
      apply hbij.1
      have hleft (y : M) :
          φ (if hy : y ∈ A then rot ⟨y, hy⟩
            else refl ⟨y * x⁻¹, by
              rw [Subgroup.mul_mem_iff_of_index_two hA, Subgroup.inv_mem_iff]
              exact iff_of_false hy hx⟩) = y := by
        by_cases hy : y ∈ A <;> simp [φ, hy]
      rw [map_mul, hleft, hleft, hleft] }

/-- Evaluation of `mulEquivOfIndexTwo` on elements of `A`. -/
@[simp]
theorem mulEquivOfIndexTwo_apply_mem {M : Type*} [Group M] (A : Subgroup M)
    (hcomm : ∀ a b : A, a * b = b * a) (hA : A.index = 2) {x : M} (hx : x ∉ A)
    (hx2 : x ^ 2 = 1) (hconj : ∀ a ∈ A, x * a * x⁻¹ = a⁻¹) {m : M} (hm : m ∈ A) :
    mulEquivOfIndexTwo A hcomm hA hx hx2 hconj m =
      @rot A (subgroupCommGroup A hcomm) ⟨m, hm⟩ := by
  classical
  change (if hm' : m ∈ A then _ else _) = _
  simp [hm]

/-- Evaluation of `mulEquivOfIndexTwo` on elements outside `A`. -/
theorem mulEquivOfIndexTwo_apply_notMem {M : Type*} [Group M] (A : Subgroup M)
    (hcomm : ∀ a b : A, a * b = b * a) (hA : A.index = 2) {x : M} (hx : x ∉ A)
    (hx2 : x ^ 2 = 1) (hconj : ∀ a ∈ A, x * a * x⁻¹ = a⁻¹) {m : M} (hm : m ∉ A) :
    mulEquivOfIndexTwo A hcomm hA hx hx2 hconj m =
      @refl A (subgroupCommGroup A hcomm) ⟨m * x⁻¹, by
        rw [Subgroup.mul_mem_iff_of_index_two hA, Subgroup.inv_mem_iff]
        exact iff_of_false hm hx⟩ := by
  classical
  change (if hm' : m ∈ A then _ else _) = _
  simp [hm]

/-- Inverse evaluation of `mulEquivOfIndexTwo` on a rotation. -/
@[simp, grind =]
theorem mulEquivOfIndexTwo_symm_rot {M : Type*} [Group M] (A : Subgroup M)
    (hcomm : ∀ a b : A, a * b = b * a) (hA : A.index = 2) {x : M} (hx : x ∉ A)
    (hx2 : x ^ 2 = 1) (hconj : ∀ a ∈ A, x * a * x⁻¹ = a⁻¹) (a : A) :
    (mulEquivOfIndexTwo A hcomm hA hx hx2 hconj).symm
      (@rot A (subgroupCommGroup A hcomm) a) = (a : M) :=
  homOfIndexTwo_rot A hcomm hx2 hconj a

/-- Inverse evaluation of `mulEquivOfIndexTwo` on a reflection. -/
@[simp, grind =]
theorem mulEquivOfIndexTwo_symm_refl {M : Type*} [Group M] (A : Subgroup M)
    (hcomm : ∀ a b : A, a * b = b * a) (hA : A.index = 2) {x : M} (hx : x ∉ A)
    (hx2 : x ^ 2 = 1) (hconj : ∀ a ∈ A, x * a * x⁻¹ = a⁻¹) (a : A) :
    (mulEquivOfIndexTwo A hcomm hA hx hx2 hconj).symm
      (@refl A (subgroupCommGroup A hcomm) a) = (a : M) * x :=
  homOfIndexTwo_refl A hcomm hx2 hconj a

/-- Existential form of the generalized dihedral recognition theorem: if `M` has an abelian
normal subgroup `A` of index `2` and an element `x ∉ A` with `x ^ 2 = 1` inverting `A` by
conjugation, then `Nonempty (M ≃* GeneralizedDihedral A)`. -/
theorem nonempty_mulEquiv_of_index_two {M : Type*} [Group M] (A : Subgroup M)
    (hcomm : ∀ a b : A, a * b = b * a) (hA : A.index = 2) {x : M} (hx : x ∉ A)
    (hx2 : x ^ 2 = 1) (hconj : ∀ a ∈ A, x * a * x⁻¹ = a⁻¹) :
    Nonempty (M ≃* @GeneralizedDihedral A (subgroupCommGroup A hcomm)) :=
  ⟨mulEquivOfIndexTwo A hcomm hA hx hx2 hconj⟩

end Recognition

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Nontrivial witness: `GeneralizedDihedral (Multiplicative (ZMod 3))` has cardinality `6`. -/
theorem card_zmod_three :
    Fintype.card (GeneralizedDihedral (Multiplicative (ZMod 3))) = 6 := by
  rw [card_eq_two_mul, Fintype.card_congr Multiplicative.toAdd, ZMod.card]

/-- Nontrivial nonabelian witness: `GeneralizedDihedral (Multiplicative (ZMod 3))` is
noncommutative. -/
theorem exists_not_commute_zmod_three :
    ∃ x y : GeneralizedDihedral (Multiplicative (ZMod 3)), x * y ≠ y * x := by
  refine ⟨rot (Multiplicative.ofAdd 1), refl 1, ?_⟩
  rw [rot_mul_refl, refl_mul_rot, mul_one, one_mul, ne_eq, refl_inj]
  decide

/-- Nontrivial witness: `GeneralizedDihedral (Multiplicative (ZMod 2))` has cardinality `4`. -/
theorem card_zmod_two :
    Fintype.card (GeneralizedDihedral (Multiplicative (ZMod 2))) = 4 := by
  rw [card_eq_two_mul, Fintype.card_congr Multiplicative.toAdd, ZMod.card]

/-- Nontrivial abelian witness: `GeneralizedDihedral (Multiplicative (ZMod 2))` is commutative
since every element of `Multiplicative (ZMod 2)` squares to `1`. -/
theorem forall_commute_zmod_two :
    ∀ x y : GeneralizedDihedral (Multiplicative (ZMod 2)), x * y = y * x := by
  rw [forall_mul_comm_iff]
  intro g
  fin_cases g <;> decide

end Witnesses

end GeneralizedDihedral

end
