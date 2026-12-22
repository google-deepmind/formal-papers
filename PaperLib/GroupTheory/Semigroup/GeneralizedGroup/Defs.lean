module

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Order.SetNotation

import Mathlib.Data.Set.Lattice.Image

/-!
# Generalized Groups, Local Identities, Generalized Subgroups, and Fiber Groups

This module develops Molaei's algebraic theory of generalized groups: nonempty semigroups in which
every element admits a unique two-sided local identity and a two-sided local inverse relative to
that local identity. We establish uniqueness and involution laws for local inverses, same-identity
cancellation and closure laws, the equivalence between commutative generalized groups and abelian
groups, normal generalized groups, preservation of local identities and inverses under
multiplicative homomorphisms, unbundled and bundled generalized subgroups, and the canonical group
structure on each local-identity fiber $G_a = \{x \in G \mid e(x) = e(a)\}$.

## Main declarations

- `PaperLib.IsGeneralizedGroup`: `Prop`-valued typeclass on a `Semigroup` axiomatizing
  nonemptiness, existence and uniqueness of two-sided local identities, and existence of two-sided
  local inverses.
- `PaperLib.GeneralizedGroup.localId`, `PaperLib.GeneralizedGroup.mul_localId`,
  `PaperLib.GeneralizedGroup.localId_mul`, `PaperLib.GeneralizedGroup.localId_unique`,
  `PaperLib.GeneralizedGroup.existsUnique_localId`, `PaperLib.GeneralizedGroup.localId_eq_iff`:
  the unique local identity $e(a)$ of $a \in G$ and its characterizing API.
- `PaperLib.GeneralizedGroup.inv`, `PaperLib.GeneralizedGroup.mul_inv`,
  `PaperLib.GeneralizedGroup.inv_mul`, `PaperLib.GeneralizedGroup.inv_unique`,
  `PaperLib.GeneralizedGroup.existsUnique_inv`, `PaperLib.GeneralizedGroup.inv_eq_iff`: the
  unique local inverse $a^{-1}$ of $a \in G$ relative to $e(a)$.
- `PaperLib.GeneralizedGroup.localId_mul_localId`, `PaperLib.GeneralizedGroup.localId_localId`,
  `PaperLib.GeneralizedGroup.localId_inv`, `PaperLib.GeneralizedGroup.inv_localId`,
  `PaperLib.GeneralizedGroup.inv_inv`: idempotence and involution laws for local identities and
  local inverses.
- `PaperLib.GeneralizedGroup.inv_mul_cancel_left_of_localId_eq`,
  `PaperLib.GeneralizedGroup.mul_inv_cancel_right_of_localId_eq`,
  `PaperLib.GeneralizedGroup.mul_left_cancel_of_localId_eq`,
  `PaperLib.GeneralizedGroup.mul_right_cancel_of_localId_eq`,
  `PaperLib.GeneralizedGroup.localId_mul_of_localId_eq`,
  `PaperLib.GeneralizedGroup.localId_mul_inv_of_localId_eq`: cancellation and local-identity closure
  for elements sharing a local identity.
- `PaperLib.GeneralizedGroup.instIsGeneralizedGroupOfGroup`,
  `PaperLib.GeneralizedGroup.localId_eq_one`, `PaperLib.GeneralizedGroup.inv_eq_inv`,
  `PaperLib.GeneralizedGroup.localId_eq_of_comm`, `PaperLib.GeneralizedGroup.groupOfLocalIdEq`,
  `PaperLib.GeneralizedGroup.toGroup`, `PaperLib.GeneralizedGroup.toCommGroup`: every group is a
  generalized group, and every generalized group with uniform local identities (in particular every
  commutative generalized group) is a group.
- `PaperLib.GeneralizedGroup.IsNormal`, `PaperLib.GeneralizedGroup.map_localId`,
  `PaperLib.GeneralizedGroup.map_inv`: normal generalized groups ($e(ab) = e(a)e(b)$) and
  preservation of local structure under `MulHomClass`.
- `PaperLib.GeneralizedGroup.IsSubgroup`, `PaperLib.GeneralizedGroup.Subgroup`: unbundled and
  bundled generalized subgroups, induced generalized group instances, intersections, images, and
  nonempty preimages.
- `PaperLib.GeneralizedGroup.fiber`, `PaperLib.GeneralizedGroup.Fiber`,
  `PaperLib.GeneralizedGroup.instGroupFiber`: local-identity fibers
  $G_a = \{x \in G \mid e(x) = e(a)\}$ and their induced `Group` structure.

## References

- M. R. Molaei, *Generalized groups*, Buletinul Institutului Politehnic din Iaşi, Secția I (1999).
- D. Rees, *On semi-groups*, Math. Proc. Cambridge Philos. Soc. **36** (1940), 387–400,
  `doi:10.1017/s0305004100017436`.
- A. H. Clifford and G. B. Preston, *The Algebraic Theory of Semigroups, Vol. I*, Math. Surveys
  **7**, Amer. Math. Soc. (1961), `doi:10.1090/surv/007.1`.
- J. M. Howie, *Fundamentals of Semigroup Theory*, Oxford Univ. Press (1995),
  `doi:10.1093/oso/9780198511946.001.0001`.
* Gheorghe Ivan, *On three generalizations of the group concept: groupoid, generalized group and
  almost groupoid*, arXiv:2510.27652 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

/-- A **generalized group** (in the sense of Molaei) is a nonempty semigroup $G$ in which every
element $a \in G$ admits a unique two-sided local identity $e \in G$ satisfying
$a \cdot e = a = e \cdot a$, together with a two-sided local inverse $b \in G$ relative to a
two-sided local identity of $a$. -/
class IsGeneralizedGroup (G : Type*) [Semigroup G] : Prop where
  /-- The underlying carrier of a generalized group is nonempty. -/
  nonempty' : Nonempty G
  /-- Every element $a \in G$ admits a unique two-sided local identity $e \in G$. -/
  existsUnique_id : ∀ a : G, ∃! e : G, a * e = a ∧ e * a = a
  /-- Every element $a \in G$ admits a two-sided local inverse relative to a two-sided local
  identity of $a$. -/
  exists_inv : ∀ a : G, ∃ b e : G, (a * e = a ∧ e * a = a) ∧ a * b = e ∧ b * a = e

namespace GeneralizedGroup

/-- The underlying carrier of a generalized group is nonempty. -/
theorem nonempty (G : Type*) [Semigroup G] [IsGeneralizedGroup G] : Nonempty G :=
  IsGeneralizedGroup.nonempty'


variable {G : Type*} [Semigroup G] [IsGeneralizedGroup G]

/-- Every element $a \in G$ admits a unique two-sided local identity in $G$. -/
theorem existsUnique_localId (a : G) : ∃! e : G, a * e = a ∧ e * a = a :=
  IsGeneralizedGroup.existsUnique_id a

/-- The unique two-sided **local identity** $e(a) \in G$ of an element $a$ in a generalized group
$G$. -/
@[expose] noncomputable def localId (a : G) : G :=
  Classical.choose (IsGeneralizedGroup.existsUnique_id a)

lemma localId_def (a : G) : localId a = Classical.choose (IsGeneralizedGroup.existsUnique_id a) :=
  rfl

/-- Right local identity law $a \cdot e(a) = a$. -/
@[simp, grind =]
theorem mul_localId (a : G) : a * localId a = a :=
  (Classical.choose_spec (IsGeneralizedGroup.existsUnique_id a)).1.1

/-- Left local identity law $e(a) \cdot a = a$. -/
@[simp, grind =]
theorem localId_mul (a : G) : localId a * a = a :=
  (Classical.choose_spec (IsGeneralizedGroup.existsUnique_id a)).1.2

/-- Uniqueness of the local identity: any element $e \in G$ satisfying $a \cdot e = a$ and
$e \cdot a = a$ equals `localId a`. -/
theorem localId_unique {a e : G} (hae : a * e = a) (hea : e * a = a) : e = localId a :=
  (IsGeneralizedGroup.existsUnique_id a).unique ⟨hae, hea⟩ ⟨mul_localId a, localId_mul a⟩

/-- Characterization of `localId a`: $e(a) = e$ if and only if $a \cdot e = a$ and
$e \cdot a = a$. -/
theorem localId_eq_iff {a e : G} : localId a = e ↔ a * e = a ∧ e * a = a :=
  ⟨fun h ↦ h ▸ ⟨mul_localId a, localId_mul a⟩, fun ⟨hae, hea⟩ ↦ (localId_unique hae hea).symm⟩

/-- Every local identity is idempotent: $e(a) \cdot e(a) = e(a)$. -/
@[simp, grind =]
theorem localId_mul_localId (a : G) : localId a * localId a = localId a := by
  refine localId_unique ?_ ?_
  · rw [← mul_assoc, mul_localId, mul_localId]
  · rw [mul_assoc, localId_mul, localId_mul]

/-- Taking the local identity is idempotent: $e(e(a)) = e(a)$. -/
@[simp, grind =]
theorem localId_localId (a : G) : localId (localId a) = localId a :=
  (localId_unique (localId_mul_localId a) (localId_mul_localId a)).symm

/-- Any element $b \in G$ satisfying $a \cdot b = e(a)$ and $b \cdot a = e(a)$ has the same local
identity as $a$. -/
theorem localId_eq_of_mul_eq_localId {a b : G} (hab : a * b = localId a)
    (hba : b * a = localId a) : localId b = localId a := by
  have h1 : localId a * localId b = localId a := by
    rw [← hab, mul_assoc, mul_localId]
  have h2 : localId b * localId a = localId a := by
    rw [← hba, ← mul_assoc, localId_mul]
  exact (localId_unique h1 h2).trans (localId_localId a)

/-- Every element $a \in G$ admits a unique two-sided local inverse relative to `localId a`. -/
theorem existsUnique_inv (a : G) : ∃! b : G, a * b = localId a ∧ b * a = localId a := by
  rcases IsGeneralizedGroup.exists_inv a with ⟨b, e, ⟨hae, hea⟩, hab, hba⟩
  have he : e = localId a := localId_unique hae hea
  subst he
  refine ⟨b, ⟨hab, hba⟩, fun b' ⟨hab', hba'⟩ ↦ ?_⟩
  have hb : localId b = localId a := localId_eq_of_mul_eq_localId hab hba
  have hb' : localId b' = localId a := localId_eq_of_mul_eq_localId hab' hba'
  calc
    b' = b' * localId b' := (mul_localId b').symm
    _ = b' * localId a := by rw [hb']
    _ = b' * (a * b) := by rw [← hab]
    _ = (b' * a) * b := (mul_assoc b' a b).symm
    _ = localId a * b := by rw [hba']
    _ = localId b * b := by rw [← hb]
    _ = b := localId_mul b

/-- The unique two-sided **local inverse** $a^{-1} \in G$ of an element $a$ in a generalized group
$G$ relative to `localId a`. -/
@[expose] noncomputable def inv (a : G) : G :=
  Classical.choose (existsUnique_inv a)

lemma inv_def (a : G) : inv a = Classical.choose (existsUnique_inv a) := rfl

/-- Right local inverse law $a \cdot a^{-1} = e(a)$. -/
@[simp, grind =]
theorem mul_inv (a : G) : a * inv a = localId a :=
  (Classical.choose_spec (existsUnique_inv a)).1.1

/-- Left local inverse law $a^{-1} \cdot a = e(a)$. -/
@[simp, grind =]
theorem inv_mul (a : G) : inv a * a = localId a :=
  (Classical.choose_spec (existsUnique_inv a)).1.2

/-- Uniqueness of the local inverse: any $b \in G$ satisfying $a \cdot b = e(a)$ and
$b \cdot a = e(a)$ equals `inv a`. -/
theorem inv_unique {a b : G} (hab : a * b = localId a) (hba : b * a = localId a) : b = inv a :=
  (existsUnique_inv a).unique ⟨hab, hba⟩ ⟨mul_inv a, inv_mul a⟩

/-- Characterization of `inv a`: $a^{-1} = b$ if and only if $a \cdot b = e(a)$ and
$b \cdot a = e(a)$. -/
theorem inv_eq_iff {a b : G} : inv a = b ↔ a * b = localId a ∧ b * a = localId a :=
  ⟨fun h ↦ h ▸ ⟨mul_inv a, inv_mul a⟩, fun ⟨hab, hba⟩ ↦ (inv_unique hab hba).symm⟩

/-- An element and its local inverse share the same local identity: $e(a^{-1}) = e(a)$. -/
@[simp, grind =]
theorem localId_inv (a : G) : localId (inv a) = localId a :=
  localId_eq_of_mul_eq_localId (mul_inv a) (inv_mul a)

/-- The local inverse of a local identity is itself: $e(a)^{-1} = e(a)$. -/
@[simp, grind =]
theorem inv_localId (a : G) : inv (localId a) = localId a := by
  refine (inv_unique ?_ ?_).symm <;> rw [localId_mul_localId, localId_localId]

/-- Local inversion is involutive: $(a^{-1})^{-1} = a$. -/
@[simp, grind =]
theorem inv_inv (a : G) : inv (inv a) = a := by
  refine (inv_unique ?_ ?_).symm
  · rw [inv_mul, localId_inv]
  · rw [mul_inv, localId_inv]

/-- Left cancellation by `inv a` when $a$ and $b$ share the same local identity:
$e(a) = e(b) \implies a^{-1} \cdot (a \cdot b) = b$. -/
theorem inv_mul_cancel_left_of_localId_eq {a b : G} (h : localId a = localId b) :
    inv a * (a * b) = b := by
  rw [← mul_assoc, inv_mul, h, localId_mul]

/-- Left cancellation by $a$ of `inv a` when $a$ and $b$ share the same local identity:
$e(a) = e(b) \implies a \cdot (a^{-1} \cdot b) = b$. -/
theorem mul_inv_cancel_left_of_localId_eq {a b : G} (h : localId a = localId b) :
    a * (inv a * b) = b := by
  rw [← mul_assoc, mul_inv, h, localId_mul]

/-- Right cancellation by `inv b` when $a$ and $b$ share the same local identity:
$e(a) = e(b) \implies (a \cdot b) \cdot b^{-1} = a$. -/
theorem mul_inv_cancel_right_of_localId_eq {a b : G} (h : localId a = localId b) :
    a * b * inv b = a := by
  rw [mul_assoc, mul_inv, ← h, mul_localId]

/-- Right cancellation by $b$ of `inv b` when $a$ and $b$ share the same local identity:
$e(a) = e(b) \implies (a \cdot b^{-1}) \cdot b = a$. -/
theorem inv_mul_cancel_right_of_localId_eq {a b : G} (h : localId a = localId b) :
    a * inv b * b = a := by
  rw [mul_assoc, inv_mul, ← h, mul_localId]

/-- Left cancellation for elements $b, c \in G$ sharing a local identity: if $e(b) = e(c)$ and
$a \cdot b = a \cdot c$ for any $a \in G$, then $b = c$. -/
theorem mul_left_cancel_of_localId_eq {a b c : G} (hbc : localId b = localId c)
    (h : a * b = a * c) : b = c := by
  let e := localId b
  let y := a * e
  have hfe : localId y * e = localId y := by
    calc
      localId y * e = inv y * y * e := by rw [inv_mul]
      _ = inv y * (a * (e * e)) := by simp only [y, mul_assoc]
      _ = inv y * y := by rw [localId_mul_localId]
      _ = localId y := inv_mul y
  have hef_idem : (e * localId y) * (e * localId y) = e * localId y := by
    calc
      (e * localId y) * (e * localId y) = e * (localId y * e) * localId y := by
        simp only [mul_assoc]
      _ = e * (localId y * localId y) := by rw [hfe, mul_assoc]
      _ = e * localId y := by rw [localId_mul_localId]
  have hef : e * localId y = e := by
    have hloc : localId (e * localId y) = e * localId y :=
      (localId_unique hef_idem hef_idem).symm
    have h1 : (e * localId y) * e = e * localId y := by rw [mul_assoc, hfe]
    have h2 : e * (e * localId y) = e * localId y := by
      rw [← mul_assoc, localId_mul_localId]
    exact hloc ▸ (localId_unique h1 h2).symm
  have hybc : y * b = y * c := by
    calc
      y * b = a * (localId b * b) := by simp only [y, e, mul_assoc]
      _ = a * b := by rw [localId_mul]
      _ = a * c := h
      _ = a * (localId c * c) := by rw [localId_mul]
      _ = y * c := by simp only [y, e, hbc, mul_assoc]
  calc
    b = e * b := (localId_mul b).symm
    _ = (e * localId y) * b := by rw [hef]
    _ = e * inv y * (y * b) := by rw [← inv_mul y]; simp only [mul_assoc]
    _ = e * inv y * (y * c) := by rw [hybc]
    _ = (e * localId y) * c := by simp only [← mul_assoc]; rw [mul_assoc e (inv y) y, inv_mul]
    _ = e * c := by rw [hef]
    _ = localId c * c := by rw [← hbc]
    _ = c := localId_mul c

/-- Right cancellation for elements $a, b \in G$ sharing a local identity: if $e(a) = e(b)$ and
$a \cdot c = b \cdot c$ for any $c \in G$, then $a = b$. -/
theorem mul_right_cancel_of_localId_eq {a b c : G} (hab : localId a = localId b)
    (h : a * c = b * c) : a = b := by
  let e := localId a
  let y := e * c
  have hef : e * localId y = localId y := by
    calc
      e * localId y = e * (y * inv y) := by rw [mul_inv]
      _ = (e * e * c) * inv y := by simp only [y, ← mul_assoc]
      _ = y * inv y := by rw [localId_mul_localId]
      _ = localId y := mul_inv y
  have hfe_idem : (localId y * e) * (localId y * e) = localId y * e := by
    calc
      (localId y * e) * (localId y * e) = localId y * (e * localId y) * e := by
        simp only [mul_assoc]
      _ = (localId y * localId y) * e := by rw [hef]
      _ = localId y * e := by rw [localId_mul_localId]
  have hfe : localId y * e = e := by
    have hloc : localId (localId y * e) = localId y * e :=
      (localId_unique hfe_idem hfe_idem).symm
    have h1 : (localId y * e) * e = localId y * e := by
      rw [mul_assoc, localId_mul_localId]
    have h2 : e * (localId y * e) = localId y * e := by rw [← mul_assoc, hef]
    exact hloc ▸ (localId_unique h1 h2).symm
  have haby : a * y = b * y := by
    calc
      a * y = (a * localId a) * c := by simp only [y, e, ← mul_assoc]
      _ = a * c := by rw [mul_localId]
      _ = b * c := h
      _ = (b * localId b) * c := by rw [mul_localId]
      _ = b * y := by simp only [y, e, hab, ← mul_assoc]
  calc
    a = a * e := (mul_localId a).symm
    _ = a * (localId y * e) := by rw [hfe]
    _ = (a * y) * (inv y * e) := by rw [← mul_inv y]; simp only [mul_assoc]
    _ = (b * y) * (inv y * e) := by rw [haby]
    _ = b * (localId y * e) := by
      calc
        (b * y) * (inv y * e) = b * ((y * inv y) * e) := by simp only [mul_assoc]
        _ = b * (localId y * e) := by rw [mul_inv]
    _ = b * e := by rw [hfe]
    _ = b * localId b := by rw [← hab]
    _ = b := mul_localId b

/-- Closure of local identities under multiplication: if $e(a) = e(b)$, then
$e(a \cdot b) = e(a)$. -/
theorem localId_mul_of_localId_eq {a b : G} (h : localId a = localId b) :
    localId (a * b) = localId a := by
  refine (localId_unique ?_ ?_).symm
  · rw [mul_assoc, h, mul_localId]
  · rw [← mul_assoc, localId_mul]

/-- Closure of local identities under right division $a \cdot b^{-1}$: if $e(a) = e(b)$, then
$e(a \cdot b^{-1}) = e(a)$. -/
theorem localId_mul_inv_of_localId_eq {a b : G} (h : localId a = localId b) :
    localId (a * inv b) = localId a :=
  localId_mul_of_localId_eq (h.trans (localId_inv b).symm)

/-- Antiautomorphism law for local inverses of elements sharing a local identity:
if $e(a) = e(b)$, then $(a \cdot b)^{-1} = b^{-1} \cdot a^{-1}$. -/
theorem mul_inv_rev_of_localId_eq {a b : G} (h : localId a = localId b) :
    inv (a * b) = inv b * inv a := by
  have hab : localId (a * b) = localId a := localId_mul_of_localId_eq h
  refine (inv_unique ?_ ?_).symm
  · calc
      a * b * (inv b * inv a) = a * (b * inv b) * inv a := by simp only [mul_assoc]
      _ = a * localId a * inv a := by rw [mul_inv, ← h]
      _ = localId (a * b) := by rw [mul_localId, mul_inv, hab]
  · calc
      inv b * inv a * (a * b) = inv b * (inv a * a) * b := by simp only [mul_assoc]
      _ = inv b * localId (inv b) * b := by rw [inv_mul, h, localId_inv]
      _ = localId (a * b) := by rw [mul_localId, inv_mul, ← h, hab]

end GeneralizedGroup

namespace GeneralizedGroup

/-- Every ordinary group is a generalized group in which every element has local identity $1$ and
local inverse $a^{-1}$. -/
instance instIsGeneralizedGroupOfGroup {G : Type*} [Group G] : IsGeneralizedGroup G where
  nonempty' := ⟨1⟩
  existsUnique_id a :=
    ⟨1, ⟨mul_one a, one_mul a⟩, fun _ ⟨hae, _⟩ ↦ mul_left_cancel (hae.trans (mul_one a).symm)⟩
  exists_inv a := ⟨a⁻¹, 1, ⟨mul_one a, one_mul a⟩, mul_inv_cancel a, inv_mul_cancel a⟩

/-- In an ordinary group $G$, the local identity of every element is $1$. -/
@[simp, grind =]
theorem localId_eq_one {G : Type*} [Group G] (a : G) : localId a = 1 :=
  (localId_unique (mul_one a) (one_mul a)).symm

/-- In an ordinary group $G$, the generalized-group inverse agrees with the group inverse. -/
@[simp, grind =]
theorem inv_eq_inv {G : Type*} [Group G] (a : G) : inv a = a⁻¹ :=
  (inv_unique (by simp) (by simp)).symm

/-- In a commutative generalized group, all elements share the same local identity. -/
theorem localId_eq_of_comm {G : Type*} [Semigroup G] [IsGeneralizedGroup G]
    (hcomm : ∀ a b : G, a * b = b * a) (a b : G) : localId a = localId b := by
  let x := localId a * localId b
  have ha_left : localId a * x = x := by
    dsimp [x]
    rw [← mul_assoc, localId_mul_localId]
  have ha : localId a = localId x :=
    localId_unique ((hcomm x (localId a)).trans ha_left) ha_left
  have hb_right : x * localId b = x := by
    dsimp [x]
    rw [mul_assoc, localId_mul_localId]
  have hb : localId b = localId x :=
    localId_unique hb_right ((hcomm (localId b) x).trans hb_right)
  exact ha.trans hb.symm

/-- Any generalized group in which all local identities coincide carries a canonical `Group`
structure extending its semigroup multiplication. -/
@[expose, instance_reducible]
noncomputable def groupOfLocalIdEq {G : Type*} [Semigroup G] [IsGeneralizedGroup G]
    (heq : ∀ a b : G, localId a = localId b) : Group G :=
  let a₀ := Classical.choice (IsGeneralizedGroup.nonempty' (G := G))
  { one := localId a₀
    mul_one := fun a ↦ heq a₀ a ▸ mul_localId a
    one_mul := fun a ↦ heq a₀ a ▸ localId_mul a
    inv := inv
    inv_mul_cancel := fun a ↦ heq a a₀ ▸ inv_mul a }

/-- Every commutative generalized group carries a canonical `Group` structure extending its
semigroup multiplication. -/
@[expose, instance_reducible]
noncomputable def toGroup {G : Type*} [Semigroup G] [IsGeneralizedGroup G]
    (hcomm : ∀ a b : G, a * b = b * a) : Group G :=
  groupOfLocalIdEq (localId_eq_of_comm hcomm)

/-- Every commutative generalized group carries a canonical `CommGroup` structure extending its
semigroup multiplication. -/
@[expose, instance_reducible]
noncomputable def toCommGroup {G : Type*} [Semigroup G] [IsGeneralizedGroup G]
    (hcomm : ∀ a b : G, a * b = b * a) : CommGroup G :=
  { toGroup hcomm with mul_comm := hcomm }

end GeneralizedGroup

namespace GeneralizedGroup

/-- A generalized group $G$ is **normal** if the local-identity map $a \mapsto e(a)$ is a
multiplicative homomorphism, i.e., $e(a \cdot b) = e(a) \cdot e(b)$ for all $a, b \in G$. -/
@[expose] def IsNormal (G : Type*) [Semigroup G] [IsGeneralizedGroup G] : Prop :=
  ∀ a b : G, localId (a * b) = localId a * localId b

lemma isNormal_def (G : Type*) [Semigroup G] [IsGeneralizedGroup G] :
    IsNormal G = ∀ a b : G, localId (a * b) = localId a * localId b :=
  rfl

theorem isNormal_iff {G : Type*} [Semigroup G] [IsGeneralizedGroup G] :
    IsNormal G ↔ ∀ a b : G, localId (a * b) = localId a * localId b :=
  Iff.rfl

/-- Multiplicativity of `localId` in a normal generalized group. -/
theorem IsNormal.localId_mul {G : Type*} [Semigroup G] [IsGeneralizedGroup G]
    (h : IsNormal G) (a b : G) : localId (a * b) = localId a * localId b :=
  h a b

/-- Every ordinary group is a normal generalized group. -/
theorem isNormal_of_group {G : Type*} [Group G] : IsNormal G :=
  fun a b ↦ by simp

end GeneralizedGroup

namespace GeneralizedGroup

variable {G G' F : Type*} [Semigroup G] [IsGeneralizedGroup G]
  [Semigroup G'] [IsGeneralizedGroup G'] [FunLike F G G'] [MulHomClass F G G']

/-- Every multiplicative homomorphism between generalized groups preserves local identities:
$f(e(a)) = e(f(a))$. -/
@[simp, grind =]
theorem map_localId (f : F) (a : G) : f (localId a) = localId (f a) := by
  refine localId_unique ?_ ?_
  · rw [← map_mul, mul_localId]
  · rw [← map_mul, localId_mul]

/-- Every multiplicative homomorphism between generalized groups preserves local inverses:
$f(a^{-1}) = f(a)^{-1}$. -/
@[simp, grind =]
theorem map_inv (f : F) (a : G) : f (inv a) = inv (f a) := by
  refine inv_unique ?_ ?_
  · rw [← map_mul, mul_inv, map_localId]
  · rw [← map_mul, inv_mul, map_localId]

end GeneralizedGroup

namespace GeneralizedGroup

variable {G : Type*} [Semigroup G] [IsGeneralizedGroup G]

/-- A subset $H \subseteq G$ of a generalized group is a **generalized subgroup** if $H$ is nonempty
and closed under $(a, b) \mapsto a \cdot b^{-1}$. -/
@[expose] def IsSubgroup (H : Set G) : Prop :=
  H.Nonempty ∧ ∀ ⦃a b : G⦄, a ∈ H → b ∈ H → a * inv b ∈ H

lemma isSubgroup_def (H : Set G) :
    IsSubgroup H = (H.Nonempty ∧ ∀ ⦃a b : G⦄, a ∈ H → b ∈ H → a * inv b ∈ H) :=
  rfl

theorem isSubgroup_iff {H : Set G} :
    IsSubgroup H ↔ H.Nonempty ∧ ∀ ⦃a b : G⦄, a ∈ H → b ∈ H → a * inv b ∈ H :=
  Iff.rfl

/-- A generalized subgroup is nonempty. -/
theorem IsSubgroup.nonempty {H : Set G} (hH : IsSubgroup H) : H.Nonempty :=
  hH.1

/-- A generalized subgroup is closed under $(a, b) \mapsto a \cdot b^{-1}$. -/
theorem IsSubgroup.mul_inv_mem {H : Set G} (hH : IsSubgroup H) {a b : G}
    (ha : a ∈ H) (hb : b ∈ H) : a * inv b ∈ H :=
  hH.2 ha hb

/-- A generalized subgroup contains the local identity of each of its elements. -/
theorem IsSubgroup.localId_mem {H : Set G} (hH : IsSubgroup H) {a : G} (ha : a ∈ H) :
    localId a ∈ H :=
  mul_inv a ▸ hH.mul_inv_mem ha ha

/-- A generalized subgroup is closed under local inverses. -/
theorem IsSubgroup.inv_mem {H : Set G} (hH : IsSubgroup H) {a : G} (ha : a ∈ H) :
    inv a ∈ H := by
  have he : localId a ∈ H := hH.localId_mem ha
  have hmem : localId a * inv a ∈ H := hH.mul_inv_mem he ha
  rwa [← localId_inv a, localId_mul] at hmem

/-- A generalized subgroup is closed under multiplication. -/
theorem IsSubgroup.mul_mem {H : Set G} (hH : IsSubgroup H) {a b : G}
    (ha : a ∈ H) (hb : b ∈ H) : a * b ∈ H :=
  inv_inv b ▸ hH.mul_inv_mem ha (hH.inv_mem hb)

/-- Characterization of generalized subgroups by nonemptiness, multiplicative closure, and closure
under local inverses. -/
theorem isSubgroup_iff_mul_mem_and_inv_mem {H : Set G} :
    IsSubgroup H ↔
      H.Nonempty ∧ (∀ ⦃a b : G⦄, a ∈ H → b ∈ H → a * b ∈ H) ∧ ∀ ⦃a : G⦄, a ∈ H → inv a ∈ H :=
  ⟨fun hH ↦ ⟨hH.nonempty, fun _ _ ha hb ↦ hH.mul_mem ha hb, fun _ ha ↦ hH.inv_mem ha⟩,
    fun ⟨hne, hmul, hinv⟩ ↦ ⟨hne, fun _ _ ha hb ↦ hmul ha (hinv hb)⟩⟩

/-- Induced `Semigroup` structure on a subset $H \subseteq G$ satisfying `IsSubgroup H`. -/
@[expose, instance_reducible]
def IsSubgroup.instSemigroup {H : Set G} (hH : IsSubgroup H) : Semigroup H where
  mul a b := ⟨(a : G) * (b : G), hH.mul_mem a.property b.property⟩
  mul_assoc a b c := Subtype.ext (mul_assoc (a : G) (b : G) (c : G))

/-- Induced `IsGeneralizedGroup` structure on a subset $H \subseteq G$ satisfying `IsSubgroup H`. -/
theorem IsSubgroup.instIsGeneralizedGroup {H : Set G} (hH : IsSubgroup H) :
    @IsGeneralizedGroup H hH.instSemigroup := by
  let instS : Semigroup H := hH.instSemigroup
  refine @IsGeneralizedGroup.mk H instS ?_ ?_ ?_
  · rcases hH.nonempty with ⟨a, ha⟩
    exact ⟨⟨a, ha⟩⟩
  · intro a
    refine ⟨⟨localId (a : G), hH.localId_mem a.property⟩,
      ⟨Subtype.ext (mul_localId (a : G)), Subtype.ext (localId_mul (a : G))⟩, ?_⟩
    rintro ⟨e, he⟩ ⟨hae, hea⟩
    exact Subtype.ext (localId_unique (congrArg Subtype.val hae) (congrArg Subtype.val hea))
  · intro a
    exact ⟨⟨inv (a : G), hH.inv_mem a.property⟩, ⟨localId (a : G), hH.localId_mem a.property⟩,
      ⟨Subtype.ext (mul_localId (a : G)), Subtype.ext (localId_mul (a : G))⟩,
      Subtype.ext (mul_inv (a : G)), Subtype.ext (inv_mul (a : G))⟩

/-- Any nonempty indexed intersection of generalized subgroups is a generalized subgroup. -/
theorem IsSubgroup.iInter {ι : Sort*} {H : ι → Set G} (hH : ∀ i, IsSubgroup (H i))
    (hne : (⋂ i, H i).Nonempty) : IsSubgroup (⋂ i, H i) :=
  ⟨hne, fun _ _ ha hb ↦
    Set.mem_iInter.mpr fun i ↦ (hH i).mul_inv_mem (Set.mem_iInter.mp ha i) (Set.mem_iInter.mp hb i)⟩

/-- Any nonempty binary intersection of generalized subgroups is a generalized subgroup. -/
theorem IsSubgroup.inter {H₁ H₂ : Set G} (h₁ : IsSubgroup H₁) (h₂ : IsSubgroup H₂)
    (hne : (H₁ ∩ H₂).Nonempty) : IsSubgroup (H₁ ∩ H₂) :=
  ⟨hne, fun _ _ ha hb ↦ ⟨h₁.mul_inv_mem ha.1 hb.1, h₂.mul_inv_mem ha.2 hb.2⟩⟩

/-- The image of a generalized subgroup under a multiplicative homomorphism is a generalized
subgroup. -/
theorem IsSubgroup.image {G' F : Type*} [Semigroup G'] [IsGeneralizedGroup G']
    [FunLike F G G'] [MulHomClass F G G'] (f : F) {H : Set G} (hH : IsSubgroup H) :
    IsSubgroup (f '' H) := by
  refine ⟨hH.nonempty.image f, ?_⟩
  rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
  exact ⟨a * inv b, hH.mul_inv_mem ha hb, by rw [map_mul, map_inv]⟩

/-- Any nonempty preimage of a generalized subgroup under a multiplicative homomorphism is a
generalized subgroup. -/
theorem IsSubgroup.preimage {G' F : Type*} [Semigroup G'] [IsGeneralizedGroup G']
    [FunLike F G G'] [MulHomClass F G G'] (f : F) {H' : Set G'} (hH' : IsSubgroup H')
    (hne : (f ⁻¹' H').Nonempty) : IsSubgroup (f ⁻¹' H') := by
  refine ⟨hne, fun a b ha hb ↦ ?_⟩
  change f (a * inv b) ∈ H'
  rw [map_mul, map_inv]
  exact hH'.mul_inv_mem ha hb

end GeneralizedGroup

namespace GeneralizedGroup

/-- A bundled **generalized subgroup** of a generalized group $G$ is a nonempty subset
$H \subseteq G$ closed under $(a, b) \mapsto a \cdot b^{-1}$. -/
@[ext]
structure Subgroup (G : Type*) [Semigroup G] [IsGeneralizedGroup G] where
  /-- The underlying carrier subset of $G$. -/
  carrier : Set G
  /-- The carrier subset is nonempty. -/
  nonempty' : carrier.Nonempty
  /-- The carrier subset is closed under $(a, b) \mapsto a \cdot b^{-1}$. -/
  mul_inv_mem' : ∀ ⦃a b : G⦄, a ∈ carrier → b ∈ carrier → a * inv b ∈ carrier

end GeneralizedGroup

namespace GeneralizedGroup

variable {G : Type*} [Semigroup G] [IsGeneralizedGroup G]

/-- `SetLike` instance identifying a bundled generalized subgroup with its carrier set. -/
instance Subgroup.instSetLike : SetLike (Subgroup G) G where
  coe := Subgroup.carrier
  coe_injective H₁ H₂ h := by cases H₁; cases H₂; congr

@[simp, grind =]
theorem Subgroup.mem_carrier {H : Subgroup G} {x : G} : x ∈ H.carrier ↔ x ∈ H :=
  Iff.rfl

@[simp, grind =]
theorem Subgroup.mem_mk {s : Set G} {hne : s.Nonempty}
    {hmul : ∀ ⦃a b : G⦄, a ∈ s → b ∈ s → a * inv b ∈ s} {x : G} :
    x ∈ (⟨s, hne, hmul⟩ : Subgroup G) ↔ x ∈ s :=
  Iff.rfl

@[simp, grind =]
theorem Subgroup.coe_set_mk {s : Set G} {hne : s.Nonempty}
    {hmul : ∀ ⦃a b : G⦄, a ∈ s → b ∈ s → a * inv b ∈ s} :
    ((⟨s, hne, hmul⟩ : Subgroup G) : Set G) = s :=
  rfl

/-- Construct a bundled generalized subgroup from an unbundled `IsSubgroup` proof. -/
@[expose] def Subgroup.ofIsSubgroup {s : Set G} (hs : IsSubgroup s) : Subgroup G :=
  ⟨s, hs.1, hs.2⟩

@[simp, grind =]
theorem Subgroup.coe_ofIsSubgroup {s : Set G} (hs : IsSubgroup s) :
    (Subgroup.ofIsSubgroup hs : Set G) = s :=
  rfl

@[simp, grind =]
theorem Subgroup.mem_ofIsSubgroup {s : Set G} (hs : IsSubgroup s) {x : G} :
    x ∈ Subgroup.ofIsSubgroup hs ↔ x ∈ s :=
  Iff.rfl

/-- Every bundled generalized subgroup satisfies `IsSubgroup`. -/
theorem Subgroup.isSubgroup (H : Subgroup G) : IsSubgroup (H : Set G) :=
  ⟨H.nonempty', H.mul_inv_mem'⟩

/-- The underlying set of a bundled generalized subgroup is nonempty. -/
theorem Subgroup.nonempty (H : Subgroup G) : (H : Set G).Nonempty :=
  H.nonempty'

/-- Closure of a bundled generalized subgroup under $(a, b) \mapsto a \cdot b^{-1}$. -/
theorem Subgroup.mul_inv_mem (H : Subgroup G) {a b : G} (ha : a ∈ H) (hb : b ∈ H) :
    a * inv b ∈ H :=
  H.mul_inv_mem' ha hb

/-- A bundled generalized subgroup contains the local identity of each of its elements. -/
theorem Subgroup.localId_mem (H : Subgroup G) {a : G} (ha : a ∈ H) : localId a ∈ H :=
  H.isSubgroup.localId_mem ha

/-- A bundled generalized subgroup is closed under local inverses. -/
theorem Subgroup.inv_mem (H : Subgroup G) {a : G} (ha : a ∈ H) : inv a ∈ H :=
  H.isSubgroup.inv_mem ha

/-- A bundled generalized subgroup is closed under multiplication. -/
theorem Subgroup.mul_mem (H : Subgroup G) {a b : G} (ha : a ∈ H) (hb : b ∈ H) : a * b ∈ H :=
  H.isSubgroup.mul_mem ha hb

/-- Induced `Semigroup` structure on a bundled generalized subgroup. -/
instance Subgroup.instSemigroup (H : Subgroup G) : Semigroup H :=
  H.isSubgroup.instSemigroup

@[simp, norm_cast, grind =]
theorem Subgroup.coe_mul (H : Subgroup G) (a b : H) : ((a * b : H) : G) = (a : G) * (b : G) :=
  rfl

/-- Induced `IsGeneralizedGroup` instance on a bundled generalized subgroup. -/
instance Subgroup.instIsGeneralizedGroup (H : Subgroup G) : IsGeneralizedGroup H :=
  H.isSubgroup.instIsGeneralizedGroup

/-- The canonical inclusion homomorphism `H →ₙ* G` of a bundled generalized subgroup. -/
@[expose] def Subgroup.subtype (H : Subgroup G) : H →ₙ* G where
  toFun := Subtype.val
  map_mul' _ _ := rfl

@[simp, grind =]
theorem Subgroup.subtype_apply (H : Subgroup G) (a : H) : H.subtype a = (a : G) :=
  rfl

@[simp, norm_cast, grind =]
theorem Subgroup.coe_localId (H : Subgroup G) (a : H) : ((localId a : H) : G) = localId (a : G) :=
  map_localId H.subtype a

@[simp, norm_cast, grind =]
theorem Subgroup.coe_inv (H : Subgroup G) (a : H) : ((inv a : H) : G) = inv (a : G) :=
  map_inv H.subtype a

end GeneralizedGroup

namespace GeneralizedGroup

variable {G : Type*} [Semigroup G] [IsGeneralizedGroup G]

/-- The **local-identity fiber** $G_a = \{x \in G \mid e(x) = e(a)\}$ of an element $a \in G$. -/
@[expose] def fiber (a : G) : Set G :=
  {x : G | localId x = localId a}

lemma fiber_def (a : G) : fiber a = {x : G | localId x = localId a} :=
  rfl

@[simp, grind =]
theorem mem_fiber_iff {a x : G} : x ∈ fiber a ↔ localId x = localId a :=
  Iff.rfl

/-- Every element belongs to its own local-identity fiber. -/
theorem self_mem_fiber (a : G) : a ∈ fiber a :=
  rfl

/-- The local identity of $a$ belongs to the local-identity fiber of $a$. -/
theorem localId_mem_fiber (a : G) : localId a ∈ fiber a :=
  localId_localId a

/-- Every local-identity fiber $G_a = \{x \in G \mid e(x) = e(a)\}$ is a generalized subgroup of
$G$. -/
theorem isSubgroup_fiber (a : G) : IsSubgroup (fiber a) :=
  ⟨⟨a, self_mem_fiber a⟩, fun _ _ hx hy ↦
    (localId_mul_inv_of_localId_eq (hx.trans hy.symm)).trans hx⟩

/-- Bundled generalized subgroup corresponding to the local-identity fiber $G_a$. -/
@[expose] def fiberSubgroup (a : G) : Subgroup G :=
  Subgroup.ofIsSubgroup (isSubgroup_fiber a)

@[simp, grind =]
theorem mem_fiberSubgroup_iff {a x : G} : x ∈ fiberSubgroup a ↔ localId x = localId a :=
  Iff.rfl

/-- The **fiber group** type $G_a = \{x \in G \mid e(x) = e(a)\}$ at $a \in G$, consisting of all
elements of $G$ sharing the local identity of $a$. -/
@[expose] def Fiber (a : G) : Type _ :=
  {x : G // localId x = localId a}

/-- Underlying element of $G$ associated with an element of `Fiber a`. -/
@[expose, coe]
def Fiber.val {a : G} (x : Fiber a) : G :=
  Subtype.val x

/-- Coercion from the fiber group `Fiber a` to the ambient generalized group $G$. -/
instance Fiber.instCoeOut (a : G) : CoeOut (Fiber a) G where
  coe := Fiber.val

/-- Construct an element of `Fiber a` from an element $x \in G$ satisfying `localId x = localId a`.
-/
@[expose] def Fiber.mk {a : G} (x : G) (hx : localId x = localId a) : Fiber a :=
  ⟨x, hx⟩

@[simp, grind =]
theorem Fiber.coe_mk {a : G} (x : G) (hx : localId x = localId a) :
    ((Fiber.mk x hx : Fiber a) : G) = x :=
  rfl

/-- Every element of `Fiber a` has local identity `localId a` in $G$. -/
@[simp, grind =]
theorem Fiber.localId_coe {a : G} (x : Fiber a) : localId (x : G) = localId a :=
  x.property

@[ext]
theorem Fiber.ext {a : G} {x y : Fiber a} (h : (x : G) = (y : G)) : x = y :=
  Subtype.ext h

/-- Every local-identity fiber `Fiber a` forms an ordinary `Group` under the multiplication of $G$,
with identity element `localId a` and inverse `inv`. -/
noncomputable instance instGroupFiber (a : G) : Group (Fiber a) where
  one := ⟨localId a, localId_localId a⟩
  mul x y :=
    ⟨(x : G) * (y : G),
      (localId_mul_of_localId_eq ((Fiber.localId_coe x).trans (Fiber.localId_coe y).symm)).trans
        (Fiber.localId_coe x)⟩
  inv x := ⟨inv (x : G), (localId_inv (x : G)).trans (Fiber.localId_coe x)⟩
  mul_assoc x y z := Fiber.ext (mul_assoc (x : G) (y : G) (z : G))
  one_mul x := Fiber.ext (by
    change localId a * (x : G) = (x : G)
    rw [← Fiber.localId_coe x, localId_mul])
  mul_one x := Fiber.ext (by
    change (x : G) * localId a = (x : G)
    rw [← Fiber.localId_coe x, mul_localId])
  inv_mul_cancel x := Fiber.ext ((inv_mul (x : G)).trans (Fiber.localId_coe x))

@[simp, norm_cast, grind =]
theorem Fiber.coe_one (a : G) : ((1 : Fiber a) : G) = localId a :=
  rfl

@[simp, norm_cast, grind =]
theorem Fiber.coe_mul {a : G} (x y : Fiber a) : ((x * y : Fiber a) : G) = (x : G) * (y : G) :=
  rfl

@[simp, norm_cast, grind =]
theorem Fiber.coe_inv {a : G} (x : Fiber a) : ((x⁻¹ : Fiber a) : G) = inv (x : G) :=
  rfl

/-- The canonical multiplicative inclusion `Fiber a →ₙ* G`. -/
@[expose] def Fiber.subtype (a : G) : Fiber a →ₙ* G where
  toFun x := (x : G)
  map_mul' _ _ := rfl

@[simp, grind =]
theorem Fiber.subtype_apply (a : G) (x : Fiber a) : Fiber.subtype a x = (x : G) :=
  rfl

end GeneralizedGroup

end PaperLib
