module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.IsPerfect

/-!
# The Non-Abelian Exterior Square of a Group

This module constructs the **Miller–Brown–Loday non-abelian exterior square** $G \wedge G$ of an
arbitrary group $G$, introduced by Miller (1952) as the group of universal commutators modulo
self-commutators and developed systematically by Brown and Loday (1987) via non-abelian tensor
products for groups acting on themselves by conjugation:

- **Crossed-alternating maps** (`IsCrossedAlternating`): binary maps $f : G \to G \to Q$ into a
  group $Q$ satisfying the conjugated left and right derivation identities
  $f(g_1 g_2, h) = f(g_1 g_2 g_1^{-1}, g_1 h g_1^{-1})\, f(g_1, h)$ and
  $f(g, h_1 h_2) = f(g, h_1)\, f(h_1 g h_1^{-1}, h_1 h_2 h_1^{-1})$ together with $f(g, g) = 1$,
  from which identity annihilation, inverse-pair annihilation, skew-inversion
  $f(h, g) = f(g, h)^{-1}$, and conjugated inverse formulas follow purely algebraically.
- **Universal group presentation** (`NonabelianExteriorSquare`, `NonabelianExteriorSquare.wedge`,
  `NonabelianExteriorSquare.lift`, `NonabelianExteriorSquare.liftEquiv`): the quotient of
  $\mathrm{FreeGroup}(G \times G)$ by the normal closure of the crossed-derivation and diagonal
  relators, representing crossed-alternating maps out of $G \times G$ by group homomorphisms out of
  $G \wedge G$.
- **Functoriality and the commutator homomorphism** (`NonabelianExteriorSquare.map`,
  `NonabelianExteriorSquare.mapEquiv`, `NonabelianExteriorSquare.conjAut`,
  `NonabelianExteriorSquare.commutatorHom`): functorial action of group homomorphisms and
  isomorphisms, the conjugation action homomorphism $G \to_* \mathrm{MulAut}(G \wedge G)$, the
  canonical homomorphism $\kappa_G : G \wedge G \to G$ sending $g \wedge h \mapsto [g, h]$ with
  image $[G, G]$ (surjective when $G$ is perfect), and explicit nontriviality on
  $S_3 = \mathrm{Perm}(\mathrm{Fin}\, 3)$.
- **Automatic commutativity for abelian groups**
  (`NonabelianExteriorSquare.commute_wedge_wedge`,
  `NonabelianExteriorSquare.mul_comm_of_commGroup`, `NonabelianExteriorSquare.instCommGroup`):
  when $G$ is commutative, double-expanding $(g_1 g_2) \wedge (h_1 h_2)$ in two orders cancels
  outer factors to force all generators $g_1 \wedge h_1$ and $g_2 \wedge h_2$ to commute, upgrading
  $G \wedge G$ to an abelian group without imposing commutativity in the presentation.

## Main declarations

- `IsCrossedAlternating`: crossed-alternating predicate on binary maps $G \to G \to Q$.
- `NonabelianExteriorSquare`: the non-abelian exterior square $G \wedge G$ of a group $G$.
- `NonabelianExteriorSquare.wedge`: universal generator $g \wedge h \in G \wedge G$.
- `NonabelianExteriorSquare.lift`, `NonabelianExteriorSquare.liftEquiv`: universal property
  identifying group homomorphisms $(G \wedge G) \to_* Q$ with crossed-alternating maps
  $G \to G \to Q$.
- `NonabelianExteriorSquare.map`, `NonabelianExteriorSquare.mapEquiv`,
  `NonabelianExteriorSquare.conjAut`: functoriality and the conjugation action homomorphism
  $G \to_* \mathrm{MulAut}(G \wedge G)$.
- `NonabelianExteriorSquare.commutatorHom`: canonical commutator homomorphism $G \wedge G \to_* G$
  with range `commutator G`.
- `NonabelianExteriorSquare.instIsMulCommutative`, `NonabelianExteriorSquare.instCommGroup`:
  automatic commutativity of $G \wedge G$ when `G` is a `CommGroup`.

## Source correspondence

- `sec:nonabelian_exterior_square`: module overview of the non-abelian exterior square $G \wedge G$.
- `def:nonabelian_exterior_square`: `IsCrossedAlternating`, `isCrossedAlternating_def`,
  `isCrossedAlternating_iff`, `nonabelianExteriorRelSet`, `nonabelianExteriorRelSubgroup`,
  `NonabelianExteriorSquare`, `NonabelianExteriorSquare.mkHom`, `NonabelianExteriorSquare.wedge`,
  `NonabelianExteriorSquare.wedge_mul_left`, `NonabelianExteriorSquare.wedge_mul_right`,
  `NonabelianExteriorSquare.wedge_self`.
- `lem:nonabelian_square_universal`: `IsCrossedAlternating.map_mul_left`,
  `IsCrossedAlternating.map_mul_right`, `IsCrossedAlternating.map_self`,
  `IsCrossedAlternating.map_one_left`, `IsCrossedAlternating.map_one_right`,
  `IsCrossedAlternating.map_inv_self_right`, `IsCrossedAlternating.map_inv_self_left`,
  `IsCrossedAlternating.map_swap`, `IsCrossedAlternating.inv_apply`,
  `IsCrossedAlternating.map_inv_left`, `IsCrossedAlternating.map_inv_right`,
  `NonabelianExteriorSquare.isCrossedAlternating_wedge`, `NonabelianExteriorSquare.wedge_one_left`,
  `NonabelianExteriorSquare.wedge_one_right`, `NonabelianExteriorSquare.wedge_inv_self_right`,
  `NonabelianExteriorSquare.wedge_inv_self_left`, `NonabelianExteriorSquare.inv_wedge`,
  `NonabelianExteriorSquare.wedge_swap`, `NonabelianExteriorSquare.wedge_inv_left`,
  `NonabelianExteriorSquare.wedge_inv_right`,
  `NonabelianExteriorSquare.relSubgroup_le_ker_lift`, `NonabelianExteriorSquare.lift`,
  `NonabelianExteriorSquare.lift_wedge`, `NonabelianExteriorSquare.hom_ext`,
  `NonabelianExteriorSquare.hom_eq_iff`, `NonabelianExteriorSquare.lift_unique`,
  `NonabelianExteriorSquare.liftEquiv`.
- `prop:nonabelian_square_commutator`: `isCrossedAlternating_commutator`,
  `exists_isCrossedAlternating`, `not_isCrossedAlternating_const`,
  `exists_not_isCrossedAlternating`, `NonabelianExteriorSquare.map`,
  `NonabelianExteriorSquare.mapEquiv`, `NonabelianExteriorSquare.conjAut`,
  `NonabelianExteriorSquare.conjAut_apply`, `NonabelianExteriorSquare.conjAut_apply_wedge`,
  `NonabelianExteriorSquare.commutatorHom`, `NonabelianExteriorSquare.commutatorHom_wedge`,
  `NonabelianExteriorSquare.map_comp_commutatorHom`,
  `NonabelianExteriorSquare.range_commutatorHom`,
  `NonabelianExteriorSquare.commutatorHom_surjective_of_isPerfect`,
  `NonabelianExteriorSquare.commutator_swap_fin3_ne_one`,
  `NonabelianExteriorSquare.wedge_swap_fin3_ne_one`,
  `NonabelianExteriorSquare.instNontrivialPermFin3`.
- `thm:nonabelian_square_commutative`:
  `NonabelianExteriorSquare.wedge_mul_left_rev_of_commGroup`,
  `NonabelianExteriorSquare.wedge_mul_right_of_commGroup`,
  `NonabelianExteriorSquare.commute_wedge_wedge`,
  `NonabelianExteriorSquare.mul_comm_of_commGroup`,
  `NonabelianExteriorSquare.instIsMulCommutative`, `NonabelianExteriorSquare.instCommGroup`,
  `NonabelianExteriorSquare.wedge_mul_left_of_commGroup`.

## References

* Ammu E. Antony, Sathasivam K, Viji Z. Thomas, *Invariance of Schur multiplier, Bogomolov
  multiplier and the minimal number of generators under a variant of isoclinism*,
  arXiv:2207.06005 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped commutatorElement

section CrossedAlternating

variable {G Q : Type*} [Group G] [Group Q]

/-- A binary map $f : G \to G \to Q$ from a group $G$ into a group $Q$ is *crossed-alternating* if
it satisfies the conjugated left and right derivation identities
$f(g_1 g_2, h) = f(g_1 g_2 g_1^{-1}, g_1 h g_1^{-1})\, f(g_1, h)$ and
$f(g, h_1 h_2) = f(g, h_1)\, f(h_1 g h_1^{-1}, h_1 h_2 h_1^{-1})$, together with the alternating
identity $f(g, g) = 1$ for all $g \in G$. -/
def IsCrossedAlternating (f : G → G → Q) : Prop :=
  (∀ g₁ g₂ h, f (g₁ * g₂) h = f (g₁ * g₂ * g₁⁻¹) (g₁ * h * g₁⁻¹) * f g₁ h) ∧
    (∀ g h₁ h₂, f g (h₁ * h₂) = f g h₁ * f (h₁ * g * h₁⁻¹) (h₁ * h₂ * h₁⁻¹)) ∧
    (∀ g, f g g = 1)

/-- Definitional equality for `IsCrossedAlternating`. -/
lemma isCrossedAlternating_def (f : G → G → Q) :
    IsCrossedAlternating f =
      ((∀ g₁ g₂ h, f (g₁ * g₂) h = f (g₁ * g₂ * g₁⁻¹) (g₁ * h * g₁⁻¹) * f g₁ h) ∧
        (∀ g h₁ h₂, f g (h₁ * h₂) = f g h₁ * f (h₁ * g * h₁⁻¹) (h₁ * h₂ * h₁⁻¹)) ∧
        (∀ g, f g g = 1)) :=
  rfl

/-- Unfolding equivalence characterizing `IsCrossedAlternating f` by the left and right conjugated
derivation laws and vanishing on the diagonal. -/
@[simp, grind =]
theorem isCrossedAlternating_iff {f : G → G → Q} :
    IsCrossedAlternating f ↔
      (∀ g₁ g₂ h, f (g₁ * g₂) h = f (g₁ * g₂ * g₁⁻¹) (g₁ * h * g₁⁻¹) * f g₁ h) ∧
        (∀ g h₁ h₂, f g (h₁ * h₂) = f g h₁ * f (h₁ * g * h₁⁻¹) (h₁ * h₂ * h₁⁻¹)) ∧
        (∀ g, f g g = 1) :=
  Iff.rfl

/-- Left conjugated-derivation law for a crossed-alternating map $f : G \to G \to Q$. -/
theorem IsCrossedAlternating.map_mul_left {f : G → G → Q} (hf : IsCrossedAlternating f)
    (g₁ g₂ h : G) :
    f (g₁ * g₂) h = f (g₁ * g₂ * g₁⁻¹) (g₁ * h * g₁⁻¹) * f g₁ h :=
  hf.1 g₁ g₂ h

/-- Right conjugated-derivation law for a crossed-alternating map $f : G \to G \to Q$. -/
theorem IsCrossedAlternating.map_mul_right {f : G → G → Q} (hf : IsCrossedAlternating f)
    (g h₁ h₂ : G) :
    f g (h₁ * h₂) = f g h₁ * f (h₁ * g * h₁⁻¹) (h₁ * h₂ * h₁⁻¹) :=
  hf.2.1 g h₁ h₂

/-- Diagonal vanishing $f(g, g) = 1$ for a crossed-alternating map $f : G \to G \to Q$. -/
theorem IsCrossedAlternating.map_self {f : G → G → Q} (hf : IsCrossedAlternating f) (g : G) :
    f g g = 1 :=
  hf.2.2 g

/-- A crossed-alternating map evaluates to $1$ when its first argument is $1$. -/
theorem IsCrossedAlternating.map_one_left {f : G → G → Q} (hf : IsCrossedAlternating f) (h : G) :
    f 1 h = 1 := by
  have h1 := hf.map_mul_left 1 1 h
  simp only [mul_one, inv_one, one_mul] at h1
  exact left_eq_mul.mp h1

/-- A crossed-alternating map evaluates to $1$ when its second argument is $1$. -/
theorem IsCrossedAlternating.map_one_right {f : G → G → Q} (hf : IsCrossedAlternating f) (g : G) :
    f g 1 = 1 := by
  have h1 := hf.map_mul_right g 1 1
  simp only [mul_one, inv_one, one_mul] at h1
  exact left_eq_mul.mp h1

/-- A crossed-alternating map evaluates to $1$ on any pair $(g, g^{-1})$. -/
theorem IsCrossedAlternating.map_inv_self_right {f : G → G → Q} (hf : IsCrossedAlternating f)
    (g : G) :
    f g g⁻¹ = 1 := by
  have h1 := hf.map_mul_right g g g⁻¹
  rw [mul_inv_cancel, hf.map_one_right, hf.map_self, one_mul, mul_inv_cancel_right,
    one_mul] at h1
  exact h1.symm

/-- A crossed-alternating map evaluates to $1$ on any pair $(g^{-1}, g)$. -/
theorem IsCrossedAlternating.map_inv_self_left {f : G → G → Q} (hf : IsCrossedAlternating f)
    (g : G) :
    f g⁻¹ g = 1 := by
  simpa only [inv_inv] using hf.map_inv_self_right g⁻¹

/-- Skew-inversion for crossed-alternating maps: $f(h, g) = f(g, h)^{-1}$ for all $g, h \in G$. -/
theorem IsCrossedAlternating.map_swap {f : G → G → Q} (hf : IsCrossedAlternating f) (g h : G) :
    f h g = (f g h)⁻¹ := by
  let x := g⁻¹ * h * g
  have hx : g * x * g⁻¹ = h := by dsimp only [x]; group
  have hgx : g * (g * x) * g⁻¹ = g * h := by dsimp only [x]; group
  have h1 : f (g * x) g = f h g := by
    rw [hf.map_mul_left g x g, hx, mul_inv_cancel_right, hf.map_self, mul_one]
  have h2 : f (g * h) h = f g h := by
    rw [hf.map_mul_left g h h, hf.map_self, one_mul]
  have h3 : f h g * f g h = 1 := by
    calc
      f h g * f g h = f (g * x) g * f (g * (g * x) * g⁻¹) (g * x * g⁻¹) := by
        rw [hgx, hx, h1, h2]
      _ = f (g * x) (g * x) := (hf.map_mul_right (g * x) g x).symm
      _ = 1 := hf.map_self (g * x)
  exact eq_inv_of_mul_eq_one_left h3

/-- Inverse formula $f(g, h)^{-1} = f(h, g)$ for a crossed-alternating map $f : G \to G \to Q$. -/
theorem IsCrossedAlternating.inv_apply {f : G → G → Q} (hf : IsCrossedAlternating f) (g h : G) :
    (f g h)⁻¹ = f h g :=
  (hf.map_swap g h).symm

/-- Left-inverse rule $f(g^{-1}, h) = f(g, g^{-1} h g)^{-1}$ for a crossed-alternating map
$f : G \to G \to Q$. -/
theorem IsCrossedAlternating.map_inv_left {f : G → G → Q} (hf : IsCrossedAlternating f)
    (g h : G) :
    f g⁻¹ h = (f g (g⁻¹ * h * g))⁻¹ := by
  have h1 := hf.map_mul_left g g⁻¹ (g⁻¹ * h * g)
  have hconj : g * (g⁻¹ * h * g) * g⁻¹ = h := by group
  rw [mul_inv_cancel, hf.map_one_left, one_mul, hconj] at h1
  exact eq_inv_of_mul_eq_one_left h1.symm

/-- Right-inverse rule $f(g, h^{-1}) = f(h^{-1} g h, h)^{-1}$ for a crossed-alternating map
$f : G \to G \to Q$. -/
theorem IsCrossedAlternating.map_inv_right {f : G → G → Q} (hf : IsCrossedAlternating f)
    (g h : G) :
    f g h⁻¹ = (f (h⁻¹ * g * h) h)⁻¹ := by
  rw [hf.map_swap h⁻¹ g, hf.map_inv_left, inv_inv, hf.map_swap (h⁻¹ * g * h) h]

/-- The group commutator $(g, h) \mapsto [g, h] = g h g^{-1} h^{-1}$ on any group $G$ is
crossed-alternating. -/
theorem isCrossedAlternating_commutator : IsCrossedAlternating (fun g h : G ↦ ⁅g, h⁆) := by
  refine ⟨fun g₁ g₂ h ↦ ?_, fun g h₁ h₂ ↦ ?_, commutatorElement_self⟩
  · simp only [commutatorElement_def]
    group
  · simp only [commutatorElement_def]
    group

/-- Positive satisfiability witness for `IsCrossedAlternating` on the non-abelian symmetric group
$\mathrm{Perm}(\mathrm{Fin}\, 3)$. -/
theorem exists_isCrossedAlternating :
    ∃ f : Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3),
      IsCrossedAlternating f :=
  ⟨fun g h ↦ ⁅g, h⁆, isCrossedAlternating_commutator⟩

/-- Any constant binary map $G \to G \to Q$ taking a non-identity value $q \ne 1$ fails to be
crossed-alternating. -/
theorem not_isCrossedAlternating_const {q : Q} (hq : q ≠ 1) :
    ¬ IsCrossedAlternating (fun _ _ : G ↦ q) :=
  fun hf ↦ hq (hf.map_self 1)

/-- Non-tautology witness for `IsCrossedAlternating`: for any group $G$ and any nontrivial group
$Q$, there exists a binary map $f : G \to G \to Q$ that is not crossed-alternating. -/
theorem exists_not_isCrossedAlternating [Nontrivial Q] :
    ∃ f : G → G → Q, ¬ IsCrossedAlternating f :=
  let ⟨q, hq⟩ := exists_ne (1 : Q)
  ⟨fun _ _ ↦ q, not_isCrossedAlternating_const hq⟩

end CrossedAlternating

section Presentation

/-- Generating set of relators in $\mathrm{FreeGroup}(G \times G)$ defining the non-abelian
exterior square $G \wedge G$: left crossed-derivation relators, right crossed-derivation relators,
and diagonal elements $(g, g)$. -/
def nonabelianExteriorRelSet (G : Type*) [Group G] : Set (FreeGroup (G × G)) :=
  {x | ∃ g₁ g₂ h : G,
      x = FreeGroup.of (g₁ * g₂, h) *
        (FreeGroup.of (g₁ * g₂ * g₁⁻¹, g₁ * h * g₁⁻¹) * FreeGroup.of (g₁, h))⁻¹} ∪
    {x | ∃ g h₁ h₂ : G,
      x = FreeGroup.of (g, h₁ * h₂) *
        (FreeGroup.of (g, h₁) * FreeGroup.of (h₁ * g * h₁⁻¹, h₁ * h₂ * h₁⁻¹))⁻¹} ∪
    {x | ∃ g : G, x = FreeGroup.of (g, g)}

/-- Definitional equality for `nonabelianExteriorRelSet`. -/
lemma nonabelianExteriorRelSet_def (G : Type*) [Group G] :
    nonabelianExteriorRelSet G =
      ({x | ∃ g₁ g₂ h : G,
          x = FreeGroup.of (g₁ * g₂, h) *
            (FreeGroup.of (g₁ * g₂ * g₁⁻¹, g₁ * h * g₁⁻¹) * FreeGroup.of (g₁, h))⁻¹} ∪
        {x | ∃ g h₁ h₂ : G,
          x = FreeGroup.of (g, h₁ * h₂) *
            (FreeGroup.of (g, h₁) * FreeGroup.of (h₁ * g * h₁⁻¹, h₁ * h₂ * h₁⁻¹))⁻¹} ∪
        {x | ∃ g : G, x = FreeGroup.of (g, g)}) :=
  rfl

/-- Membership characterization for `nonabelianExteriorRelSet G`. -/
@[simp, grind =]
theorem mem_nonabelianExteriorRelSet_iff {G : Type*} [Group G] {x : FreeGroup (G × G)} :
    x ∈ nonabelianExteriorRelSet G ↔
      ((∃ g₁ g₂ h : G,
          x = FreeGroup.of (g₁ * g₂, h) *
            (FreeGroup.of (g₁ * g₂ * g₁⁻¹, g₁ * h * g₁⁻¹) * FreeGroup.of (g₁, h))⁻¹) ∨
        (∃ g h₁ h₂ : G,
          x = FreeGroup.of (g, h₁ * h₂) *
            (FreeGroup.of (g, h₁) * FreeGroup.of (h₁ * g * h₁⁻¹, h₁ * h₂ * h₁⁻¹))⁻¹)) ∨
      (∃ g : G, x = FreeGroup.of (g, g)) :=
  Iff.rfl

/-- The normal subgroup of $\mathrm{FreeGroup}(G \times G)$ generated by
`nonabelianExteriorRelSet G`. -/
def nonabelianExteriorRelSubgroup (G : Type*) [Group G] : Subgroup (FreeGroup (G × G)) :=
  Subgroup.normalClosure (nonabelianExteriorRelSet G)

/-- Definitional equality for `nonabelianExteriorRelSubgroup`. -/
lemma nonabelianExteriorRelSubgroup_def (G : Type*) [Group G] :
    nonabelianExteriorRelSubgroup G = Subgroup.normalClosure (nonabelianExteriorRelSet G) :=
  rfl

/-- Normality of `nonabelianExteriorRelSubgroup G` in $\mathrm{FreeGroup}(G \times G)$. -/
instance NonabelianExteriorSquare.instNormalRelSubgroup (G : Type*) [Group G] :
    (nonabelianExteriorRelSubgroup G).Normal :=
  Subgroup.normalClosure_normal

/-- The **Miller–Brown–Loday non-abelian exterior square** $G \wedge G$ of a group $G$, constructed
as the quotient of $\mathrm{FreeGroup}(G \times G)$ by the normal closure of the crossed-derivation
and diagonal relations. -/
def NonabelianExteriorSquare (G : Type*) [Group G] : Type _ :=
  FreeGroup (G × G) ⧸ nonabelianExteriorRelSubgroup G
deriving Group

end Presentation

namespace NonabelianExteriorSquare

section Universal

variable {G Q : Type*} [Group G] [Group Q]

/-- The canonical quotient group homomorphism $\mathrm{FreeGroup}(G \times G) \to_* G \wedge G$. -/
def mkHom : FreeGroup (G × G) →* NonabelianExteriorSquare G :=
  QuotientGroup.mk' (nonabelianExteriorRelSubgroup G)

/-- Definitional equality for `mkHom`. -/
lemma mkHom_def :
    mkHom (G := G) = QuotientGroup.mk' (nonabelianExteriorRelSubgroup G) :=
  rfl

/-- The exterior generator $g \wedge h \in G \wedge G$ associated to $g, h \in G$. -/
def wedge (g h : G) : NonabelianExteriorSquare G :=
  QuotientGroup.mk (s := nonabelianExteriorRelSubgroup G) (FreeGroup.of (g, h))

/-- Definitional equality for `wedge`. -/
lemma wedge_def (g h : G) :
    wedge g h = QuotientGroup.mk (s := nonabelianExteriorRelSubgroup G) (FreeGroup.of (g, h)) :=
  rfl

@[simp, grind =]
theorem mkHom_of (g h : G) : mkHom (FreeGroup.of (g, h)) = wedge g h :=
  rfl

/-- Left crossed-derivation identity $(g_1 g_2) \wedge h =
(g_1 g_2 g_1^{-1} \wedge g_1 h g_1^{-1})\, (g_1 \wedge h)$ in $G \wedge G$. -/
theorem wedge_mul_left (g₁ g₂ h : G) :
    wedge (g₁ * g₂) h = wedge (g₁ * g₂ * g₁⁻¹) (g₁ * h * g₁⁻¹) * wedge g₁ h := by
  apply mul_inv_eq_one.mp
  change QuotientGroup.mk (s := nonabelianExteriorRelSubgroup G)
    (FreeGroup.of (g₁ * g₂, h) *
      (FreeGroup.of (g₁ * g₂ * g₁⁻¹, g₁ * h * g₁⁻¹) * FreeGroup.of (g₁, h))⁻¹) = 1
  exact (QuotientGroup.eq_one_iff _).mpr
    (Subgroup.subset_normalClosure (Or.inl (Or.inl ⟨g₁, g₂, h, rfl⟩)))

/-- Right crossed-derivation identity $g \wedge (h_1 h_2) =
(g \wedge h_1)\, (h_1 g h_1^{-1} \wedge h_1 h_2 h_1^{-1})$ in $G \wedge G$. -/
theorem wedge_mul_right (g h₁ h₂ : G) :
    wedge g (h₁ * h₂) = wedge g h₁ * wedge (h₁ * g * h₁⁻¹) (h₁ * h₂ * h₁⁻¹) := by
  apply mul_inv_eq_one.mp
  change QuotientGroup.mk (s := nonabelianExteriorRelSubgroup G)
    (FreeGroup.of (g, h₁ * h₂) *
      (FreeGroup.of (g, h₁) * FreeGroup.of (h₁ * g * h₁⁻¹, h₁ * h₂ * h₁⁻¹))⁻¹) = 1
  exact (QuotientGroup.eq_one_iff _).mpr
    (Subgroup.subset_normalClosure (Or.inl (Or.inr ⟨g, h₁, h₂, rfl⟩)))

/-- Alternating identity $g \wedge g = 1$ in $G \wedge G$. -/
@[simp, grind =]
theorem wedge_self (g : G) : wedge g g = 1 := by
  change QuotientGroup.mk (s := nonabelianExteriorRelSubgroup G) (FreeGroup.of (g, g)) = 1
  rw [QuotientGroup.eq_one_iff]
  exact Subgroup.subset_normalClosure (Or.inr ⟨g, rfl⟩)

/-- The canonical pairing `wedge : G → G → NonabelianExteriorSquare G` is crossed-alternating. -/
theorem isCrossedAlternating_wedge : IsCrossedAlternating (wedge (G := G)) :=
  ⟨wedge_mul_left, wedge_mul_right, wedge_self⟩

/-- Left identity annihilation $1 \wedge h = 1$ in $G \wedge G$. -/
@[simp, grind =]
theorem wedge_one_left (h : G) : wedge (1 : G) h = 1 :=
  isCrossedAlternating_wedge.map_one_left h

/-- Right identity annihilation $g \wedge 1 = 1$ in $G \wedge G$. -/
@[simp, grind =]
theorem wedge_one_right (g : G) : wedge g (1 : G) = 1 :=
  isCrossedAlternating_wedge.map_one_right g

/-- Right inverse-pair annihilation $g \wedge g^{-1} = 1$ in $G \wedge G$. -/
@[simp, grind =]
theorem wedge_inv_self_right (g : G) : wedge g g⁻¹ = 1 :=
  isCrossedAlternating_wedge.map_inv_self_right g

/-- Left inverse-pair annihilation $g^{-1} \wedge g = 1$ in $G \wedge G$. -/
@[simp, grind =]
theorem wedge_inv_self_left (g : G) : wedge g⁻¹ g = 1 :=
  isCrossedAlternating_wedge.map_inv_self_left g

/-- Inverse of a generator in $G \wedge G$: $(g \wedge h)^{-1} = h \wedge g$. -/
@[simp, grind =]
theorem inv_wedge (g h : G) : (wedge g h)⁻¹ = wedge h g :=
  isCrossedAlternating_wedge.inv_apply g h

/-- Swapping arguments in $G \wedge G$ inverts the exterior generator:
$h \wedge g = (g \wedge h)^{-1}$. -/
theorem wedge_swap (g h : G) : wedge h g = (wedge g h)⁻¹ :=
  isCrossedAlternating_wedge.map_swap g h

/-- Left-inverse expansion $g^{-1} \wedge h = (g \wedge g^{-1} h g)^{-1}$ in $G \wedge G$. -/
theorem wedge_inv_left (g h : G) : wedge g⁻¹ h = (wedge g (g⁻¹ * h * g))⁻¹ :=
  isCrossedAlternating_wedge.map_inv_left g h

/-- Right-inverse expansion $g \wedge h^{-1} = (h^{-1} g h \wedge h)^{-1}$ in $G \wedge G$. -/
theorem wedge_inv_right (g h : G) : wedge g h⁻¹ = (wedge (h⁻¹ * g * h) h)⁻¹ :=
  isCrossedAlternating_wedge.map_inv_right g h

/-- Every crossed-alternating map $f : G \to G \to Q$ annihilates `nonabelianExteriorRelSubgroup G`
under the free-group lift on $G \times G$. -/
theorem relSubgroup_le_ker_lift {f : G → G → Q} (hf : IsCrossedAlternating f) :
    nonabelianExteriorRelSubgroup G ≤ (FreeGroup.lift (fun p : G × G ↦ f p.1 p.2)).ker := by
  apply Subgroup.normalClosure_le_normal
  rintro x ((⟨g₁, g₂, h, rfl⟩ | ⟨g, h₁, h₂, rfl⟩) | ⟨g, rfl⟩)
  · change FreeGroup.lift (fun p : G × G ↦ f p.1 p.2) _ = 1
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    exact mul_inv_eq_one.mpr (hf.map_mul_left g₁ g₂ h)
  · change FreeGroup.lift (fun p : G × G ↦ f p.1 p.2) _ = 1
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    exact mul_inv_eq_one.mpr (hf.map_mul_right g h₁ h₂)
  · change FreeGroup.lift (fun p : G × G ↦ f p.1 p.2) _ = 1
    simp only [FreeGroup.lift_apply_of, hf.map_self]

/-- Universal property of the non-abelian exterior square: any crossed-alternating map
$f : G \to G \to Q$ descends to a group homomorphism $(G \wedge G) \to_* Q$. -/
def lift (f : G → G → Q) (hf : IsCrossedAlternating f) : NonabelianExteriorSquare G →* Q :=
  QuotientGroup.lift (nonabelianExteriorRelSubgroup G)
    (FreeGroup.lift (fun p : G × G ↦ f p.1 p.2)) (relSubgroup_le_ker_lift hf)

/-- Definitional equality for `lift`. -/
lemma lift_def (f : G → G → Q) (hf : IsCrossedAlternating f) :
    lift f hf =
      QuotientGroup.lift (nonabelianExteriorRelSubgroup G)
        (FreeGroup.lift (fun p : G × G ↦ f p.1 p.2)) (relSubgroup_le_ker_lift hf) :=
  rfl

/-- Evaluation of the universal lift `lift f hf` on a pure exterior generator $g \wedge h$. -/
@[simp, grind =]
theorem lift_wedge (f : G → G → Q) (hf : IsCrossedAlternating f) (g h : G) :
    lift f hf (wedge g h) = f g h := by
  change QuotientGroup.lift (nonabelianExteriorRelSubgroup G)
    (FreeGroup.lift (fun p : G × G ↦ f p.1 p.2)) (relSubgroup_le_ker_lift hf)
    (QuotientGroup.mk (FreeGroup.of (g, h))) = f g h
  rw [QuotientGroup.lift_mk, FreeGroup.lift_apply_of]

/-- Two group homomorphisms out of $G \wedge G$ are equal if they agree on all exterior generators
$g_1 \wedge g_2$. -/
@[ext]
theorem hom_ext {Φ Ψ : NonabelianExteriorSquare G →* Q}
    (h : ∀ g₁ g₂ : G, Φ (wedge g₁ g₂) = Ψ (wedge g₁ g₂)) : Φ = Ψ := by
  ext x
  refine QuotientGroup.induction_on x fun z ↦ ?_
  exact DFunLike.congr_fun
    (FreeGroup.ext_hom (Φ.comp mkHom) (Ψ.comp mkHom) fun p ↦ h p.1 p.2) z

/-- Group homomorphisms out of $G \wedge G$ agree if and only if they agree on all generators
$g_1 \wedge g_2$. -/
theorem hom_eq_iff {Φ Ψ : NonabelianExteriorSquare G →* Q} :
    Φ = Ψ ↔ ∀ g₁ g₂ : G, Φ (wedge g₁ g₂) = Ψ (wedge g₁ g₂) :=
  ⟨fun h g₁ g₂ ↦ by rw [h], hom_ext⟩

/-- Uniqueness in the universal property of $G \wedge G$: any group homomorphism $\Phi$ satisfying
$\Phi(g \wedge h) = f(g, h)$ for all $g, h \in G$ equals `lift f hf`. -/
theorem lift_unique {f : G → G → Q} (hf : IsCrossedAlternating f)
    {Φ : NonabelianExteriorSquare G →* Q} (hΦ : ∀ g h : G, Φ (wedge g h) = f g h) :
    Φ = lift f hf :=
  hom_ext fun g h ↦ by rw [hΦ, lift_wedge]

/-- Composing any group homomorphism $\Phi : (G \wedge G) \to_* Q$ with `wedge` yields a
crossed-alternating map $G \to G \to Q$. -/
theorem isCrossedAlternating_comp_wedge (Φ : NonabelianExteriorSquare G →* Q) :
    IsCrossedAlternating (fun g h : G ↦ Φ (wedge g h)) :=
  ⟨fun g₁ g₂ h ↦ by dsimp only; rw [wedge_mul_left, map_mul],
    fun g h₁ h₂ ↦ by dsimp only; rw [wedge_mul_right, map_mul],
    fun g ↦ by dsimp only; rw [wedge_self, map_one]⟩

/-- Equivalence between group homomorphisms $(G \wedge G) \to_* Q$ and crossed-alternating maps
$G \to G \to Q$. -/
def liftEquiv :
    (NonabelianExteriorSquare G →* Q) ≃ {f : G → G → Q // IsCrossedAlternating f} where
  toFun Φ := ⟨fun g h ↦ Φ (wedge g h), isCrossedAlternating_comp_wedge Φ⟩
  invFun f := lift f.val f.property
  left_inv Φ := (lift_unique (isCrossedAlternating_comp_wedge Φ) fun _ _ ↦ rfl).symm
  right_inv f := Subtype.ext <| funext₂ fun g h ↦ lift_wedge f.val f.property g h

@[simp, grind =]
theorem liftEquiv_apply_coe (Φ : NonabelianExteriorSquare G →* Q) (g h : G) :
    (liftEquiv Φ : G → G → Q) g h = Φ (wedge g h) :=
  rfl

/-- Explicit subtype value of `liftEquiv Φ`. -/
theorem liftEquiv_apply (Φ : NonabelianExteriorSquare G →* Q) :
    liftEquiv Φ = ⟨fun g h ↦ Φ (wedge g h), isCrossedAlternating_comp_wedge Φ⟩ :=
  rfl

@[simp, grind =]
theorem liftEquiv_symm_apply (f : {f : G → G → Q // IsCrossedAlternating f}) :
    liftEquiv.symm f = lift f.val f.property :=
  rfl

end Universal

section Functoriality

variable {G H K : Type*} [Group G] [Group H] [Group K]

/-- Pulling back `wedge` along a group homomorphism $\varphi : G \to_* H$ yields a
crossed-alternating map $G \to G \to (H \wedge H)$. -/
theorem isCrossedAlternating_wedge_comp (φ : G →* H) :
    IsCrossedAlternating (fun g h : G ↦ wedge (φ g) (φ h)) := by
  refine ⟨fun g₁ g₂ h ↦ ?_, fun g h₁ h₂ ↦ ?_, fun g ↦ wedge_self (φ g)⟩
  · dsimp only
    rw [map_mul, wedge_mul_left]
    simp only [map_mul, map_inv]
  · dsimp only
    rw [map_mul, wedge_mul_right]
    simp only [map_mul, map_inv]

/-- Functorial group homomorphism $(G \wedge G) \to_* (H \wedge H)$ induced by a group
homomorphism $\varphi : G \to_* H$, sending $g \wedge h \mapsto \varphi(g) \wedge \varphi(h)$. -/
def map (φ : G →* H) : NonabelianExteriorSquare G →* NonabelianExteriorSquare H :=
  lift (fun g h ↦ wedge (φ g) (φ h)) (isCrossedAlternating_wedge_comp φ)

/-- Definitional equality for `map`. -/
lemma map_def (φ : G →* H) :
    map φ = lift (fun g h ↦ wedge (φ g) (φ h)) (isCrossedAlternating_wedge_comp φ) :=
  rfl

@[simp, grind =]
theorem map_wedge (φ : G →* H) (g h : G) :
    map φ (wedge g h) = wedge (φ g) (φ h) :=
  lift_wedge _ _ g h

@[simp]
theorem map_id :
    map (MonoidHom.id G) = MonoidHom.id (NonabelianExteriorSquare G) := by
  ext g h
  simp

/-- Functoriality of `map` with respect to composition of group homomorphisms. -/
theorem map_comp (ψ : H →* K) (φ : G →* H) :
    map (ψ.comp φ) = (map ψ).comp (map φ) := by
  ext g h
  simp

@[simp]
theorem map_comp_apply (ψ : H →* K) (φ : G →* H) (x : NonabelianExteriorSquare G) :
    map ψ (map φ x) = map (ψ.comp φ) x :=
  (DFunLike.congr_fun (map_comp ψ φ) x).symm

/-- A surjective group homomorphism $\varphi : G \to_* H$ induces a surjective homomorphism
$G \wedge G \to_* H \wedge H$. -/
theorem map_surjective {φ : G →* H} (hφ : Function.Surjective φ) :
    Function.Surjective (map φ) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff]
  rintro y -
  refine QuotientGroup.induction_on y fun z ↦ ?_
  change mkHom z ∈ (map φ).range
  refine FreeGroup.induction_on z ?_ ?_ ?_ ?_
  · rw [map_one]
    exact (map φ).range.one_mem
  · rintro ⟨h₁, h₂⟩
    obtain ⟨g₁, rfl⟩ := hφ h₁
    obtain ⟨g₂, rfl⟩ := hφ h₂
    exact ⟨wedge g₁ g₂, map_wedge φ g₁ g₂⟩
  · rintro ⟨h₁, h₂⟩ ih
    rw [map_inv]
    exact (map φ).range.inv_mem ih
  · intro z₁ z₂ ih₁ ih₂
    rw [map_mul]
    exact (map φ).range.mul_mem ih₁ ih₂

/-- Group isomorphism $(G \wedge G) \simeq_* (H \wedge H)$ induced by a group isomorphism
$e : G \simeq_* H$. -/
def mapEquiv (e : G ≃* H) : NonabelianExteriorSquare G ≃* NonabelianExteriorSquare H :=
  { map e.toMonoidHom with
    invFun := map e.symm.toMonoidHom
    left_inv := fun x ↦ by simp
    right_inv := fun y ↦ by simp }

@[simp, grind =]
theorem mapEquiv_apply (e : G ≃* H) (x : NonabelianExteriorSquare G) :
    mapEquiv e x = map e.toMonoidHom x :=
  rfl

@[simp]
theorem mapEquiv_symm (e : G ≃* H) :
    (mapEquiv e).symm = mapEquiv e.symm :=
  rfl

/-- Inverse evaluation of `mapEquiv e`. -/
theorem mapEquiv_symm_apply (e : G ≃* H) (y : NonabelianExteriorSquare H) :
    (mapEquiv e).symm y = map e.symm.toMonoidHom y :=
  rfl

@[simp]
theorem mapEquiv_refl :
    mapEquiv (MulEquiv.refl G) = MulEquiv.refl (NonabelianExteriorSquare G) := by
  ext x
  change map (MonoidHom.id G) x = x
  simp

/-- Transitivity of `mapEquiv` under composition of group isomorphisms. -/
theorem mapEquiv_trans (e₁ : G ≃* H) (e₂ : H ≃* K) :
    mapEquiv (e₁.trans e₂) = (mapEquiv e₁).trans (mapEquiv e₂) := by
  ext x
  simp

/-- Left conjugation action of $G$ on its non-abelian exterior square $G \wedge G$ as a group
homomorphism $G \to_* \mathrm{MulAut}(G \wedge G)$ induced by inner automorphisms. -/
def conjAut : G →* MulAut (NonabelianExteriorSquare G) where
  toFun x := mapEquiv (MulAut.conj x)
  map_one' := by rw [map_one, MulAut.one_def, mapEquiv_refl, ← MulAut.one_def]
  map_mul' x y := by rw [map_mul, MulAut.mul_def, MulAut.mul_def, mapEquiv_trans]

/-- Evaluation of `conjAut` at $x \in G$ as the exterior-square automorphism induced by
`MulAut.conj x`. -/
theorem conjAut_apply (x : G) :
    conjAut x = mapEquiv (MulAut.conj x) :=
  rfl

/-- Action of `conjAut x` on a pure exterior generator $g \wedge h$, conjugating both factors by
$x$. -/
@[simp, grind =]
theorem conjAut_apply_wedge (x g h : G) :
    conjAut x (wedge g h) = wedge (x * g * x⁻¹) (x * h * x⁻¹) :=
  rfl

end Functoriality

section Commutator

variable {G H : Type*} [Group G] [Group H]

/-- The canonical commutator homomorphism $\kappa_G : (G \wedge G) \to_* G$ sending each generator
$g \wedge h$ to the commutator $[g, h] = g h g^{-1} h^{-1}$. -/
def commutatorHom : NonabelianExteriorSquare G →* G :=
  lift (fun g h ↦ ⁅g, h⁆) isCrossedAlternating_commutator

/-- Definitional equality for `commutatorHom`. -/
lemma commutatorHom_def :
    commutatorHom (G := G) = lift (fun g h ↦ ⁅g, h⁆) isCrossedAlternating_commutator :=
  rfl

/-- Evaluation of `commutatorHom` on a pure exterior generator $g \wedge h$. -/
@[simp, grind =]
theorem commutatorHom_wedge (g h : G) :
    commutatorHom (wedge g h) = ⁅g, h⁆ :=
  lift_wedge _ _ g h

/-- Naturality of `commutatorHom` with respect to any group homomorphism $\varphi : G \to_* H$:
$\varphi \circ \kappa_G = \kappa_H \circ (\varphi \wedge \varphi)$. -/
theorem map_comp_commutatorHom (φ : G →* H) :
    φ.comp commutatorHom = commutatorHom.comp (map φ) := by
  ext g h
  simp

/-- The image of $\kappa_G : (G \wedge G) \to_* G$ equals the commutator subgroup $[G, G]$. -/
theorem range_commutatorHom :
    (commutatorHom (G := G)).range = commutator G := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    refine QuotientGroup.induction_on x fun z ↦ ?_
    change commutatorHom (mkHom z) ∈ commutator G
    refine FreeGroup.induction_on z ?_ ?_ ?_ ?_
    · rw [map_one, map_one]
      exact (commutator G).one_mem
    · rintro ⟨g, h⟩
      rw [mkHom_of, commutatorHom_wedge, commutator_def]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top h)
    · rintro ⟨g, h⟩ ih
      rw [map_inv, map_inv]
      exact (commutator G).inv_mem ih
    · intro z₁ z₂ ih₁ ih₂
      rw [map_mul, map_mul]
      exact (commutator G).mul_mem ih₁ ih₂
  · rw [commutator_def, Subgroup.commutator_le]
    rintro g₁ - g₂ -
    exact ⟨wedge g₁ g₂, commutatorHom_wedge g₁ g₂⟩

/-- When $G$ is a perfect group ($[G, G] = G$), the commutator homomorphism
$\kappa_G : (G \wedge G) \to_* G$ is surjective. -/
theorem commutatorHom_surjective_of_isPerfect [Group.IsPerfect G] :
    Function.Surjective (commutatorHom (G := G)) := by
  rw [← MonoidHom.range_eq_top, range_commutatorHom, Group.IsPerfect.commutator_eq_top]

/-- In the symmetric group $\mathrm{Perm}(\mathrm{Fin}\, 3)$, the adjacent transpositions $(0\ 1)$
and $(1\ 2)$ have nontrivial commutator. -/
theorem commutator_swap_fin3_ne_one :
    ⁅Equiv.swap (0 : Fin 3) 1, Equiv.swap (1 : Fin 3) 2⁆ ≠ 1 := by
  decide

/-- In $\mathrm{Perm}(\mathrm{Fin}\, 3) \wedge \mathrm{Perm}(\mathrm{Fin}\, 3)$, the exterior
product of the adjacent transpositions $(0\ 1)$ and $(1\ 2)$ is nontrivial. -/
theorem wedge_swap_fin3_ne_one :
    wedge (Equiv.swap (0 : Fin 3) 1) (Equiv.swap (1 : Fin 3) 2) ≠ 1 := by
  intro h
  apply commutator_swap_fin3_ne_one
  rw [← commutatorHom_wedge, h, map_one]

/-- The non-abelian exterior square of $\mathrm{Perm}(\mathrm{Fin}\, 3)$ is nontrivial. -/
instance instNontrivialPermFin3 :
    Nontrivial (NonabelianExteriorSquare (Equiv.Perm (Fin 3))) :=
  ⟨⟨wedge (Equiv.swap 0 1) (Equiv.swap 1 2), 1, wedge_swap_fin3_ne_one⟩⟩

end Commutator

section Commutative

variable {G : Type*} [CommGroup G]

/-- When $G$ is commutative, the left crossed-derivation relation simplifies to the reversed
multiplicativity identity $(g_1 g_2) \wedge h = (g_2 \wedge h)\, (g_1 \wedge h)$. -/
theorem wedge_mul_left_rev_of_commGroup (g₁ g₂ h : G) :
    wedge (g₁ * g₂) h = wedge g₂ h * wedge g₁ h := by
  have hg : g₁ * g₂ * g₁⁻¹ = g₂ := mul_inv_cancel_comm g₁ g₂
  have hh : g₁ * h * g₁⁻¹ = h := mul_inv_cancel_comm g₁ h
  rw [wedge_mul_left, hg, hh]

/-- When $G$ is commutative, the right crossed-derivation relation simplifies to right
multiplicativity $g \wedge (h_1 h_2) = (g \wedge h_1)\, (g \wedge h_2)$. -/
theorem wedge_mul_right_of_commGroup (g h₁ h₂ : G) :
    wedge g (h₁ * h₂) = wedge g h₁ * wedge g h₂ := by
  have hg : h₁ * g * h₁⁻¹ = g := mul_inv_cancel_comm h₁ g
  have hh : h₁ * h₂ * h₁⁻¹ = h₂ := mul_inv_cancel_comm h₁ h₂
  rw [wedge_mul_right, hg, hh]

/-- When $G$ is commutative, any two exterior generators $g_1 \wedge h_1$ and $g_2 \wedge h_2$
commute in $G \wedge G$. -/
theorem commute_wedge_wedge (g₁ h₁ g₂ h₂ : G) :
    Commute (wedge g₁ h₁) (wedge g₂ h₂) := by
  have h_double :
      wedge g₂ h₁ * (wedge g₁ h₁ * wedge g₂ h₂) * wedge g₁ h₂ =
        wedge g₂ h₁ * (wedge g₂ h₂ * wedge g₁ h₁) * wedge g₁ h₂ := by
    calc
      wedge g₂ h₁ * (wedge g₁ h₁ * wedge g₂ h₂) * wedge g₁ h₂ =
          (wedge g₂ h₁ * wedge g₁ h₁) * (wedge g₂ h₂ * wedge g₁ h₂) := by group
      _ = wedge (g₁ * g₂) h₁ * wedge (g₁ * g₂) h₂ := by
          rw [← wedge_mul_left_rev_of_commGroup, ← wedge_mul_left_rev_of_commGroup]
      _ = wedge (g₁ * g₂) (h₁ * h₂) := (wedge_mul_right_of_commGroup (g₁ * g₂) h₁ h₂).symm
      _ = wedge g₂ (h₁ * h₂) * wedge g₁ (h₁ * h₂) :=
          wedge_mul_left_rev_of_commGroup g₁ g₂ (h₁ * h₂)
      _ = (wedge g₂ h₁ * wedge g₂ h₂) * (wedge g₁ h₁ * wedge g₁ h₂) := by
          rw [wedge_mul_right_of_commGroup, wedge_mul_right_of_commGroup]
      _ = wedge g₂ h₁ * (wedge g₂ h₂ * wedge g₁ h₁) * wedge g₁ h₂ := by group
  exact mul_left_cancel (mul_right_cancel h_double)

private lemma commute_wedge_left (g₁ h₁ : G) (y : NonabelianExteriorSquare G) :
    Commute (wedge g₁ h₁) y := by
  refine QuotientGroup.induction_on y fun z ↦ ?_
  change Commute (wedge g₁ h₁) (mkHom z)
  refine FreeGroup.induction_on z ?_ ?_ ?_ ?_
  · rw [map_one]
    exact Commute.one_right _
  · rintro ⟨g₂, h₂⟩
    exact commute_wedge_wedge g₁ h₁ g₂ h₂
  · rintro ⟨g₂, h₂⟩ ih
    rw [map_inv]
    exact ih.inv_right
  · intro z₁ z₂ ih₁ ih₂
    rw [map_mul]
    exact ih₁.mul_right ih₂

/-- When $G$ is a commutative group, multiplication in $G \wedge G$ is automatically commutative. -/
theorem mul_comm_of_commGroup (x y : NonabelianExteriorSquare G) :
    x * y = y * x := by
  suffices h : Commute x y from h.eq
  refine QuotientGroup.induction_on x fun z ↦ ?_
  change Commute (mkHom z) y
  refine FreeGroup.induction_on z ?_ ?_ ?_ ?_
  · rw [map_one]
    exact Commute.one_left y
  · rintro ⟨g₁, h₁⟩
    exact commute_wedge_left g₁ h₁ y
  · rintro ⟨g₁, h₁⟩ ih
    rw [map_inv]
    exact ih.inv_left
  · intro z₁ z₂ ih₁ ih₂
    rw [map_mul]
    exact ih₁.mul_left ih₂

/-- When $G$ is a commutative group, $G \wedge G$ satisfies `IsMulCommutative`. -/
instance instIsMulCommutative : IsMulCommutative (NonabelianExteriorSquare G) :=
  ⟨⟨mul_comm_of_commGroup⟩⟩

/-- When $G$ is a commutative group, $G \wedge G$ carries a canonical `CommGroup` structure sharing
its underlying `Group` structure definitionally. -/
instance instCommGroup : CommGroup (NonabelianExteriorSquare G) :=
  { (inferInstance : Group (NonabelianExteriorSquare G)) with
    mul_comm := mul_comm_of_commGroup }

/-- When $G$ is a commutative group, `wedge` is multiplicative in its left argument without
reversal: $(g_1 g_2) \wedge h = (g_1 \wedge h)\, (g_2 \wedge h)$. -/
theorem wedge_mul_left_of_commGroup (g₁ g₂ h : G) :
    wedge (g₁ * g₂) h = wedge g₁ h * wedge g₂ h := by
  rw [wedge_mul_left_rev_of_commGroup, mul_comm]

end Commutative

end NonabelianExteriorSquare
