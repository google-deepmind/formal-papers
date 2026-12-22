module

public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.Topology.Algebra.ConstMulAction
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient

import TauCeti.GroupTheory.GroupAction.Orbit.IntUnits

/-!
# Invariant Subsets, Set-Theoretic Categorical Quotients, and Geometric Quotients

This module develops $G$-invariant maps (`PaperLib.MulAction.IsInvariantMap`), $G$-invariant
subsets (`PaperLib.MulAction.IsInvariantSet`) and their lattice, set-theoretic, and topological
closure laws, set-theoretic categorical quotients (`PaperLib.MulAction.IsSetCategoricalQuotient`),
and geometric quotients (`PaperLib.MulAction.IsGeometricQuotient`) for group actions. We prove
canonical uniqueness of set-theoretic categorical quotients up to unique compatible bijection, the
two-way equivalence between set-theoretic categorical quotients and geometric quotients, the
orbit-space bijection $X/G \simeq Y$ (`PaperLib.MulAction.IsGeometricQuotient.orbitEquiv`) and
homeomorphism $X/G \simeq_t Y$ when $\pi$ is a topological quotient map
(`PaperLib.MulAction.IsGeometricQuotient.orbitHomeomorph`), and concrete positive and negative
sign-action witnesses on $\mathbb{Z}$ under $\mathbb{Z}^\times = \{\pm 1\}$.

## Main declarations

- `PaperLib.MulAction.IsInvariantMap`, `PaperLib.MulAction.IsInvariantMap.orbitRelQuotientLift`:
  $G$-invariant maps and their descent to `MulAction.orbitRel.Quotient` via
  `TauCeti.MulAction.orbitRelQuotientLift`.
- `PaperLib.MulAction.IsInvariantSet`, `PaperLib.MulAction.IsInvariantSet.toSubMulAction`:
  $G$-invariant subsets, their bridge to `SubMulAction`, and closure under set-theoretic and
  topological operations (`closure`, `interior`, `frontier`).
- `PaperLib.MulAction.IsSetCategoricalQuotient`, `PaperLib.MulAction.IsGeometricQuotient`,
  `PaperLib.MulAction.setCategoricalQuotientEquiv`,
  `PaperLib.MulAction.existsUnique_setCategoricalQuotientEquiv`,
  `PaperLib.MulAction.isSetCategoricalQuotient_iff_isGeometricQuotient`: set-theoretic categorical
  and geometric quotients, canonical uniqueness, and their exact two-way equivalence.
- `PaperLib.MulAction.IsGeometricQuotient.orbitEquiv`,
  `PaperLib.MulAction.IsGeometricQuotient.orbitHomeomorph`: canonical bijection $X/G \simeq Y$ and
  homeomorphism $X/G \simeq_t Y$ for a quotient-map geometric quotient.
- `PaperLib.MulAction.isGeometricQuotient_int_natAbs`, `PaperLib.MulAction.clampedIntNatAbs`,
  `PaperLib.MulAction.not_isGeometricQuotient_clampedIntNatAbs`: integer sign-action positive and
  negative quotient witnesses on $\mathbb{Z} \to \mathbb{N}$.

## References

- D. Mumford, J. Fogarty, and F. Kirwan, *Geometric Invariant Theory*, 3rd ed., Springer, 1994
  (ISBN 978-3-642-57916-5).
- A. Białynicki-Birula, *Quotients by Actions of Groups*, in *Algebraic Quotients. Torus Actions
  and Cohomology*, Springer, 2002 (DOI 10.1007/978-3-662-05071-2_1).
- G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press, 1972
  (ISBN 978-0-12-128850-1).
- N. Bourbaki, *Elements of Mathematics. General Topology. Part 1*, Hermann / Addison-Wesley, 1966.
-/

public section

namespace PaperLib.MulAction

open _root_.MulAction

section InvariantMaps

/-- Let $G$ act by scalar multiplication on $X$. A map $f : X \to Z$ is $G$-invariant if
$f(g \cdot x) = f(x)$ for all $g \in G$ and $x \in X$. -/
@[expose]
def IsInvariantMap (G : Type*) {X Z : Type*} [SMul G X] (f : X → Z) : Prop :=
  ∀ (g : G) (x : X), f (g • x) = f x

/-- Explicit equational unfolding of `PaperLib.MulAction.IsInvariantMap`. -/
lemma isInvariantMap_def (G : Type*) {X Z : Type*} [SMul G X] (f : X → Z) :
    IsInvariantMap G f = ∀ (g : G) (x : X), f (g • x) = f x :=
  rfl

/-- A map $f : X \to Z$ is $G$-invariant if and only if $f(g \cdot x) = f(x)$ for all $g \in G$
and $x \in X$. -/
@[grind =]
lemma isInvariantMap_iff {G X Z : Type*} [SMul G X] {f : X → Z} :
    IsInvariantMap G f ↔ ∀ (g : G) (x : X), f (g • x) = f x :=
  Iff.rfl

/-- Applying a $G$-invariant map $f : X \to Z$ to a scalar translate $g \cdot x$ yields $f(x)$. -/
lemma IsInvariantMap.map_smul {G X Z : Type*} [SMul G X] {f : X → Z}
    (hf : IsInvariantMap G f) (g : G) (x : X) :
    f (g • x) = f x :=
  hf g x

/-- Postcomposing a $G$-invariant map $f : X \to Z$ with any map $h : Z \to W$ yields a
$G$-invariant map $h \circ f : X \to W$. -/
lemma IsInvariantMap.comp {G X Z W : Type*} [SMul G X] {f : X → Z}
    (hf : IsInvariantMap G f) (h : Z → W) :
    IsInvariantMap G (h ∘ f) :=
  fun g x ↦ congrArg h (hf g x)

/-- Every constant map $X \to Z$ is $G$-invariant for any scalar action of $G$ on $X$. -/
lemma isInvariantMap_const {G X Z : Type*} [SMul G X] (z : Z) :
    IsInvariantMap G (Function.const X z) :=
  fun g x ↦
    (Function.const_apply (y := z) (x := g • x)).trans
      (Function.const_apply (y := z) (x := x)).symm

/-- For a group $G$ acting on $X$, the canonical orbit projection `Quotient.mk (orbitRel G X)` onto
$X/G$ is $G$-invariant. -/
lemma isInvariantMap_quotientMk {G X : Type*} [Group G] [MulAction G X] :
    IsInvariantMap G (Quotient.mk (orbitRel G X)) :=
  fun g x ↦ Quotient.sound (mem_orbit x g)

/-- Descent of a $G$-invariant map $f : X \to Z$ to the orbit quotient $X/G$
(`MulAction.orbitRel.Quotient`), bridging `PaperLib.MulAction.IsInvariantMap` to
`TauCeti.MulAction.orbitRelQuotientLift`. -/
@[expose]
def IsInvariantMap.orbitRelQuotientLift {G X Z : Type*} [Group G] [MulAction G X] {f : X → Z}
    (hf : IsInvariantMap G f) : orbitRel.Quotient G X → Z :=
  TauCeti.MulAction.orbitRelQuotientLift f hf

/-- Explicit equational unfolding of `PaperLib.MulAction.IsInvariantMap.orbitRelQuotientLift`. -/
lemma IsInvariantMap.orbitRelQuotientLift_def {G X Z : Type*} [Group G] [MulAction G X]
    {f : X → Z} (hf : IsInvariantMap G f) :
    hf.orbitRelQuotientLift = TauCeti.MulAction.orbitRelQuotientLift f hf :=
  rfl

/-- Evaluating `PaperLib.MulAction.IsInvariantMap.orbitRelQuotientLift` on the orbit class of
$x \in X$ recovers $f(x)$. -/
@[simp, grind =]
lemma IsInvariantMap.orbitRelQuotientLift_mk {G X Z : Type*} [Group G] [MulAction G X]
    {f : X → Z} (hf : IsInvariantMap G f) (x : X) :
    hf.orbitRelQuotientLift ⟦x⟧ = f x :=
  TauCeti.MulAction.orbitRelQuotientLift_mk x

/-- Composing `PaperLib.MulAction.IsInvariantMap.orbitRelQuotientLift` with the canonical orbit
projection recovers $f$. -/
@[simp]
lemma IsInvariantMap.orbitRelQuotientLift_comp_mk {G X Z : Type*} [Group G] [MulAction G X]
    {f : X → Z} (hf : IsInvariantMap G f) :
    hf.orbitRelQuotientLift ∘ Quotient.mk (orbitRel G X) = f :=
  TauCeti.MulAction.orbitRelQuotientLift_comp_mk

/-- A map $\varphi : X/G \to Z$ equals `hf.orbitRelQuotientLift` if and only if its composition
with the orbit projection equals $f$. -/
lemma IsInvariantMap.eq_orbitRelQuotientLift_iff {G X Z : Type*} [Group G] [MulAction G X]
    {f : X → Z} (hf : IsInvariantMap G f) {φ : orbitRel.Quotient G X → Z} :
    φ = hf.orbitRelQuotientLift ↔ φ ∘ Quotient.mk (orbitRel G X) = f :=
  TauCeti.MulAction.eq_orbitRelQuotientLift_iff

end InvariantMaps

section InvariantSets

/-- Let $G$ act by scalar multiplication on $X$. A subset $S \subseteq X$ is $G$-invariant (or
$G$-stable) if $g \cdot x \in S$ whenever $x \in S$ and $g \in G$. -/
@[expose]
def IsInvariantSet (G : Type*) {X : Type*} [SMul G X] (S : Set X) : Prop :=
  ∀ (g : G) ⦃x : X⦄, x ∈ S → g • x ∈ S

/-- Explicit equational unfolding of `PaperLib.MulAction.IsInvariantSet`. -/
lemma isInvariantSet_def (G : Type*) {X : Type*} [SMul G X] (S : Set X) :
    IsInvariantSet G S = ∀ (g : G) ⦃x : X⦄, x ∈ S → g • x ∈ S :=
  rfl

/-- A subset $S \subseteq X$ is $G$-invariant if and only if $g \cdot x \in S$ for all $g \in G$
and $x \in S$. -/
@[grind =]
lemma isInvariantSet_iff {G X : Type*} [SMul G X] {S : Set X} :
    IsInvariantSet G S ↔ ∀ (g : G) ⦃x : X⦄, x ∈ S → g • x ∈ S :=
  Iff.rfl

/-- Scalar multiplication by $g \in G$ preserves membership in a $G$-invariant subset $S$. -/
lemma IsInvariantSet.smul_mem {G X : Type*} [SMul G X] {S : Set X}
    (hS : IsInvariantSet G S) (g : G) {x : X} (hx : x ∈ S) :
    g • x ∈ S :=
  hS g hx

/-- Bundles a $G$-invariant subset $S \subseteq X$ as a `SubMulAction G X`. -/
@[expose]
def IsInvariantSet.toSubMulAction {G X : Type*} [SMul G X] {S : Set X}
    (hS : IsInvariantSet G S) : SubMulAction G X where
  carrier := S
  smul_mem' := hS

/-- Explicit equational unfolding of `PaperLib.MulAction.IsInvariantSet.toSubMulAction`. -/
lemma IsInvariantSet.toSubMulAction_def {G X : Type*} [SMul G X] {S : Set X}
    (hS : IsInvariantSet G S) :
    hS.toSubMulAction = ⟨S, hS⟩ :=
  rfl

/-- Membership in `hS.toSubMulAction` coincides with membership in $S$. -/
@[simp, grind =]
lemma IsInvariantSet.mem_toSubMulAction {G X : Type*} [SMul G X] {S : Set X}
    (hS : IsInvariantSet G S) {x : X} :
    x ∈ hS.toSubMulAction ↔ x ∈ S :=
  Iff.rfl

/-- Underlying carrier set of `hS.toSubMulAction`. -/
@[simp, grind =]
lemma IsInvariantSet.coe_toSubMulAction {G X : Type*} [SMul G X] {S : Set X}
    (hS : IsInvariantSet G S) :
    (hS.toSubMulAction : Set X) = S :=
  rfl

/-- The underlying set of any `SubMulAction G X` is $G$-invariant. -/
lemma isInvariantSet_coe_subMulAction {G X : Type*} [SMul G X] (p : SubMulAction G X) :
    IsInvariantSet G (p : Set X) :=
  p.smul_mem'

/-- The empty subset $\emptyset \subseteq X$ is $G$-invariant. -/
lemma isInvariantSet_empty {G X : Type*} [SMul G X] :
    IsInvariantSet G (∅ : Set X) := by
  simp only [isInvariantSet_iff, Set.mem_empty_iff_false, IsEmpty.forall_iff, implies_true]

/-- The whole space $X$ is $G$-invariant. -/
lemma isInvariantSet_univ {G X : Type*} [SMul G X] :
    IsInvariantSet G (Set.univ : Set X) := by
  simp only [isInvariantSet_iff, Set.mem_univ, implies_true]

/-- The binary union of two $G$-invariant subsets is $G$-invariant. -/
lemma IsInvariantSet.union {G X : Type*} [SMul G X] {S T : Set X}
    (hS : IsInvariantSet G S) (hT : IsInvariantSet G T) :
    IsInvariantSet G (S ∪ T) :=
  fun g x hx ↦
    hx.elim (fun hxS ↦ Or.inl (hS g (x := x) hxS)) (fun hxT ↦ Or.inr (hT g (x := x) hxT))

/-- The binary intersection of two $G$-invariant subsets is $G$-invariant. -/
lemma IsInvariantSet.inter {G X : Type*} [SMul G X] {S T : Set X}
    (hS : IsInvariantSet G S) (hT : IsInvariantSet G T) :
    IsInvariantSet G (S ∩ T) :=
  fun g x hx ↦ ⟨hS g (x := x) hx.1, hT g (x := x) hx.2⟩

/-- Any indexed union $\bigcup_i S_i$ of $G$-invariant subsets is $G$-invariant. -/
lemma isInvariantSet_iUnion {G X : Type*} {ι : Sort*} [SMul G X] {S : ι → Set X}
    (hS : ∀ i, IsInvariantSet G (S i)) :
    IsInvariantSet G (⋃ i, S i) := by
  intro g x hx
  obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
  exact Set.mem_iUnion.mpr ⟨i, hS i g hxi⟩

/-- Any indexed intersection $\bigcap_i S_i$ of $G$-invariant subsets is $G$-invariant. -/
lemma isInvariantSet_iInter {G X : Type*} {ι : Sort*} [SMul G X] {S : ι → Set X}
    (hS : ∀ i, IsInvariantSet G (S i)) :
    IsInvariantSet G (⋂ i, S i) :=
  fun g x hx ↦ Set.mem_iInter.mpr fun i ↦ hS i g (x := x) (Set.mem_iInter.mp hx i)

/-- The union $\bigcup \mathcal{A}$ of any collection $\mathcal{A}$ of $G$-invariant subsets is
$G$-invariant. -/
lemma isInvariantSet_sUnion {G X : Type*} [SMul G X] {𝒜 : Set (Set X)}
    (h𝒜 : ∀ S ∈ 𝒜, IsInvariantSet G S) :
    IsInvariantSet G (⋃₀ 𝒜) := by
  intro g x hx
  obtain ⟨S, hS𝒜, hxS⟩ := Set.mem_sUnion.mp hx
  exact Set.mem_sUnion.mpr ⟨S, hS𝒜, h𝒜 S hS𝒜 g hxS⟩

/-- The intersection $\bigcap \mathcal{A}$ of any collection $\mathcal{A}$ of $G$-invariant subsets
is $G$-invariant. -/
lemma isInvariantSet_sInter {G X : Type*} [SMul G X] {𝒜 : Set (Set X)}
    (h𝒜 : ∀ S ∈ 𝒜, IsInvariantSet G S) :
    IsInvariantSet G (⋂₀ 𝒜) :=
  fun g x hx ↦ Set.mem_sInter.mpr fun S hS𝒜 ↦ h𝒜 S hS𝒜 g (x := x) (Set.mem_sInter.mp hx S hS𝒜)

/-- The preimage $f^{-1}(T)$ of any subset $T \subseteq Z$ under a $G$-invariant map $f : X \to Z$
is $G$-invariant. -/
lemma IsInvariantMap.isInvariantSet_preimage {G X Z : Type*} [SMul G X] {f : X → Z}
    (hf : IsInvariantMap G f) (T : Set Z) :
    IsInvariantSet G (f ⁻¹' T) := by
  intro g x hx
  simp only [Set.mem_preimage] at hx ⊢
  rwa [hf g x]

/-- Every $G$-orbit $G \cdot x \subseteq X$ of a monoid action is $G$-invariant. -/
lemma isInvariantSet_orbit {G X : Type*} [Monoid G] [MulAction G X] (x : X) :
    IsInvariantSet G (orbit G x) := by
  intro g y hy
  obtain ⟨h, rfl⟩ := mem_orbit_iff.mp hy
  exact mem_orbit_iff.mpr ⟨g * h, mul_smul g h x⟩

end InvariantSets

section GroupInvariantSets

variable {G X : Type*} [Group G] [MulAction G X]

/-- For a group action of $G$ on $X$ and a $G$-invariant subset $S \subseteq X$, scalar
multiplication by $g \in G$ preserves and reflects membership in $S$. -/
lemma IsInvariantSet.smul_mem_iff {S : Set X} (hS : IsInvariantSet G S) (g : G) {x : X} :
    g • x ∈ S ↔ x ∈ S :=
  ⟨fun hgx ↦ inv_smul_smul g x ▸ hS g⁻¹ hgx, fun hx ↦ hS g hx⟩

/-- For a group action of $G$ on $X$ and a $G$-invariant subset $S \subseteq X$, the preimage of
$S$ under scalar multiplication by $g \in G$ equals $S$. -/
lemma IsInvariantSet.preimage_smul {S : Set X} (hS : IsInvariantSet G S) (g : G) :
    (fun x ↦ g • x) ⁻¹' S = S :=
  Set.ext fun x ↦ hS.smul_mem_iff g (x := x)

/-- For a group action of $G$ on $X$, a subset $S \subseteq X$ is $G$-invariant if and only if
$(x \mapsto g \cdot x)^{-1}(S) = S$ for all $g \in G$. -/
lemma isInvariantSet_iff_forall_preimage_smul {S : Set X} :
    IsInvariantSet G S ↔ ∀ g : G, (fun x ↦ g • x) ⁻¹' S = S :=
  ⟨fun hS g ↦ hS.preimage_smul g, fun h g x hx ↦ by
    have hmem : x ∈ (fun y ↦ g • y) ⁻¹' S := (h g).symm ▸ hx
    exact hmem⟩

/-- For a group action of $G$ on $X$, the complement $S^{\mathrm{c}}$ of a $G$-invariant subset
$S \subseteq X$ is $G$-invariant. -/
lemma IsInvariantSet.compl {S : Set X} (hS : IsInvariantSet G S) :
    IsInvariantSet G Sᶜ :=
  fun g x hx hgx ↦ hx ((hS.smul_mem_iff g (x := x)).mp hgx)

/-- For a group action of $G$ on $X$, the set difference $S \setminus T$ of two $G$-invariant
subsets is $G$-invariant. -/
lemma IsInvariantSet.diff {S T : Set X} (hS : IsInvariantSet G S) (hT : IsInvariantSet G T) :
    IsInvariantSet G (S \ T) :=
  hS.inter hT.compl

end GroupInvariantSets

section TopologicalInvariantSets

/-- Under a scalar action with continuous constant scalar multiplication, the topological closure
$\overline{S}$ of a $G$-invariant subset $S \subseteq X$ is $G$-invariant. -/
protected lemma IsInvariantSet.closure {G X : Type*} [TopologicalSpace X] [SMul G X]
    [ContinuousConstSMul G X] {S : Set X} (hS : IsInvariantSet G S) :
    IsInvariantSet G (closure S) := by
  intro g x hx
  have hsub : closure ((fun y ↦ g • y) '' S) ⊆ closure S :=
    closure_mono (Set.image_subset_iff.mpr fun y hy ↦ hS g hy)
  exact hsub (image_closure_subset_closure_image (continuous_const_smul g) ⟨x, hx, rfl⟩)

/-- Under a monoid action with continuous constant scalar multiplication, the closure
$\overline{G \cdot x}$ of every orbit is $G$-invariant. -/
lemma isInvariantSet_closure_orbit {G X : Type*} [Monoid G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] (x : X) :
    IsInvariantSet G (closure (orbit G x)) :=
  (isInvariantSet_orbit x).closure

/-- Under a group action with continuous constant scalar multiplication, the topological interior
$\mathrm{int}(S)$ of a $G$-invariant subset $S \subseteq X$ is $G$-invariant. -/
protected lemma IsInvariantSet.interior {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] {S : Set X} (hS : IsInvariantSet G S) :
    IsInvariantSet G (interior S) := by
  rw [← compl_compl (interior S), ← closure_compl]
  exact hS.compl.closure.compl

/-- Under a group action with continuous constant scalar multiplication, the topological frontier
$\partial S$ of a $G$-invariant subset $S \subseteq X$ is $G$-invariant. -/
protected lemma IsInvariantSet.frontier {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] {S : Set X} (hS : IsInvariantSet G S) :
    IsInvariantSet G (frontier S) :=
  hS.closure.diff hS.interior

end TopologicalInvariantSets

section CategoricalAndGeometricQuotients

universe u

/-- A map $\pi : X \to Y$ between types in the same universe is a set-theoretic categorical
quotient for a $G$-action on $X$ if $\pi$ is $G$-invariant and every $G$-invariant map
$f : X \to Z$ into any target type $Z$ in the same universe factors uniquely through $\pi$. -/
@[expose]
def IsSetCategoricalQuotient (G : Type*) {X Y : Type u} [Group G] [MulAction G X]
    (π : X → Y) : Prop :=
  IsInvariantMap G π ∧ ∀ ⦃Z : Type u⦄ (f : X → Z), IsInvariantMap G f → ∃! h : Y → Z, h ∘ π = f

/-- Explicit equational unfolding of `PaperLib.MulAction.IsSetCategoricalQuotient`. -/
lemma isSetCategoricalQuotient_def (G : Type*) {X Y : Type u} [Group G] [MulAction G X]
    (π : X → Y) :
    IsSetCategoricalQuotient G π =
      (IsInvariantMap G π ∧
        ∀ ⦃Z : Type u⦄ (f : X → Z), IsInvariantMap G f → ∃! h : Y → Z, h ∘ π = f) :=
  rfl

/-- Defining equivalence for `PaperLib.MulAction.IsSetCategoricalQuotient`. -/
@[grind =]
lemma isSetCategoricalQuotient_iff {G : Type*} {X Y : Type u} [Group G] [MulAction G X]
    {π : X → Y} :
    IsSetCategoricalQuotient G π ↔
      IsInvariantMap G π ∧
        ∀ ⦃Z : Type u⦄ (f : X → Z), IsInvariantMap G f → ∃! h : Y → Z, h ∘ π = f :=
  Iff.rfl

/-- Every set-theoretic categorical quotient $\pi : X \to Y$ is $G$-invariant. -/
lemma IsSetCategoricalQuotient.isInvariantMap {G : Type*} {X Y : Type u} [Group G]
    [MulAction G X] {π : X → Y} (hπ : IsSetCategoricalQuotient G π) :
    IsInvariantMap G π :=
  hπ.1

/-- Unique factorization of any $G$-invariant map $f : X \to Z$ through a set-theoretic categorical
quotient $\pi : X \to Y$. -/
lemma IsSetCategoricalQuotient.existsUnique_factor {G : Type*} {X Y Z : Type u} [Group G]
    [MulAction G X] {π : X → Y} (hπ : IsSetCategoricalQuotient G π) {f : X → Z}
    (hf : IsInvariantMap G f) :
    ∃! h : Y → Z, h ∘ π = f :=
  hπ.2 f hf

/-- A map $\pi : X \to Y$ is a geometric quotient (or orbit space projection) for a $G$-action on
$X$ if $\pi$ is surjective and $\pi(x_1) = \pi(x_2) \iff x_1 \in G \cdot x_2$ for all
$x_1, x_2 \in X$. -/
@[expose]
def IsGeometricQuotient (G : Type*) {X Y : Type*} [Group G] [MulAction G X] (π : X → Y) : Prop :=
  Function.Surjective π ∧ ∀ x₁ x₂ : X, π x₁ = π x₂ ↔ x₁ ∈ orbit G x₂

/-- Explicit equational unfolding of `PaperLib.MulAction.IsGeometricQuotient`. -/
lemma isGeometricQuotient_def (G : Type*) {X Y : Type*} [Group G] [MulAction G X] (π : X → Y) :
    IsGeometricQuotient G π =
      (Function.Surjective π ∧ ∀ x₁ x₂ : X, π x₁ = π x₂ ↔ x₁ ∈ orbit G x₂) :=
  rfl

/-- Defining equivalence for `PaperLib.MulAction.IsGeometricQuotient`. -/
@[grind =]
lemma isGeometricQuotient_iff {G X Y : Type*} [Group G] [MulAction G X] {π : X → Y} :
    IsGeometricQuotient G π ↔
      Function.Surjective π ∧ ∀ x₁ x₂ : X, π x₁ = π x₂ ↔ x₁ ∈ orbit G x₂ :=
  Iff.rfl

/-- Every geometric quotient $\pi : X \to Y$ is surjective. -/
lemma IsGeometricQuotient.surjective {G X Y : Type*} [Group G] [MulAction G X] {π : X → Y}
    (hπ : IsGeometricQuotient G π) :
    Function.Surjective π :=
  hπ.1

/-- A geometric quotient $\pi : X \to Y$ identifies $x_1$ and $x_2$ if and only if $x_1$ lies in
the $G$-orbit of $x_2$. -/
lemma IsGeometricQuotient.eq_iff_mem_orbit {G X Y : Type*} [Group G] [MulAction G X] {π : X → Y}
    (hπ : IsGeometricQuotient G π) {x₁ x₂ : X} :
    π x₁ = π x₂ ↔ x₁ ∈ orbit G x₂ :=
  hπ.2 x₁ x₂

/-- Every geometric quotient $\pi : X \to Y$ is $G$-invariant. -/
lemma IsGeometricQuotient.isInvariantMap {G X Y : Type*} [Group G] [MulAction G X] {π : X → Y}
    (hπ : IsGeometricQuotient G π) :
    IsInvariantMap G π :=
  fun g x ↦ hπ.eq_iff_mem_orbit.mpr (mem_orbit x g)

/-- The canonical orbit projection `Quotient.mk (orbitRel G X)` onto $X/G$ is a geometric
quotient. -/
theorem isGeometricQuotient_quotientMk {G X : Type*} [Group G] [MulAction G X] :
    IsGeometricQuotient G (Quotient.mk (orbitRel G X)) :=
  ⟨Quotient.mk_surjective, fun x₁ x₂ ↦ Quotient.eq (r := orbitRel G X) (x := x₁) (y := x₂)⟩

/-- Along a geometric quotient $\pi : X \to Y$, every $G$-invariant subset $S \subseteq X$ is
saturated: $\pi^{-1}(\pi(S)) = S$. -/
lemma IsGeometricQuotient.preimage_image_eq_of_isInvariantSet {G X Y : Type*} [Group G]
    [MulAction G X] {π : X → Y} {S : Set X} (hπ : IsGeometricQuotient G π)
    (hS : IsInvariantSet G S) :
    π ⁻¹' (π '' S) = S := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (Set.subset_preimage_image π S)
  obtain ⟨s, hs, hsx⟩ := hx
  obtain ⟨g, rfl⟩ := mem_orbit_iff.mp (hπ.eq_iff_mem_orbit.mp hsx.symm)
  exact hS g hs

/-- Along a geometric quotient $\pi : X \to Y$, a subset $S \subseteq X$ is $G$-invariant if and
only if $\pi^{-1}(\pi(S)) = S$. -/
theorem IsGeometricQuotient.isInvariantSet_iff_preimage_image_eq {G X Y : Type*} [Group G]
    [MulAction G X] {π : X → Y} {S : Set X} (hπ : IsGeometricQuotient G π) :
    IsInvariantSet G S ↔ π ⁻¹' (π '' S) = S :=
  ⟨hπ.preimage_image_eq_of_isInvariantSet,
    fun h ↦ h ▸ hπ.isInvariantMap.isInvariantSet_preimage (π '' S)⟩

/-- Mutual factorizations between two set-theoretic categorical quotients $\pi_1 : X \to Y_1$ and
$\pi_2 : X \to Y_2$ compose to the identity on $Y_1$. -/
lemma setCategoricalQuotient_leftInverse {G : Type*} {X Y₁ Y₂ : Type u} [Group G]
    [MulAction G X] {π₁ : X → Y₁} {π₂ : X → Y₂}
    (h₁ : IsSetCategoricalQuotient G π₁) (h₂ : IsSetCategoricalQuotient G π₂) :
    Function.LeftInverse
      (h₂.existsUnique_factor h₁.isInvariantMap).choose
      (h₁.existsUnique_factor h₂.isInvariantMap).choose := by
  intro y₁
  have hfac₁ := (h₁.existsUnique_factor h₂.isInvariantMap).choose_spec.1
  have hfac₂ := (h₂.existsUnique_factor h₁.isInvariantMap).choose_spec.1
  have hcomp :
      ((h₂.existsUnique_factor h₁.isInvariantMap).choose ∘
        (h₁.existsUnique_factor h₂.isInvariantMap).choose) ∘ π₁ = id ∘ π₁ := by
    rw [Function.comp_assoc, hfac₁, hfac₂, Function.id_comp]
  exact congrFun ((h₁.existsUnique_factor h₁.isInvariantMap).unique hcomp (Function.id_comp π₁)) y₁

/-- Canonical bijection $Y_1 \simeq Y_2$ between any two set-theoretic categorical quotients
$\pi_1 : X \to Y_1$ and $\pi_2 : X \to Y_2$ for the same $G$-action on $X$. -/
noncomputable def setCategoricalQuotientEquiv {G : Type*} {X Y₁ Y₂ : Type u} [Group G]
    [MulAction G X] {π₁ : X → Y₁} {π₂ : X → Y₂}
    (h₁ : IsSetCategoricalQuotient G π₁) (h₂ : IsSetCategoricalQuotient G π₂) : Y₁ ≃ Y₂ where
  toFun := (h₁.existsUnique_factor h₂.isInvariantMap).choose
  invFun := (h₂.existsUnique_factor h₁.isInvariantMap).choose
  left_inv := setCategoricalQuotient_leftInverse h₁ h₂
  right_inv := setCategoricalQuotient_leftInverse h₂ h₁

/-- `PaperLib.MulAction.setCategoricalQuotientEquiv` intertwines $\pi_1$ with $\pi_2$. -/
@[simp]
lemma setCategoricalQuotientEquiv_apply {G : Type*} {X Y₁ Y₂ : Type u} [Group G]
    [MulAction G X] {π₁ : X → Y₁} {π₂ : X → Y₂}
    (h₁ : IsSetCategoricalQuotient G π₁) (h₂ : IsSetCategoricalQuotient G π₂) (x : X) :
    setCategoricalQuotientEquiv h₁ h₂ (π₁ x) = π₂ x :=
  congrFun (h₁.existsUnique_factor h₂.isInvariantMap).choose_spec.1 x

/-- The inverse of `PaperLib.MulAction.setCategoricalQuotientEquiv` intertwines $\pi_2$ with
$\pi_1$. -/
@[simp]
lemma setCategoricalQuotientEquiv_symm_apply {G : Type*} {X Y₁ Y₂ : Type u} [Group G]
    [MulAction G X] {π₁ : X → Y₁} {π₂ : X → Y₂}
    (h₁ : IsSetCategoricalQuotient G π₁) (h₂ : IsSetCategoricalQuotient G π₂) (x : X) :
    (setCategoricalQuotientEquiv h₁ h₂).symm (π₂ x) = π₁ x :=
  congrFun (h₂.existsUnique_factor h₁.isInvariantMap).choose_spec.1 x

/-- Any two set-theoretic categorical quotients $\pi_1 : X \to Y_1$ and $\pi_2 : X \to Y_2$ are
related by a unique bijection $e : Y_1 \simeq Y_2$ satisfying $e(\pi_1(x)) = \pi_2(x)$ for all
$x \in X$. -/
theorem existsUnique_setCategoricalQuotientEquiv {G : Type*} {X Y₁ Y₂ : Type u} [Group G]
    [MulAction G X] {π₁ : X → Y₁} {π₂ : X → Y₂}
    (h₁ : IsSetCategoricalQuotient G π₁) (h₂ : IsSetCategoricalQuotient G π₂) :
    ∃! e : Y₁ ≃ Y₂, ∀ x : X, e (π₁ x) = π₂ x := by
  refine ⟨setCategoricalQuotientEquiv h₁ h₂, setCategoricalQuotientEquiv_apply h₁ h₂, ?_⟩
  intro e he
  ext y
  have h_eq : (e : Y₁ → Y₂) = setCategoricalQuotientEquiv h₁ h₂ :=
    (h₁.existsUnique_factor h₂.isInvariantMap).unique (funext he)
      (h₁.existsUnique_factor h₂.isInvariantMap).choose_spec.1
  exact congrFun h_eq y

/-- The canonical equivalence of a set-theoretic categorical quotient with itself is the identity
equivalence. -/
@[simp]
lemma setCategoricalQuotientEquiv_refl {G : Type*} {X Y : Type u} [Group G] [MulAction G X]
    {π : X → Y} (h : IsSetCategoricalQuotient G π) :
    setCategoricalQuotientEquiv h h = Equiv.refl Y :=
  ((existsUnique_setCategoricalQuotientEquiv h h).unique
    (fun x ↦ Equiv.refl_apply (π x)) (setCategoricalQuotientEquiv_apply h h)).symm

/-- Inverting `PaperLib.MulAction.setCategoricalQuotientEquiv` swaps the two quotients. -/
lemma setCategoricalQuotientEquiv_symm {G : Type*} {X Y₁ Y₂ : Type u} [Group G] [MulAction G X]
    {π₁ : X → Y₁} {π₂ : X → Y₂}
    (h₁ : IsSetCategoricalQuotient G π₁) (h₂ : IsSetCategoricalQuotient G π₂) :
    (setCategoricalQuotientEquiv h₁ h₂).symm = setCategoricalQuotientEquiv h₂ h₁ :=
  (existsUnique_setCategoricalQuotientEquiv h₂ h₁).unique
    (setCategoricalQuotientEquiv_symm_apply h₁ h₂)
    (setCategoricalQuotientEquiv_apply h₂ h₁)

/-- Composing canonical equivalences between three set-theoretic categorical quotients yields the
canonical equivalence from the first to the third. -/
lemma setCategoricalQuotientEquiv_trans {G : Type*} {X Y₁ Y₂ Y₃ : Type u} [Group G]
    [MulAction G X] {π₁ : X → Y₁} {π₂ : X → Y₂} {π₃ : X → Y₃}
    (h₁ : IsSetCategoricalQuotient G π₁) (h₂ : IsSetCategoricalQuotient G π₂)
    (h₃ : IsSetCategoricalQuotient G π₃) :
    (setCategoricalQuotientEquiv h₁ h₂).trans (setCategoricalQuotientEquiv h₂ h₃) =
      setCategoricalQuotientEquiv h₁ h₃ :=
  (existsUnique_setCategoricalQuotientEquiv h₁ h₃).unique
    (fun x ↦ by simp) (setCategoricalQuotientEquiv_apply h₁ h₃)

/-- Every geometric quotient $\pi : X \to Y$ between types in the same universe is a set-theoretic
categorical quotient. -/
theorem IsGeometricQuotient.isSetCategoricalQuotient {G : Type*} {X Y : Type u} [Group G]
    [MulAction G X] {π : X → Y} (hπ : IsGeometricQuotient G π) :
    IsSetCategoricalQuotient G π := by
  refine ⟨hπ.isInvariantMap, fun Z f hf ↦ ⟨fun y ↦ f (hπ.surjective y).choose, ?_, ?_⟩⟩
  · ext x
    have h_eq : π (hπ.surjective (π x)).choose = π x := (hπ.surjective (π x)).choose_spec
    obtain ⟨g, hg⟩ := hπ.eq_iff_mem_orbit.mp h_eq
    simp only [Function.comp_apply, ← hg, hf g x]
  · intro h hh
    ext y
    obtain ⟨x, rfl⟩ := hπ.surjective y
    have h_eq : π (hπ.surjective (π x)).choose = π x := (hπ.surjective (π x)).choose_spec
    obtain ⟨g, hg⟩ := hπ.eq_iff_mem_orbit.mp h_eq
    have hx : h (π x) = f x := congrFun hh x
    rw [hx, ← hg, hf g x]

/-- Every set-theoretic categorical quotient $\pi : X \to Y$ is a geometric quotient: unique
factorization into `ULift.{u} Bool` forces surjectivity of $\pi$ and separation of distinct
$G$-orbits. -/
theorem IsSetCategoricalQuotient.isGeometricQuotient {G : Type*} {X Y : Type u} [Group G]
    [MulAction G X] {π : X → Y} (hπ : IsSetCategoricalQuotient G π) :
    IsGeometricQuotient G π := by
  classical
  refine ⟨fun y ↦ ?_, fun x₁ x₂ ↦ ⟨fun h_eq ↦ ?_, fun h_orb ↦ ?_⟩⟩
  · let fConst : X → ULift.{u} Bool := Function.const X (ULift.up true)
    let hTrue : Y → ULift.{u} Bool := Function.const Y (ULift.up true)
    let hRange : Y → ULift.{u} Bool := fun y' ↦ ULift.up (decide (y' ∈ Set.range π))
    have hRange_comp : hRange ∘ π = fConst := by
      ext x
      simp only [Function.comp_apply, hRange, fConst, Function.const_apply, decide_eq_true_eq]
      exact Set.mem_range_self x
    have hTrue_comp : hTrue ∘ π = fConst := by
      ext x
      simp only [Function.comp_apply, hTrue, fConst, Function.const_apply]
    have hEq :=
      (hπ.existsUnique_factor (isInvariantMap_const (ULift.up true))).unique
        hRange_comp hTrue_comp
    have hy : decide (y ∈ Set.range π) = true :=
      congrArg ULift.down (congrFun hEq y)
    exact of_decide_eq_true hy
  · let fOrb : X → ULift.{u} Bool := fun x ↦ ULift.up (decide (x ∈ orbit G x₂))
    have hfOrb : IsInvariantMap G fOrb := by
      intro g x
      simp only [fOrb, ULift.up.injEq, decide_eq_decide]
      exact (isInvariantSet_orbit x₂).smul_mem_iff g
    have hh : (hπ.existsUnique_factor hfOrb).choose ∘ π = fOrb :=
      (hπ.existsUnique_factor hfOrb).choose_spec.1
    have hx₁ : (hπ.existsUnique_factor hfOrb).choose (π x₁) = fOrb x₁ := congrFun hh x₁
    have hx₂ : (hπ.existsUnique_factor hfOrb).choose (π x₂) = fOrb x₂ := congrFun hh x₂
    rw [h_eq, hx₂] at hx₁
    have hdec : decide (x₂ ∈ orbit G x₂) = decide (x₁ ∈ orbit G x₂) :=
      congrArg ULift.down hx₁
    rw [decide_eq_true (mem_orbit_self x₂)] at hdec
    exact of_decide_eq_true hdec.symm
  · obtain ⟨g, rfl⟩ := mem_orbit_iff.mp h_orb
    exact hπ.isInvariantMap g x₂

/-- Two-way equivalence between set-theoretic categorical quotients and geometric quotients for a
group action on types in the same universe. -/
theorem isSetCategoricalQuotient_iff_isGeometricQuotient {G : Type*} {X Y : Type u} [Group G]
    [MulAction G X] {π : X → Y} :
    IsSetCategoricalQuotient G π ↔ IsGeometricQuotient G π :=
  ⟨IsSetCategoricalQuotient.isGeometricQuotient, IsGeometricQuotient.isSetCategoricalQuotient⟩

/-- The canonical orbit projection `Quotient.mk (orbitRel G X)` onto $X/G$ is a set-theoretic
categorical quotient. -/
theorem isSetCategoricalQuotient_quotientMk {G : Type*} {X : Type u} [Group G] [MulAction G X] :
    IsSetCategoricalQuotient G (Quotient.mk (orbitRel G X)) :=
  isGeometricQuotient_quotientMk.isSetCategoricalQuotient

end CategoricalAndGeometricQuotients

section OrbitEquivAndHomeomorph

/-- Every geometric quotient $\pi : X \to Y$ descends along `MulAction.orbitRel` to a bijection
$X/G \to Y$. -/
lemma IsGeometricQuotient.bijective_quotientLift {G X Y : Type*} [Group G] [MulAction G X]
    {π : X → Y} (hπ : IsGeometricQuotient G π) :
    Function.Bijective hπ.isInvariantMap.orbitRelQuotientLift := by
  refine ⟨fun q₁ q₂ hq ↦ ?_, fun y ↦ ?_⟩
  · induction q₁ using Quotient.inductionOn with
    | h x₁ =>
      induction q₂ using Quotient.inductionOn with
      | h x₂ =>
        rw [IsInvariantMap.orbitRelQuotientLift_mk, IsInvariantMap.orbitRelQuotientLift_mk] at hq
        exact Quotient.sound (hπ.eq_iff_mem_orbit.mp hq)
  · obtain ⟨x, rfl⟩ := hπ.surjective y
    exact ⟨⟦x⟧, hπ.isInvariantMap.orbitRelQuotientLift_mk x⟩

/-- The canonical orbit-space bijection $X/G \simeq Y$ (`MulAction.orbitRel.Quotient`) induced by a
geometric quotient $\pi : X \to Y$. -/
noncomputable def IsGeometricQuotient.orbitEquiv {G X Y : Type*} [Group G] [MulAction G X]
    {π : X → Y} (hπ : IsGeometricQuotient G π) :
    orbitRel.Quotient G X ≃ Y :=
  Equiv.ofBijective hπ.isInvariantMap.orbitRelQuotientLift hπ.bijective_quotientLift

/-- Evaluating `PaperLib.MulAction.IsGeometricQuotient.orbitEquiv` on the orbit class
$\llbracket x \rrbracket$ yields $\pi(x)$. -/
@[simp, grind =]
lemma IsGeometricQuotient.orbitEquiv_mk {G X Y : Type*} [Group G] [MulAction G X] {π : X → Y}
    (hπ : IsGeometricQuotient G π) (x : X) :
    hπ.orbitEquiv ⟦x⟧ = π x :=
  hπ.isInvariantMap.orbitRelQuotientLift_mk x

/-- Evaluating the inverse of `PaperLib.MulAction.IsGeometricQuotient.orbitEquiv` at $\pi(x)$
yields the orbit class $\llbracket x \rrbracket$. -/
@[simp]
lemma IsGeometricQuotient.orbitEquiv_symm_apply {G X Y : Type*} [Group G] [MulAction G X]
    {π : X → Y} (hπ : IsGeometricQuotient G π) (x : X) :
    hπ.orbitEquiv.symm (π x) = ⟦x⟧ :=
  hπ.orbitEquiv.injective (by simp)

/-- Composing `PaperLib.MulAction.IsGeometricQuotient.orbitEquiv` with the canonical orbit
projection recovers $\pi$. -/
lemma IsGeometricQuotient.orbitEquiv_comp_quotientMk {G X Y : Type*} [Group G] [MulAction G X]
    {π : X → Y} (hπ : IsGeometricQuotient G π) :
    hπ.orbitEquiv ∘ Quotient.mk (orbitRel G X) = π :=
  funext hπ.orbitEquiv_mk

/-- When a geometric quotient $\pi : X \to Y$ between topological spaces is a topological quotient
map, its induced orbit bijection $X/G \simeq Y$ is also a topological quotient map. -/
lemma IsGeometricQuotient.isQuotientMap_orbitEquiv {G X Y : Type*} [Group G] [MulAction G X]
    [TopologicalSpace X] [TopologicalSpace Y] {π : X → Y}
    (hπ : IsGeometricQuotient G π) (hquot : Topology.IsQuotientMap π) :
    Topology.IsQuotientMap hπ.orbitEquiv := by
  have hmk : Topology.IsQuotientMap (Quotient.mk (orbitRel G X)) := isQuotientMap_quot_mk
  exact hmk.of_comp_isQuotientMap (hπ.orbitEquiv_comp_quotientMk.symm ▸ hquot)

/-- When a geometric quotient $\pi : X \to Y$ between topological spaces is a topological quotient
map, the orbit bijection upgrades to a canonical homeomorphism $X/G \simeq_t Y$. -/
noncomputable def IsGeometricQuotient.orbitHomeomorph {G X Y : Type*} [Group G] [MulAction G X]
    [TopologicalSpace X] [TopologicalSpace Y] {π : X → Y}
    (hπ : IsGeometricQuotient G π) (hquot : Topology.IsQuotientMap π) :
    orbitRel.Quotient G X ≃ₜ Y :=
  hπ.orbitEquiv.toHomeomorph fun s ↦ (hπ.isQuotientMap_orbitEquiv hquot).isOpen_preimage (s := s)

/-- Underlying equivalence of `PaperLib.MulAction.IsGeometricQuotient.orbitHomeomorph`. -/
@[simp]
lemma IsGeometricQuotient.orbitHomeomorph_toEquiv {G X Y : Type*} [Group G] [MulAction G X]
    [TopologicalSpace X] [TopologicalSpace Y] {π : X → Y}
    (hπ : IsGeometricQuotient G π) (hquot : Topology.IsQuotientMap π) :
    (hπ.orbitHomeomorph hquot).toEquiv = hπ.orbitEquiv :=
  Equiv.ext fun _ ↦ rfl

/-- Evaluating `PaperLib.MulAction.IsGeometricQuotient.orbitHomeomorph` on the orbit class
$\llbracket x \rrbracket$ yields $\pi(x)$. -/
@[simp, grind =]
lemma IsGeometricQuotient.orbitHomeomorph_mk {G X Y : Type*} [Group G] [MulAction G X]
    [TopologicalSpace X] [TopologicalSpace Y] {π : X → Y}
    (hπ : IsGeometricQuotient G π) (hquot : Topology.IsQuotientMap π) (x : X) :
    hπ.orbitHomeomorph hquot ⟦x⟧ = π x :=
  hπ.orbitEquiv_mk x

/-- Evaluating the inverse of `PaperLib.MulAction.IsGeometricQuotient.orbitHomeomorph` at $\pi(x)$
yields the orbit class $\llbracket x \rrbracket$. -/
@[simp]
lemma IsGeometricQuotient.orbitHomeomorph_symm_apply {G X Y : Type*} [Group G] [MulAction G X]
    [TopologicalSpace X] [TopologicalSpace Y] {π : X → Y}
    (hπ : IsGeometricQuotient G π) (hquot : Topology.IsQuotientMap π) (x : X) :
    (hπ.orbitHomeomorph hquot).symm (π x) = ⟦x⟧ :=
  (hπ.orbitHomeomorph hquot).injective (by simp)

/-- Composing `PaperLib.MulAction.IsGeometricQuotient.orbitHomeomorph` with the canonical orbit
projection recovers $\pi$. -/
lemma IsGeometricQuotient.orbitHomeomorph_comp_quotientMk {G X Y : Type*} [Group G]
    [MulAction G X] [TopologicalSpace X] [TopologicalSpace Y] {π : X → Y}
    (hπ : IsGeometricQuotient G π) (hquot : Topology.IsQuotientMap π) :
    hπ.orbitHomeomorph hquot ∘ Quotient.mk (orbitRel G X) = π :=
  funext (hπ.orbitHomeomorph_mk hquot)

end OrbitEquivAndHomeomorph

section IntSignActionWitnesses

/-- The integer absolute-value map `Int.natAbs : ℤ → ℕ` is invariant under the sign action of
$\mathbb{Z}^\times = \{\pm 1\}$ on $\mathbb{Z}$. -/
lemma isInvariantMap_int_natAbs :
    IsInvariantMap ℤˣ Int.natAbs := by
  intro u n
  rcases orbitRel_intUnits_iff.mp (mem_orbit n u) with h | h
  · exact congrArg Int.natAbs h
  · rw [h, Int.natAbs_neg]

/-- For the sign action of $\mathbb{Z}^\times = \{\pm 1\}$ on $\mathbb{Z}$, `Int.natAbs : ℤ → ℕ`
is a geometric quotient. -/
theorem isGeometricQuotient_int_natAbs :
    IsGeometricQuotient ℤˣ Int.natAbs := by
  refine ⟨fun k ↦ ⟨(k : ℤ), Int.natAbs_natCast k⟩, fun m n ↦ ?_⟩
  exact Int.natAbs_eq_natAbs_iff.trans orbitRel_intUnits_iff.symm

/-- For the sign action of $\mathbb{Z}^\times = \{\pm 1\}$ on $\mathbb{Z}$, `Int.natAbs : ℤ → ℕ`
is a set-theoretic categorical quotient. -/
theorem isSetCategoricalQuotient_int_natAbs :
    IsSetCategoricalQuotient ℤˣ Int.natAbs :=
  isGeometricQuotient_int_natAbs.isSetCategoricalQuotient

/-- Surjective $\mathbb{Z}^\times$-invariant orbit-collapsing map $\mathbb{Z} \to \mathbb{N}$ given
by $n \mapsto \max(|n| - 1, 0)$ (realized via truncated natural subtraction `n.natAbs - 1`), which
identifies the distinct $\mathbb{Z}^\times$-orbits $\{0\}$ and $\{\pm 1\}$ at $0$. -/
@[expose]
def clampedIntNatAbs (n : ℤ) : ℕ :=
  n.natAbs - 1

/-- Explicit function-level unfolding of `PaperLib.MulAction.clampedIntNatAbs`. -/
lemma clampedIntNatAbs_def :
    clampedIntNatAbs = fun n : ℤ ↦ n.natAbs - 1 :=
  rfl

/-- Pointwise evaluation of `PaperLib.MulAction.clampedIntNatAbs`. -/
@[simp, grind =]
lemma clampedIntNatAbs_apply (n : ℤ) :
    clampedIntNatAbs n = n.natAbs - 1 :=
  rfl

/-- The orbit-collapsing map `PaperLib.MulAction.clampedIntNatAbs` is surjective onto
$\mathbb{N}$. -/
lemma surjective_clampedIntNatAbs :
    Function.Surjective clampedIntNatAbs :=
  fun k ↦
    ⟨Nat.cast (k + 1), by rw [clampedIntNatAbs_apply, Int.natAbs_natCast, Nat.add_sub_cancel]⟩

/-- The orbit-collapsing map `PaperLib.MulAction.clampedIntNatAbs` is invariant under the sign
action of $\mathbb{Z}^\times = \{\pm 1\}$ on $\mathbb{Z}$. -/
lemma isInvariantMap_clampedIntNatAbs :
    IsInvariantMap ℤˣ clampedIntNatAbs :=
  isInvariantMap_int_natAbs.comp (fun k ↦ k - 1)

/-- The map `PaperLib.MulAction.clampedIntNatAbs` is not a geometric quotient for the sign action
of $\mathbb{Z}^\times$ on $\mathbb{Z}$, because it collapses the distinct orbits of $0$ and $1$ to
$0$. -/
theorem not_isGeometricQuotient_clampedIntNatAbs :
    ¬ IsGeometricQuotient ℤˣ clampedIntNatAbs := by
  intro hgeom
  have h01 : clampedIntNatAbs 0 = clampedIntNatAbs 1 := by decide
  have horb : (0 : ℤ) ∈ orbit ℤˣ (1 : ℤ) := hgeom.eq_iff_mem_orbit.mp h01
  have heq : (0 : ℤ) = 1 ∨ (0 : ℤ) = -1 := orbitRel_intUnits_iff.mp horb
  omega

/-- The map `PaperLib.MulAction.clampedIntNatAbs` is not a set-theoretic categorical quotient for
the sign action of $\mathbb{Z}^\times$ on $\mathbb{Z}$. -/
theorem not_isSetCategoricalQuotient_clampedIntNatAbs :
    ¬ IsSetCategoricalQuotient ℤˣ clampedIntNatAbs :=
  mt IsSetCategoricalQuotient.isGeometricQuotient not_isGeometricQuotient_clampedIntNatAbs

/-- On $\mathbb{Z}$, the $\mathbb{Z}^\times$-orbit $\{\pm 1\}$ of $1$ is a
$\mathbb{Z}^\times$-invariant subset. -/
lemma isInvariantSet_orbit_one_intUnits_int :
    IsInvariantSet ℤˣ (orbit ℤˣ (1 : ℤ)) :=
  isInvariantSet_orbit (1 : ℤ)

/-- On $\mathbb{Z}$, the singleton $\{1\}$ is not invariant under the sign action of
$\mathbb{Z}^\times = \{\pm 1\}$. -/
theorem not_isInvariantSet_singleton_one_intUnits_int :
    ¬ IsInvariantSet ℤˣ ({(1 : ℤ)} : Set ℤ) := by
  intro hinv
  have hmem : (-1 : ℤˣ) • (1 : ℤ) ∈ ({(1 : ℤ)} : Set ℤ) := hinv (-1) (Set.mem_singleton (1 : ℤ))
  simp [Units.smul_def] at hmem

private lemma nontrivial_intUnits : Nontrivial ℤˣ :=
  ⟨1, -1, by decide⟩

private lemma orbit_one_intUnits_ne_univ : orbit ℤˣ (1 : ℤ) ≠ Set.univ := by
  intro huniv
  have h0 : (0 : ℤ) ∈ orbit ℤˣ (1 : ℤ) := huniv ▸ Set.mem_univ (0 : ℤ)
  have heq : (0 : ℤ) = 1 ∨ (0 : ℤ) = -1 := orbitRel_intUnits_iff.mp h0
  omega

private lemma singleton_one_int_ne_univ : ({(1 : ℤ)} : Set ℤ) ≠ Set.univ := by
  intro huniv
  have h0 : (0 : ℤ) ∈ ({(1 : ℤ)} : Set ℤ) := huniv ▸ Set.mem_univ (0 : ℤ)
  exact Int.zero_ne_one (Set.mem_singleton_iff.mp h0)

/-- Positive non-vacuity witness for `PaperLib.MulAction.IsInvariantMap`: there exist nontrivial
types $G, X, Z$ with a scalar action of $G$ on $X$ and a surjective $G$-invariant map
$f : X \to Z$. -/
theorem exists_nontrivial_isInvariantMap :
    ∃ (G X Z : Type) (instSMul : SMul G X) (f : X → Z),
      Nontrivial G ∧ Nontrivial X ∧ Nontrivial Z ∧
        Function.Surjective f ∧ @IsInvariantMap G X Z instSMul f :=
  ⟨ℤˣ, ℤ, ℕ, inferInstance, Int.natAbs, nontrivial_intUnits, inferInstance, inferInstance,
    isGeometricQuotient_int_natAbs.surjective, isInvariantMap_int_natAbs⟩

/-- Negative non-tautology witness for `PaperLib.MulAction.IsInvariantMap`: there exist nontrivial
types $G, X, Z$ with a scalar action of $G$ on $X$ and a surjective map $f : X \to Z$ that is not
$G$-invariant. -/
theorem exists_nontrivial_not_isInvariantMap :
    ∃ (G X Z : Type) (instSMul : SMul G X) (f : X → Z),
      Nontrivial G ∧ Nontrivial X ∧ Nontrivial Z ∧
        Function.Surjective f ∧ ¬ @IsInvariantMap G X Z instSMul f := by
  refine ⟨ℤˣ, ℤ, ℤ, inferInstance, id, nontrivial_intUnits, inferInstance, inferInstance,
    Function.surjective_id, fun hinv ↦ ?_⟩
  have h1 : id ((-1 : ℤˣ) • (1 : ℤ)) = id (1 : ℤ) := hinv (-1) 1
  simp [Units.smul_def] at h1

/-- Positive non-vacuity witness for `PaperLib.MulAction.IsInvariantSet`: there exist a nontrivial
acting type $G$, a nontrivial carrier $X$, and a proper nonempty $G$-invariant subset
$S \subseteq X$. -/
theorem exists_nontrivial_isInvariantSet :
    ∃ (G X : Type) (instSMul : SMul G X) (S : Set X),
      Nontrivial G ∧ Nontrivial X ∧ S.Nonempty ∧ S ≠ Set.univ ∧
        @IsInvariantSet G X instSMul S :=
  ⟨ℤˣ, ℤ, inferInstance, orbit ℤˣ (1 : ℤ), nontrivial_intUnits, inferInstance,
    ⟨1, mem_orbit_self 1⟩, orbit_one_intUnits_ne_univ, isInvariantSet_orbit_one_intUnits_int⟩

/-- Negative non-tautology witness for `PaperLib.MulAction.IsInvariantSet`: there exist a nontrivial
acting type $G$, a nontrivial carrier $X$, and a proper nonempty subset $S \subseteq X$ that is not
$G$-invariant. -/
theorem exists_nontrivial_not_isInvariantSet :
    ∃ (G X : Type) (instSMul : SMul G X) (S : Set X),
      Nontrivial G ∧ Nontrivial X ∧ S.Nonempty ∧ S ≠ Set.univ ∧
        ¬ @IsInvariantSet G X instSMul S :=
  ⟨ℤˣ, ℤ, inferInstance, {(1 : ℤ)}, nontrivial_intUnits, inferInstance,
    Set.singleton_nonempty 1, singleton_one_int_ne_univ,
    not_isInvariantSet_singleton_one_intUnits_int⟩

/-- Positive non-vacuity witness for `PaperLib.MulAction.IsGeometricQuotient`: there exist a
nontrivial group $G$ acting on a nontrivial type $X$, a nontrivial type $Y$, and a geometric
quotient $\pi : X \to Y$. -/
theorem exists_nontrivial_isGeometricQuotient :
    ∃ (G X Y : Type) (instG : Group G) (instAct : MulAction G X) (π : X → Y),
      Nontrivial G ∧ Nontrivial X ∧ Nontrivial Y ∧
        @IsGeometricQuotient G X Y instG instAct π :=
  ⟨ℤˣ, ℤ, ℕ, inferInstance, inferInstance, Int.natAbs, nontrivial_intUnits, inferInstance,
    inferInstance, isGeometricQuotient_int_natAbs⟩

/-- Negative non-tautology witness for `PaperLib.MulAction.IsGeometricQuotient`: there exist a
nontrivial group $G$ acting on a nontrivial type $X$, a nontrivial type $Y$, and a surjective
$G$-invariant map $\pi : X \to Y$ that is not a geometric quotient. -/
theorem exists_nontrivial_not_isGeometricQuotient :
    ∃ (G X Y : Type) (instG : Group G) (instAct : MulAction G X) (π : X → Y),
      Nontrivial G ∧ Nontrivial X ∧ Nontrivial Y ∧
        Function.Surjective π ∧ @IsInvariantMap G X Y instAct.toSMul π ∧
        ¬ @IsGeometricQuotient G X Y instG instAct π :=
  ⟨ℤˣ, ℤ, ℕ, inferInstance, inferInstance, clampedIntNatAbs, nontrivial_intUnits, inferInstance,
    inferInstance, surjective_clampedIntNatAbs, isInvariantMap_clampedIntNatAbs,
    not_isGeometricQuotient_clampedIntNatAbs⟩

/-- Positive non-vacuity witness for `PaperLib.MulAction.IsSetCategoricalQuotient`: there exist a
nontrivial group $G$ acting on a nontrivial type $X$, a nontrivial type $Y$, and a set-theoretic
categorical quotient $\pi : X \to Y$. -/
theorem exists_nontrivial_isSetCategoricalQuotient :
    ∃ (G X Y : Type) (instG : Group G) (instAct : MulAction G X) (π : X → Y),
      Nontrivial G ∧ Nontrivial X ∧ Nontrivial Y ∧
        @IsSetCategoricalQuotient G X Y instG instAct π :=
  ⟨ℤˣ, ℤ, ℕ, inferInstance, inferInstance, Int.natAbs, nontrivial_intUnits, inferInstance,
    inferInstance, isSetCategoricalQuotient_int_natAbs⟩

/-- Negative non-tautology witness for `PaperLib.MulAction.IsSetCategoricalQuotient`: there exist a
nontrivial group $G$ acting on a nontrivial type $X$, a nontrivial type $Y$, and a surjective
$G$-invariant map $\pi : X \to Y$ that is not a set-theoretic categorical quotient. -/
theorem exists_nontrivial_not_isSetCategoricalQuotient :
    ∃ (G X Y : Type) (instG : Group G) (instAct : MulAction G X) (π : X → Y),
      Nontrivial G ∧ Nontrivial X ∧ Nontrivial Y ∧
        Function.Surjective π ∧ @IsInvariantMap G X Y instAct.toSMul π ∧
        ¬ @IsSetCategoricalQuotient G X Y instG instAct π :=
  ⟨ℤˣ, ℤ, ℕ, inferInstance, inferInstance, clampedIntNatAbs, nontrivial_intUnits, inferInstance,
    inferInstance, surjective_clampedIntNatAbs, isInvariantMap_clampedIntNatAbs,
    not_isSetCategoricalQuotient_clampedIntNatAbs⟩

end IntSignActionWitnesses

end PaperLib.MulAction
