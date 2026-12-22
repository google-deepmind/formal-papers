module

public import Mathlib.Data.List.TFAE
public import TauCeti.GroupTheory.PresentedGroup

import Mathlib.Tactic.TFAE

/-!
# Word Evaluation Maps and Presented Group Fiber Equivalences

This module develops the word evaluation map associated to an indexed family of relator words in a
free group, characterizes its fiber over the identity tuple via normal closures and universal lifts,
bridges relator-set normal-closure invariance to `TauCeti.GroupTheory.PresentedGroup`
(`PresentedGroup.equivOfNormalClosureEq`, `PresentedGroup.toGroup_mk`,
`PresentedGroup.lift_of_eq_mk`), upgrades the universal homomorphism bijection to a group
isomorphism onto the evaluation kernel for abelian targets, and specializes to the pairwise
commutator relator family with both abelian universal isomorphisms and non-abelian witnesses in
$\mathrm{Perm}(\mathrm{Fin}\,3)$.

## Main declarations

- `PaperLib.PresentedGroup.wordEvalMap`: evaluates a family of relator words
  $r : \beta \to \mathrm{F}(\alpha)$ at a generator tuple $g : \alpha \to G$ via the universal
  free-group lift.
- `PaperLib.PresentedGroup.forall_mem_lift_eq_one_tfae`,
  `PaperLib.PresentedGroup.forall_mem_lift_eq_one_iff_of_normalClosure_eq`: equivalence of relator
  annihilation, kernel inclusion, normal-closure containment, and presented-group homomorphism
  extension, together with invariance under equality of normal closures.
- `PaperLib.PresentedGroup.wordEvalMap_eq_one_tfae`: five-way equivalence between vanishing of the
  word evaluation map, indexwise/rangewise relator annihilation, normal-closure containment, and
  homomorphism extension.
- `PaperLib.PresentedGroup.homEquiv`,
  `PaperLib.PresentedGroup.homEquiv_comp_equivOfNormalClosureEq`: canonical bijection between
  $\mathrm{Pres}(R) \to^* G$ and valid generator tuples $g : \alpha \to G$, compatible with
  `PresentedGroup.equivOfNormalClosureEq`.
- `PaperLib.PresentedGroup.homEquivWordEvalFiber`,
  `PaperLib.PresentedGroup.homEquivWordEvalPreimage`: canonical bijections between
  $\mathrm{Pres}(\mathrm{range}(r)) \to^* G$ and the fiber
  $\{g : \alpha \to G \mid \mathrm{ev}_r(g) = 1\}$ or preimage $\mathrm{ev}_r^{-1}(\{1\})$.
- `PaperLib.PresentedGroup.wordEvalMonoidHom`, `PaperLib.PresentedGroup.homMulEquivKer`: the word
  evaluation group homomorphism $(\alpha \to A) \to^* (\beta \to A)$ and canonical kernel
  isomorphism $(\mathrm{Pres}(\mathrm{range}(r)) \to^* A) \simeq^* \ker(\mathrm{ev}_r)$ for a
  commutative group $A$.
- `PaperLib.PresentedGroup.commutatorFamily`,
  `PaperLib.PresentedGroup.homCommutatorFamilyMulEquiv`: pairwise commutator relator family on
  $\alpha \times \alpha$, universal multiplicative isomorphism into commutative targets, and
  non-abelian witnesses in $\mathrm{Perm}(\mathrm{Fin}\,3)$.

## References

- Roger C. Lyndon and Paul E. Schupp, *Combinatorial Group Theory*, Springer-Verlag, Berlin, 2001,
  DOI: `10.1007/978-3-642-61896-3`.
- Wilhelm Magnus, Abraham Karrass, and Donald Solitar, *Combinatorial Group Theory: Presentations
  of Groups in Terms of Generators and Relations*, Interscience Publishers, New York, 1966.
- Dan Segal, *Words: Notes on Verbal Width in Groups*, Cambridge University Press, 2009.
-/

public section

namespace PaperLib.PresentedGroup

open _root_.PresentedGroup

section WordEvalMap

variable {α β G : Type*} [Group G]

private lemma lift_one_eq_one (w : FreeGroup α) :
    FreeGroup.lift (1 : α → G) w = 1 := by
  have h1 : FreeGroup.lift (1 : α → G) = 1 := by
    ext i
    simp
  exact DFunLike.congr_fun h1 w

private lemma lift_comp_hom {H : Type*} [Group H] (ψ : G →* H) (g : α → G) :
    FreeGroup.lift (ψ ∘ g) = ψ.comp (FreeGroup.lift g) := by
  ext i
  simp

private lemma lift_comp_hom_eq_one {H : Type*} [Group H] {g : α → G} {w : FreeGroup α}
    (ψ : G →* H) (hw : FreeGroup.lift g w = 1) :
    FreeGroup.lift (ψ ∘ g) w = 1 := by
  rw [DFunLike.congr_fun (lift_comp_hom ψ g) w, MonoidHom.comp_apply, hw, map_one]

/-- Given index types $\alpha$ and $\beta$, a family of relator words
$r : \beta \to \mathrm{F}(\alpha)$ in the free group on $\alpha$, and a group $G$, the word
evaluation map sends each generator tuple $g : \alpha \to G$ to $j \mapsto \ell_g(r(j))$ via the
universal free-group homomorphism $\ell_g : \mathrm{F}(\alpha) \to^* G$. -/
def wordEvalMap (r : β → FreeGroup α) (g : α → G) : β → G :=
  fun j ↦ FreeGroup.lift g (r j)

/-- Definitional unfolding of `PaperLib.PresentedGroup.wordEvalMap` as a function $\beta \to G$. -/
theorem wordEvalMap_def (r : β → FreeGroup α) (g : α → G) :
    wordEvalMap r g = fun j ↦ FreeGroup.lift g (r j) := by
  rfl

/-- Evaluating `PaperLib.PresentedGroup.wordEvalMap` of $r : \beta \to \mathrm{F}(\alpha)$ on
$g : \alpha \to G$ at $j \in \beta$ returns $\ell_g(r(j))$. -/
@[simp, grind =]
theorem wordEvalMap_apply (r : β → FreeGroup α) (g : α → G) (j : β) :
    wordEvalMap r g j = FreeGroup.lift g (r j) := by
  rfl

/-- Evaluating any family of relator words $r : \beta \to \mathrm{F}(\alpha)$ at the trivial
generator tuple $1 : \alpha \to G$ yields the identity tuple $1 : \beta \to G$. -/
@[simp, grind =]
theorem wordEvalMap_one (r : β → FreeGroup α) :
    wordEvalMap r (1 : α → G) = 1 := by
  ext j
  exact lift_one_eq_one (r j)

/-- For any group homomorphism $\psi : G \to^* H$ and generator tuple $g : \alpha \to G$, the word
evaluation map satisfies $\mathrm{ev}_r(\psi \circ g) = \psi \circ \mathrm{ev}_r(g)$. -/
@[simp, grind =]
theorem wordEvalMap_comp_hom {H : Type*} [Group H] (r : β → FreeGroup α) (ψ : G →* H)
    (g : α → G) :
    wordEvalMap r (ψ ∘ g) = ψ ∘ wordEvalMap r g := by
  ext j
  exact DFunLike.congr_fun (lift_comp_hom ψ g) (r j)

/-- Pointwise functoriality of `PaperLib.PresentedGroup.wordEvalMap` under postcomposition with a
group homomorphism $\psi : G \to^* H$. -/
@[grind =]
theorem wordEvalMap_comp_hom_apply {H : Type*} [Group H] (r : β → FreeGroup α) (ψ : G →* H)
    (g : α → G) (j : β) :
    wordEvalMap r (ψ ∘ g) j = ψ (wordEvalMap r g j) :=
  congrFun (wordEvalMap_comp_hom r ψ g) j

/-- If $g : \alpha \to G$ lies in the fiber of `PaperLib.PresentedGroup.wordEvalMap` over $1$,
then for every group homomorphism $\psi : G \to^* H$ the pushed-forward tuple $\psi \circ g$ also
lies in the fiber over $1$. -/
theorem wordEvalMap_comp_hom_eq_one {H : Type*} [Group H] {r : β → FreeGroup α} {g : α → G}
    (ψ : G →* H) (hg : wordEvalMap r g = 1) :
    wordEvalMap r (ψ ∘ g) = 1 := by
  ext j
  exact lift_comp_hom_eq_one ψ (congrFun hg j)

/-- For any set of relators $R \subseteq \mathrm{F}(\alpha)$ and group homomorphism
$\varphi : \mathrm{Pres}(R) \to^* G$, the free-group lift of $i \mapsto \varphi(\iota_R(i))$ equals
$\varphi \circ \pi_R$. -/
theorem lift_comp_of {rels : Set (FreeGroup α)} (φ : _root_.PresentedGroup rels →* G) :
    FreeGroup.lift (fun i ↦ φ (of i)) = φ.comp (mk rels) :=
  (lift_comp_hom φ (of : α → _root_.PresentedGroup rels)).trans (DFunLike.ext _ _ fun w ↦ by simp)

/-- Pointwise evaluation of the free-group lift of $i \mapsto \varphi(\iota_R(i))$ on a word
$w \in \mathrm{F}(\alpha)$ equals $\varphi(\pi_R(w))$. -/
@[simp]
theorem lift_of_apply {rels : Set (FreeGroup α)} (φ : _root_.PresentedGroup rels →* G)
    (w : FreeGroup α) :
    FreeGroup.lift (fun i ↦ φ (of i)) w = φ (mk rels w) :=
  DFunLike.congr_fun (lift_comp_of φ) w

/-- For any set of relators $R \subseteq \mathrm{F}(\alpha)$, group homomorphism
$\varphi : \mathrm{Pres}(R) \to^* G$, and relator word $w \in R$, the free-group lift of
$i \mapsto \varphi(\iota_R(i))$ maps $w$ to $1$. -/
theorem lift_of_eq_one {rels : Set (FreeGroup α)} (φ : _root_.PresentedGroup rels →* G)
    {w : FreeGroup α} (hw : w ∈ rels) :
    FreeGroup.lift (fun i ↦ φ (of i)) w = 1 := by
  rw [lift_of_apply, one_of_mem hw, map_one]

/-- For any family of relator words $r : \beta \to \mathrm{F}(\alpha)$ and group homomorphism
$\varphi : \mathrm{Pres}(\mathrm{range}(r)) \to^* G$, the generator tuple
$i \mapsto \varphi(\iota(i))$ maps to $1$ under `PaperLib.PresentedGroup.wordEvalMap`. -/
@[simp]
theorem wordEvalMap_of (r : β → FreeGroup α) (φ : _root_.PresentedGroup (Set.range r) →* G) :
    wordEvalMap r (fun i ↦ φ (of i)) = 1 := by
  ext j
  exact lift_of_eq_one φ (Set.mem_range_self j)

/-- A generator tuple $g : \alpha \to G$ annihilates every word in $R \subseteq \mathrm{F}(\alpha)$
under the free-group lift if and only if $R \subseteq \ker(\ell_g)$. -/
theorem forall_mem_lift_eq_one_iff_subset_ker (rels : Set (FreeGroup α)) (g : α → G) :
    (∀ w ∈ rels, FreeGroup.lift g w = 1) ↔ rels ⊆ (FreeGroup.lift g).ker :=
  Iff.rfl

/-- A generator tuple $g : \alpha \to G$ annihilates every word in $R \subseteq \mathrm{F}(\alpha)$
under the free-group lift if and only if the normal closure of $R$ is contained in
$\ker(\ell_g)$. -/
theorem forall_mem_lift_eq_one_iff_normalClosure_le_ker (rels : Set (FreeGroup α)) (g : α → G) :
    (∀ w ∈ rels, FreeGroup.lift g w = 1) ↔
      Subgroup.normalClosure rels ≤ (FreeGroup.lift g).ker :=
  ⟨closure_rels_subset_ker,
    fun h _ hw ↦ MonoidHom.mem_ker.mp (h (Subgroup.subset_normalClosure hw))⟩

/-- A generator tuple $g : \alpha \to G$ annihilates every word in $R \subseteq \mathrm{F}(\alpha)$
under the free-group lift if and only if $g$ extends to a group homomorphism
$\mathrm{Pres}(R) \to^* G$ on the canonical generators. -/
theorem forall_mem_lift_eq_one_iff_exists_hom (rels : Set (FreeGroup α)) (g : α → G) :
    (∀ w ∈ rels, FreeGroup.lift g w = 1) ↔
      ∃ φ : _root_.PresentedGroup rels →* G, ∀ i : α, φ (of i) = g i := by
  refine ⟨fun h ↦ ⟨toGroup h, fun _ ↦ toGroup.of h⟩, ?_⟩
  rintro ⟨φ, hφ⟩ w hw
  have hfg : g = fun i ↦ φ (of i) := funext fun i ↦ (hφ i).symm
  rw [hfg]
  exact lift_of_eq_one φ hw

/-- Two relator sets $S, T \subseteq \mathrm{F}(\alpha)$ with the same normal closure cut out the
exact same valid generator tuples $g : \alpha \to G$. -/
theorem forall_mem_lift_eq_one_iff_of_normalClosure_eq {S T : Set (FreeGroup α)}
    (h : Subgroup.normalClosure S = Subgroup.normalClosure T) (g : α → G) :
    (∀ w ∈ S, FreeGroup.lift g w = 1) ↔ (∀ w ∈ T, FreeGroup.lift g w = 1) := by
  rw [forall_mem_lift_eq_one_iff_normalClosure_le_ker,
    forall_mem_lift_eq_one_iff_normalClosure_le_ker, h]

/-- For any set of relators $R \subseteq \mathrm{F}(\alpha)$ and tuple $g : \alpha \to G$, the
following are equivalent: (1) $\ell_g(w) = 1$ for every $w \in R$; (2) $R \subseteq \ker(\ell_g)$;
(3) the normal closure of $R$ is contained in $\ker(\ell_g)$; (4) $g$ extends to a group
homomorphism $\mathrm{Pres}(R) \to^* G$ on the canonical generators. -/
theorem forall_mem_lift_eq_one_tfae (rels : Set (FreeGroup α)) (g : α → G) :
    List.TFAE
      [∀ w ∈ rels, FreeGroup.lift g w = 1,
        rels ⊆ (FreeGroup.lift g).ker,
        Subgroup.normalClosure rels ≤ (FreeGroup.lift g).ker,
        ∃ φ : _root_.PresentedGroup rels →* G, ∀ i : α, φ (of i) = g i] := by
  tfae_have 1 ↔ 2 := forall_mem_lift_eq_one_iff_subset_ker rels g
  tfae_have 1 ↔ 3 := forall_mem_lift_eq_one_iff_normalClosure_le_ker rels g
  tfae_have 1 ↔ 4 := forall_mem_lift_eq_one_iff_exists_hom rels g
  tfae_finish

/-- A generator tuple $g : \alpha \to G$ maps to $1$ under `PaperLib.PresentedGroup.wordEvalMap` of
$r : \beta \to \mathrm{F}(\alpha)$ if and only if $\ell_g(r(j)) = 1$ for every $j \in \beta$. -/
theorem wordEvalMap_eq_one_iff (r : β → FreeGroup α) (g : α → G) :
    wordEvalMap r g = 1 ↔ ∀ j : β, FreeGroup.lift g (r j) = 1 := by
  simp [funext_iff]

/-- A generator tuple $g : \alpha \to G$ maps to $1$ under `PaperLib.PresentedGroup.wordEvalMap` of
$r : \beta \to \mathrm{F}(\alpha)$ if and only if $\ell_g(w) = 1$ for every
$w \in \mathrm{range}(r)$. -/
theorem wordEvalMap_eq_one_iff_forall_mem_range (r : β → FreeGroup α) (g : α → G) :
    wordEvalMap r g = 1 ↔ ∀ w ∈ Set.range r, FreeGroup.lift g w = 1 := by
  rw [wordEvalMap_eq_one_iff, Set.forall_mem_range]

/-- A generator tuple $g : \alpha \to G$ maps to $1$ under `PaperLib.PresentedGroup.wordEvalMap` of
$r : \beta \to \mathrm{F}(\alpha)$ if and only if the normal closure of $\mathrm{range}(r)$ is
contained in $\ker(\ell_g)$. -/
theorem wordEvalMap_eq_one_iff_normalClosure_le_ker (r : β → FreeGroup α) (g : α → G) :
    wordEvalMap r g = 1 ↔ Subgroup.normalClosure (Set.range r) ≤ (FreeGroup.lift g).ker :=
  (wordEvalMap_eq_one_iff_forall_mem_range r g).trans
    (forall_mem_lift_eq_one_iff_normalClosure_le_ker (Set.range r) g)

/-- A generator tuple $g : \alpha \to G$ maps to $1$ under `PaperLib.PresentedGroup.wordEvalMap` of
$r : \beta \to \mathrm{F}(\alpha)$ if and only if $g$ extends to a group homomorphism
$\mathrm{Pres}(\mathrm{range}(r)) \to^* G$ on the canonical generators. -/
theorem wordEvalMap_eq_one_iff_exists_hom (r : β → FreeGroup α) (g : α → G) :
    wordEvalMap r g = 1 ↔
      ∃ φ : _root_.PresentedGroup (Set.range r) →* G, ∀ i : α, φ (of i) = g i :=
  (wordEvalMap_eq_one_iff_forall_mem_range r g).trans
    (forall_mem_lift_eq_one_iff_exists_hom (Set.range r) g)

/-- Two relator families whose ranges have the same normal closure in $\mathrm{F}(\alpha)$ have
identical fibers over $1$ under `PaperLib.PresentedGroup.wordEvalMap`. -/
theorem wordEvalMap_eq_one_iff_of_normalClosure_eq {γ : Type*} {r : β → FreeGroup α}
    {s : γ → FreeGroup α}
    (h : Subgroup.normalClosure (Set.range r) = Subgroup.normalClosure (Set.range s))
    (g : α → G) :
    wordEvalMap r g = 1 ↔ wordEvalMap s g = 1 := by
  rw [wordEvalMap_eq_one_iff_forall_mem_range, wordEvalMap_eq_one_iff_forall_mem_range]
  exact forall_mem_lift_eq_one_iff_of_normalClosure_eq h g

/-- For any family of relator words $r : \beta \to \mathrm{F}(\alpha)$ and tuple $g : \alpha \to G$,
the following are equivalent: (1) $\mathrm{ev}_r(g) = 1$; (2) $\ell_g(r(j)) = 1$ for all
$j \in \beta$; (3) $\ell_g(w) = 1$ for every $w \in \mathrm{range}(r)$; (4) the normal closure of
$\mathrm{range}(r)$ is contained in $\ker(\ell_g)$; (5) $g$ extends to a group homomorphism
$\mathrm{Pres}(\mathrm{range}(r)) \to^* G$ on the canonical generators. -/
theorem wordEvalMap_eq_one_tfae (r : β → FreeGroup α) (g : α → G) :
    List.TFAE
      [wordEvalMap r g = 1,
        ∀ j : β, FreeGroup.lift g (r j) = 1,
        ∀ w ∈ Set.range r, FreeGroup.lift g w = 1,
        Subgroup.normalClosure (Set.range r) ≤ (FreeGroup.lift g).ker,
        ∃ φ : _root_.PresentedGroup (Set.range r) →* G, ∀ i : α, φ (of i) = g i] := by
  tfae_have 1 ↔ 2 := wordEvalMap_eq_one_iff r g
  tfae_have 1 ↔ 3 := wordEvalMap_eq_one_iff_forall_mem_range r g
  tfae_have 1 ↔ 4 := wordEvalMap_eq_one_iff_normalClosure_le_ker r g
  tfae_have 1 ↔ 5 := wordEvalMap_eq_one_iff_exists_hom r g
  tfae_finish

end WordEvalMap

section HomEquiv

variable {α β G : Type*} [Group G]

/-- The canonical isomorphism `PresentedGroup.equivOfNormalClosureEq` preserves every canonical
generator `PresentedGroup.of i`. -/
@[grind =]
theorem equivOfNormalClosureEq_of_word_evaluation {S T : Set (FreeGroup α)}
    (h : Subgroup.normalClosure S = Subgroup.normalClosure T) (i : α) :
    equivOfNormalClosureEq h (of i) = of i :=
  equivOfNormalClosureEq_mk h (FreeGroup.of i)

/-- The inverse of `PresentedGroup.equivOfNormalClosureEq` preserves every canonical generator
`PresentedGroup.of i`. -/
@[grind =]
theorem equivOfNormalClosureEq_symm_of_word_evaluation {S T : Set (FreeGroup α)}
    (h : Subgroup.normalClosure S = Subgroup.normalClosure T) (i : α) :
    (equivOfNormalClosureEq h).symm (of i) = of i :=
  equivOfNormalClosureEq_symm_mk h (FreeGroup.of i)

/-- For any set of relators $R \subseteq \mathrm{F}(\alpha)$ and group $G$, evaluating a group
homomorphism $\varphi : \mathrm{Pres}(R) \to^* G$ on the canonical generators $\iota_R(i)$
($i \in \alpha$) defines a canonical bijection onto the subtype of generator tuples
$g : \alpha \to G$ whose free-group lift annihilates every word in $R$. -/
def homEquiv (rels : Set (FreeGroup α)) :
    (_root_.PresentedGroup rels →* G) ≃ {g : α → G // ∀ w ∈ rels, FreeGroup.lift g w = 1} where
  toFun φ := ⟨fun i ↦ φ (of i), fun _ hw ↦ lift_of_eq_one φ hw⟩
  invFun g := toGroup g.property
  left_inv _ := ext fun _ ↦ toGroup.of _
  right_inv g := Subtype.ext <| funext fun _ ↦ toGroup.of g.property

/-- Underlying generator tuple of the image of $\varphi : \mathrm{Pres}(R) \to^* G$ under
`PaperLib.PresentedGroup.homEquiv`. -/
theorem homEquiv_apply_coe (rels : Set (FreeGroup α)) (φ : _root_.PresentedGroup rels →* G) :
    (homEquiv rels φ : α → G) = fun i ↦ φ (of i) := by
  rfl

/-- Evaluating the generator tuple associated to $\varphi : \mathrm{Pres}(R) \to^* G$ at
$i \in \alpha$ returns $\varphi(\iota_R(i))$. -/
@[simp, grind =]
theorem homEquiv_apply (rels : Set (FreeGroup α)) (φ : _root_.PresentedGroup rels →* G) (i : α) :
    (homEquiv rels φ : α → G) i = φ (of i) := by
  rfl

/-- The inverse of `PaperLib.PresentedGroup.homEquiv` sends a valid generator tuple $g$ to the
canonical quotient extension `PresentedGroup.toGroup g.2`. -/
theorem homEquiv_symm_apply (rels : Set (FreeGroup α))
    (g : {g : α → G // ∀ w ∈ rels, FreeGroup.lift g w = 1}) :
    (homEquiv rels).symm g = toGroup g.property := by
  rfl

/-- Evaluating the inverse of `PaperLib.PresentedGroup.homEquiv` on a canonical generator
$\iota_R(i)$ recovers $g(i)$. -/
@[simp, grind =]
theorem homEquiv_symm_apply_of (rels : Set (FreeGroup α))
    (g : {g : α → G // ∀ w ∈ rels, FreeGroup.lift g w = 1}) (i : α) :
    (homEquiv rels).symm g (of i) = g.val i := by
  rw [homEquiv_symm_apply, toGroup.of]

/-- Evaluating the inverse of `PaperLib.PresentedGroup.homEquiv` on the quotient class $\pi_R(w)$
of a word $w \in \mathrm{F}(\alpha)$ equals $\ell_g(w)$. -/
@[simp, grind =]
theorem homEquiv_symm_apply_mk (rels : Set (FreeGroup α))
    (g : {g : α → G // ∀ w ∈ rels, FreeGroup.lift g w = 1}) (w : FreeGroup α) :
    (homEquiv rels).symm g (mk rels w) = FreeGroup.lift g.val w := by
  rw [homEquiv_symm_apply, toGroup_mk]

/-- `PaperLib.PresentedGroup.homEquiv` sends the trivial homomorphism $1 : \mathrm{Pres}(R) \to^*
G$ to the trivial generator tuple $1 : \alpha \to G$. -/
@[simp, grind =]
theorem homEquiv_one (rels : Set (FreeGroup α)) :
    homEquiv rels (1 : _root_.PresentedGroup rels →* G) =
      ⟨1, fun _ hw ↦ lift_of_eq_one (1 : _root_.PresentedGroup rels →* G) hw⟩ := by
  ext i
  simp

/-- The inverse of `PaperLib.PresentedGroup.homEquiv` sends a valid tuple with underlying map
$1 : \alpha \to G$ to the trivial homomorphism $1 : \mathrm{Pres}(R) \to^* G$. -/
@[simp, grind =]
theorem homEquiv_symm_one (rels : Set (FreeGroup α))
    (h : ∀ w ∈ rels, FreeGroup.lift (1 : α → G) w = 1) :
    (homEquiv rels).symm ⟨1, h⟩ = 1 := by
  ext i
  simp

/-- Naturality of `PaperLib.PresentedGroup.homEquiv` under postcomposition with a group homomorphism
$\psi : G \to^* H$. -/
@[simp, grind =]
theorem homEquiv_comp_hom {H : Type*} [Group H] (rels : Set (FreeGroup α)) (ψ : G →* H)
    (φ : _root_.PresentedGroup rels →* G) :
    (homEquiv rels (ψ.comp φ) : α → H) = ψ ∘ (homEquiv rels φ : α → G) := by
  rfl

/-- Postcomposing the inverse of `PaperLib.PresentedGroup.homEquiv` with $\psi : G \to^* H$ yields
the homomorphism induced by the pushed-forward tuple $\psi \circ g$. -/
theorem comp_homEquiv_symm {H : Type*} [Group H] (rels : Set (FreeGroup α)) (ψ : G →* H)
    (g : {g : α → G // ∀ w ∈ rels, FreeGroup.lift g w = 1}) :
    ψ.comp ((homEquiv rels).symm g) =
      (homEquiv rels).symm
        ⟨ψ ∘ g.val, (forall_mem_lift_eq_one_iff_exists_hom rels (ψ ∘ g.val)).mpr
          ⟨ψ.comp ((homEquiv rels).symm g),
            fun i ↦ congrArg ψ (homEquiv_symm_apply_of rels g i)⟩⟩ := by
  ext i
  simp

/-- Applying `PaperLib.PresentedGroup.homEquiv` to `PresentedGroup.equivOfNormalClosureEq`
recovers the canonical generator tuple `PresentedGroup.of`. -/
@[simp, grind =]
theorem homEquiv_equivOfNormalClosureEq {S T : Set (FreeGroup α)}
    (h : Subgroup.normalClosure S = Subgroup.normalClosure T) :
    (homEquiv S (equivOfNormalClosureEq h : _root_.PresentedGroup S →* _root_.PresentedGroup T) :
      α → _root_.PresentedGroup T) = of := by
  ext i
  simp

/-- Precomposing a homomorphism $\varphi : \mathrm{Pres}(T) \to^* G$ with
`PresentedGroup.equivOfNormalClosureEq` preserves the underlying generator tuple under
`PaperLib.PresentedGroup.homEquiv`. -/
@[grind =]
theorem homEquiv_comp_equivOfNormalClosureEq {S T : Set (FreeGroup α)}
    (h : Subgroup.normalClosure S = Subgroup.normalClosure T) (φ : _root_.PresentedGroup T →* G) :
    (homEquiv S (φ.comp (equivOfNormalClosureEq h).toMonoidHom) : α → G) =
      (homEquiv T φ : α → G) := by
  ext i
  simp

/-- For any family of relator words $r : \beta \to \mathrm{F}(\alpha)$ and group $G$, evaluating a
homomorphism $\varphi : \mathrm{Pres}(\mathrm{range}(r)) \to^* G$ on the canonical generators
defines a canonical bijection onto the fiber $\{g : \alpha \to G \mid \mathrm{ev}_r(g) = 1\}$. -/
def homEquivWordEvalFiber (r : β → FreeGroup α) :
    (_root_.PresentedGroup (Set.range r) →* G) ≃ {g : α → G // wordEvalMap r g = 1} :=
  (homEquiv (Set.range r)).trans
    (Equiv.subtypeEquivRight fun g ↦ (wordEvalMap_eq_one_iff_forall_mem_range r g).symm)

/-- Underlying generator tuple of the image of $\varphi : \mathrm{Pres}(\mathrm{range}(r)) \to^* G$
under `PaperLib.PresentedGroup.homEquivWordEvalFiber`. -/
theorem homEquivWordEvalFiber_apply_coe (r : β → FreeGroup α)
    (φ : _root_.PresentedGroup (Set.range r) →* G) :
    (homEquivWordEvalFiber r φ : α → G) = fun i ↦ φ (of i) :=
  homEquiv_apply_coe (Set.range r) φ

/-- Evaluating `PaperLib.PresentedGroup.homEquivWordEvalFiber` at a generator index $i \in \alpha$
returns $\varphi(\iota_{\mathrm{range}(r)}(i))$. -/
@[simp, grind =]
theorem homEquivWordEvalFiber_apply (r : β → FreeGroup α)
    (φ : _root_.PresentedGroup (Set.range r) →* G) (i : α) :
    (homEquivWordEvalFiber r φ : α → G) i = φ (of i) := by
  rfl

/-- The inverse of `PaperLib.PresentedGroup.homEquivWordEvalFiber` agrees with
`PresentedGroup.toGroup` on the range of $r$. -/
theorem homEquivWordEvalFiber_symm_apply (r : β → FreeGroup α)
    (g : {g : α → G // wordEvalMap r g = 1}) :
    (homEquivWordEvalFiber r).symm g =
      toGroup ((wordEvalMap_eq_one_iff_forall_mem_range r g.val).mp g.property) :=
  homEquiv_symm_apply (Set.range r)
    ⟨g.val, (wordEvalMap_eq_one_iff_forall_mem_range r g.val).mp g.property⟩

/-- Evaluating the inverse of `PaperLib.PresentedGroup.homEquivWordEvalFiber` on a canonical
generator $\iota_{\mathrm{range}(r)}(i)$ recovers $g(i)$. -/
@[simp, grind =]
theorem homEquivWordEvalFiber_symm_apply_of (r : β → FreeGroup α)
    (g : {g : α → G // wordEvalMap r g = 1}) (i : α) :
    (homEquivWordEvalFiber r).symm g (of i) = g.val i := by
  rw [homEquivWordEvalFiber_symm_apply, toGroup.of]

/-- Evaluating the inverse of `PaperLib.PresentedGroup.homEquivWordEvalFiber` on the quotient
class of a word $w \in \mathrm{F}(\alpha)$ equals $\ell_g(w)$. -/
@[simp, grind =]
theorem homEquivWordEvalFiber_symm_apply_mk (r : β → FreeGroup α)
    (g : {g : α → G // wordEvalMap r g = 1}) (w : FreeGroup α) :
    (homEquivWordEvalFiber r).symm g (mk (Set.range r) w) = FreeGroup.lift g.val w :=
  homEquiv_symm_apply_mk (Set.range r)
    ⟨g.val, (wordEvalMap_eq_one_iff_forall_mem_range r g.val).mp g.property⟩ w

/-- `PaperLib.PresentedGroup.homEquivWordEvalFiber` sends the trivial homomorphism
$1 : \mathrm{Pres}(\mathrm{range}(r)) \to^* G$ to the trivial tuple $1$ in the fiber over $1$. -/
@[simp, grind =]
theorem homEquivWordEvalFiber_one (r : β → FreeGroup α) :
    homEquivWordEvalFiber r (1 : _root_.PresentedGroup (Set.range r) →* G) =
      ⟨1, wordEvalMap_one r⟩ := by
  ext i
  simp

/-- The inverse of `PaperLib.PresentedGroup.homEquivWordEvalFiber` sends the trivial tuple $1$ in
the fiber over $1$ to the trivial homomorphism $1 : \mathrm{Pres}(\mathrm{range}(r)) \to^* G$. -/
@[simp, grind =]
theorem homEquivWordEvalFiber_symm_one (r : β → FreeGroup α) :
    (homEquivWordEvalFiber r).symm ⟨(1 : α → G), wordEvalMap_one r⟩ = 1 := by
  ext i
  simp

/-- Naturality of `PaperLib.PresentedGroup.homEquivWordEvalFiber` under postcomposition with a group
homomorphism $\psi : G \to^* H$. -/
@[simp, grind =]
theorem homEquivWordEvalFiber_comp_hom {H : Type*} [Group H] (r : β → FreeGroup α) (ψ : G →* H)
    (φ : _root_.PresentedGroup (Set.range r) →* G) :
    homEquivWordEvalFiber r (ψ.comp φ) =
      ⟨ψ ∘ (homEquivWordEvalFiber r φ : α → G),
        wordEvalMap_comp_hom_eq_one ψ (homEquivWordEvalFiber r φ).property⟩ := by
  ext i
  simp

/-- Postcomposing the inverse of `PaperLib.PresentedGroup.homEquivWordEvalFiber` with $\psi : G
\to^* H$ equals the inverse applied to the pushed-forward fiber element $\psi \circ g$. -/
theorem comp_homEquivWordEvalFiber_symm {H : Type*} [Group H] (r : β → FreeGroup α) (ψ : G →* H)
    (g : {g : α → G // wordEvalMap r g = 1}) :
    ψ.comp ((homEquivWordEvalFiber r).symm g) =
      (homEquivWordEvalFiber r).symm ⟨ψ ∘ g.val, wordEvalMap_comp_hom_eq_one ψ g.property⟩ := by
  ext i
  simp

/-- Canonical bijection between homomorphisms $\mathrm{Pres}(\mathrm{range}(r)) \to^* G$ and the
preimage $\mathrm{ev}_r^{-1}(\{1\}) \subseteq (\alpha \to G)$. -/
def homEquivWordEvalPreimage (r : β → FreeGroup α) :
    (_root_.PresentedGroup (Set.range r) →* G) ≃ (wordEvalMap r ⁻¹' {(1 : β → G)}) :=
  (homEquivWordEvalFiber r).trans
    (Equiv.subtypeEquivRight fun _ ↦ Set.mem_singleton_iff.symm)

/-- Underlying generator tuple of the image of $\varphi : \mathrm{Pres}(\mathrm{range}(r)) \to^* G$
under `PaperLib.PresentedGroup.homEquivWordEvalPreimage`. -/
theorem homEquivWordEvalPreimage_apply_coe (r : β → FreeGroup α)
    (φ : _root_.PresentedGroup (Set.range r) →* G) :
    (homEquivWordEvalPreimage r φ : α → G) = fun i ↦ φ (of i) :=
  homEquivWordEvalFiber_apply_coe r φ

/-- Evaluating `PaperLib.PresentedGroup.homEquivWordEvalPreimage` at a generator index $i \in
\alpha$ returns $\varphi(\iota_{\mathrm{range}(r)}(i))$. -/
@[simp, grind =]
theorem homEquivWordEvalPreimage_apply (r : β → FreeGroup α)
    (φ : _root_.PresentedGroup (Set.range r) →* G) (i : α) :
    (homEquivWordEvalPreimage r φ : α → G) i = φ (of i) := by
  rfl

/-- The inverse of `PaperLib.PresentedGroup.homEquivWordEvalPreimage` agrees with the inverse of
`PaperLib.PresentedGroup.homEquivWordEvalFiber` on the corresponding fiber element. -/
theorem homEquivWordEvalPreimage_symm_apply (r : β → FreeGroup α)
    (g : wordEvalMap r ⁻¹' {(1 : β → G)}) :
    (homEquivWordEvalPreimage r).symm g =
      (homEquivWordEvalFiber r).symm ⟨g.val, Set.mem_singleton_iff.mp g.property⟩ := by
  rfl

/-- Evaluating the inverse of `PaperLib.PresentedGroup.homEquivWordEvalPreimage` on a canonical
generator $\iota_{\mathrm{range}(r)}(i)$ recovers $g(i)$. -/
@[simp, grind =]
theorem homEquivWordEvalPreimage_symm_apply_of (r : β → FreeGroup α)
    (g : wordEvalMap r ⁻¹' {(1 : β → G)}) (i : α) :
    (homEquivWordEvalPreimage r).symm g (of i) = g.val i :=
  homEquivWordEvalFiber_symm_apply_of r ⟨g.val, g.property⟩ i

/-- Evaluating the inverse of `PaperLib.PresentedGroup.homEquivWordEvalPreimage` on the quotient
class of a word $w \in \mathrm{F}(\alpha)$ equals $\ell_g(w)$. -/
@[simp, grind =]
theorem homEquivWordEvalPreimage_symm_apply_mk (r : β → FreeGroup α)
    (g : wordEvalMap r ⁻¹' {(1 : β → G)}) (w : FreeGroup α) :
    (homEquivWordEvalPreimage r).symm g (mk (Set.range r) w) = FreeGroup.lift g.val w :=
  homEquivWordEvalFiber_symm_apply_mk r ⟨g.val, g.property⟩ w

/-- `PaperLib.PresentedGroup.homEquivWordEvalPreimage` sends the trivial homomorphism
$1 : \mathrm{Pres}(\mathrm{range}(r)) \to^* G$ to the trivial tuple $1$ in
$\mathrm{ev}_r^{-1}(\{1\})$. -/
@[simp, grind =]
theorem homEquivWordEvalPreimage_one (r : β → FreeGroup α) :
    homEquivWordEvalPreimage r (1 : _root_.PresentedGroup (Set.range r) →* G) =
      ⟨1, Set.mem_singleton_iff.mpr (wordEvalMap_one r)⟩ := by
  ext i
  simp

/-- The inverse of `PaperLib.PresentedGroup.homEquivWordEvalPreimage` sends the trivial tuple $1$ in
$\mathrm{ev}_r^{-1}(\{1\})$ to the trivial homomorphism
$1 : \mathrm{Pres}(\mathrm{range}(r)) \to^* G$. -/
@[simp, grind =]
theorem homEquivWordEvalPreimage_symm_one (r : β → FreeGroup α) :
    (homEquivWordEvalPreimage r).symm
      ⟨(1 : α → G), Set.mem_singleton_iff.mpr (wordEvalMap_one r)⟩ = 1 := by
  ext i
  simp

/-- Naturality of `PaperLib.PresentedGroup.homEquivWordEvalPreimage` under postcomposition with a
group homomorphism $\psi : G \to^* H$. -/
@[simp, grind =]
theorem homEquivWordEvalPreimage_comp_hom {H : Type*} [Group H] (r : β → FreeGroup α)
    (ψ : G →* H) (φ : _root_.PresentedGroup (Set.range r) →* G) :
    homEquivWordEvalPreimage r (ψ.comp φ) =
      ⟨ψ ∘ (homEquivWordEvalPreimage r φ : α → G),
        Set.mem_singleton_iff.mpr
          (wordEvalMap_comp_hom_eq_one ψ
            (Set.mem_singleton_iff.mp (homEquivWordEvalPreimage r φ).property))⟩ := by
  ext i
  simp

/-- Postcomposing the inverse of `PaperLib.PresentedGroup.homEquivWordEvalPreimage` with $\psi : G
\to^* H$ equals the inverse applied to the pushed-forward preimage element $\psi \circ g$. -/
theorem comp_homEquivWordEvalPreimage_symm {H : Type*} [Group H] (r : β → FreeGroup α)
    (ψ : G →* H) (g : wordEvalMap r ⁻¹' {(1 : β → G)}) :
    ψ.comp ((homEquivWordEvalPreimage r).symm g) =
      (homEquivWordEvalPreimage r).symm
        ⟨ψ ∘ g.val, Set.mem_singleton_iff.mpr
          (wordEvalMap_comp_hom_eq_one ψ (Set.mem_singleton_iff.mp g.property))⟩ := by
  ext i
  simp

end HomEquiv

section CommGroupTarget

variable {α β A : Type*} [CommGroup A]

/-- When the target group $A$ is commutative, `PaperLib.PresentedGroup.wordEvalMap` of
$r : \beta \to \mathrm{F}(\alpha)$ preserves pointwise multiplication of generator tuples. -/
theorem wordEvalMap_mul (r : β → FreeGroup α) (g₁ g₂ : α → A) :
    wordEvalMap r (g₁ * g₂) = wordEvalMap r g₁ * wordEvalMap r g₂ := by
  have hmul : FreeGroup.lift (g₁ * g₂) = FreeGroup.lift g₁ * FreeGroup.lift g₂ := by
    ext i
    simp
  ext j
  simp [hmul]

variable (A) in
/-- For a commutative group $A$ and a family of relator words $r : \beta \to \mathrm{F}(\alpha)$,
the word evaluation map bundled as a group homomorphism $(\alpha \to A) \to^* (\beta \to A)$ between
pointwise product groups. -/
def wordEvalMonoidHom (r : β → FreeGroup α) :
    (α → A) →* (β → A) where
  toFun := wordEvalMap r
  map_one' := wordEvalMap_one r
  map_mul' := wordEvalMap_mul r

/-- Definitional unfolding of the underlying function of
`PaperLib.PresentedGroup.wordEvalMonoidHom`. -/
theorem wordEvalMonoidHom_def (r : β → FreeGroup α) :
    ⇑(wordEvalMonoidHom A r) = wordEvalMap r := by
  rfl

/-- Applying `PaperLib.PresentedGroup.wordEvalMonoidHom` agrees with
`PaperLib.PresentedGroup.wordEvalMap`. -/
@[simp, grind =]
theorem wordEvalMonoidHom_apply (r : β → FreeGroup α) (g : α → A) :
    wordEvalMonoidHom A r g = wordEvalMap r g := by
  rfl

/-- Membership in the kernel of `PaperLib.PresentedGroup.wordEvalMonoidHom` into a commutative
group $A$ is equivalent to vanishing under `PaperLib.PresentedGroup.wordEvalMap`. -/
@[grind =]
theorem mem_wordEvalMonoidHom_ker (r : β → FreeGroup α) (g : α → A) :
    g ∈ (wordEvalMonoidHom A r).ker ↔ wordEvalMap r g = 1 :=
  MonoidHom.mem_ker

/-- For a commutative group $A$ and a family of relator words $r : \beta \to \mathrm{F}(\alpha)$,
generator evaluation defines a canonical group isomorphism between
$\mathrm{Pres}(\mathrm{range}(r)) \to^* A$ and the kernel subgroup of
`PaperLib.PresentedGroup.wordEvalMonoidHom`. -/
def homMulEquivKer (r : β → FreeGroup α) :
    (_root_.PresentedGroup (Set.range r) →* A) ≃* (wordEvalMonoidHom A r).ker :=
  { (homEquivWordEvalFiber r).trans
      (Equiv.subtypeEquivRight fun g ↦ (mem_wordEvalMonoidHom_ker r g).symm) with
    map_mul' := fun _ _ ↦ rfl }

/-- Underlying generator tuple of the image of $\varphi : \mathrm{Pres}(\mathrm{range}(r)) \to^* A$
under `PaperLib.PresentedGroup.homMulEquivKer`. -/
@[grind =]
theorem homMulEquivKer_apply_coe (r : β → FreeGroup α)
    (φ : _root_.PresentedGroup (Set.range r) →* A) :
    (homMulEquivKer r φ : α → A) = fun i ↦ φ (of i) :=
  homEquivWordEvalFiber_apply_coe r φ

/-- Evaluating `PaperLib.PresentedGroup.homMulEquivKer` at a generator index $i \in \alpha$ returns
$\varphi(\iota_{\mathrm{range}(r)}(i))$. -/
@[simp, grind =]
theorem homMulEquivKer_apply (r : β → FreeGroup α)
    (φ : _root_.PresentedGroup (Set.range r) →* A) (i : α) :
    (homMulEquivKer r φ : α → A) i = φ (of i) := by
  rfl

/-- The inverse of `PaperLib.PresentedGroup.homMulEquivKer` agrees with the inverse of
`PaperLib.PresentedGroup.homEquivWordEvalFiber` on the corresponding fiber element. -/
theorem homMulEquivKer_symm_apply (r : β → FreeGroup α)
    (g : (wordEvalMonoidHom A r).ker) :
    (homMulEquivKer r).symm g =
      (homEquivWordEvalFiber r).symm ⟨g.val,
        (mem_wordEvalMonoidHom_ker r g.val).mp g.property⟩ := by
  rfl

/-- Evaluating the inverse of `PaperLib.PresentedGroup.homMulEquivKer` on a canonical generator
$\iota_{\mathrm{range}(r)}(i)$ recovers $g(i)$. -/
@[simp, grind =]
theorem homMulEquivKer_symm_apply_of (r : β → FreeGroup α)
    (g : (wordEvalMonoidHom A r).ker) (i : α) :
    (homMulEquivKer r).symm g (of i) = g.val i :=
  homEquivWordEvalFiber_symm_apply_of r ⟨g.val, (mem_wordEvalMonoidHom_ker r g.val).mp g.property⟩ i

/-- Evaluating the inverse of `PaperLib.PresentedGroup.homMulEquivKer` on the quotient class of a
word $w \in \mathrm{F}(\alpha)$ equals $\ell_g(w)$. -/
@[simp, grind =]
theorem homMulEquivKer_symm_apply_mk (r : β → FreeGroup α)
    (g : (wordEvalMonoidHom A r).ker) (w : FreeGroup α) :
    (homMulEquivKer r).symm g (mk (Set.range r) w) = FreeGroup.lift g.val w :=
  homEquivWordEvalFiber_symm_apply_mk r ⟨g.val, (mem_wordEvalMonoidHom_ker r g.val).mp g.property⟩ w

end CommGroupTarget

section CommutatorFamily

/-- For any generator index type $\alpha$, the pairwise commutator family sends each pair
$(i, j) \in \alpha \times \alpha$ to the commutator word
$\eta(i)\,\eta(j)\,\eta(i)^{-1}\,\eta(j)^{-1} \in \mathrm{F}(\alpha)$. -/
def commutatorFamily (α : Type*) : α × α → FreeGroup α :=
  fun p ↦ FreeGroup.of p.1 * FreeGroup.of p.2 * (FreeGroup.of p.1)⁻¹ * (FreeGroup.of p.2)⁻¹

/-- Definitional unfolding of `PaperLib.PresentedGroup.commutatorFamily`. -/
theorem commutatorFamily_def (α : Type*) :
    commutatorFamily α =
      fun p ↦
        FreeGroup.of p.1 * FreeGroup.of p.2 * (FreeGroup.of p.1)⁻¹ * (FreeGroup.of p.2)⁻¹ := by
  rfl

/-- Evaluation of `PaperLib.PresentedGroup.commutatorFamily` at a pair
$(i, j) \in \alpha \times \alpha$. -/
@[simp, grind =]
theorem commutatorFamily_apply {α : Type*} (p : α × α) :
    commutatorFamily α p =
      FreeGroup.of p.1 * FreeGroup.of p.2 * (FreeGroup.of p.1)⁻¹ * (FreeGroup.of p.2)⁻¹ := by
  rfl

/-- A generator tuple $g : \alpha \to G$ lies in the fiber over $1$ of
`PaperLib.PresentedGroup.commutatorFamily` if and only if $g(i)$ and $g(j)$ commute in $G$ for all
$i, j \in \alpha$. -/
theorem wordEvalMap_commutatorFamily_eq_one_iff {α G : Type*} [Group G] (g : α → G) :
    wordEvalMap (commutatorFamily α) g = 1 ↔ ∀ i j : α, Commute (g i) (g j) := by
  rw [wordEvalMap_eq_one_iff, Prod.forall]
  refine forall₂_congr fun i j ↦ ?_
  simp only [commutatorFamily_apply, map_mul, map_inv, FreeGroup.lift_apply_of, Commute,
    SemiconjBy]
  rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul]

/-- Every generator tuple $g : \alpha \to A$ valued in a commutative group $A$ annihilates the
pairwise commutator relator family under `PaperLib.PresentedGroup.wordEvalMap`. -/
@[simp, grind =]
theorem wordEvalMap_commutatorFamily_eq_one {α A : Type*} [CommGroup A] (g : α → A) :
    wordEvalMap (commutatorFamily α) g = 1 :=
  (wordEvalMap_commutatorFamily_eq_one_iff g).mpr fun i j ↦ Commute.all (g i) (g j)

/-- For any generator index type $\alpha$ and commutative group $A$, evaluating homomorphisms on
the canonical generators defines a canonical group isomorphism between
$\mathrm{Pres}(\mathrm{range}(c_\alpha)) \to^* A$ and the full product group $\alpha \to A$. -/
def homCommutatorFamilyMulEquiv (α : Type*) {A : Type*} [CommGroup A] :
    (_root_.PresentedGroup (Set.range (commutatorFamily α)) →* A) ≃* (α → A) where
  toFun φ i := φ (of i)
  invFun g := (homEquivWordEvalFiber (commutatorFamily α)).symm
    ⟨g, wordEvalMap_commutatorFamily_eq_one g⟩
  left_inv φ := (homEquivWordEvalFiber (commutatorFamily α)).symm_apply_apply φ
  right_inv g := congrArg Subtype.val
    ((homEquivWordEvalFiber (commutatorFamily α)).apply_symm_apply
      ⟨g, wordEvalMap_commutatorFamily_eq_one g⟩)
  map_mul' _ _ := rfl

/-- Definitional unfolding of the forward map of
`PaperLib.PresentedGroup.homCommutatorFamilyMulEquiv`. -/
theorem homCommutatorFamilyMulEquiv_def (α : Type*) {A : Type*} [CommGroup A] :
    ⇑(homCommutatorFamilyMulEquiv α (A := A)) = fun φ i ↦ φ (of i) := by
  rfl

/-- Evaluating `PaperLib.PresentedGroup.homCommutatorFamilyMulEquiv` at $i \in \alpha$ returns
$\varphi(\iota_{\mathrm{range}(c_\alpha)}(i))$. -/
@[simp, grind =]
theorem homCommutatorFamilyMulEquiv_apply {α A : Type*} [CommGroup A]
    (φ : _root_.PresentedGroup (Set.range (commutatorFamily α)) →* A) (i : α) :
    homCommutatorFamilyMulEquiv α φ i = φ (of i) := by
  rfl

/-- The inverse of `PaperLib.PresentedGroup.homCommutatorFamilyMulEquiv` sends a tuple $g : \alpha
\to A$ to the universal extension via `PaperLib.PresentedGroup.homEquivWordEvalFiber`. -/
theorem homCommutatorFamilyMulEquiv_symm_apply {α A : Type*} [CommGroup A] (g : α → A) :
    (homCommutatorFamilyMulEquiv α).symm g =
      (homEquivWordEvalFiber (commutatorFamily α)).symm
        ⟨g, wordEvalMap_commutatorFamily_eq_one g⟩ := by
  rfl

/-- Evaluating the inverse of `PaperLib.PresentedGroup.homCommutatorFamilyMulEquiv` on a canonical
generator $\iota_{\mathrm{range}(c_\alpha)}(i)$ recovers $g(i)$. -/
@[simp, grind =]
theorem homCommutatorFamilyMulEquiv_symm_apply_of {α A : Type*} [CommGroup A]
    (g : α → A) (i : α) :
    (homCommutatorFamilyMulEquiv α).symm g (of i) = g i :=
  homEquivWordEvalFiber_symm_apply_of (commutatorFamily α)
    ⟨g, wordEvalMap_commutatorFamily_eq_one g⟩ i

/-- Evaluating the inverse of `PaperLib.PresentedGroup.homCommutatorFamilyMulEquiv` on the
quotient class of a word $w \in \mathrm{F}(\alpha)$ equals $\ell_g(w)$. -/
@[simp, grind =]
theorem homCommutatorFamilyMulEquiv_symm_apply_mk {α A : Type*} [CommGroup A]
    (g : α → A) (w : FreeGroup α) :
    (homCommutatorFamilyMulEquiv α).symm g (mk (Set.range (commutatorFamily α)) w) =
      FreeGroup.lift g w :=
  homEquivWordEvalFiber_symm_apply_mk (commutatorFamily α)
    ⟨g, wordEvalMap_commutatorFamily_eq_one g⟩ w

/-- In the non-abelian symmetric group $\mathrm{Perm}(\mathrm{Fin}\,3)$, there exists a nontrivial
two-generator tuple $g \neq 1$ lying in the fiber over $1$ of
`PaperLib.PresentedGroup.commutatorFamily`. -/
theorem exists_ne_one_wordEvalMap_commutatorFamily_eq_one :
    ∃ g : {g : Fin 2 → Equiv.Perm (Fin 3) // wordEvalMap (commutatorFamily (Fin 2)) g = 1},
      (g : Fin 2 → Equiv.Perm (Fin 3)) ≠ 1 := by
  refine ⟨⟨fun _ ↦ Equiv.swap 0 1, ?_⟩, ?_⟩
  · rw [wordEvalMap_commutatorFamily_eq_one_iff]
    intro _ _
    exact Commute.refl _
  · intro h
    have h0 : (Equiv.swap (0 : Fin 3) 1) 0 = (1 : Equiv.Perm (Fin 3)) 0 :=
      DFunLike.congr_fun (congrFun h 0) 0
    have hne : (Equiv.swap (0 : Fin 3) 1) 0 ≠ (1 : Equiv.Perm (Fin 3)) 0 := by decide
    exact hne h0

/-- There exists a nontrivial group homomorphism from the two-generator group presented by
`PaperLib.PresentedGroup.commutatorFamily` into the non-abelian symmetric group
$\mathrm{Perm}(\mathrm{Fin}\,3)$. -/
theorem exists_ne_one_hom_commutatorFamily_perm_fin_three :
    ∃ φ : _root_.PresentedGroup (Set.range (commutatorFamily (Fin 2))) →* Equiv.Perm (Fin 3), φ ≠
      1 := by
  obtain ⟨g, hg⟩ := exists_ne_one_wordEvalMap_commutatorFamily_eq_one
  refine ⟨(homEquivWordEvalFiber (commutatorFamily (Fin 2))).symm g, ?_⟩
  intro hφ
  apply hg
  have h1 := congrArg (homEquivWordEvalFiber (commutatorFamily (Fin 2))) hφ
  rw [Equiv.apply_symm_apply, homEquivWordEvalFiber_one] at h1
  exact congrArg Subtype.val h1

/-- In the non-abelian symmetric group $\mathrm{Perm}(\mathrm{Fin}\,3)$, there exists a
two-generator tuple whose image under `PaperLib.PresentedGroup.wordEvalMap` of
`PaperLib.PresentedGroup.commutatorFamily` is not $1$. -/
theorem exists_wordEvalMap_commutatorFamily_ne_one :
    ∃ g : Fin 2 → Equiv.Perm (Fin 3), wordEvalMap (commutatorFamily (Fin 2)) g ≠ 1 := by
  let σ₀₁ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let σ₁₂ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  refine ⟨fun i ↦ if i = 0 then σ₀₁ else σ₁₂, ?_⟩
  rw [ne_eq, wordEvalMap_commutatorFamily_eq_one_iff]
  intro h
  have h01 : (σ₀₁ * σ₁₂) 0 = (σ₁₂ * σ₀₁) 0 := DFunLike.congr_fun (h 0 1) 0
  have hne : (σ₀₁ * σ₁₂) 0 ≠ (σ₁₂ * σ₀₁) 0 := by decide
  exact hne h01

end CommutatorFamily

end PaperLib.PresentedGroup
