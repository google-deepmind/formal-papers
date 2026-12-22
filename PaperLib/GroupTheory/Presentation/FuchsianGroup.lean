module

public import PaperLib.GroupTheory.Presentation.FuchsianSignature
public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import Mathlib.GroupTheory.IsPerfect

/-!
# Presented Cocompact Fuchsian Groups, Triangle Bridges, and Generating Vectors

This module formalizes Fuchsian generator vectors $v = (a_1, \dots, a_{g_0}; b_1, \dots, b_{g_0};
c_1, \dots, c_r)$ in a group $G$ for a cocompact Fuchsian signature
$\sigma = (g_0; [m_1, \dots, m_r])$, their functorial pushforwards and isomorphism invariance,
the finitely presented cocompact Fuchsian group `PaperLib.FuchsianSignature.CocompactGroup`
together with its universal homomorphism bijection
`PaperLib.FuchsianSignature.CocompactGroup.homEquiv`, the canonical generator-inverting group
isomorphism `PaperLib.FuchsianSignature.CocompactGroup.triangleGroupEquiv` onto
`TauCeti.TriangleGroup`, Harvey's abelian least-common-multiple divisibility criterion and
single-branch obstruction, Breuer's pairwise-coprime genus-zero perfectness and non-solvability
criteria, and explicit witnesses in $\mathbb{Z}^\times$ and $\mathrm{Perm}(\mathrm{Fin}\,5)$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.FuchsianGeneratingVector`, `PaperLib.FuchsianGeneratingVector.SatisfiesRel`,
  `PaperLib.FuchsianGeneratingVector.PreservesBranchOrders`,
  `PaperLib.FuchsianGeneratingVector.GeneratesGroup`,
  `PaperLib.FuchsianGeneratingVector.IsGeneratingVector`: Fuchsian generator vectors,
  hyperbolic/branch/long products, relation satisfaction, branch-order preservation, and group
  generation.
- `PaperLib.FuchsianGeneratingVector.map`, `PaperLib.FuchsianGeneratingVector.mapEquiv`:
  functorial pushforward along group homomorphisms and equivalence along group isomorphisms.
- `PaperLib.FuchsianSignature.CocompactGroup`, `PaperLib.FuchsianSignature.canonicalVector`,
  `PaperLib.FuchsianSignature.CocompactGroup.lift`,
  `PaperLib.FuchsianSignature.CocompactGroup.homEquiv`,
  `PaperLib.FuchsianSignature.CocompactGroup.triangleGroupEquiv`: finitely presented cocompact
  Fuchsian group, universal property, and canonical isomorphism with `TauCeti.TriangleGroup`.
- `PaperLib.FuchsianGeneratingVector.intUnitsElementaryTwoVector`,
  `PaperLib.FuchsianGeneratingVector.permFiveTwoThreeFiveSubgroup`,
  `PaperLib.FuchsianGeneratingVector.permFiveTwoThreeFiveVector`: explicit abelian and
  non-solvable perfect witnesses in $\mathbb{Z}^\times$ and $\mathrm{Perm}(\mathrm{Fin}\,5)$.

## Main results

- `PaperLib.FuchsianGeneratingVector.isGeneratingVector_mapEquiv_iff`: isomorphism invariance of
  Fuchsian generating vectors.
- `PaperLib.FuchsianSignature.CocompactGroup.instIsFinitelyPresented`: finite presentability of
  `PaperLib.FuchsianSignature.CocompactGroup`.
- `PaperLib.FuchsianGeneratingVector.orderOf_c_dvd_lcm_erase_of_commGroup`,
  `PaperLib.FuchsianGeneratingVector.branchPeriods_get_dvd_lcm_erase_of_commGroup`,
  `PaperLib.FuchsianGeneratingVector.not_exists_isGeneratingVector_of_length_eq_one`,
  `PaperLib.FuchsianGeneratingVector.isPerfect_of_orbitGenus_eq_zero_of_pairwise_coprime`,
  `PaperLib.FuchsianGeneratingVector.not_isSolvable_of_orbitGenus_eq_zero_of_coprime`: Harvey's
  abelian divisibility criteria and Breuer's pairwise-coprime genus-zero perfectness and
  non-solvability theorems.

## References

- A. M. Macbeath, *The classification of non-Euclidean plane crystallographic groups*,
  Canadian Journal of Mathematics, 1967, doi:10.4153/cjm-1967-108-5.
- H. Zieschang, E. Vogt, and H.-D. Coldewey, *Surfaces and Planar Discontinuous Groups*,
  Springer-Verlag, Berlin, 1980, doi:10.1007/bfb0089692.
- A. F. Beardon, *The Geometry of Discrete Groups*, Springer-Verlag, New York, 1983,
  doi:10.1007/978-1-4612-1146-4.
- R. C. Lyndon and P. E. Schupp, *Combinatorial Group Theory*, Springer-Verlag, Berlin, 2001,
  doi:10.1007/978-3-642-61896-3.
-/

public section

namespace PaperLib

section FuchsianGeneratingVectors

open scoped commutatorElement

/-- Fuchsian generator vector in $G$ of signature $\sigma = (g_0; [m_1, \dots, m_r])$, consisting
of hyperbolic generator tuples $a_1, \dots, a_{g_0}$ and $b_1, \dots, b_{g_0}$ together with
elliptic branch generators $c_1, \dots, c_r$ in $G$. -/
@[ext]
structure FuchsianGeneratingVector (G : Type*) (σ : FuchsianSignature) where
  /-- First hyperbolic generators $a_1, \dots, a_{g_0}$. -/
  a : Fin σ.orbitGenus → G
  /-- Second hyperbolic generators $b_1, \dots, b_{g_0}$. -/
  b : Fin σ.orbitGenus → G
  /-- Elliptic branch generators $c_1, \dots, c_r$. -/
  c : Fin σ.branchPeriods.length → G

namespace FuchsianGeneratingVector

section CarrierAPI

variable {H : Type*} {σ : FuchsianSignature}

/-- First hyperbolic generator projection of `PaperLib.FuchsianGeneratingVector.mk a b c`. -/
@[simp] lemma mk_a (a b : Fin σ.orbitGenus → H) (c : Fin σ.branchPeriods.length → H) :
    (mk a b c).a = a := rfl

/-- Second hyperbolic generator projection of `PaperLib.FuchsianGeneratingVector.mk a b c`. -/
@[simp] lemma mk_b (a b : Fin σ.orbitGenus → H) (c : Fin σ.branchPeriods.length → H) :
    (mk a b c).b = b := rfl

/-- Elliptic branch generator projection of `PaperLib.FuchsianGeneratingVector.mk a b c`. -/
@[simp] lemma mk_c (a b : Fin σ.orbitGenus → H) (c : Fin σ.branchPeriods.length → H) :
    (mk a b c).c = c := rfl

/-- For any nontrivial carrier $H$ and positive branch count $r + 1$, Fuchsian generator vectors
of signature $(0; [2, \dots, 2])$ form a nontrivial type. -/
instance instNontrivialElementaryTwo [Nontrivial H] (r : ℕ) :
    Nontrivial (FuchsianGeneratingVector H (FuchsianSignature.elementaryTwo (r + 1))) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne H
  refine ⟨⟨Fin.elim0, Fin.elim0, fun _ ↦ x⟩, ⟨Fin.elim0, Fin.elim0, fun _ ↦ y⟩, fun h ↦ hxy ?_⟩
  exact congrFun (congrArg FuchsianGeneratingVector.c h) ⟨0, by simp⟩

/-- Set $S(v) = \{a_1, \dots, a_{g_0}\} \cup \{b_1, \dots, b_{g_0}\} \cup \{c_1, \dots, c_r\}$
of all generators occurring in a Fuchsian generator vector $v$. -/
@[expose]
def generatorSet (v : FuchsianGeneratingVector H σ) : Set H :=
  Set.range v.a ∪ Set.range v.b ∪ Set.range v.c

/-- Definitional unfolding of `PaperLib.FuchsianGeneratingVector.generatorSet`. -/
lemma generatorSet_def (v : FuchsianGeneratingVector H σ) :
    v.generatorSet = Set.range v.a ∪ Set.range v.b ∪ Set.range v.c := rfl

/-- Membership characterization for `PaperLib.FuchsianGeneratingVector.generatorSet`. -/
@[grind =] lemma mem_generatorSet_iff (v : FuchsianGeneratingVector H σ) (x : H) :
    x ∈ v.generatorSet ↔ (∃ i, v.a i = x) ∨ (∃ i, v.b i = x) ∨ (∃ j, v.c j = x) := by
  simp [generatorSet_def, or_assoc]

end CarrierAPI

section GroupAPI

variable {G G' G'' : Type*} [Group G] [Group G'] [Group G''] {σ : FuchsianSignature}

/-- Ordered product $P_{\mathrm{hyp}}(v) = \prod_{i=1}^{g_0} [a_i, b_i]$ of the hyperbolic
commutators $[a_i, b_i] = a_i b_i a_i^{-1} b_i^{-1}$ of $v$. -/
@[expose]
def hyperbolicProd (v : FuchsianGeneratingVector G σ) : G :=
  (List.ofFn (fun i : Fin σ.orbitGenus ↦ ⁅v.a i, v.b i⁆)).prod

/-- Definitional unfolding of `PaperLib.FuchsianGeneratingVector.hyperbolicProd`. -/
lemma hyperbolicProd_def (v : FuchsianGeneratingVector G σ) :
    v.hyperbolicProd = (List.ofFn (fun i : Fin σ.orbitGenus ↦ ⁅v.a i, v.b i⁆)).prod := rfl

/-- Ordered product $P_{\mathrm{br}}(v) = \prod_{j=1}^r c_j$ of the elliptic branch generators. -/
@[expose]
def branchProd (v : FuchsianGeneratingVector G σ) : G := (List.ofFn v.c).prod

/-- Definitional unfolding of `PaperLib.FuchsianGeneratingVector.branchProd`. -/
lemma branchProd_def (v : FuchsianGeneratingVector G σ) : v.branchProd = (List.ofFn v.c).prod := rfl

/-- Long surface product $P_{\mathrm{long}}(v) = P_{\mathrm{hyp}}(v) P_{\mathrm{br}}(v)$ of $v$. -/
@[expose]
def longProd (v : FuchsianGeneratingVector G σ) : G := v.hyperbolicProd * v.branchProd

/-- Definitional unfolding of `PaperLib.FuchsianGeneratingVector.longProd`. -/
lemma longProd_def (v : FuchsianGeneratingVector G σ) :
    v.longProd = v.hyperbolicProd * v.branchProd := rfl

/-- Cocompact Fuchsian group relations: $c_j^{m_j} = 1$ for every $j$ and
$P_{\mathrm{long}}(v) = 1$. -/
@[expose]
def SatisfiesRel (v : FuchsianGeneratingVector G σ) : Prop :=
  (∀ j : Fin σ.branchPeriods.length, (v.c j) ^ (σ.branchPeriods.get j) = 1) ∧ v.longProd = 1

/-- Unfolding characterization of `PaperLib.FuchsianGeneratingVector.SatisfiesRel`. -/
@[grind =] theorem satisfiesRel_iff (v : FuchsianGeneratingVector G σ) :
    v.SatisfiesRel ↔ (∀ j : Fin σ.branchPeriods.length, (v.c j) ^ (σ.branchPeriods.get j) = 1) ∧
      v.longProd = 1 := Iff.rfl

/-- Branch-order preservation: $\mathrm{ord}(c_j) = m_j$ for every branch index $j$. -/
@[expose]
def PreservesBranchOrders (v : FuchsianGeneratingVector G σ) : Prop :=
  ∀ j : Fin σ.branchPeriods.length, orderOf (v.c j) = σ.branchPeriods.get j

/-- Unfolding characterization of `PaperLib.FuchsianGeneratingVector.PreservesBranchOrders`. -/
@[grind =] theorem preservesBranchOrders_iff (v : FuchsianGeneratingVector G σ) :
    v.PreservesBranchOrders ↔
      ∀ j : Fin σ.branchPeriods.length, orderOf (v.c j) = σ.branchPeriods.get j := Iff.rfl

/-- Group generation predicate: the subgroup generated by `v.generatorSet` equals $G$. -/
@[expose]
def GeneratesGroup (v : FuchsianGeneratingVector G σ) : Prop := Subgroup.closure v.generatorSet = ⊤

/-- Unfolding characterization of `PaperLib.FuchsianGeneratingVector.GeneratesGroup`. -/
@[simp, grind =] lemma generatesGroup_iff (v : FuchsianGeneratingVector G σ) :
    v.GeneratesGroup ↔ Subgroup.closure v.generatorSet = ⊤ := Iff.rfl

/-- A Fuchsian generator vector $v$ is a generating vector for $G$ of signature $\sigma$ if it
preserves branch orders, satisfies $P_{\mathrm{long}}(v) = 1$, and generates $G$. -/
@[expose]
def IsGeneratingVector (v : FuchsianGeneratingVector G σ) : Prop :=
  v.PreservesBranchOrders ∧ v.longProd = 1 ∧ v.GeneratesGroup

/-- Unfolding characterization of `PaperLib.FuchsianGeneratingVector.IsGeneratingVector`. -/
@[grind =] theorem isGeneratingVector_iff (v : FuchsianGeneratingVector G σ) :
    v.IsGeneratingVector ↔ v.PreservesBranchOrders ∧ v.longProd = 1 ∧ v.GeneratesGroup := Iff.rfl

/-- Branch-order preservation projection for
`PaperLib.FuchsianGeneratingVector.IsGeneratingVector`. -/
lemma IsGeneratingVector.preservesBranchOrders {v : FuchsianGeneratingVector G σ}
    (hv : v.IsGeneratingVector) : v.PreservesBranchOrders := hv.1

/-- Long-relation projection `v.longProd = 1` for
`PaperLib.FuchsianGeneratingVector.IsGeneratingVector`. -/
lemma IsGeneratingVector.longProd_eq_one {v : FuchsianGeneratingVector G σ}
    (hv : v.IsGeneratingVector) : v.longProd = 1 := hv.2.1

/-- Group-generation projection for `PaperLib.FuchsianGeneratingVector.IsGeneratingVector`. -/
lemma IsGeneratingVector.generatesGroup {v : FuchsianGeneratingVector G σ}
    (hv : v.IsGeneratingVector) : v.GeneratesGroup := hv.2.2

/-- Every Fuchsian generating vector satisfies the cocompact Fuchsian relations. -/
lemma IsGeneratingVector.satisfiesRel {v : FuchsianGeneratingVector G σ}
    (hv : v.IsGeneratingVector) : v.SatisfiesRel :=
  ⟨fun j ↦ by rw [← hv.preservesBranchOrders j, pow_orderOf_eq_one], hv.longProd_eq_one⟩

/-- Componentwise pushforward $f_*(v)$ of a Fuchsian generator vector along $f : G \to^* G'$. -/
@[expose]
def map (f : G →* G') (v : FuchsianGeneratingVector G σ) : FuchsianGeneratingVector G' σ :=
  ⟨fun i ↦ f (v.a i), fun i ↦ f (v.b i), fun j ↦ f (v.c j)⟩

/-- Definitional unfolding of `PaperLib.FuchsianGeneratingVector.map`. -/
lemma map_def (f : G →* G') (v : FuchsianGeneratingVector G σ) :
    v.map f = ⟨fun i ↦ f (v.a i), fun i ↦ f (v.b i), fun j ↦ f (v.c j)⟩ := rfl

/-- First hyperbolic generator coordinate of `v.map f`. -/
@[simp, grind =] theorem map_a (f : G →* G') (v : FuchsianGeneratingVector G σ)
    (i : Fin σ.orbitGenus) : (v.map f).a i = f (v.a i) := rfl

/-- Second hyperbolic generator coordinate of `v.map f`. -/
@[simp, grind =] theorem map_b (f : G →* G') (v : FuchsianGeneratingVector G σ)
    (i : Fin σ.orbitGenus) : (v.map f).b i = f (v.b i) := rfl

/-- Elliptic branch generator coordinate of `v.map f`. -/
@[simp, grind =] theorem map_c (f : G →* G') (v : FuchsianGeneratingVector G σ)
    (j : Fin σ.branchPeriods.length) : (v.map f).c j = f (v.c j) := rfl

/-- Pushforward along `MonoidHom.id G` is the identity. -/
@[simp] theorem map_id (v : FuchsianGeneratingVector G σ) : v.map (MonoidHom.id G) = v := rfl

/-- Functoriality of `map` under composition: $(g \circ f)_*(v) = g_*(f_*(v))$. -/
theorem map_comp (g : G' →* G'') (f : G →* G') (v : FuchsianGeneratingVector G σ) :
    v.map (g.comp f) = (v.map f).map g := rfl

/-- Pushforward of `generatorSet` along a group homomorphism $f$: $S(f_*(v)) = f(S(v))$. -/
@[simp] lemma generatorSet_map (f : G →* G') (v : FuchsianGeneratingVector G σ) :
    (v.map f).generatorSet = f '' v.generatorSet := by
  ext y
  simp only [mem_generatorSet_iff, Set.mem_image, map_a, map_b, map_c]
  constructor
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩)
    exacts [⟨v.a i, Or.inl ⟨i, rfl⟩, rfl⟩, ⟨v.b i, Or.inr (Or.inl ⟨i, rfl⟩), rfl⟩,
      ⟨v.c j, Or.inr (Or.inr ⟨j, rfl⟩), rfl⟩]
  · rintro ⟨x, (⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩), rfl⟩
    exacts [Or.inl ⟨i, rfl⟩, Or.inr (Or.inl ⟨i, rfl⟩), Or.inr (Or.inr ⟨j, rfl⟩)]

/-- Pushforward of `hyperbolicProd` along $f$:
$P_{\mathrm{hyp}}(f_*(v)) = f(P_{\mathrm{hyp}}(v))$. -/
@[simp] lemma map_hyperbolicProd (f : G →* G') (v : FuchsianGeneratingVector G σ) :
    (v.map f).hyperbolicProd = f v.hyperbolicProd := by
  rw [hyperbolicProd_def, hyperbolicProd_def, map_list_prod, List.map_ofFn]
  congr 2; ext i
  exact (map_commutatorElement f (v.a i) (v.b i)).symm

/-- Pushforward of `branchProd` along $f$: $P_{\mathrm{br}}(f_*(v)) = f(P_{\mathrm{br}}(v))$. -/
@[simp] lemma map_branchProd (f : G →* G') (v : FuchsianGeneratingVector G σ) :
    (v.map f).branchProd = f v.branchProd := by
  rw [branchProd_def, branchProd_def, map_list_prod, List.map_ofFn]; rfl

/-- Pushforward of `longProd` along $f$: $P_{\mathrm{long}}(f_*(v)) = f(P_{\mathrm{long}}(v))$. -/
@[simp] lemma map_longProd (f : G →* G') (v : FuchsianGeneratingVector G σ) :
    (v.map f).longProd = f v.longProd := by
  rw [longProd_def, longProd_def, map_mul, map_hyperbolicProd, map_branchProd]

/-- Pushforward along a group homomorphism preserves `SatisfiesRel`. -/
lemma SatisfiesRel.map {v : FuchsianGeneratingVector G σ} (hv : v.SatisfiesRel) (f : G →* G') :
    (v.map f).SatisfiesRel :=
  ⟨fun j ↦ by rw [map_c, ← map_pow, hv.1 j, map_one], by rw [map_longProd, hv.2, map_one]⟩

/-- Bijection on `PaperLib.FuchsianGeneratingVector` induced by a group isomorphism
$e : G \simeq^* G'$. -/
@[expose]
def mapEquiv (e : G ≃* G') : FuchsianGeneratingVector G σ ≃ FuchsianGeneratingVector G' σ where
  toFun := map e.toMonoidHom
  invFun := map e.symm.toMonoidHom
  left_inv v := by ext <;> simp
  right_inv v := by ext <;> simp

/-- Forward application of `PaperLib.FuchsianGeneratingVector.mapEquiv` pushes forward
along `e`. -/
@[simp, grind =] lemma mapEquiv_apply (e : G ≃* G') (v : FuchsianGeneratingVector G σ) :
    mapEquiv e v = v.map e.toMonoidHom := rfl

/-- Inverse application of `PaperLib.FuchsianGeneratingVector.mapEquiv` pushes forward along
`e.symm`. -/
@[simp, grind =] lemma mapEquiv_symm_apply (e : G ≃* G') (v : FuchsianGeneratingVector G' σ) :
    (mapEquiv e).symm v = v.map e.symm.toMonoidHom := rfl

/-- A group isomorphism $e : G \simeq^* G'$ preserves and reflects `SatisfiesRel`. -/
@[grind =] theorem satisfiesRel_mapEquiv_iff (e : G ≃* G') (v : FuchsianGeneratingVector G σ) :
    (mapEquiv e v).SatisfiesRel ↔ v.SatisfiesRel := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map e.toMonoidHom⟩
  have hsymm := h.map e.symm.toMonoidHom
  rwa [← mapEquiv_symm_apply, Equiv.symm_apply_apply] at hsymm

/-- A group isomorphism $e : G \simeq^* G'$ preserves and reflects `PreservesBranchOrders`. -/
@[grind =]
theorem preservesBranchOrders_mapEquiv_iff (e : G ≃* G') (v : FuchsianGeneratingVector G σ) :
    (mapEquiv e v).PreservesBranchOrders ↔ v.PreservesBranchOrders := by
  simp only [preservesBranchOrders_iff, mapEquiv_apply, map_c,
    orderOf_injective e.toMonoidHom e.injective]

/-- A group isomorphism $e : G \simeq^* G'$ preserves and reflects `GeneratesGroup`. -/
@[grind =] theorem generatesGroup_mapEquiv_iff (e : G ≃* G') (v : FuchsianGeneratingVector G σ) :
    (mapEquiv e v).GeneratesGroup ↔ v.GeneratesGroup := by
  simp only [generatesGroup_iff, mapEquiv_apply, generatorSet_map, ← MonoidHom.map_closure]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Subgroup.map_top_of_surjective _ e.surjective]⟩
  apply Subgroup.map_injective (f := e.toMonoidHom) e.injective
  rw [h, Subgroup.map_top_of_surjective _ e.surjective]

/-- A group isomorphism $e : G \simeq^* G'$ preserves and reflects `IsGeneratingVector`. -/
@[grind =]
theorem isGeneratingVector_mapEquiv_iff (e : G ≃* G') (v : FuchsianGeneratingVector G σ) :
    (mapEquiv e v).IsGeneratingVector ↔ v.IsGeneratingVector := by
  rw [isGeneratingVector_iff, isGeneratingVector_iff, preservesBranchOrders_mapEquiv_iff,
    generatesGroup_mapEquiv_iff, mapEquiv_apply, map_longProd,
    map_eq_one_iff e.toMonoidHom e.injective]

end GroupAPI

end FuchsianGeneratingVector

end FuchsianGeneratingVectors

section PresentedFuchsianGroup

namespace FuchsianSignature

/-- Formal generator alphabet
$I_\sigma = \{1, \dots, g_0\} \sqcup \{1, \dots, g_0\} \sqcup \{1, \dots, r\}$ of $\sigma$. -/
abbrev Gen (σ : FuchsianSignature) : Type :=
  Fin σ.orbitGenus ⊕ Fin σ.orbitGenus ⊕ Fin σ.branchPeriods.length

end FuchsianSignature

namespace FuchsianGeneratingVector

/-- Evaluation map `σ.Gen → H` associated to a `PaperLib.FuchsianGeneratingVector H σ`. -/
@[expose]
def evalGen {H : Type*} {σ : FuchsianSignature}
    (v : FuchsianGeneratingVector H σ) : σ.Gen → H := Sum.elim v.a (Sum.elim v.b v.c)

/-- Definitional unfolding of `PaperLib.FuchsianGeneratingVector.evalGen`. -/
lemma evalGen_def {H : Type*} {σ : FuchsianSignature}
    (v : FuchsianGeneratingVector H σ) : v.evalGen = Sum.elim v.a (Sum.elim v.b v.c) := rfl

/-- Evaluation of `PaperLib.FuchsianGeneratingVector.evalGen` on a first hyperbolic generator
index. -/
@[simp, grind =] lemma evalGen_inl {H : Type*}
    {σ : FuchsianSignature} (v : FuchsianGeneratingVector H σ) (i : Fin σ.orbitGenus) :
    v.evalGen (Sum.inl i) = v.a i := rfl

/-- Evaluation of `PaperLib.FuchsianGeneratingVector.evalGen` on a second hyperbolic generator
index. -/
@[simp, grind =] lemma evalGen_inr_inl {H : Type*}
    {σ : FuchsianSignature} (v : FuchsianGeneratingVector H σ) (i : Fin σ.orbitGenus) :
    v.evalGen (Sum.inr (Sum.inl i)) = v.b i := rfl

/-- Evaluation of `PaperLib.FuchsianGeneratingVector.evalGen` on an elliptic branch generator
index. -/
@[simp, grind =] lemma evalGen_inr_inr {H : Type*}
    {σ : FuchsianSignature} (v : FuchsianGeneratingVector H σ)
    (j : Fin σ.branchPeriods.length) : v.evalGen (Sum.inr (Sum.inr j)) = v.c j := rfl

end FuchsianGeneratingVector

namespace FuchsianSignature

/-- Canonical free-group generator vector $v_{\mathrm{free}}$ in `FreeGroup σ.Gen`. -/
@[expose]
def freeVector (σ : FuchsianSignature) : FuchsianGeneratingVector (FreeGroup σ.Gen) σ where
  a i := FreeGroup.of (Sum.inl i)
  b i := FreeGroup.of (Sum.inr (Sum.inl i))
  c j := FreeGroup.of (Sum.inr (Sum.inr j))

/-- Definitional unfolding of `PaperLib.FuchsianSignature.freeVector`. -/
lemma freeVector_def (σ : FuchsianSignature) :
    σ.freeVector = ⟨fun i ↦ FreeGroup.of (Sum.inl i), fun i ↦ FreeGroup.of (Sum.inr (Sum.inl i)),
      fun j ↦ FreeGroup.of (Sum.inr (Sum.inr j))⟩ := rfl

/-- First hyperbolic generator coordinate of `PaperLib.FuchsianSignature.freeVector`. -/
@[simp, grind =] lemma freeVector_a (σ : FuchsianSignature) (i : Fin σ.orbitGenus) :
    σ.freeVector.a i = FreeGroup.of (Sum.inl i) := rfl

/-- Second hyperbolic generator coordinate of `PaperLib.FuchsianSignature.freeVector`. -/
@[simp, grind =] lemma freeVector_b (σ : FuchsianSignature) (i : Fin σ.orbitGenus) :
    σ.freeVector.b i = FreeGroup.of (Sum.inr (Sum.inl i)) := rfl

/-- Elliptic branch generator coordinate of `PaperLib.FuchsianSignature.freeVector`. -/
@[simp, grind =] lemma freeVector_c (σ : FuchsianSignature) (j : Fin σ.branchPeriods.length) :
    σ.freeVector.c j = FreeGroup.of (Sum.inr (Sum.inr j)) := rfl

/-- Defining relator set
$R_\sigma = \{P_{\mathrm{long}}(v_{\mathrm{free}})\} \cup \{c_{\mathrm{free}, j}^{m_j}\}_j$ in
`FreeGroup σ.Gen`. -/
@[expose]
def relatorSet (σ : FuchsianSignature) : Set (FreeGroup σ.Gen) := {σ.freeVector.longProd} ∪
    Set.range (fun j : Fin σ.branchPeriods.length ↦ (σ.freeVector.c j) ^ (σ.branchPeriods.get j))

/-- Definitional unfolding of `PaperLib.FuchsianSignature.relatorSet`. -/
lemma relatorSet_def (σ : FuchsianSignature) :
    σ.relatorSet = {σ.freeVector.longProd} ∪ Set.range (fun j : Fin σ.branchPeriods.length ↦
      (σ.freeVector.c j) ^ (σ.branchPeriods.get j)) := rfl

/-- Membership characterization for `PaperLib.FuchsianSignature.relatorSet`. -/
@[grind =] lemma mem_relatorSet_iff (σ : FuchsianSignature) (r : FreeGroup σ.Gen) :
    r ∈ σ.relatorSet ↔ r = σ.freeVector.longProd ∨
      ∃ j : Fin σ.branchPeriods.length, (σ.freeVector.c j) ^ (σ.branchPeriods.get j) = r := by
  simp [relatorSet_def]

/-- The defining relator set $R_\sigma$ of any cocompact Fuchsian signature is finite. -/
theorem finite_relatorSet (σ : FuchsianSignature) : σ.relatorSet.Finite :=
  (Set.finite_singleton _).union (Set.finite_range _)

/-- Presented cocompact Fuchsian group $\Gamma(\sigma) = \mathrm{F}(I_\sigma) /
\langle\langle R_\sigma \rangle\rangle$ of signature $\sigma$. -/
abbrev CocompactGroup (σ : FuchsianSignature) : Type := PresentedGroup σ.relatorSet

namespace CocompactGroup

/-- Every presented cocompact Fuchsian group $\Gamma(\sigma)$ is finitely presented. -/
instance instIsFinitelyPresented (σ : FuchsianSignature) :
    Group.IsFinitelyPresented σ.CocompactGroup := by
  have : Finite σ.relatorSet := σ.finite_relatorSet.to_subtype
  infer_instance

end CocompactGroup

/-- Canonical generator vector $\bar{v}_\sigma$ in `σ.CocompactGroup`. -/
@[expose]
def canonicalVector (σ : FuchsianSignature) : FuchsianGeneratingVector σ.CocompactGroup σ :=
  σ.freeVector.map (PresentedGroup.mk σ.relatorSet)

/-- Definitional unfolding of `PaperLib.FuchsianSignature.canonicalVector`. -/
lemma canonicalVector_def (σ : FuchsianSignature) :
    σ.canonicalVector = σ.freeVector.map (PresentedGroup.mk σ.relatorSet) := rfl

/-- First hyperbolic generator coordinate of `PaperLib.FuchsianSignature.canonicalVector`. -/
@[grind =] lemma canonicalVector_a (σ : FuchsianSignature) (i : Fin σ.orbitGenus) :
    σ.canonicalVector.a i = PresentedGroup.of (Sum.inl i) := rfl

/-- Second hyperbolic generator coordinate of `PaperLib.FuchsianSignature.canonicalVector`. -/
@[grind =] lemma canonicalVector_b (σ : FuchsianSignature) (i : Fin σ.orbitGenus) :
    σ.canonicalVector.b i = PresentedGroup.of (Sum.inr (Sum.inl i)) := rfl

/-- Elliptic branch generator coordinate of `PaperLib.FuchsianSignature.canonicalVector`. -/
@[grind =] lemma canonicalVector_c (σ : FuchsianSignature) (j : Fin σ.branchPeriods.length) :
    σ.canonicalVector.c j = PresentedGroup.of (Sum.inr (Sum.inr j)) := rfl

/-- The canonical generator vector $\bar{v}_\sigma$ satisfies the cocompact Fuchsian relations in
`σ.CocompactGroup`. -/
theorem satisfiesRel_canonicalVector (σ : FuchsianSignature) : σ.canonicalVector.SatisfiesRel := by
  rw [canonicalVector_def, FuchsianGeneratingVector.satisfiesRel_iff]
  refine ⟨fun j ↦ ?_, ?_⟩
  · rw [FuchsianGeneratingVector.map_c, ← map_pow]
    exact PresentedGroup.one_of_mem (Or.inr ⟨j, rfl⟩)
  · rw [FuchsianGeneratingVector.map_longProd]
    exact PresentedGroup.one_of_mem (Or.inl rfl)

/-- Every canonical branch generator $c_{\sigma, j}$ satisfies $c_{\sigma, j}^{m_j} = 1$. -/
@[simp, grind =]
theorem canonicalVector_c_pow (σ : FuchsianSignature) (j : Fin σ.branchPeriods.length) :
    (σ.canonicalVector.c j) ^ σ.branchPeriods[j.val] = 1 := (σ.satisfiesRel_canonicalVector).1 j

/-- The canonical generator vector satisfies $P_{\mathrm{long}}(\bar{v}_\sigma) = 1$. -/
@[simp, grind =]
theorem canonicalVector_longProd (σ : FuchsianSignature) : σ.canonicalVector.longProd = 1 :=
  (σ.satisfiesRel_canonicalVector).2

/-- The canonical generator vector $\bar{v}_\sigma$ generates `σ.CocompactGroup`. -/
theorem generatesGroup_canonicalVector (σ : FuchsianSignature) :
    σ.canonicalVector.GeneratesGroup := by
  rw [FuchsianGeneratingVector.generatesGroup_iff, eq_top_iff,
    ← PresentedGroup.closure_range_of σ.relatorSet]
  apply Subgroup.closure_mono
  rintro _ ⟨s, rfl⟩
  rw [FuchsianGeneratingVector.mem_generatorSet_iff]
  rcases s with i | i | j
  · exact Or.inl ⟨i, σ.canonicalVector_a i⟩
  · exact Or.inr (Or.inl ⟨i, σ.canonicalVector_b i⟩)
  · exact Or.inr (Or.inr ⟨j, σ.canonicalVector_c j⟩)

/-- A relation-satisfying Fuchsian generator vector annihilates every relator in `σ.relatorSet`
under `FreeGroup.lift v.evalGen`. -/
lemma freeGroupLift_relatorSet_eq_one {G : Type*} [Group G] {σ : FuchsianSignature}
    {v : FuchsianGeneratingVector G σ} (hv : v.SatisfiesRel) :
    ∀ r ∈ σ.relatorSet, FreeGroup.lift v.evalGen r = 1 := by
  have hmap : σ.freeVector.map (FreeGroup.lift v.evalGen) = v := by ext <;> simp
  rintro r (rfl | ⟨j, rfl⟩)
  · rw [← FuchsianGeneratingVector.map_longProd, hmap, hv.2]
  · dsimp only; rw [map_pow, ← FuchsianGeneratingVector.map_c, hmap, hv.1 j]

/-- Universal lifting homomorphism `σ.CocompactGroup →* G` induced by a relation-satisfying vector
`v : PaperLib.FuchsianGeneratingVector G σ`. -/
@[expose]
def CocompactGroup.lift {G : Type*} [Group G] {σ : FuchsianSignature}
    (v : FuchsianGeneratingVector G σ) (hv : v.SatisfiesRel) : σ.CocompactGroup →* G :=
  PresentedGroup.toGroup (freeGroupLift_relatorSet_eq_one hv)

/-- Definitional unfolding of `PaperLib.FuchsianSignature.CocompactGroup.lift`. -/
lemma CocompactGroup.lift_def {G : Type*} [Group G] {σ : FuchsianSignature}
    (v : FuchsianGeneratingVector G σ) (hv : v.SatisfiesRel) :
    CocompactGroup.lift v hv = PresentedGroup.toGroup (freeGroupLift_relatorSet_eq_one hv) := rfl

/-- Evaluating `PaperLib.FuchsianSignature.CocompactGroup.lift` on a first canonical hyperbolic
generator recovers `v.a i`. -/
@[simp, grind =]
theorem CocompactGroup.lift_canonicalVector_a {G : Type*} [Group G] {σ : FuchsianSignature}
    (v : FuchsianGeneratingVector G σ) (hv : v.SatisfiesRel) (i : Fin σ.orbitGenus) :
    CocompactGroup.lift v hv (σ.canonicalVector.a i) = v.a i := by
  rw [CocompactGroup.lift_def, canonicalVector_a, PresentedGroup.toGroup.of]; rfl

/-- Evaluating `PaperLib.FuchsianSignature.CocompactGroup.lift` on a second canonical hyperbolic
generator recovers `v.b i`. -/
@[simp, grind =]
theorem CocompactGroup.lift_canonicalVector_b {G : Type*} [Group G] {σ : FuchsianSignature}
    (v : FuchsianGeneratingVector G σ) (hv : v.SatisfiesRel) (i : Fin σ.orbitGenus) :
    CocompactGroup.lift v hv (σ.canonicalVector.b i) = v.b i := by
  rw [CocompactGroup.lift_def, canonicalVector_b, PresentedGroup.toGroup.of]; rfl

/-- Evaluating `PaperLib.FuchsianSignature.CocompactGroup.lift` on a canonical elliptic branch
generator recovers `v.c j`. -/
@[simp, grind =]
theorem CocompactGroup.lift_canonicalVector_c {G : Type*} [Group G] {σ : FuchsianSignature}
    (v : FuchsianGeneratingVector G σ) (hv : v.SatisfiesRel) (j : Fin σ.branchPeriods.length) :
    CocompactGroup.lift v hv (σ.canonicalVector.c j) = v.c j := by
  rw [CocompactGroup.lift_def, canonicalVector_c, PresentedGroup.toGroup.of]; rfl

/-- Pushing `σ.canonicalVector` forward along
`PaperLib.FuchsianSignature.CocompactGroup.lift v hv` recovers `v`. -/
@[simp, grind =]
theorem CocompactGroup.map_lift_canonicalVector {G : Type*} [Group G] {σ : FuchsianSignature}
    (v : FuchsianGeneratingVector G σ) (hv : v.SatisfiesRel) :
    σ.canonicalVector.map (CocompactGroup.lift v hv) = v := by
  ext <;> simp

/-- Two monoid homomorphisms out of `σ.CocompactGroup` are equal if they agree on all coordinates
of `σ.canonicalVector`. -/
@[ext]
theorem CocompactGroup.hom_ext {M : Type*} [Monoid M] {σ : FuchsianSignature}
    {f g : σ.CocompactGroup →* M}
    (ha : ∀ i, f (σ.canonicalVector.a i) = g (σ.canonicalVector.a i))
    (hb : ∀ i, f (σ.canonicalVector.b i) = g (σ.canonicalVector.b i))
    (hc : ∀ j, f (σ.canonicalVector.c j) = g (σ.canonicalVector.c j)) : f = g := by
  refine MonoidHom.eq_of_eqOn_dense σ.generatesGroup_canonicalVector fun x hx ↦ ?_
  rw [FuchsianGeneratingVector.mem_generatorSet_iff] at hx
  rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩
  exacts [ha i, hb i, hc j]

/-- Universal property of `σ.CocompactGroup`: evaluation on `σ.canonicalVector` induces a
canonical bijection between group homomorphisms `σ.CocompactGroup →* G` and relation-satisfying
Fuchsian generator vectors in $G$. -/
@[expose]
def CocompactGroup.homEquiv (G : Type*) [Group G] (σ : FuchsianSignature) :
    (σ.CocompactGroup →* G) ≃ { v : FuchsianGeneratingVector G σ // v.SatisfiesRel } where
  toFun f := ⟨σ.canonicalVector.map f, σ.satisfiesRel_canonicalVector.map f⟩
  invFun v := CocompactGroup.lift v.val v.property
  left_inv f := by ext <;> simp
  right_inv v := Subtype.ext (CocompactGroup.map_lift_canonicalVector v.val v.property)

/-- Underlying generator vector of the image of `f : σ.CocompactGroup →* G` under
`PaperLib.FuchsianSignature.CocompactGroup.homEquiv`. -/
@[simp, grind =]
lemma CocompactGroup.homEquiv_apply_coe {G : Type*} [Group G] {σ : FuchsianSignature}
    (f : σ.CocompactGroup →* G) :
    ((CocompactGroup.homEquiv G σ f) : FuchsianGeneratingVector G σ) = σ.canonicalVector.map f :=
  rfl

/-- Inverse application of `PaperLib.FuchsianSignature.CocompactGroup.homEquiv` agrees with
`PaperLib.FuchsianSignature.CocompactGroup.lift`. -/
@[simp, grind =]
lemma CocompactGroup.homEquiv_symm_apply {G : Type*} [Group G] {σ : FuchsianSignature}
    (v : { v : FuchsianGeneratingVector G σ // v.SatisfiesRel }) :
    (CocompactGroup.homEquiv G σ).symm v = CocompactGroup.lift v.val v.property := rfl

/-- Canonical group isomorphism $\Gamma(0; [a, b, c]) \simeq^* \Delta(a, b, c)$ between the
genus-zero three-branch cocompact Fuchsian group and `TauCeti.TriangleGroup a b c`, sending the
canonical branch generators $(c_0, c_1, c_2)$ to $(x^{-1}, y^{-1}, z^{-1})$ and inversely sending
$(x, y, z)$ to $(c_0^{-1}, c_1^{-1}, c_2^{-1})$. -/
def CocompactGroup.triangleGroupEquiv (a b c : ℕ) :
    (⟨0, [a, b, c]⟩ : FuchsianSignature).CocompactGroup ≃* TauCeti.TriangleGroup a b c :=
  MonoidHom.toMulEquiv
    (CocompactGroup.lift (σ := ⟨0, [a, b, c]⟩)
      ⟨Fin.elim0, Fin.elim0, ![(TauCeti.TriangleGroup.x a b c)⁻¹,
        (TauCeti.TriangleGroup.y a b c)⁻¹, (TauCeti.TriangleGroup.z a b c)⁻¹]⟩
      (by
        rw [FuchsianGeneratingVector.satisfiesRel_iff]
        refine ⟨fun j ↦ ?_, ?_⟩
        · fin_cases j
          · change (TauCeti.TriangleGroup.x a b c)⁻¹ ^ a = 1
            rw [inv_pow, TauCeti.TriangleGroup.x_pow, inv_one]
          · change (TauCeti.TriangleGroup.y a b c)⁻¹ ^ b = 1
            rw [inv_pow, TauCeti.TriangleGroup.y_pow, inv_one]
          · change (TauCeti.TriangleGroup.z a b c)⁻¹ ^ c = 1
            rw [inv_pow, TauCeti.TriangleGroup.z_pow, inv_one]
        · rw [FuchsianGeneratingVector.longProd_def, FuchsianGeneratingVector.hyperbolicProd_def,
            FuchsianGeneratingVector.branchProd_def]
          change ([].prod : TauCeti.TriangleGroup a b c) * ((TauCeti.TriangleGroup.x a b c)⁻¹ *
            ((TauCeti.TriangleGroup.y a b c)⁻¹ * ((TauCeti.TriangleGroup.z a b c)⁻¹ * 1))) = 1
          rw [List.prod_nil, show (1 : TauCeti.TriangleGroup a b c) *
              ((TauCeti.TriangleGroup.x a b c)⁻¹ * ((TauCeti.TriangleGroup.y a b c)⁻¹ *
                ((TauCeti.TriangleGroup.z a b c)⁻¹ * 1))) =
              (TauCeti.TriangleGroup.z a b c * TauCeti.TriangleGroup.y a b c *
                TauCeti.TriangleGroup.x a b c)⁻¹ by group,
            TauCeti.TriangleGroup.z_mul_y_mul_x, inv_one]))
    (TauCeti.TriangleGroup.lift
      ((⟨0, [a, b, c]⟩ : FuchsianSignature).canonicalVector.c 0)⁻¹
      ((⟨0, [a, b, c]⟩ : FuchsianSignature).canonicalVector.c 1)⁻¹
      ((⟨0, [a, b, c]⟩ : FuchsianSignature).canonicalVector.c 2)⁻¹
      ((inv_pow _ a).trans
        (inv_eq_one.mpr ((⟨0, [a, b, c]⟩ : FuchsianSignature).canonicalVector_c_pow 0)))
      ((inv_pow _ b).trans
        (inv_eq_one.mpr ((⟨0, [a, b, c]⟩ : FuchsianSignature).canonicalVector_c_pow 1)))
      ((inv_pow _ c).trans
        (inv_eq_one.mpr ((⟨0, [a, b, c]⟩ : FuchsianSignature).canonicalVector_c_pow 2)))
      (by
        let σ₀ : FuchsianSignature := ⟨0, [a, b, c]⟩
        have hlong := σ₀.canonicalVector_longProd
        rw [FuchsianGeneratingVector.longProd_def, FuchsianGeneratingVector.hyperbolicProd_def,
          FuchsianGeneratingVector.branchProd_def] at hlong
        change (1 : σ₀.CocompactGroup) * (σ₀.canonicalVector.c 0 *
          (σ₀.canonicalVector.c 1 * (σ₀.canonicalVector.c 2 * 1))) = 1 at hlong
        rw [one_mul, mul_one] at hlong
        rw [show (σ₀.canonicalVector.c 2)⁻¹ * (σ₀.canonicalVector.c 1)⁻¹ *
            (σ₀.canonicalVector.c 0)⁻¹ =
            (σ₀.canonicalVector.c 0 * (σ₀.canonicalVector.c 1 * σ₀.canonicalVector.c 2))⁻¹ by group,
          hlong, inv_one]))
    (by
      refine CocompactGroup.hom_ext (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i) fun j ↦ ?_
      fin_cases j <;> simp)
    (by apply TauCeti.TriangleGroup.hom_ext <;> simp)

/-- Image of the first canonical branch generator $c_0$ under
`PaperLib.FuchsianSignature.CocompactGroup.triangleGroupEquiv`. -/
@[simp, grind =] theorem CocompactGroup.triangleGroupEquiv_c_zero (a b c : ℕ) :
    CocompactGroup.triangleGroupEquiv a b c
      ((⟨0, [a, b, c]⟩ : FuchsianSignature).canonicalVector.c 0) =
      (TauCeti.TriangleGroup.x a b c)⁻¹ := by simp [CocompactGroup.triangleGroupEquiv]

/-- Image of the second canonical branch generator $c_1$ under
`PaperLib.FuchsianSignature.CocompactGroup.triangleGroupEquiv`. -/
@[simp, grind =] theorem CocompactGroup.triangleGroupEquiv_c_one (a b c : ℕ) :
    CocompactGroup.triangleGroupEquiv a b c
      ((⟨0, [a, b, c]⟩ : FuchsianSignature).canonicalVector.c 1) =
      (TauCeti.TriangleGroup.y a b c)⁻¹ := by simp [CocompactGroup.triangleGroupEquiv]

/-- Image of the third canonical branch generator $c_2$ under
`PaperLib.FuchsianSignature.CocompactGroup.triangleGroupEquiv`. -/
@[simp, grind =] theorem CocompactGroup.triangleGroupEquiv_c_two (a b c : ℕ) :
    CocompactGroup.triangleGroupEquiv a b c
      ((⟨0, [a, b, c]⟩ : FuchsianSignature).canonicalVector.c 2) =
      (TauCeti.TriangleGroup.z a b c)⁻¹ := by simp [CocompactGroup.triangleGroupEquiv]

/-- Image of the triangle generator `TauCeti.TriangleGroup.x` under the inverse of
`PaperLib.FuchsianSignature.CocompactGroup.triangleGroupEquiv`. -/
@[simp, grind =] theorem CocompactGroup.triangleGroupEquiv_symm_x (a b c : ℕ) :
    (CocompactGroup.triangleGroupEquiv a b c).symm (TauCeti.TriangleGroup.x a b c) =
      ((⟨0, [a, b, c]⟩ : FuchsianSignature).canonicalVector.c 0)⁻¹ :=
  TauCeti.TriangleGroup.lift_x ..

/-- Image of the triangle generator `TauCeti.TriangleGroup.y` under the inverse of
`PaperLib.FuchsianSignature.CocompactGroup.triangleGroupEquiv`. -/
@[simp, grind =] theorem CocompactGroup.triangleGroupEquiv_symm_y (a b c : ℕ) :
    (CocompactGroup.triangleGroupEquiv a b c).symm (TauCeti.TriangleGroup.y a b c) =
      ((⟨0, [a, b, c]⟩ : FuchsianSignature).canonicalVector.c 1)⁻¹ :=
  TauCeti.TriangleGroup.lift_y ..

/-- Image of the triangle generator `TauCeti.TriangleGroup.z` under the inverse of
`PaperLib.FuchsianSignature.CocompactGroup.triangleGroupEquiv`. -/
@[simp, grind =] theorem CocompactGroup.triangleGroupEquiv_symm_z (a b c : ℕ) :
    (CocompactGroup.triangleGroupEquiv a b c).symm (TauCeti.TriangleGroup.z a b c) =
      ((⟨0, [a, b, c]⟩ : FuchsianSignature).canonicalVector.c 2)⁻¹ :=
  TauCeti.TriangleGroup.lift_z ..

end FuchsianSignature

end PresentedFuchsianGroup

section HarveyBreuerCriteria

open scoped commutatorElement

namespace FuchsianGeneratingVector

section CommGroupCriteria

variable {H : Type*} [CommGroup H] {σ : FuchsianSignature}

/-- In any commutative group, the hyperbolic commutator product $P_{\mathrm{hyp}}(v)$ equals $1$. -/
theorem hyperbolicProd_eq_one_of_commGroup (v : FuchsianGeneratingVector H σ) :
    v.hyperbolicProd = 1 := by
  rw [hyperbolicProd_def, List.prod_ofFn]
  exact Finset.prod_eq_one fun _ _ ↦ commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)

/-- In any commutative group, if $v$ satisfies the Fuchsian relations, its branch product
$P_{\mathrm{br}}(v) = \prod_{j=1}^r c_j$ equals $1$. -/
theorem branchProd_eq_one_of_commGroup (v : FuchsianGeneratingVector H σ)
    (hrel : v.SatisfiesRel) : v.branchProd = 1 := by
  have hlong : v.hyperbolicProd * v.branchProd = 1 := hrel.2
  rwa [v.hyperbolicProd_eq_one_of_commGroup, one_mul] at hlong

/-- Harvey's branch-period least-common-multiple divisibility criterion (element-order form): in
any commutative group, if $v$ satisfies the Fuchsian relations for $\sigma$, then for every branch
index $j$ the multiplicative order $\mathrm{ord}(c_j)$ divides $\mathrm{lcm}_{k \ne j}(m_k)$. -/
theorem orderOf_c_dvd_lcm_erase_of_commGroup (v : FuchsianGeneratingVector H σ)
    (hrel : v.SatisfiesRel) (j : Fin σ.branchPeriods.length) :
    orderOf (v.c j) ∣ (Finset.univ.erase j).lcm σ.branchPeriods.get := by
  let L := (Finset.univ.erase j).lcm σ.branchPeriods.get
  rw [orderOf_dvd_iff_pow_eq_one]
  have hprod : v.c j * ∏ k ∈ Finset.univ.erase j, v.c k = 1 := by
    rw [Finset.mul_prod_erase Finset.univ v.c (Finset.mem_univ j), ← List.prod_ofFn,
      ← branchProd_def]
    exact v.branchProd_eq_one_of_commGroup hrel
  have herase : (∏ k ∈ Finset.univ.erase j, v.c k) ^ L = 1 := by
    rw [← Finset.prod_pow]
    refine Finset.prod_eq_one fun k hk ↦ ?_
    rcases Finset.dvd_lcm (f := σ.branchPeriods.get) hk with ⟨q, hq⟩
    dsimp only [L]; rw [hq, pow_mul, hrel.1 k, one_pow]
  have hpow : (v.c j * ∏ k ∈ Finset.univ.erase j, v.c k) ^ L = 1 := by rw [hprod, one_pow]
  rwa [mul_pow, herase, mul_one] at hpow

/-- Harvey's branch-period least-common-multiple divisibility criterion (period form): in any
commutative group, if $v$ satisfies the Fuchsian relations and preserves branch orders, then $m_j$
divides $\mathrm{lcm}_{k \ne j}(m_k)$ for every branch index $j$. -/
theorem branchPeriods_get_dvd_lcm_erase_of_commGroup (v : FuchsianGeneratingVector H σ)
    (hrel : v.SatisfiesRel) (hord : v.PreservesBranchOrders) (j : Fin σ.branchPeriods.length) :
    σ.branchPeriods.get j ∣ (Finset.univ.erase j).lcm σ.branchPeriods.get := by
  rw [← hord j]; exact v.orderOf_c_dvd_lcm_erase_of_commGroup hrel j

/-- Harvey's single-branch obstruction for commutative groups: if $\sigma$ is an ordered signature
with $r = 1$ branch point, no commutative group admits a Fuchsian generating vector for $\sigma$. -/
theorem not_exists_isGeneratingVector_of_length_eq_one [hσ : σ.IsOrdered]
    (hlen : σ.branchPeriods.length = 1) :
    ¬ ∃ v : FuchsianGeneratingVector H σ, v.IsGeneratingVector := by
  rintro ⟨v, hv⟩
  let j : Fin σ.branchPeriods.length := ⟨0, by omega⟩
  have hdvd := v.branchPeriods_get_dvd_lcm_erase_of_commGroup hv.satisfiesRel
    hv.preservesBranchOrders j
  have herase : (Finset.univ.erase j : Finset (Fin σ.branchPeriods.length)) = ∅ := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.notMem_empty, iff_false, not_not]
    ext; omega
  rw [herase, Finset.lcm_empty] at hdvd
  have hge2 := hσ.two_le_mem (σ.branchPeriods.get j) (List.get_mem _ _)
  have hle1 := Nat.le_of_dvd zero_lt_one hdvd
  omega

end CommGroupCriteria

section PerfectnessCriteria

variable {G : Type*} [Group G] {σ : FuchsianSignature}

/-- Breuer's pairwise-coprime genus-zero perfectness criterion: if $v$ satisfies the Fuchsian
relations for $\sigma = (0; [m_1, \dots, m_r])$ with orbit genus $0$ and pairwise coprime branch
periods and generates $G$, then $G$ is a perfect group (`Group.IsPerfect G`). -/
theorem isPerfect_of_orbitGenus_eq_zero_of_pairwise_coprime (v : FuchsianGeneratingVector G σ)
    (hrel : v.SatisfiesRel) (hgen : v.GeneratesGroup) (hg0 : σ.orbitGenus = 0)
    (hcop : σ.branchPeriods.Pairwise Nat.Coprime) : Group.IsPerfect G := by
  rw [Group.isPerfect_def]
  let ab : G →* Group.Abelianization G := Group.Abelianization.of
  let w : FuchsianGeneratingVector (Group.Abelianization G) σ := v.map ab
  have hw_rel : w.SatisfiesRel := hrel.map ab
  have hpair := List.pairwise_iff_get.mp hcop
  have hc_mem : ∀ j : Fin σ.branchPeriods.length, v.c j ∈ commutator G := fun j ↦ by
    rw [← Group.Abelianization.ker_of G, MonoidHom.mem_ker]
    have hdvd_m : orderOf (w.c j) ∣ σ.branchPeriods.get j :=
      orderOf_dvd_iff_pow_eq_one.mpr (hw_rel.1 j)
    have hdvd_prod : orderOf (w.c j) ∣ ∏ k ∈ Finset.univ.erase j, σ.branchPeriods.get k :=
      dvd_trans (w.orderOf_c_dvd_lcm_erase_of_commGroup hw_rel j)
        (Finset.lcm_dvd_iff.mpr fun _ hk ↦ Finset.dvd_prod_of_mem σ.branchPeriods.get hk)
    have hcop_prod :
        Nat.Coprime (σ.branchPeriods.get j) (∏ k ∈ Finset.univ.erase j, σ.branchPeriods.get k) :=
      Nat.Coprime.prod_right fun k hk ↦
        (lt_or_gt_of_ne (Finset.ne_of_mem_erase hk)).elim (fun hlt ↦ (hpair k j hlt).symm)
          (hpair j k)
    have hdvd_one : orderOf (w.c j) ∣ 1 := hcop_prod.gcd_eq_one ▸ Nat.dvd_gcd hdvd_m hdvd_prod
    rw [← v.map_c ab j, ← pow_one (w.c j)]
    exact orderOf_dvd_iff_pow_eq_one.mp hdvd_one
  have hsub : v.generatorSet ⊆ (commutator G : Set G) := fun x hx ↦ by
    rcases (mem_generatorSet_iff v x).mp hx with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact False.elim (Nat.not_lt_zero i.val (hg0 ▸ i.isLt))
    · exact False.elim (Nat.not_lt_zero i.val (hg0 ▸ i.isLt))
    · exact hc_mem j
  exact top_unique (hgen ▸ (Subgroup.closure_le (commutator G)).mpr hsub)

/-- Breuer's pairwise-coprime genus-zero non-solvability criterion: if a nontrivial group $G$ is
generated by $v$ satisfying the Fuchsian relations for $\sigma = (0; [m_1, \dots, m_r])$ with
orbit genus $0$ and pairwise coprime branch periods, then $G$ is not solvable
(`¬ Group.IsSolvable G`). -/
theorem not_isSolvable_of_orbitGenus_eq_zero_of_coprime [Nontrivial G]
    (v : FuchsianGeneratingVector G σ) (hrel : v.SatisfiesRel) (hgen : v.GeneratesGroup)
    (hg0 : σ.orbitGenus = 0) (hcop : σ.branchPeriods.Pairwise Nat.Coprime) :
    ¬ Group.IsSolvable G := by
  have : Group.IsPerfect G :=
    v.isPerfect_of_orbitGenus_eq_zero_of_pairwise_coprime hrel hgen hg0 hcop
  exact Group.IsPerfect.not_isSolvable G

end PerfectnessCriteria

end FuchsianGeneratingVector

end HarveyBreuerCriteria

section NonVacuityWitnesses

namespace FuchsianGeneratingVector

/-- Explicit Fuchsian generating vector on $\mathbb{Z}^\times$ for $(0; [2, 2])$ with $c_j = -1$. -/
@[expose]
def intUnitsElementaryTwoVector :
    FuchsianGeneratingVector ℤˣ (FuchsianSignature.elementaryTwo 2) :=
  ⟨Fin.elim0, Fin.elim0, fun _ ↦ -1⟩

/-- Definitional unfolding of `PaperLib.FuchsianGeneratingVector.intUnitsElementaryTwoVector`. -/
lemma intUnitsElementaryTwoVector_def :
    intUnitsElementaryTwoVector = ⟨Fin.elim0, Fin.elim0, fun _ ↦ -1⟩ := rfl

/-- Every branch generator coordinate of `intUnitsElementaryTwoVector` equals
$-1 \in \mathbb{Z}^\times$. -/
@[simp, grind =] lemma intUnitsElementaryTwoVector_c
    (j : Fin (FuchsianSignature.elementaryTwo 2).branchPeriods.length) :
    intUnitsElementaryTwoVector.c j = -1 := rfl

/-- Trivial Fuchsian generator vector on $\mathbb{Z}^\times$ for $(0; [2, 2])$ with $c_j = 1$. -/
@[expose]
def intUnitsTrivialVector : FuchsianGeneratingVector ℤˣ (FuchsianSignature.elementaryTwo 2) :=
  ⟨Fin.elim0, Fin.elim0, fun _ ↦ 1⟩

/-- Definitional unfolding of `PaperLib.FuchsianGeneratingVector.intUnitsTrivialVector`. -/
lemma intUnitsTrivialVector_def : intUnitsTrivialVector = ⟨Fin.elim0, Fin.elim0, fun _ ↦ 1⟩ := rfl

/-- Every branch generator coordinate of `intUnitsTrivialVector` equals
$1 \in \mathbb{Z}^\times$. -/
@[simp, grind =] lemma intUnitsTrivialVector_c
    (j : Fin (FuchsianSignature.elementaryTwo 2).branchPeriods.length) :
    intUnitsTrivialVector.c j = 1 := rfl

/-- Single-branch generator vector on $\mathbb{Z}^\times$ for $(0; [2])$ with $c_0 = -1$. -/
@[expose]
def intUnitsSingleTwoVector : FuchsianGeneratingVector ℤˣ (FuchsianSignature.elementaryTwo 1) :=
  ⟨Fin.elim0, Fin.elim0, fun _ ↦ -1⟩

/-- Definitional unfolding of `PaperLib.FuchsianGeneratingVector.intUnitsSingleTwoVector`. -/
lemma intUnitsSingleTwoVector_def :
    intUnitsSingleTwoVector = ⟨Fin.elim0, Fin.elim0, fun _ ↦ -1⟩ := rfl

/-- Every branch generator coordinate of `intUnitsSingleTwoVector` equals
$-1 \in \mathbb{Z}^\times$. -/
@[simp, grind =] lemma intUnitsSingleTwoVector_c
    (j : Fin (FuchsianSignature.elementaryTwo 1).branchPeriods.length) :
    intUnitsSingleTwoVector.c j = -1 := rfl

private lemma generatesGroup_intUnits_of_c_eq_neg_one {σ : FuchsianSignature}
    {v : FuchsianGeneratingVector ℤˣ σ} (j : Fin σ.branchPeriods.length) (hj : v.c j = -1) :
    v.GeneratesGroup := by
  rw [generatesGroup_iff, Subgroup.eq_top_iff']
  intro u
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact Subgroup.one_mem _
  · exact Subgroup.subset_closure (Or.inr ⟨j, hj⟩)

/-- `intUnitsElementaryTwoVector` is a Fuchsian generating vector for $\mathbb{Z}^\times$ of
signature $(0; [2, 2])$. -/
theorem isGeneratingVector_intUnitsElementaryTwoVector :
    intUnitsElementaryTwoVector.IsGeneratingVector := by
  refine ⟨fun j ↦ ?_, ?_, generatesGroup_intUnits_of_c_eq_neg_one ⟨0, by simp⟩ rfl⟩
  · rw [FuchsianSignature.get_branchPeriods_elementaryTwo, intUnitsElementaryTwoVector_c]
    exact orderOf_eq_prime (by decide) (by decide)
  · rw [longProd_def, hyperbolicProd_def, branchProd_def, intUnitsElementaryTwoVector_def]; decide

/-- `intUnitsElementaryTwoVector` preserves branch orders on $(0; [2, 2])$. -/
theorem preservesBranchOrders_intUnitsElementaryTwoVector :
    intUnitsElementaryTwoVector.PreservesBranchOrders :=
  isGeneratingVector_intUnitsElementaryTwoVector.preservesBranchOrders

/-- `intUnitsElementaryTwoVector` satisfies the cocompact Fuchsian relations on $(0; [2, 2])$. -/
theorem satisfiesRel_intUnitsElementaryTwoVector : intUnitsElementaryTwoVector.SatisfiesRel :=
  isGeneratingVector_intUnitsElementaryTwoVector.satisfiesRel

/-- `intUnitsElementaryTwoVector` generates $\mathbb{Z}^\times$. -/
theorem generatesGroup_intUnitsElementaryTwoVector : intUnitsElementaryTwoVector.GeneratesGroup :=
  isGeneratingVector_intUnitsElementaryTwoVector.generatesGroup

end FuchsianGeneratingVector

namespace FuchsianSignature.CocompactGroup

/-- The presented cocompact Fuchsian group of $(0; [2, 2])$ is nontrivial. -/
instance instNontrivialElementaryTwoTwo :
    Nontrivial (FuchsianSignature.elementaryTwo 2).CocompactGroup := by
  let φ := FuchsianSignature.CocompactGroup.lift
    FuchsianGeneratingVector.intUnitsElementaryTwoVector
    FuchsianGeneratingVector.satisfiesRel_intUnitsElementaryTwoVector
  refine ⟨1, (FuchsianSignature.elementaryTwo 2).canonicalVector.c ⟨0, by simp⟩, fun h ↦ ?_⟩
  have hφ := congrArg φ h
  rw [map_one, FuchsianSignature.CocompactGroup.lift_canonicalVector_c,
    FuchsianGeneratingVector.intUnitsElementaryTwoVector_c] at hφ
  revert hφ; decide

end FuchsianSignature.CocompactGroup

namespace FuchsianGeneratingVector

/-- The trivial vector $(; ; 1, 1)$ on $\mathbb{Z}^\times$ satisfies the Fuchsian relations on
$(0; [2, 2])$. -/
theorem satisfiesRel_intUnitsTrivialVector : intUnitsTrivialVector.SatisfiesRel := by
  refine ⟨fun _ ↦ by simp, ?_⟩
  rw [longProd_def, hyperbolicProd_def, branchProd_def, intUnitsTrivialVector_def]; decide

/-- `intUnitsTrivialVector` does not preserve branch orders on $(0; [2, 2])$. -/
theorem not_preservesBranchOrders_intUnitsTrivialVector :
    ¬ intUnitsTrivialVector.PreservesBranchOrders := fun h ↦ by
  have h0 := h ⟨0, by simp⟩
  rw [FuchsianSignature.get_branchPeriods_elementaryTwo, intUnitsTrivialVector_c, orderOf_one] at h0
  omega

/-- `intUnitsTrivialVector` is not a Fuchsian generating vector for $\mathbb{Z}^\times$. -/
theorem not_isGeneratingVector_intUnitsTrivialVector :
    ¬ intUnitsTrivialVector.IsGeneratingVector :=
  fun h ↦ not_preservesBranchOrders_intUnitsTrivialVector h.preservesBranchOrders

/-- `intUnitsTrivialVector` does not generate $\mathbb{Z}^\times$. -/
theorem not_generatesGroup_intUnitsTrivialVector : ¬ intUnitsTrivialVector.GeneratesGroup := by
  rw [generatesGroup_iff]
  intro h
  have hle : Subgroup.closure intUnitsTrivialVector.generatorSet ≤ ⊥ :=
    (Subgroup.closure_le _).mpr fun x hx ↦ by
      rcases (mem_generatorSet_iff _ x).mp hx with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨_, rfl⟩
      · exact Fin.elim0 (FuchsianSignature.orbitGenus_elementaryTwo 2 ▸ i)
      · exact Fin.elim0 (FuchsianSignature.orbitGenus_elementaryTwo 2 ▸ i)
      · simp
  have hmem : (-1 : ℤˣ) ∈ (⊥ : Subgroup ℤˣ) := hle (h ▸ Subgroup.mem_top (-1))
  rw [Subgroup.mem_bot] at hmem
  revert hmem; decide

/-- `intUnitsSingleTwoVector` preserves the branch order $\mathrm{ord}(-1) = 2$ on $(0; [2])$. -/
theorem preservesBranchOrders_intUnitsSingleTwoVector :
    intUnitsSingleTwoVector.PreservesBranchOrders := fun j ↦ by
  rw [FuchsianSignature.get_branchPeriods_elementaryTwo, intUnitsSingleTwoVector_c]
  exact orderOf_eq_prime (by decide) (by decide)

/-- `intUnitsSingleTwoVector` generates $\mathbb{Z}^\times$. -/
theorem generatesGroup_intUnitsSingleTwoVector : intUnitsSingleTwoVector.GeneratesGroup :=
  generatesGroup_intUnits_of_c_eq_neg_one ⟨0, by simp⟩ rfl

/-- On the single-branch signature $(0; [2])$, the vector $(; ; -1)$ in $\mathbb{Z}^\times$
violates the long Fuchsian relation. -/
theorem not_satisfiesRel_intUnits_elementaryTwo_one : ¬ intUnitsSingleTwoVector.SatisfiesRel := by
  rintro ⟨_, hlong⟩
  rw [longProd_def, hyperbolicProd_def, branchProd_def, intUnitsSingleTwoVector_def] at hlong
  revert hlong; decide

/-- Involution $(0\,1)(2\,3) \in \mathrm{Perm}(\mathrm{Fin}\,5)$ of order $2$. -/
@[expose]
def permFiveC1 : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 2 3

/-- Definitional unfolding of `PaperLib.FuchsianGeneratingVector.permFiveC1`. -/
lemma permFiveC1_def : permFiveC1 = Equiv.swap 0 1 * Equiv.swap 2 3 := rfl

/-- $3$-cycle $(0\,2\,4) \in \mathrm{Perm}(\mathrm{Fin}\,5)$ of order $3$. -/
@[expose]
def permFiveC2 : Equiv.Perm (Fin 5) := Equiv.swap 0 4 * Equiv.swap 0 2

/-- Definitional unfolding of `PaperLib.FuchsianGeneratingVector.permFiveC2`. -/
lemma permFiveC2_def : permFiveC2 = Equiv.swap 0 4 * Equiv.swap 0 2 := rfl

/-- $5$-cycle $((0\,1)(2\,3)(0\,2\,4))^{-1} = (0\,1\,4\,2\,3) \in \mathrm{Perm}(\mathrm{Fin}\,5)$
of order $5$. -/
@[expose]
def permFiveC3 : Equiv.Perm (Fin 5) := (permFiveC1 * permFiveC2)⁻¹

/-- Definitional unfolding of `PaperLib.FuchsianGeneratingVector.permFiveC3`. -/
lemma permFiveC3_def : permFiveC3 = (permFiveC1 * permFiveC2)⁻¹ := rfl

/-- Subgroup $\langle c_1, c_2, c_3 \rangle \le \mathrm{Perm}(\mathrm{Fin}\,5)$ realizing the
pairwise-coprime genus-zero signature $(0; [2, 3, 5])$. -/
@[expose]
def permFiveTwoThreeFiveSubgroup : Subgroup (Equiv.Perm (Fin 5)) :=
  Subgroup.closure {permFiveC1, permFiveC2, permFiveC3}

/-- Definitional unfolding of `PaperLib.FuchsianGeneratingVector.permFiveTwoThreeFiveSubgroup`. -/
lemma permFiveTwoThreeFiveSubgroup_def :
    permFiveTwoThreeFiveSubgroup = Subgroup.closure {permFiveC1, permFiveC2, permFiveC3} := rfl

/-- Nontriviality of `permFiveTwoThreeFiveSubgroup`. -/
instance instNontrivialPermFiveTwoThreeFiveSubgroup :
    Nontrivial permFiveTwoThreeFiveSubgroup := by
  refine ⟨⟨1, Subgroup.one_mem _⟩, ⟨permFiveC1, Subgroup.subset_closure (by simp)⟩, fun h ↦ ?_⟩
  have h0 : (1 : Equiv.Perm (Fin 5)) 0 = permFiveC1 0 :=
    congrFun (congrArg Equiv.toFun (congrArg Subtype.val h)) 0
  revert h0; decide

/-- Canonical $(0; [2, 3, 5])$ Fuchsian generator vector in `permFiveTwoThreeFiveSubgroup`. -/
@[expose]
def permFiveTwoThreeFiveVector :
    FuchsianGeneratingVector permFiveTwoThreeFiveSubgroup ⟨0, [2, 3, 5]⟩ where
  a := Fin.elim0
  b := Fin.elim0
  c
    | ⟨0, _⟩ => ⟨permFiveC1, Subgroup.subset_closure (by simp)⟩
    | ⟨1, _⟩ => ⟨permFiveC2, Subgroup.subset_closure (by simp)⟩
    | ⟨2, _⟩ => ⟨permFiveC3, Subgroup.subset_closure (by simp)⟩

/-- Definitional unfolding of `PaperLib.FuchsianGeneratingVector.permFiveTwoThreeFiveVector`. -/
lemma permFiveTwoThreeFiveVector_def :
    permFiveTwoThreeFiveVector = ⟨Fin.elim0, Fin.elim0, fun
      | ⟨0, _⟩ => ⟨permFiveC1, Subgroup.subset_closure (by simp)⟩
      | ⟨1, _⟩ => ⟨permFiveC2, Subgroup.subset_closure (by simp)⟩
      | ⟨2, _⟩ => ⟨permFiveC3, Subgroup.subset_closure (by simp)⟩⟩ := rfl

/-- Underlying permutation of the first branch generator of `permFiveTwoThreeFiveVector`. -/
@[simp, grind =] lemma permFiveTwoThreeFiveVector_c_zero :
    (permFiveTwoThreeFiveVector.c 0 : Equiv.Perm (Fin 5)) = permFiveC1 := rfl

/-- Underlying permutation of the second branch generator of `permFiveTwoThreeFiveVector`. -/
@[simp, grind =] lemma permFiveTwoThreeFiveVector_c_one :
    (permFiveTwoThreeFiveVector.c 1 : Equiv.Perm (Fin 5)) = permFiveC2 := rfl

/-- Underlying permutation of the third branch generator of `permFiveTwoThreeFiveVector`. -/
@[simp, grind =] lemma permFiveTwoThreeFiveVector_c_two :
    (permFiveTwoThreeFiveVector.c 2 : Equiv.Perm (Fin 5)) = permFiveC3 := rfl

/-- `permFiveTwoThreeFiveVector` is a Fuchsian generating vector for
`permFiveTwoThreeFiveSubgroup` of signature $(0; [2, 3, 5])$. -/
theorem isGeneratingVector_permFiveTwoThreeFiveVector :
    permFiveTwoThreeFiveVector.IsGeneratingVector := by
  refine ⟨fun j ↦ ?_, ?_, ?_⟩
  · rw [← Subgroup.orderOf_coe]
    fin_cases j
    · exact @orderOf_eq_prime _ _ _ 2 ⟨by decide⟩ (by decide) (by decide)
    · exact @orderOf_eq_prime _ _ _ 3 ⟨by decide⟩ (by decide) (by decide)
    · exact @orderOf_eq_prime _ _ _ 5 ⟨by decide⟩ (by decide) (by decide)
  · apply Subtype.ext
    have hcoe : (permFiveTwoThreeFiveVector.longProd : Equiv.Perm (Fin 5)) =
        (permFiveTwoThreeFiveVector.map permFiveTwoThreeFiveSubgroup.subtype).longProd :=
      (map_longProd permFiveTwoThreeFiveSubgroup.subtype permFiveTwoThreeFiveVector).symm
    rw [OneMemClass.coe_one, hcoe, longProd_def, hyperbolicProd_def, branchProd_def]
    simp [List.ofFn_succ, permFiveC3_def]
  · rw [generatesGroup_iff, eq_top_iff]
    intro x _
    have hmap : Subgroup.map permFiveTwoThreeFiveSubgroup.subtype
        (Subgroup.closure permFiveTwoThreeFiveVector.generatorSet) =
        permFiveTwoThreeFiveSubgroup := by
      rw [MonoidHom.map_closure]
      refine (congrArg Subgroup.closure ?_).trans permFiveTwoThreeFiveSubgroup_def.symm
      ext g
      simp only [Set.mem_image, mem_generatorSet_iff, Subgroup.coe_subtype, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨y, ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩, rfl⟩
        · exact Fin.elim0 i
        · exact Fin.elim0 i
        · fin_cases j <;> simp
      · rintro (rfl | rfl | rfl)
        exacts [⟨permFiveTwoThreeFiveVector.c 0, Or.inr (Or.inr ⟨0, rfl⟩), rfl⟩,
          ⟨permFiveTwoThreeFiveVector.c 1, Or.inr (Or.inr ⟨1, rfl⟩), rfl⟩,
          ⟨permFiveTwoThreeFiveVector.c 2, Or.inr (Or.inr ⟨2, rfl⟩), rfl⟩]
    have hx : (x : Equiv.Perm (Fin 5)) ∈ Subgroup.map permFiveTwoThreeFiveSubgroup.subtype
        (Subgroup.closure permFiveTwoThreeFiveVector.generatorSet) := hmap.symm ▸ x.property
    rcases hx with ⟨y, hy, hyx⟩
    exact Subtype.ext hyx ▸ hy

/-- By Breuer's pairwise-coprime genus-zero criterion, `permFiveTwoThreeFiveSubgroup` is a perfect
group. -/
theorem isPerfect_permFiveTwoThreeFiveSubgroup :
    Group.IsPerfect permFiveTwoThreeFiveSubgroup :=
  permFiveTwoThreeFiveVector.isPerfect_of_orbitGenus_eq_zero_of_pairwise_coprime
    isGeneratingVector_permFiveTwoThreeFiveVector.satisfiesRel
    isGeneratingVector_permFiveTwoThreeFiveVector.generatesGroup rfl (by decide)

/-- By Breuer's pairwise-coprime genus-zero criterion, `permFiveTwoThreeFiveSubgroup` is not
solvable. -/
theorem not_isSolvable_permFiveTwoThreeFiveSubgroup :
    ¬ Group.IsSolvable permFiveTwoThreeFiveSubgroup :=
  permFiveTwoThreeFiveVector.not_isSolvable_of_orbitGenus_eq_zero_of_coprime
    isGeneratingVector_permFiveTwoThreeFiveVector.satisfiesRel
    isGeneratingVector_permFiveTwoThreeFiveVector.generatesGroup rfl (by decide)

end FuchsianGeneratingVector

end NonVacuityWitnesses

end PaperLib
