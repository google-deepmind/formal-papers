module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.Nilpotent.LowerCentralSeries

import Mathlib.GroupTheory.Nilpotent

/-!
# Group Words, Verbal Subgroups, Variety Identities, and Quasi-Identities

This module develops evaluation of free-group words on arbitrary groups, canonical words defining
the abelian, nilpotent, solvable, and Burnside exponent varieties, verbal subgroups and their
universal quotient property, characterization of lower central and derived series as verbal
subgroups, and group quasi-identities over arbitrary variable alphabets together with
homomorphism/product preservation properties and `[Nontrivial]` separating witnesses.

## Main declarations

* `FreeGroup.evalWord`: evaluation of a word `w : FreeGroup α` on a valuation `g : α → G`.
* `FreeGroup.commutatorWord`, `FreeGroup.nilpotentWord`, `FreeGroup.solvableWord`,
  `FreeGroup.exponentWord`: canonical variety words for commutativity, nilpotency, solvability,
  and bounded exponent.
* `FreeGroup.evalWord_solvableWord_mem_derivedSeries`,
  `FreeGroup.evalWord_nilpotentWord_mem_lowerCentralSeries`: values of `solvableWord d` and
  `nilpotentWord c` lie in `Subgroup.derivedSeries G d` and `(⊤ : Subgroup G).lowerCentralSeries c`.
* `Group.SatisfiesIdentity`, `Group.SatisfiesIdentitySet`, `Group.verbalSubgroup`: group laws,
  verbal subgroups, functoriality (`Group.map_verbalSubgroup_le`,
  `Group.map_verbalSubgroup_of_surjective`), and universal verbal quotients
  (`Group.satisfiesIdentitySet_quotient_iff`, `Group.satisfiesIdentitySet_quotient_verbalSubgroup`).
* `Group.verbalSubgroup_singleton_nilpotentWord`, `Group.satisfiesIdentity_nilpotentWord_iff`,
  `Group.verbalSubgroup_singleton_solvableWord`, `Group.satisfiesIdentity_solvableWord_iff`:
  identification of lower central and derived series terms with verbal subgroups of
  `nilpotentWord c` and `solvableWord d`.
* `Group.QuasiIdentity`, `Group.QuasiIdentity.Satisfies`, `Group.identityQuasiIdentity`,
  `Group.powerQuasiIdentity`, `Group.avoidsMonolithicQuasiIdentity`: universal Horn clauses over
  arbitrary variable alphabets, characterization of `IsMulTorsionFree`, `HasUniqueRoots`
  satisfaction, failure under quotients (`Group.not_satisfies_powerQuasiIdentity_two_zmod_two`),
  and subgroup/product preservation.

## References

* Paolo Marimon, Michael Pinsker, *All mixed identities are singular in groups with no
  algebraicity*, arXiv:2606.24741 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped commutatorElement

namespace FreeGroup

section EvalWord

variable {α β G H : Type*} [Group G] [Group H]

/-- Evaluates a free-group word `w : FreeGroup α` at an assignment `g : α → G` via the universal
homomorphism `FreeGroup.lift g`. -/
def evalWord (w : FreeGroup α) (g : α → G) : G :=
  FreeGroup.lift g w

/-- Definitional unfolding of `FreeGroup.evalWord`. -/
theorem evalWord_def (w : FreeGroup α) (g : α → G) :
    evalWord w g = FreeGroup.lift g w :=
  rfl

/-- Evaluating the identity word `1` at any assignment `g : α → G` gives `1`. -/
@[simp, grind =]
theorem evalWord_one (g : α → G) : evalWord (1 : FreeGroup α) g = 1 :=
  _root_.map_one (FreeGroup.lift g)

/-- Word evaluation distributes over multiplication in `FreeGroup α`. -/
@[simp, grind =]
theorem evalWord_mul (u v : FreeGroup α) (g : α → G) :
    evalWord (u * v) g = evalWord u g * evalWord v g :=
  _root_.map_mul (FreeGroup.lift g) u v

/-- Word evaluation commutes with inversion in `FreeGroup α`. -/
@[simp, grind =]
theorem evalWord_inv (w : FreeGroup α) (g : α → G) :
    evalWord w⁻¹ g = (evalWord w g)⁻¹ :=
  _root_.map_inv (FreeGroup.lift g) w

/-- Word evaluation commutes with natural-number powers in `FreeGroup α`. -/
@[simp, grind =]
theorem evalWord_pow (w : FreeGroup α) (n : ℕ) (g : α → G) :
    evalWord (w ^ n) g = evalWord w g ^ n :=
  _root_.map_pow (FreeGroup.lift g) w n

/-- Word evaluation commutes with integer powers in `FreeGroup α`. -/
@[simp, grind =]
theorem evalWord_zpow (w : FreeGroup α) (n : ℤ) (g : α → G) :
    evalWord (w ^ n) g = evalWord w g ^ n :=
  _root_.map_zpow (FreeGroup.lift g) w n

/-- Evaluating a free generator `FreeGroup.of a` at `g : α → G` returns `g a`. -/
@[simp, grind =]
theorem evalWord_of (a : α) (g : α → G) :
    evalWord (FreeGroup.of a) g = g a :=
  FreeGroup.lift_apply_of

/-- Word evaluation commutes with group commutators in `FreeGroup α`. -/
@[simp, grind =]
theorem evalWord_commutatorElement (u v : FreeGroup α) (g : α → G) :
    evalWord ⁅u, v⁆ g = ⁅evalWord u g, evalWord v g⁆ :=
  _root_.map_commutatorElement (FreeGroup.lift g) u v

/-- Group homomorphisms commute with word evaluation. -/
theorem map_evalWord (φ : G →* H) (w : FreeGroup α) (g : α → G) :
    φ (evalWord w g) = evalWord w (φ ∘ g) := by
  have hhom : φ.comp (FreeGroup.lift g) = FreeGroup.lift (φ ∘ g) := by
    ext a
    simp
  exact DFunLike.congr_fun hhom w

/-- Word evaluation after substituting variables along `f : α → β` equals evaluating at `g ∘ f`. -/
theorem evalWord_lift_of_comp (f : α → β) (w : FreeGroup α) (g : β → G) :
    evalWord (FreeGroup.lift (FreeGroup.of ∘ f) w) g = evalWord w (g ∘ f) := by
  have hhom : (FreeGroup.lift g).comp (FreeGroup.lift (FreeGroup.of ∘ f)) =
      FreeGroup.lift (g ∘ f) := by
    ext a
    simp
  exact DFunLike.congr_fun hhom w

end EvalWord

section VarietyWords

/-- The commutator word `⁅x₀, x₁⁆ = x₀ x₁ x₀⁻¹ x₁⁻¹` in `FreeGroup (Fin 2)`. -/
def commutatorWord : FreeGroup (Fin 2) :=
  ⁅FreeGroup.of (0 : Fin 2), FreeGroup.of (1 : Fin 2)⁆

/-- Definitional unfolding of `FreeGroup.commutatorWord`. -/
theorem commutatorWord_def :
    commutatorWord = ⁅FreeGroup.of (0 : Fin 2), FreeGroup.of (1 : Fin 2)⁆ :=
  rfl

/-- Evaluates `FreeGroup.commutatorWord` at `g : Fin 2 → G` as `g 0 * g 1 * (g 0)⁻¹ * (g 1)⁻¹`. -/
@[simp, grind =]
theorem evalWord_commutatorWord {G : Type*} [Group G] (g : Fin 2 → G) :
    evalWord commutatorWord g = g 0 * g 1 * (g 0)⁻¹ * (g 1)⁻¹ := by
  rw [commutatorWord_def, evalWord_commutatorElement, evalWord_of, evalWord_of,
    commutatorElement_def]

/-- Evaluates `FreeGroup.commutatorWord` at `g : Fin 2 → G` as the group commutator `⁅g 0, g 1⁆`. -/
theorem evalWord_commutatorWord_eq_commutatorElement {G : Type*} [Group G] (g : Fin 2 → G) :
    evalWord commutatorWord g = ⁅g 0, g 1⁆ := by
  rw [commutatorWord_def, evalWord_commutatorElement, evalWord_of, evalWord_of]

/-- The `(c + 1)`-variable left-normed simple commutator word defining nilpotency of class at most
`c`: `nilpotentWord 0 = x₀` and `nilpotentWord (c + 1) = ⁅nilpotentWord c, x_{c+1}⁆`. -/
def nilpotentWord : (c : ℕ) → FreeGroup (Fin (c + 1))
  | 0 => FreeGroup.of 0
  | c + 1 =>
    ⁅FreeGroup.lift (FreeGroup.of ∘ Fin.castSucc) (nilpotentWord c),
      FreeGroup.of (Fin.last (c + 1))⁆

/-- Base case of `FreeGroup.nilpotentWord` at class `0`. -/
@[simp, grind =]
theorem nilpotentWord_zero : nilpotentWord 0 = FreeGroup.of 0 :=
  rfl

/-- Recursive unfolding of `FreeGroup.nilpotentWord (c + 1)`. -/
theorem nilpotentWord_succ (c : ℕ) :
    nilpotentWord (c + 1) =
      ⁅FreeGroup.lift (FreeGroup.of ∘ Fin.castSucc) (nilpotentWord c),
        FreeGroup.of (Fin.last (c + 1))⁆ :=
  rfl

/-- Evaluates `FreeGroup.nilpotentWord (c + 1)` as the commutator of `nilpotentWord c` on the
initial coordinates with the last coordinate `g (Fin.last (c + 1))`. -/
theorem evalWord_nilpotentWord_succ {G : Type*} [Group G] (c : ℕ) (g : Fin (c + 2) → G) :
    evalWord (nilpotentWord (c + 1)) g =
      ⁅evalWord (nilpotentWord c) (g ∘ Fin.castSucc), g (Fin.last (c + 1))⁆ := by
  rw [nilpotentWord_succ, evalWord_commutatorElement, evalWord_lift_of_comp, evalWord_of]

/-- The class-`1` nilpotent word equals `commutatorWord`. -/
theorem nilpotentWord_one : nilpotentWord 1 = commutatorWord := by
  rw [nilpotentWord_succ, nilpotentWord_zero, commutatorWord_def, FreeGroup.lift_apply_of]
  rfl

/-- The `2 ^ d`-variable iterated commutator word defining solvability of derived length at most
`d`. -/
def solvableWord : (d : ℕ) → FreeGroup (Fin (2 ^ d))
  | 0 => FreeGroup.of ⟨0, Nat.one_pos⟩
  | d + 1 =>
    ⁅FreeGroup.lift (FreeGroup.of ∘ Fin.cast (Nat.two_pow_succ d).symm ∘ Fin.castAdd (2 ^ d))
      (solvableWord d),
      FreeGroup.lift (FreeGroup.of ∘ Fin.cast (Nat.two_pow_succ d).symm ∘ Fin.natAdd (2 ^ d))
        (solvableWord d)⁆

/-- Base case of `FreeGroup.solvableWord` at derived length `0`. -/
@[simp, grind =]
theorem solvableWord_zero : solvableWord 0 = FreeGroup.of ⟨0, Nat.one_pos⟩ :=
  rfl

/-- Recursive unfolding of `FreeGroup.solvableWord (d + 1)`. -/
theorem solvableWord_succ (d : ℕ) :
    solvableWord (d + 1) =
      ⁅FreeGroup.lift (FreeGroup.of ∘ Fin.cast (Nat.two_pow_succ d).symm ∘ Fin.castAdd (2 ^ d))
        (solvableWord d),
        FreeGroup.lift (FreeGroup.of ∘ Fin.cast (Nat.two_pow_succ d).symm ∘ Fin.natAdd (2 ^ d))
          (solvableWord d)⁆ :=
  rfl

/-- Evaluates `FreeGroup.solvableWord (d + 1)` as the commutator of `solvableWord d` on the first
and second halves of `g : Fin (2 ^ (d + 1)) → G`. -/
theorem evalWord_solvableWord_succ {G : Type*} [Group G] (d : ℕ) (g : Fin (2 ^ (d + 1)) → G) :
    evalWord (solvableWord (d + 1)) g =
      ⁅evalWord (solvableWord d)
        (g ∘ Fin.cast (Nat.two_pow_succ d).symm ∘ Fin.castAdd (2 ^ d)),
        evalWord (solvableWord d)
          (g ∘ Fin.cast (Nat.two_pow_succ d).symm ∘ Fin.natAdd (2 ^ d))⁆ := by
  rw [solvableWord_succ, evalWord_commutatorElement, evalWord_lift_of_comp, evalWord_lift_of_comp]

/-- The derived-length-`1` solvable word equals `commutatorWord`. -/
theorem solvableWord_one : solvableWord 1 = commutatorWord := by
  rw [solvableWord_succ, solvableWord_zero, commutatorWord_def, FreeGroup.lift_apply_of,
    FreeGroup.lift_apply_of]
  rfl

/-- The single-variable power word `x₀ ^ e` defining groups of exponent dividing `e`. -/
def exponentWord (e : ℕ) : FreeGroup (Fin 1) :=
  FreeGroup.of 0 ^ e

/-- Definitional unfolding of `FreeGroup.exponentWord`. -/
theorem exponentWord_def (e : ℕ) : exponentWord e = FreeGroup.of 0 ^ e :=
  rfl

/-- Evaluates `FreeGroup.exponentWord e` at `g : Fin 1 → G` as `g 0 ^ e`. -/
@[simp, grind =]
theorem evalWord_exponentWord {G : Type*} [Group G] (e : ℕ) (g : Fin 1 → G) :
    evalWord (exponentWord e) g = g 0 ^ e := by
  rw [exponentWord_def, evalWord_pow, evalWord_of]

/-- Every evaluation of `solvableWord d` in a group `G` belongs to the `d`-th term
`Subgroup.derivedSeries G d` of the derived series of `G`. -/
theorem evalWord_solvableWord_mem_derivedSeries (G : Type*) [Group G] :
    ∀ (d : ℕ) (g : Fin (2 ^ d) → G),
      evalWord (solvableWord d) g ∈ Subgroup.derivedSeries G d
  | 0, g => by simp [Subgroup.derivedSeries_zero]
  | d + 1, g => by
    rw [evalWord_solvableWord_succ, Subgroup.derivedSeries_succ]
    exact Subgroup.commutator_mem_commutator
      (evalWord_solvableWord_mem_derivedSeries G d _)
      (evalWord_solvableWord_mem_derivedSeries G d _)

/-- Every evaluation of `nilpotentWord c` in a group `G` belongs to the `c`-th term
`(⊤ : Subgroup G).lowerCentralSeries c` of the lower central series of `G`. -/
theorem evalWord_nilpotentWord_mem_lowerCentralSeries (G : Type*) [Group G] :
    ∀ (c : ℕ) (g : Fin (c + 1) → G),
      evalWord (nilpotentWord c) g ∈ (⊤ : Subgroup G).lowerCentralSeries c
  | 0, g => by simp
  | c + 1, g => by
    rw [evalWord_nilpotentWord_succ, Subgroup.lowerCentralSeries_succ]
    exact Subgroup.commutator_mem_commutator
      (evalWord_nilpotentWord_mem_lowerCentralSeries G c (g ∘ Fin.castSucc))
      (Subgroup.mem_top (g (Fin.last (c + 1))))

end VarietyWords

end FreeGroup

namespace Group

section Identities

variable {α : Type*}

/-- A group `G` satisfies the group identity (law) `w : FreeGroup α` if `w` evaluates to `1` on
every assignment `α → G`. -/
def SatisfiesIdentity (G : Type*) [Group G] (w : FreeGroup α) : Prop :=
  ∀ g : α → G, FreeGroup.evalWord w g = 1

/-- Equivalence characterization of `Group.SatisfiesIdentity`. -/
@[simp, grind =]
theorem satisfiesIdentity_iff {G : Type*} [Group G] {w : FreeGroup α} :
    SatisfiesIdentity G w ↔ ∀ g : α → G, FreeGroup.evalWord w g = 1 :=
  Iff.rfl

/-- Group identities are preserved under surjective homomorphisms (quotients). -/
theorem SatisfiesIdentity.of_surjective {G H : Type*} [Group G] [Group H] {w : FreeGroup α}
    (hG : SatisfiesIdentity G w) (φ : G →* H) (hφ : Function.Surjective φ) :
    SatisfiesIdentity H w := by
  intro h
  have hex : ∀ a : α, ∃ x : G, φ x = h a := fun a ↦ hφ (h a)
  choose g hg using hex
  have hcomp : φ ∘ g = h := funext hg
  rw [← hcomp, ← FreeGroup.map_evalWord, hG g, map_one]

/-- Group identities are preserved under injective homomorphisms (subgroups). -/
theorem SatisfiesIdentity.of_injective {G H : Type*} [Group G] [Group H] {w : FreeGroup α}
    (hH : SatisfiesIdentity H w) (φ : G →* H) (hφ : Function.Injective φ) :
    SatisfiesIdentity G w := by
  intro g
  apply hφ
  rw [FreeGroup.map_evalWord, hH (φ ∘ g), map_one]

/-- Group identities are preserved under binary direct products. -/
theorem SatisfiesIdentity.prod {G H : Type*} [Group G] [Group H] {w : FreeGroup α}
    (hG : SatisfiesIdentity G w) (hH : SatisfiesIdentity H w) :
    SatisfiesIdentity (G × H) w := by
  intro gh
  ext
  · exact (FreeGroup.map_evalWord (MonoidHom.fst G H) w gh).trans (hG (Prod.fst ∘ gh))
  · exact (FreeGroup.map_evalWord (MonoidHom.snd G H) w gh).trans (hH (Prod.snd ∘ gh))

/-- Group identities are preserved under arbitrary indexed direct products. -/
theorem SatisfiesIdentity.pi {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] {w : FreeGroup α}
    (hG : ∀ i, SatisfiesIdentity (G i) w) :
    SatisfiesIdentity (∀ i, G i) w := by
  intro g
  ext i
  exact (FreeGroup.map_evalWord (Pi.evalMonoidHom G i) w g).trans (hG i fun a ↦ g a i)

/-- Multiplicatively isomorphic groups satisfy the same identities. -/
theorem _root_.MulEquiv.satisfiesIdentity_iff {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) {w : FreeGroup α} :
    SatisfiesIdentity G w ↔ SatisfiesIdentity H w :=
  ⟨fun h ↦ h.of_surjective e.toMonoidHom e.surjective,
    fun h ↦ h.of_injective e.toMonoidHom e.injective⟩

/-- A group `G` satisfies a set of words `W : Set (FreeGroup α)` if it satisfies every `w ∈ W`. -/
def SatisfiesIdentitySet (G : Type*) [Group G] (W : Set (FreeGroup α)) : Prop :=
  ∀ w ∈ W, SatisfiesIdentity G w

/-- Equivalence characterization of `Group.SatisfiesIdentitySet`. -/
@[simp, grind =]
theorem satisfiesIdentitySet_iff {G : Type*} [Group G] {W : Set (FreeGroup α)} :
    SatisfiesIdentitySet G W ↔ ∀ w ∈ W, SatisfiesIdentity G w :=
  Iff.rfl

/-- The verbal subgroup of `G` associated to a set of words `W : Set (FreeGroup α)`, defined as
the normal closure of all evaluations of words in `W` on `G`. -/
def verbalSubgroup (G : Type*) [Group G] (W : Set (FreeGroup α)) : Subgroup G :=
  Subgroup.normalClosure (⋃ w ∈ W, Set.range (FreeGroup.evalWord w : (α → G) → G))

/-- Definitional unfolding of `Group.verbalSubgroup`. -/
theorem verbalSubgroup_def (G : Type*) [Group G] (W : Set (FreeGroup α)) :
    verbalSubgroup G W =
      Subgroup.normalClosure (⋃ w ∈ W, Set.range (FreeGroup.evalWord w : (α → G) → G)) :=
  rfl

/-- Every verbal subgroup is normal. -/
instance instNormalVerbalSubgroup (G : Type*) [Group G] (W : Set (FreeGroup α)) :
    (verbalSubgroup G W).Normal := by
  rw [verbalSubgroup_def]
  infer_instance

/-- Every evaluation of a word `w ∈ W` on `G` belongs to `verbalSubgroup G W`. -/
theorem evalWord_mem_verbalSubgroup {G : Type*} [Group G] {W : Set (FreeGroup α)}
    {w : FreeGroup α} (hw : w ∈ W) (g : α → G) :
    FreeGroup.evalWord w g ∈ verbalSubgroup G W := by
  rw [verbalSubgroup_def]
  exact Subgroup.subset_normalClosure (Set.mem_biUnion hw ⟨g, rfl⟩)

/-- Because the set of `W`-values in `G` is conjugation-invariant, `verbalSubgroup G W` coincides
with the plain subgroup closure `Subgroup.closure` of all evaluations of words in `W`. -/
theorem verbalSubgroup_eq_closure (G : Type*) [Group G] (W : Set (FreeGroup α)) :
    verbalSubgroup G W =
      Subgroup.closure (⋃ w ∈ W, Set.range (FreeGroup.evalWord w : (α → G) → G)) := by
  rw [verbalSubgroup_def, Subgroup.normalClosure]
  congr 1
  refine Set.Subset.antisymm ?_ Group.subset_conjugatesOfSet
  intro x hx
  rw [Group.mem_conjugatesOfSet_iff] at hx
  rcases hx with ⟨y, hy, hconj⟩
  rcases Set.mem_iUnion₂.mp hy with ⟨w, hw, g, rfl⟩
  rcases isConj_iff.mp hconj with ⟨c, rfl⟩
  exact Set.mem_biUnion hw
    ⟨(MulAut.conj c).toMonoidHom ∘ g, (FreeGroup.map_evalWord (MulAut.conj c).toMonoidHom w g).symm⟩

/-- The verbal subgroup `verbalSubgroup G W` is trivial if and only if `G` satisfies every identity
in `W`. -/
theorem verbalSubgroup_eq_bot_iff_satisfiesIdentitySet {G : Type*} [Group G]
    (W : Set (FreeGroup α)) :
    verbalSubgroup G W = ⊥ ↔ SatisfiesIdentitySet G W := by
  rw [verbalSubgroup_def, Subgroup.normalClosure_eq_bot_iff]
  constructor
  · intro h w hw g
    have hmem : FreeGroup.evalWord w g ∈
        ⋃ u ∈ W, Set.range (FreeGroup.evalWord u : (α → G) → G) :=
      Set.mem_biUnion hw ⟨g, rfl⟩
    exact h hmem
  · rintro h x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨w, hw, g, rfl⟩
    exact h w hw g

/-- Monotonicity of `verbalSubgroup G` in the defining word set `W`. -/
theorem verbalSubgroup_mono {G : Type*} [Group G] {W₁ W₂ : Set (FreeGroup α)}
    (hW : W₁ ⊆ W₂) : verbalSubgroup G W₁ ≤ verbalSubgroup G W₂ := by
  rw [verbalSubgroup_def, verbalSubgroup_def]
  exact Subgroup.normalClosure_mono (Set.biUnion_mono hW fun _ _ ↦ Set.Subset.rfl)

/-- Every group homomorphism maps the verbal subgroup of `G` into the verbal subgroup of `H`. -/
theorem map_verbalSubgroup_le {G H : Type*} [Group G] [Group H]
    (φ : G →* H) (W : Set (FreeGroup α)) :
    (verbalSubgroup G W).map φ ≤ verbalSubgroup H W := by
  rw [Subgroup.map_le_iff_le_comap, verbalSubgroup_eq_closure, Subgroup.closure_le]
  rintro x hx
  rcases Set.mem_iUnion₂.mp hx with ⟨w, hw, g, rfl⟩
  change φ (FreeGroup.evalWord w g) ∈ verbalSubgroup H W
  rw [FreeGroup.map_evalWord]
  exact evalWord_mem_verbalSubgroup hw (φ ∘ g)

/-- Surjective group homomorphisms map verbal subgroups onto verbal subgroups. -/
theorem map_verbalSubgroup_of_surjective {G H : Type*} [Group G] [Group H]
    (φ : G →* H) (hφ : Function.Surjective φ) (W : Set (FreeGroup α)) :
    (verbalSubgroup G W).map φ = verbalSubgroup H W := by
  rw [verbalSubgroup_def, verbalSubgroup_def, Subgroup.map_normalClosure _ φ hφ]
  congr 1
  ext y
  simp only [Set.mem_image, Set.mem_iUnion, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨w, ⟨hw, g, rfl⟩⟩, rfl⟩
    exact ⟨w, hw, φ ∘ g, (FreeGroup.map_evalWord φ w g).symm⟩
  · rintro ⟨w, hw, h, rfl⟩
    choose g hg using fun a ↦ hφ (h a)
    have hcomp : φ ∘ g = h := funext hg
    refine ⟨FreeGroup.evalWord w g, ⟨w, ⟨hw, g, rfl⟩⟩, ?_⟩
    rw [FreeGroup.map_evalWord, hcomp]

/-- A quotient `G ⧸ N` by a normal subgroup `N` satisfies `W` if and only if `verbalSubgroup G W ≤
N` (universal property of `G ⧸ verbalSubgroup G W` as the largest quotient of `G` satisfying
`W`). -/
theorem satisfiesIdentitySet_quotient_iff {G : Type*} [Group G] {N : Subgroup G} [N.Normal]
    (W : Set (FreeGroup α)) :
    SatisfiesIdentitySet (G ⧸ N) W ↔ verbalSubgroup G W ≤ N := by
  rw [← verbalSubgroup_eq_bot_iff_satisfiesIdentitySet,
    ← map_verbalSubgroup_of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N) W,
    Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']

/-- The verbal quotient `G ⧸ verbalSubgroup G W` satisfies every identity in `W`. -/
theorem satisfiesIdentitySet_quotient_verbalSubgroup (G : Type*) [Group G]
    (W : Set (FreeGroup α)) :
    SatisfiesIdentitySet (G ⧸ verbalSubgroup G W) W :=
  (satisfiesIdentitySet_quotient_iff W).mpr le_rfl

end Identities

section VarietyCharacterizations

/-- The verbal subgroup generated by `FreeGroup.nilpotentWord c` equals the `c`-th term
`(⊤ : Subgroup G).lowerCentralSeries c` of the lower central series of `G`. -/
theorem verbalSubgroup_singleton_nilpotentWord (G : Type*) [Group G] (c : ℕ) :
    verbalSubgroup G {FreeGroup.nilpotentWord c} = (⊤ : Subgroup G).lowerCentralSeries c := by
  induction c generalizing G with
  | zero =>
    refine le_antisymm le_top fun x _ ↦ ?_
    simpa using evalWord_mem_verbalSubgroup (Set.mem_singleton (FreeGroup.nilpotentWord 0))
      (fun _ ↦ x)
  | succ c ih =>
    refine le_antisymm ?_ ?_
    · rw [verbalSubgroup_eq_closure, Subgroup.closure_le]
      rintro x hx
      rcases Set.mem_iUnion₂.mp hx with ⟨w, hw, g, rfl⟩
      rw [Set.mem_singleton_iff.mp hw]
      exact FreeGroup.evalWord_nilpotentWord_mem_lowerCentralSeries G (c + 1) g
    · let N := verbalSubgroup G {FreeGroup.nilpotentWord (c + 1)}
      let Q := G ⧸ N
      have hQsat : SatisfiesIdentity Q (FreeGroup.nilpotentWord (c + 1)) :=
        satisfiesIdentitySet_quotient_verbalSubgroup G {FreeGroup.nilpotentWord (c + 1)} _
          (Set.mem_singleton _)
      have hcenter : verbalSubgroup Q {FreeGroup.nilpotentWord c} ≤ Subgroup.center Q := by
        rw [verbalSubgroup_eq_closure, Subgroup.closure_le]
        rintro x hx
        rcases Set.mem_iUnion₂.mp hx with ⟨w, hw, g, rfl⟩
        rw [Set.mem_singleton_iff.mp hw, SetLike.mem_coe, Subgroup.mem_center_iff]
        intro y
        have hsnoc := hQsat (Fin.snoc g y)
        rw [FreeGroup.evalWord_nilpotentWord_succ] at hsnoc
        have hcast : Fin.snoc g y ∘ Fin.castSucc = g := by funext i; simp
        rw [hcast, Fin.snoc_last, commutatorElement_eq_one_iff_mul_comm] at hsnoc
        exact hsnoc.symm
      rw [ih Q] at hcenter
      have hQbot : (⊤ : Subgroup Q).lowerCentralSeries (c + 1) = ⊥ :=
        (⊤ : Subgroup Q).lowerCentralSeries_succ_eq_bot hcenter
      have hmap : ((⊤ : Subgroup G).lowerCentralSeries (c + 1)).map (QuotientGroup.mk' N) = ⊥ := by
        rw [Subgroup.map_lowerCentralSeries,
          Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N), hQbot]
      rwa [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hmap

/-- A group `G` satisfies `FreeGroup.nilpotentWord c` if and only if the `c`-th term
`(⊤ : Subgroup G).lowerCentralSeries c` of its lower central series is trivial. -/
theorem satisfiesIdentity_nilpotentWord_iff (G : Type*) [Group G] (c : ℕ) :
    SatisfiesIdentity G (FreeGroup.nilpotentWord c) ↔
      (⊤ : Subgroup G).lowerCentralSeries c = ⊥ := by
  rw [← verbalSubgroup_singleton_nilpotentWord, verbalSubgroup_eq_bot_iff_satisfiesIdentitySet,
    satisfiesIdentitySet_iff, Set.forall_mem_singleton]

/-- The verbal subgroup generated by `FreeGroup.solvableWord d` equals the `d`-th term
`Subgroup.derivedSeries G d` of the derived series of `G`. -/
theorem verbalSubgroup_singleton_solvableWord (G : Type*) [Group G] (d : ℕ) :
    verbalSubgroup G {FreeGroup.solvableWord d} = Subgroup.derivedSeries G d := by
  induction d generalizing G with
  | zero =>
    rw [Subgroup.derivedSeries_zero]
    refine le_antisymm le_top fun x _ ↦ ?_
    simpa using evalWord_mem_verbalSubgroup (Set.mem_singleton (FreeGroup.solvableWord 0))
      (fun _ ↦ x)
  | succ d ih =>
    refine le_antisymm ?_ ?_
    · rw [verbalSubgroup_eq_closure, Subgroup.closure_le]
      rintro x hx
      rcases Set.mem_iUnion₂.mp hx with ⟨w, hw, g, rfl⟩
      rw [Set.mem_singleton_iff.mp hw]
      exact FreeGroup.evalWord_solvableWord_mem_derivedSeries G (d + 1) g
    · let N := verbalSubgroup G {FreeGroup.solvableWord (d + 1)}
      let Q := G ⧸ N
      have hQsat : SatisfiesIdentity Q (FreeGroup.solvableWord (d + 1)) :=
        satisfiesIdentitySet_quotient_verbalSubgroup G {FreeGroup.solvableWord (d + 1)} _
          (Set.mem_singleton _)
      let S : Set Q := Set.range (FreeGroup.evalWord (FreeGroup.solvableWord d))
      have hVQ : verbalSubgroup Q {FreeGroup.solvableWord d} = Subgroup.closure S := by
        rw [verbalSubgroup_eq_closure]
        simp [S]
      have hpair : S.Pairwise Commute := by
        rintro _ ⟨g₁, rfl⟩ _ ⟨g₂, rfl⟩ _
        let g : Fin (2 ^ (d + 1)) → Q := Fin.append g₁ g₂ ∘ Fin.cast (Nat.two_pow_succ d)
        have hsatg := hQsat g
        rw [FreeGroup.evalWord_solvableWord_succ] at hsatg
        have hL : g ∘ Fin.cast (Nat.two_pow_succ d).symm ∘ Fin.castAdd (2 ^ d) = g₁ :=
          funext fun i ↦ Fin.append_left g₁ g₂ i
        have hR : g ∘ Fin.cast (Nat.two_pow_succ d).symm ∘ Fin.natAdd (2 ^ d) = g₂ :=
          funext fun i ↦ Fin.append_right g₁ g₂ i
        rw [hL, hR] at hsatg
        exact commutatorElement_eq_one_iff_commute.mp hsatg
      have hcomm : IsMulCommutative (Subgroup.derivedSeries Q d) := by
        rw [← ih Q, hVQ]
        exact Subgroup.isMulCommutative_closure hpair
      have hQbot : Subgroup.derivedSeries Q (d + 1) = ⊥ := by
        rw [Subgroup.derivedSeries_succ, Subgroup.commutator_self_eq_bot_iff]
        exact hcomm
      have hmap : (Subgroup.derivedSeries G (d + 1)).map (QuotientGroup.mk' N) = ⊥ := by
        rw [Subgroup.map_derivedSeries_eq (QuotientGroup.mk'_surjective N) (d + 1), hQbot]
      rwa [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hmap

/-- A group `G` satisfies `FreeGroup.solvableWord d` if and only if the `d`-th term
`Subgroup.derivedSeries G d` of its derived series is trivial. -/
theorem satisfiesIdentity_solvableWord_iff (G : Type*) [Group G] (d : ℕ) :
    SatisfiesIdentity G (FreeGroup.solvableWord d) ↔ Subgroup.derivedSeries G d = ⊥ := by
  rw [← verbalSubgroup_singleton_solvableWord, verbalSubgroup_eq_bot_iff_satisfiesIdentitySet,
    satisfiesIdentitySet_iff, Set.forall_mem_singleton]

variable {G : Type*} [Group G]

/-- A group satisfies `FreeGroup.commutatorWord` if and only if its multiplication is
commutative. -/
theorem satisfiesIdentity_commutatorWord_iff_mul_comm :
    SatisfiesIdentity G FreeGroup.commutatorWord ↔ ∀ x y : G, x * y = y * x := by
  rw [satisfiesIdentity_iff]
  constructor
  · intro h x y
    have hxy := h ![x, y]
    simp only [FreeGroup.evalWord_commutatorWord, Matrix.cons_val_zero, Matrix.cons_val_one] at hxy
    exact commutatorElement_eq_one_iff_mul_comm.mp hxy
  · intro h g
    rw [FreeGroup.evalWord_commutatorWord_eq_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (h (g 0) (g 1))

/-- A group satisfies `FreeGroup.nilpotentWord 1` if and only if its multiplication is
commutative. -/
theorem satisfiesIdentity_nilpotentWord_one_iff_mul_comm :
    SatisfiesIdentity G (FreeGroup.nilpotentWord 1) ↔ ∀ x y : G, x * y = y * x := by
  rw [FreeGroup.nilpotentWord_one, satisfiesIdentity_commutatorWord_iff_mul_comm]

/-- A group satisfies `FreeGroup.solvableWord 1` if and only if its multiplication is
commutative. -/
theorem satisfiesIdentity_solvableWord_one_iff_mul_comm :
    SatisfiesIdentity G (FreeGroup.solvableWord 1) ↔ ∀ x y : G, x * y = y * x := by
  rw [FreeGroup.solvableWord_one, satisfiesIdentity_commutatorWord_iff_mul_comm]

/-- A group satisfies `FreeGroup.exponentWord e` if and only if `x ^ e = 1` for every `x : G`. -/
theorem satisfiesIdentity_exponentWord_iff (e : ℕ) :
    SatisfiesIdentity G (FreeGroup.exponentWord e) ↔ ∀ x : G, x ^ e = 1 := by
  rw [satisfiesIdentity_iff]
  exact ⟨fun h x ↦ by simpa using h (fun _ ↦ x), fun h g ↦ by simp [h (g 0)]⟩

end VarietyCharacterizations

section QuasiIdentities

/-- A group quasi-identity (universal Horn clause) over a variable alphabet `α`, consisting of a
finite set of antecedent words `antecedents` and a single consequent word `consequent` in
`FreeGroup α`. -/
@[ext]
structure QuasiIdentity (α : Type*) where
  /-- Finite set of antecedent equations `r = 1` of the quasi-identity. -/
  antecedents : Finset (FreeGroup α)
  /-- Consequent equation `w = 1` of the quasi-identity. -/
  consequent : FreeGroup α

/-- A group `G` satisfies a quasi-identity `q : QuasiIdentity α` if every valuation `g : α → G`
annihilating all words in `q.antecedents` also annihilates `q.consequent`. -/
def QuasiIdentity.Satisfies {α : Type*} (q : QuasiIdentity α) (G : Type*) [Group G] : Prop :=
  ∀ g : α → G,
    (∀ r ∈ q.antecedents, FreeGroup.evalWord r g = 1) → FreeGroup.evalWord q.consequent g = 1

/-- Equivalence characterization of `Group.QuasiIdentity.Satisfies`. -/
@[simp, grind =]
theorem QuasiIdentity.satisfies_iff {α : Type*} {q : QuasiIdentity α} {G : Type*} [Group G] :
    q.Satisfies G ↔
      ∀ g : α → G,
        (∀ r ∈ q.antecedents, FreeGroup.evalWord r g = 1) →
          FreeGroup.evalWord q.consequent g = 1 :=
  Iff.rfl

/-- Group quasi-identities are inherited along injective homomorphisms (subgroups). -/
theorem QuasiIdentity.Satisfies.of_injective {α : Type*} {q : QuasiIdentity α}
    {G H : Type*} [Group G] [Group H] (hH : q.Satisfies H)
    (φ : G →* H) (hφ : Function.Injective φ) : q.Satisfies G := by
  intro g hg
  apply hφ
  rw [FreeGroup.map_evalWord, map_one]
  refine hH (φ ∘ g) fun r hr ↦ ?_
  rw [← FreeGroup.map_evalWord, hg r hr, map_one]

/-- Multiplicatively isomorphic groups satisfy the same quasi-identities. -/
theorem QuasiIdentity.Satisfies.iff_of_mulEquiv {α : Type*} {q : QuasiIdentity α}
    {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    q.Satisfies G ↔ q.Satisfies H :=
  ⟨fun h ↦ h.of_injective e.symm.toMonoidHom e.symm.injective,
    fun h ↦ h.of_injective e.toMonoidHom e.injective⟩

/-- Group quasi-identities are preserved under binary direct products. -/
theorem QuasiIdentity.Satisfies.prod {α : Type*} {q : QuasiIdentity α}
    {G H : Type*} [Group G] [Group H] (hG : q.Satisfies G) (hH : q.Satisfies H) :
    q.Satisfies (G × H) := by
  intro gh hgh
  ext
  · refine (FreeGroup.map_evalWord (MonoidHom.fst G H) q.consequent gh).trans
      (hG (Prod.fst ∘ gh) fun r hr ↦ ?_)
    exact (FreeGroup.map_evalWord (MonoidHom.fst G H) r gh).symm.trans
      (congrArg Prod.fst (hgh r hr))
  · refine (FreeGroup.map_evalWord (MonoidHom.snd G H) q.consequent gh).trans
      (hH (Prod.snd ∘ gh) fun r hr ↦ ?_)
    exact (FreeGroup.map_evalWord (MonoidHom.snd G H) r gh).symm.trans
      (congrArg Prod.snd (hgh r hr))

/-- Group quasi-identities are preserved under arbitrary indexed direct products. -/
theorem QuasiIdentity.Satisfies.pi {α : Type*} {q : QuasiIdentity α}
    {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    (hG : ∀ i, q.Satisfies (G i)) : q.Satisfies (∀ i, G i) := by
  intro g hg
  ext i
  have hi : ∀ r ∈ q.antecedents, FreeGroup.evalWord r (fun j ↦ g j i) = 1 := fun r hr ↦ by
    have hproj := FreeGroup.map_evalWord (Pi.evalMonoidHom G i) r g
    simpa [Function.comp_def, hg r hr] using hproj.symm
  have hcon := hG i (fun j ↦ g j i) hi
  have hproj := FreeGroup.map_evalWord (Pi.evalMonoidHom G i) q.consequent g
  simpa [Function.comp_def, hcon] using hproj

/-- The empty-antecedent quasi-identity `(∅, w)` determined by a word `w : FreeGroup α`. -/
def identityQuasiIdentity {α : Type*} (w : FreeGroup α) : QuasiIdentity α :=
  ⟨∅, w⟩

/-- The antecedent set of `Group.identityQuasiIdentity w` is empty. -/
@[simp, grind =]
theorem identityQuasiIdentity_antecedents {α : Type*} (w : FreeGroup α) :
    (identityQuasiIdentity w).antecedents = ∅ :=
  rfl

/-- The consequent word of `Group.identityQuasiIdentity w` is `w`. -/
@[simp, grind =]
theorem identityQuasiIdentity_consequent {α : Type*} (w : FreeGroup α) :
    (identityQuasiIdentity w).consequent = w :=
  rfl

/-- A group `G` satisfies `identityQuasiIdentity w` if and only if `G` satisfies the identity
`w`. -/
theorem satisfies_identityQuasiIdentity_iff {α G : Type*} [Group G] (w : FreeGroup α) :
    (identityQuasiIdentity w).Satisfies G ↔ SatisfiesIdentity G w := by
  simp [QuasiIdentity.satisfies_iff, satisfiesIdentity_iff]

/-- The 1-variable power quasi-identity `x₀ ^ n = 1 → x₀ = 1`. -/
def powerQuasiIdentity (n : ℕ) : QuasiIdentity (Fin 1) :=
  ⟨{FreeGroup.of 0 ^ n}, FreeGroup.of 0⟩

/-- The antecedent set of `Group.powerQuasiIdentity n` is `{FreeGroup.of 0 ^ n}`. -/
@[simp, grind =]
theorem powerQuasiIdentity_antecedents (n : ℕ) :
    (powerQuasiIdentity n).antecedents = {FreeGroup.of 0 ^ n} :=
  rfl

/-- The consequent word of `Group.powerQuasiIdentity n` is `FreeGroup.of 0`. -/
@[simp, grind =]
theorem powerQuasiIdentity_consequent (n : ℕ) :
    (powerQuasiIdentity n).consequent = FreeGroup.of 0 :=
  rfl

/-- A group `G` satisfies `powerQuasiIdentity n` if and only if every `x : G` with `x ^ n = 1`
satisfies `x = 1`. -/
theorem satisfies_powerQuasiIdentity_iff {G : Type*} [Group G] (n : ℕ) :
    (powerQuasiIdentity n).Satisfies G ↔ ∀ x : G, x ^ n = 1 → x = 1 := by
  simp only [QuasiIdentity.satisfies_iff, powerQuasiIdentity_antecedents,
    powerQuasiIdentity_consequent, Finset.mem_singleton, forall_eq, FreeGroup.evalWord_pow,
    FreeGroup.evalWord_of]
  exact ⟨fun h x hx ↦ h (fun _ ↦ x) hx, fun h g hg ↦ h (g 0) hg⟩

/-- A torsion-free group satisfies `powerQuasiIdentity n` for every nonzero exponent `n ≠ 0`. -/
theorem _root_.IsMulTorsionFree.satisfies_powerQuasiIdentity {G : Type*} [Group G]
    [IsMulTorsionFree G] {n : ℕ} (hn : n ≠ 0) :
    (powerQuasiIdentity n).Satisfies G := by
  rw [satisfies_powerQuasiIdentity_iff]
  intro x hx
  exact (pow_eq_one_iff_left hn).mp hx

/-- Every group with unique roots (`HasUniqueRoots G`) satisfies `powerQuasiIdentity n` for every
nonzero exponent `n ≠ 0`. -/
theorem _root_.HasUniqueRoots.satisfies_powerQuasiIdentity {G : Type*} [Group G]
    [HasUniqueRoots G] {n : ℕ} (hn : n ≠ 0) :
    (powerQuasiIdentity n).Satisfies G :=
  IsMulTorsionFree.satisfies_powerQuasiIdentity hn

/-- A group `G` is torsion-free (`IsMulTorsionFree G`) if and only if it satisfies
`powerQuasiIdentity n` for every nonzero natural number `n ≠ 0`. -/
theorem forall_satisfies_powerQuasiIdentity_iff (G : Type*) [Group G] :
    (∀ n : ℕ, n ≠ 0 → (powerQuasiIdentity n).Satisfies G) ↔ IsMulTorsionFree G := by
  constructor
  · intro h
    refine IsMulTorsionFree.of_not_isOfFinOrder fun x hx hfin ↦ hx ?_
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    exact (satisfies_powerQuasiIdentity_iff n).mp (h n hn.ne') x hpow
  · intro hG n hn
    exact hG.satisfies_powerQuasiIdentity hn

/-- Satisfaction of `powerQuasiIdentity 2` fails on the quotient `Multiplicative (ZMod 2)` of the
torsion-free group `Multiplicative ℤ`, witnessing that group quasi-identities are not preserved
under surjective homomorphisms. -/
theorem not_satisfies_powerQuasiIdentity_two_zmod_two :
    ¬ (powerQuasiIdentity 2).Satisfies (Multiplicative (ZMod 2)) := by
  rw [satisfies_powerQuasiIdentity_iff]
  intro h
  have h1 : (Multiplicative.ofAdd (1 : ZMod 2)) ^ 2 = 1 := by decide
  have h10 : (1 : ZMod 2) = 0 := Multiplicative.ofAdd.injective (h _ h1)
  revert h10
  decide

/-- The `k`-variable quasi-identity `⋀_{r ∈ R} (r = 1) → w₀ = 1` expressing avoidance of a finitely
presented monolithic marked quotient `⟨Fin k | R⟩` with monolith generator `w₀`. -/
def avoidsMonolithicQuasiIdentity {k : ℕ} (R : Finset (FreeGroup (Fin k)))
    (w₀ : FreeGroup (Fin k)) : QuasiIdentity (Fin k) :=
  ⟨R, w₀⟩

/-- The antecedent set of `Group.avoidsMonolithicQuasiIdentity R w₀` is `R`. -/
@[simp, grind =]
theorem avoidsMonolithicQuasiIdentity_antecedents {k : ℕ} (R : Finset (FreeGroup (Fin k)))
    (w₀ : FreeGroup (Fin k)) :
    (avoidsMonolithicQuasiIdentity R w₀).antecedents = R :=
  rfl

/-- The consequent word of `Group.avoidsMonolithicQuasiIdentity R w₀` is `w₀`. -/
@[simp, grind =]
theorem avoidsMonolithicQuasiIdentity_consequent {k : ℕ} (R : Finset (FreeGroup (Fin k)))
    (w₀ : FreeGroup (Fin k)) :
    (avoidsMonolithicQuasiIdentity R w₀).consequent = w₀ :=
  rfl

end QuasiIdentities

section Witnesses

/-- Nontrivial positive witness for `SatisfiesIdentity`: `Multiplicative ℤ` satisfies
`FreeGroup.commutatorWord`. -/
theorem exists_nontrivial_satisfiesIdentity :
    Nontrivial (Multiplicative ℤ) ∧
      SatisfiesIdentity (Multiplicative ℤ) FreeGroup.commutatorWord :=
  ⟨inferInstance, satisfiesIdentity_commutatorWord_iff_mul_comm.mpr mul_comm⟩

/-- Nontrivial negative witness for `SatisfiesIdentity`: `Equiv.Perm (Fin 3)` does not satisfy
`FreeGroup.commutatorWord`. -/
theorem exists_nontrivial_not_satisfiesIdentity :
    Nontrivial (Equiv.Perm (Fin 3)) ∧
      ¬ SatisfiesIdentity (Equiv.Perm (Fin 3)) FreeGroup.commutatorWord := by
  refine ⟨inferInstance, ?_⟩
  rw [satisfiesIdentity_commutatorWord_iff_mul_comm]
  intro hcomm
  have h := hcomm (Equiv.swap 0 1) (Equiv.swap 1 2)
  have h0 := Equiv.Perm.ext_iff.mp h 0
  revert h0
  decide

/-- Nontrivial positive witness for `SatisfiesIdentitySet`: `Multiplicative ℤ` satisfies
`{FreeGroup.commutatorWord}`. -/
theorem exists_nontrivial_satisfiesIdentitySet :
    Nontrivial (Multiplicative ℤ) ∧
      SatisfiesIdentitySet (Multiplicative ℤ) {FreeGroup.commutatorWord} := by
  refine ⟨inferInstance, fun w hw ↦ ?_⟩
  rw [Set.mem_singleton_iff.mp hw]
  exact exists_nontrivial_satisfiesIdentity.2

/-- Nontrivial negative witness for `SatisfiesIdentitySet`: `Equiv.Perm (Fin 3)` does not satisfy
`{FreeGroup.commutatorWord}`. -/
theorem exists_nontrivial_not_satisfiesIdentitySet :
    Nontrivial (Equiv.Perm (Fin 3)) ∧
      ¬ SatisfiesIdentitySet (Equiv.Perm (Fin 3)) {FreeGroup.commutatorWord} := by
  refine ⟨inferInstance, fun h ↦ ?_⟩
  exact exists_nontrivial_not_satisfiesIdentity.2 (h _ (Set.mem_singleton _))

/-- Two-variable square-cancellation quasi-identity `(x₀ * x₁⁻¹) ^ 2 = 1 → x₀ * x₁⁻¹ = 1`, which
admits non-identity satisfying assignments `g 0 = g 1 ≠ 1` in any nontrivial torsion-free group. -/
private def sqCancelQuasiIdentity : QuasiIdentity (Fin 2) :=
  ⟨{(FreeGroup.of 0 * (FreeGroup.of 1)⁻¹) ^ 2}, FreeGroup.of 0 * (FreeGroup.of 1)⁻¹⟩

/-- Nontrivial positive witness for `QuasiIdentity.Satisfies` with an active non-identity tuple
satisfying all antecedents in `Multiplicative ℤ`, paired with a nontrivial negative witness in
`Multiplicative (ZMod 2)`. -/
theorem exists_nontrivial_quasiIdentity_satisfies_and_not :
    ∃ q : QuasiIdentity (Fin 2),
      Nontrivial (Multiplicative ℤ) ∧
      q.Satisfies (Multiplicative ℤ) ∧
      (∃ g : Fin 2 → Multiplicative ℤ,
        g ≠ 1 ∧ ∀ r ∈ q.antecedents, FreeGroup.evalWord r g = 1) ∧
      Nontrivial (Multiplicative (ZMod 2)) ∧
      ¬ q.Satisfies (Multiplicative (ZMod 2)) := by
  refine ⟨sqCancelQuasiIdentity, inferInstance, ?_, ?_, inferInstance, ?_⟩
  · intro g hg
    have hsq : (g 0 * (g 1)⁻¹) ^ 2 = 1 := by
      simpa [sqCancelQuasiIdentity] using hg _ (Finset.mem_singleton_self _)
    simpa [sqCancelQuasiIdentity] using (sq_eq_one.mp hsq)
  · refine ⟨fun _ ↦ Multiplicative.ofAdd (1 : ℤ), ?_, ?_⟩
    · intro htriv
      have h0 : Multiplicative.ofAdd (1 : ℤ) = 1 := congrFun htriv 0
      exact one_ne_zero (Multiplicative.ofAdd.injective h0)
    · intro r hr
      rw [Finset.mem_singleton.mp hr]
      simp
  · intro hsat
    let g : Fin 2 → Multiplicative (ZMod 2) := ![Multiplicative.ofAdd 1, 1]
    have hant : ∀ r ∈ sqCancelQuasiIdentity.antecedents, FreeGroup.evalWord r g = 1 := by
      intro r hr
      rw [Finset.mem_singleton.mp hr]
      simp only [FreeGroup.evalWord_pow, FreeGroup.evalWord_mul, FreeGroup.evalWord_inv,
        FreeGroup.evalWord_of, g, Matrix.cons_val_zero, Matrix.cons_val_one, inv_one, mul_one]
      decide
    have hcon := hsat g hant
    simp only [sqCancelQuasiIdentity, FreeGroup.evalWord_mul, FreeGroup.evalWord_inv,
      FreeGroup.evalWord_of, g, Matrix.cons_val_zero, Matrix.cons_val_one,
      inv_one, mul_one] at hcon
    have h10 : (1 : ZMod 2) = 0 := Multiplicative.ofAdd.injective hcon
    revert h10
    decide

end Witnesses

end Group
