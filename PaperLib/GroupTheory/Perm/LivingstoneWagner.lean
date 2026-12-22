module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination

import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Ordered Distinct Embeddings, Boolean Incidence Operators, and the Livingstone–Wagner Theorem

This module develops the group-action combinatorics of ordered distinct $t$-element embeddings
`Fin t ↪ α` and $t$-element subsets `Set.powersetCard α t`, the algebraic theory of upward and
downward Boolean subset incidence operators `Finset.upOp` and `Finset.downOp` on `Finset α → R`,
and Livingstone and Wagner's 1965 set-orbit monotonicity and $m$-homogeneity descent theorem.

## Main declarations

- `Function.Embedding.truncate`, `Function.Embedding.compPerm`,
  `Function.Embedding.underlyingPowersetCard`,
  `Function.Embedding.underlyingPowersetCard_surjective`,
  `Function.Embedding.underlyingPowersetCard_eq_iff`: truncation `Fin s ↪ α` ($s \le t$), right
  coordinate reindexing by `Equiv.Perm (Fin t)`, the equivariant forgetful projection onto
  `Set.powersetCard α t`, surjectivity, and the symmetric-group fiber characterization.
- `MulAction.stabilizer_finEmb_eq_fixingSubgroup`, `MulAction.stabilizer_finEmb_eq_iInf`,
  `MulAction.stabilizer_finEmb_le_stabilizer_underlyingPowersetCard`,
  `MulAction.quotientStabilizerEquivOfPretransitive`,
  `MulAction.index_stabilizer_finEmb`, `MulAction.index_stabilizer_powersetCard`,
  `Equiv.Perm.isMultiplyPretransitive_alternatingGroup`: stabilizer bridges to `fixingSubgroup`
  and setwise stabilizers, left-coset orbit bijections, falling-factorial and binomial index
  formulas under `MulAction.IsMultiplyPretransitive`, and $(|\alpha| - 2)$-pretransitivity of
  `alternatingGroup α` for $t + 2 \le |\alpha|$.
- `Finset.upOp`, `Finset.downOp`, `Finset.upLinearMap`, `Finset.downLinearMap`,
  `Finset.sum_upOp_mul`, `Finset.downOp_upOp_sub_upOp_downOp`,
  `Finset.sum_upOp_sq_sub_sum_downOp_sq`, `Finset.eq_zero_of_upOp_eq_zero`: Boolean subset
  incidence operators over a commutative ring $R$, formal adjointness, the exact rank commutator
  $((D \circ U - U \circ D) f)(A) = (|\alpha| - 2|A|) f(A)$, the quadratic energy identity, and
  lower-half kernel vanishing ($2k < |\alpha|$) over linearly ordered fields and $\mathbb{Q}$.
- `Set.powersetCard.liftOrbitFun`, `Set.powersetCard.orbitUpLinearMap`,
  `Set.powersetCard.orbitUpLinearMap_injective`, `Set.powersetCard.orbitRelQuotientComplEquiv`,
  `Set.powersetCard.natCard_orbitRel_quotient_compl`,
  `Set.powersetCard.natCard_orbitRel_quotient_le_succ`,
  `Set.powersetCard.natCard_orbitRel_quotient_le`,
  `Set.powersetCard.isPretransitive_of_le`,
  `Set.powersetCard.card_orbitRel_quotient_bot_fin_four_one_lt_two`,
  `Set.powersetCard.not_injective_orbitUpLinearMap_bot_fin_four_two`: the Livingstone–Wagner
  $\mathbb{Q}$-linear upward orbit operator, complement orbit bijection
  $n_k(G) = n_{|\alpha|-k}(G)$, set-orbit monotonicity across $k \le m$ with $k + m \le |\alpha|$,
  homogeneity descent, and middle-rank sharpness witnesses on `Fin 4`.
-/

@[expose] public section

section OrderedEmbeddingsAndPowersetCard

namespace Function.Embedding

variable {α : Type*} {s t : ℕ}

/-- For any type $\alpha$ and $t \in \mathbb{N}$, `Nat.card (Fin t ↪ α)` equals the falling
factorial `(Nat.card α).descFactorial t`, using `Nat.card α = 0` when $\alpha$ is infinite. -/
theorem natCard_fin_eq_descFactorial (α : Type*) (t : ℕ) :
    Nat.card (Fin t ↪ α) = (Nat.card α).descFactorial t := by
  rcases fintypeOrInfinite α with hα | hα
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_embedding_eq,
      Fintype.card_fin]
  · rcases t with _ | t
    · simp
    · have : Infinite (Fin (t + 1) ↪ α) :=
        Infinite.of_surjective _ (Set.powersetCard.ofFinEmb_surjective (t + 1) α)
      simp [Nat.card_eq_zero_of_infinite]

/-- Truncation of an ordered distinct $t$-element embedding $u : \mathrm{Fin}\,t \hookrightarrow
\alpha$ to its first $s$ coordinates along $h : s \le t$. -/
def truncate (h : s ≤ t) (u : Fin t ↪ α) : Fin s ↪ α :=
  (Fin.castLEEmb h).trans u

/-- Definitional unfolding of `Function.Embedding.truncate`. -/
lemma truncate_def (h : s ≤ t) (u : Fin t ↪ α) :
    u.truncate h = (Fin.castLEEmb h).trans u := rfl

/-- Pointwise evaluation of `Function.Embedding.truncate` at `i : Fin s`. -/
@[simp, grind =] lemma truncate_apply (h : s ≤ t) (u : Fin t ↪ α) (i : Fin s) :
    u.truncate h i = u (Fin.castLE h i) := rfl

/-- Composition law for nested truncations of `Fin t ↪ α`. -/
@[simp, grind =] lemma truncate_truncate {r : ℕ} (hrs : r ≤ s) (hst : s ≤ t) (u : Fin t ↪ α) :
    (u.truncate hst).truncate hrs = u.truncate (hrs.trans hst) := rfl

/-- Truncating `u : Fin t ↪ α` along `le_refl t` returns `u`. -/
@[simp, grind =] lemma truncate_refl (u : Fin t ↪ α) : u.truncate (le_refl t) = u := rfl

/-- Right coordinate reindexing of $u : \mathrm{Fin}\,t \hookrightarrow \alpha$ by a permutation
$\pi \in \mathrm{Perm}(\mathrm{Fin}\,t)$, sending $i$ to $u(\pi(i))$. -/
def compPerm (u : Fin t ↪ α) (π : Equiv.Perm (Fin t)) : Fin t ↪ α :=
  π.toEmbedding.trans u

/-- Definitional unfolding of `Function.Embedding.compPerm`. -/
lemma compPerm_def (u : Fin t ↪ α) (π : Equiv.Perm (Fin t)) :
    u.compPerm π = π.toEmbedding.trans u := rfl

/-- Pointwise evaluation of `Function.Embedding.compPerm` at `i : Fin t`. -/
@[simp, grind =] lemma compPerm_apply (u : Fin t ↪ α) (π : Equiv.Perm (Fin t)) (i : Fin t) :
    u.compPerm π i = u (π i) := rfl

/-- Reindexing `u : Fin t ↪ α` by the identity permutation leaves `u` unchanged. -/
@[simp, grind =] lemma compPerm_one (u : Fin t ↪ α) : u.compPerm 1 = u := rfl

/-- Right action composition law for `Function.Embedding.compPerm`. -/
@[simp, grind =] lemma compPerm_mul (u : Fin t ↪ α) (π₁ π₂ : Equiv.Perm (Fin t)) :
    u.compPerm (π₁ * π₂) = (u.compPerm π₁).compPerm π₂ := rfl

/-- The forgetful map sending an ordered distinct $t$-element embedding
$u : \mathrm{Fin}\,t \hookrightarrow \alpha$ to its underlying $t$-element subset in
`Set.powersetCard α t`. -/
def underlyingPowersetCard (u : Fin t ↪ α) : Set.powersetCard α t :=
  Set.powersetCard.ofFinEmb t α u

/-- Definitional unfolding of `Function.Embedding.underlyingPowersetCard`. -/
lemma underlyingPowersetCard_def (u : Fin t ↪ α) :
    u.underlyingPowersetCard = Set.powersetCard.ofFinEmb t α u := rfl

/-- Underlying `Finset α` of `u.underlyingPowersetCard` as `Finset.univ.map u`. -/
@[simp, grind =] lemma val_underlyingPowersetCard (u : Fin t ↪ α) :
    (u.underlyingPowersetCard : Finset α) = Finset.univ.map u :=
  Set.powersetCard.val_ofFinEmb t α u

/-- Underlying `Set α` of `u.underlyingPowersetCard` as `Set.range u`. -/
@[simp, grind =] lemma coe_underlyingPowersetCard (u : Fin t ↪ α) :
    (u.underlyingPowersetCard : Set α) = Set.range u :=
  Set.powersetCard.coe_ofFinEmb t α u

/-- Membership in `u.underlyingPowersetCard` is equivalent to lying in the image of `u`. -/
@[simp, grind =] lemma mem_underlyingPowersetCard_iff (u : Fin t ↪ α) (a : α) :
    a ∈ u.underlyingPowersetCard ↔ ∃ i : Fin t, u i = a :=
  Set.powersetCard.mem_ofFinEmb_iff_mem_range t α u a

/-- Every entry `u i` belongs to the underlying $t$-element subset `u.underlyingPowersetCard`. -/
lemma apply_mem_underlyingPowersetCard (u : Fin t ↪ α) (i : Fin t) :
    u i ∈ u.underlyingPowersetCard :=
  (mem_underlyingPowersetCard_iff u (u i)).mpr ⟨i, rfl⟩

/-- Every $t$-element subset $A \in \mathcal{P}_t(\alpha)$ is the underlying subset of some
embedding $u : \mathrm{Fin}\,t \hookrightarrow \alpha$. -/
theorem underlyingPowersetCard_surjective :
    Function.Surjective (underlyingPowersetCard (α := α) (t := t)) :=
  Set.powersetCard.ofFinEmb_surjective t α

/-- Reindexing `u : Fin t ↪ α` by a permutation of `Fin t` preserves `u.underlyingPowersetCard`. -/
@[simp, grind =] lemma underlyingPowersetCard_compPerm (u : Fin t ↪ α) (π : Equiv.Perm (Fin t)) :
    (u.compPerm π).underlyingPowersetCard = u.underlyingPowersetCard := by
  apply SetLike.ext; intro a; simp only [mem_underlyingPowersetCard_iff, compPerm_apply]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨π k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨π.symm k, by simp [hk]⟩⟩

/-- Fiber characterization of `Function.Embedding.underlyingPowersetCard`: two embeddings
$u, v : \mathrm{Fin}\,t \hookrightarrow \alpha$ determine the same $t$-element subset if and only
if $v = \pi.\mathrm{toEmbedding}.\mathrm{trans}\,u$ for some
$\pi \in \mathrm{Perm}(\mathrm{Fin}\,t)$. -/
theorem underlyingPowersetCard_eq_iff (u v : Fin t ↪ α) :
    u.underlyingPowersetCard = v.underlyingPowersetCard ↔
      ∃ π : Equiv.Perm (Fin t), v = π.toEmbedding.trans u := by
  constructor
  · intro h
    have hmem : ∀ i : Fin t, ∃ j : Fin t, u j = v i := fun i ↦
      (mem_underlyingPowersetCard_iff u (v i)).mp (h ▸ v.apply_mem_underlyingPowersetCard i)
    choose f hf using hmem
    have hfinj : Function.Injective f := fun i₁ i₂ hfeq ↦
      v.injective (by rw [← hf i₁, ← hf i₂, hfeq])
    exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj),
      (Function.Embedding.ext hf).symm⟩
  · rintro ⟨π, rfl⟩
    exact (u.underlyingPowersetCard_compPerm π).symm

section Equivariance

variable {G : Type*} [Group G] [MulAction G α]

/-- Truncation of ordered embeddings is $G$-equivariant. -/
@[simp, grind =] lemma truncate_smul (h : s ≤ t) (g : G) (u : Fin t ↪ α) :
    (g • u).truncate h = g • u.truncate h := rfl

/-- Right coordinate reindexing of ordered embeddings commutes with the left $G$-action. -/
@[simp, grind =] lemma compPerm_smul (g : G) (u : Fin t ↪ α) (π : Equiv.Perm (Fin t)) :
    (g • u).compPerm π = g • u.compPerm π := rfl

/-- The forgetful projection `Function.Embedding.underlyingPowersetCard` is $G$-equivariant. -/
@[simp, grind =] lemma underlyingPowersetCard_smul [DecidableEq α] (g : G) (u : Fin t ↪ α) :
    (g • u).underlyingPowersetCard = g • u.underlyingPowersetCard :=
  (Set.powersetCard.mulActionHom_of_embedding G α t).map_smul' g u

end Equivariance

end Function.Embedding

namespace Set.powersetCard

variable {G α : Type*} [Group G] [DecidableEq α] [MulAction G α] {t : ℕ}

/-- Membership characterization for the pointwise action of $G$ on `Set.powersetCard α t`. -/
@[simp, grind =] lemma mem_smul_iff (g : G) (A : Set.powersetCard α t) (a : α) :
    a ∈ g • A ↔ ∃ x ∈ A, g • x = a := by
  rw [← Set.powersetCard.mem_coe_iff, Set.powersetCard.coe_smul, Finset.mem_smul_finset]
  simp [Set.powersetCard.mem_coe_iff]

end Set.powersetCard

end OrderedEmbeddingsAndPowersetCard

section StabilizersCosetsAndAlternating

namespace MulAction

variable (G : Type*) [Group G] {α : Type*} [MulAction G α] {s t : ℕ}

/-- The stabilizer in $G$ of an ordered embedding $u : \mathrm{Fin}\,t \hookrightarrow \alpha$
coincides with the pointwise fixing subgroup `fixingSubgroup G (Set.range u)`. -/
@[grind =] theorem stabilizer_finEmb_eq_fixingSubgroup (u : Fin t ↪ α) :
    stabilizer G u = fixingSubgroup G (Set.range u) := by
  ext g; simp [mem_stabilizer_iff, Function.Embedding.ext_iff, mem_fixingSubgroup_iff]

/-- The stabilizer in $G$ of $u : \mathrm{Fin}\,t \hookrightarrow \alpha$ equals the intersection
$\bigcap_{i : \mathrm{Fin}\,t} \mathrm{Stab}_G(u(i))$ of the point stabilizers of its entries. -/
theorem stabilizer_finEmb_eq_iInf (u : Fin t ↪ α) :
    stabilizer G u = ⨅ i : Fin t, stabilizer G (u i) := by
  ext g; simp [mem_stabilizer_iff, Function.Embedding.ext_iff, Subgroup.mem_iInf]

/-- Truncating $u : \mathrm{Fin}\,t \hookrightarrow \alpha$ along $h : s \le t$ enlarges its
pointwise stabilizer: $\mathrm{Stab}_G(u) \le \mathrm{Stab}_G(u|_s)$. -/
theorem stabilizer_finEmb_le_truncate (h : s ≤ t) (u : Fin t ↪ α) :
    stabilizer G u ≤ stabilizer G (u.truncate h) := by
  intro g hg; rw [mem_stabilizer_iff, Function.Embedding.ext_iff] at hg ⊢
  exact fun i ↦ hg (Fin.castLE h i)

/-- Reindexing `u : Fin t ↪ α` by a permutation of `Fin t` leaves its pointwise stabilizer
unchanged. -/
@[simp] lemma stabilizer_finEmb_compPerm (u : Fin t ↪ α) (π : Equiv.Perm (Fin t)) :
    stabilizer G (u.compPerm π) = stabilizer G u := by
  rw [stabilizer_finEmb_eq_fixingSubgroup, stabilizer_finEmb_eq_fixingSubgroup]
  congr 1; ext a; simp only [Set.mem_range, Function.Embedding.compPerm_apply]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨π i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨π.symm i, by simp [hi]⟩⟩

/-- Every element fixing $u : \mathrm{Fin}\,t \hookrightarrow \alpha$ coordinatewise also fixes its
underlying $t$-element subset `u.underlyingPowersetCard` setwise. -/
theorem stabilizer_finEmb_le_stabilizer_underlyingPowersetCard [DecidableEq α] (u : Fin t ↪ α) :
    stabilizer G u ≤ stabilizer G u.underlyingPowersetCard := by
  intro g hg; rw [mem_stabilizer_iff] at hg ⊢; rw [← u.underlyingPowersetCard_smul g, hg]

/-- Reindexing `u : Fin t ↪ α` by a permutation of `Fin t` leaves the setwise stabilizer of
`u.underlyingPowersetCard` unchanged. -/
lemma stabilizer_underlyingPowersetCard_compPerm [DecidableEq α] (u : Fin t ↪ α)
    (π : Equiv.Perm (Fin t)) :
    stabilizer G (u.compPerm π).underlyingPowersetCard =
      stabilizer G u.underlyingPowersetCard := by
  rw [u.underlyingPowersetCard_compPerm π]

/-- For $t = 1$, the stabilizer of $u : \mathrm{Fin}\,1 \hookrightarrow \alpha$ equals the point
stabilizer $\mathrm{Stab}_G(u(0))$. -/
@[simp] theorem stabilizer_finEmb_one_eq (u : Fin 1 ↪ α) :
    stabilizer G u = stabilizer G (u 0) := by
  ext g; simp [mem_stabilizer_iff, Function.Embedding.ext_iff, Fin.forall_fin_one]

/-- For $t = 1$, the setwise stabilizer of `u.underlyingPowersetCard` coincides with the point
stabilizer $\mathrm{Stab}_G(u(0))$. -/
@[simp] theorem stabilizer_underlyingPowersetCard_one_eq [DecidableEq α] (u : Fin 1 ↪ α) :
    stabilizer G u.underlyingPowersetCard = stabilizer G (u 0) := by
  refine le_antisymm (fun g hg ↦ ?_)
    (stabilizer_finEmb_one_eq G u ▸ stabilizer_finEmb_le_stabilizer_underlyingPowersetCard G u)
  have hmem : g • u 0 ∈ u.underlyingPowersetCard := by
    rw [← mem_stabilizer_iff.mp hg, Set.powersetCard.mem_smul_iff]
    exact ⟨u 0, u.apply_mem_underlyingPowersetCard 0, rfl⟩
  obtain ⟨i, hi⟩ := (u.mem_underlyingPowersetCard_iff (g • u 0)).mp hmem
  exact mem_stabilizer_iff.mpr (Fin.eq_zero i ▸ hi.symm)

/-- For a pretransitive $G$-action on $X$ and a basepoint $x \in X$, the canonical left-coset orbit
evaluation map `MulAction.ofQuotientStabilizer G x` upgrades to a $G$-equivariant bijection
$G \mathbin{\!/\!} \mathrm{Stab}_G(x) \simeq X$. -/
noncomputable def quotientStabilizerEquivOfPretransitive {X : Type*} [MulAction G X]
    [IsPretransitive G X] (x : X) :
    G ⧸ stabilizer G x ≃ X :=
  (orbitEquivQuotientStabilizer G x).symm.trans
    ((Set.equivOfEq (orbit_eq_univ G x)).trans (Equiv.Set.univ X))

/-- Definitional unfolding of `MulAction.quotientStabilizerEquivOfPretransitive`. -/
lemma quotientStabilizerEquivOfPretransitive_def {X : Type*} [MulAction G X]
    [IsPretransitive G X] (x : X) :
    quotientStabilizerEquivOfPretransitive G x =
      (orbitEquivQuotientStabilizer G x).symm.trans
        ((Set.equivOfEq (orbit_eq_univ G x)).trans (Equiv.Set.univ X)) := rfl

/-- Pointwise evaluation of `MulAction.quotientStabilizerEquivOfPretransitive` agrees with
`MulAction.ofQuotientStabilizer`. -/
@[simp, grind =] lemma quotientStabilizerEquivOfPretransitive_apply {X : Type*} [MulAction G X]
    [IsPretransitive G X] (x : X) (q : G ⧸ stabilizer G x) :
    quotientStabilizerEquivOfPretransitive G x q = ofQuotientStabilizer G x q := rfl

/-- On a coset `(g : G ⧸ stabilizer G x)`, `MulAction.quotientStabilizerEquivOfPretransitive G x`
evaluates to `g • x`. -/
@[simp, grind =] lemma quotientStabilizerEquivOfPretransitive_mk {X : Type*} [MulAction G X]
    [IsPretransitive G X] (x : X) (g : G) :
    quotientStabilizerEquivOfPretransitive G x (g : G ⧸ stabilizer G x) = g • x := rfl

/-- `MulAction.quotientStabilizerEquivOfPretransitive` is $G$-equivariant. -/
lemma quotientStabilizerEquivOfPretransitive_smul {X : Type*} [MulAction G X]
    [IsPretransitive G X] (x : X) (g : G) (q : G ⧸ stabilizer G x) :
    quotientStabilizerEquivOfPretransitive G x (g • q) =
      g • quotientStabilizerEquivOfPretransitive G x q :=
  ofQuotientStabilizer_smul G x g q

/-- The inverse of `MulAction.quotientStabilizerEquivOfPretransitive` is $G$-equivariant. -/
@[simp] lemma quotientStabilizerEquivOfPretransitive_symm_smul {X : Type*} [MulAction G X]
    [IsPretransitive G X] (x : X) (g : G) (y : X) :
    (quotientStabilizerEquivOfPretransitive G x).symm (g • y) =
      g • (quotientStabilizerEquivOfPretransitive G x).symm y := by
  apply (quotientStabilizerEquivOfPretransitive G x).injective
  rw [quotientStabilizerEquivOfPretransitive_smul, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]

/-- Under $t$-pretransitivity of $G$ on $\alpha$, the left coset space
$G \mathbin{\!/\!} \mathrm{Stab}_G(u)$ is $G$-equivariantly bijective to `Fin t ↪ α`. -/
noncomputable def quotientStabilizerFinEmbEquiv [IsMultiplyPretransitive G α t]
    (u : Fin t ↪ α) :
    G ⧸ stabilizer G u ≃ (Fin t ↪ α) :=
  quotientStabilizerEquivOfPretransitive G u

/-- On a coset `(g : G ⧸ stabilizer G u)`, `MulAction.quotientStabilizerFinEmbEquiv G u` evaluates
to `g • u`. -/
@[simp, grind =] lemma quotientStabilizerFinEmbEquiv_mk [IsMultiplyPretransitive G α t]
    (u : Fin t ↪ α) (g : G) :
    quotientStabilizerFinEmbEquiv G u (g : G ⧸ stabilizer G u) = g • u := rfl

/-- Under $t$-pretransitivity of $G$ on $\alpha$, the left coset space
$G \mathbin{\!/\!} \mathrm{Stab}_G(A)$ is $G$-equivariantly bijective to `Set.powersetCard α t`. -/
noncomputable def quotientStabilizerPowersetCardEquiv [DecidableEq α]
    [hmt : IsMultiplyPretransitive G α t] (A : Set.powersetCard α t) :
    G ⧸ stabilizer G A ≃ Set.powersetCard α t :=
  have : IsPretransitive G (Set.powersetCard α t) :=
    Set.powersetCard.isPretransitive_of_isMultiplyPretransitive G hmt
  quotientStabilizerEquivOfPretransitive G A

/-- On a coset `(g : G ⧸ stabilizer G A)`, `MulAction.quotientStabilizerPowersetCardEquiv G A`
evaluates to `g • A`. -/
@[simp, grind =] lemma quotientStabilizerPowersetCardEquiv_mk [DecidableEq α]
    [IsMultiplyPretransitive G α t] (A : Set.powersetCard α t) (g : G) :
    quotientStabilizerPowersetCardEquiv G A (g : G ⧸ stabilizer G A) = g • A := rfl

/-- The forgetful projection `Function.Embedding.underlyingPowersetCard` intertwines the canonical
left-coset evaluation maps on `G ⧸ stabilizer G u` and
`G ⧸ stabilizer G u.underlyingPowersetCard`. -/
theorem underlyingPowersetCard_ofQuotientStabilizer [DecidableEq α] (u : Fin t ↪ α)
    (q : G ⧸ stabilizer G u) :
    (ofQuotientStabilizer G u q).underlyingPowersetCard =
      ofQuotientStabilizer G u.underlyingPowersetCard
        (Quotient.map' id
          (fun _ _ h ↦ QuotientGroup.leftRel_apply.mpr
            (stabilizer_finEmb_le_stabilizer_underlyingPowersetCard G u
              (QuotientGroup.leftRel_apply.mp h))) q) := by
  induction q using QuotientGroup.induction_on with
  | H g => exact u.underlyingPowersetCard_smul g

/-- Under $t$-pretransitivity of $G$ on $\alpha$, the subgroup index `(stabilizer G u).index`
equals the falling factorial `(Nat.card α).descFactorial t`. -/
theorem index_stabilizer_finEmb [IsMultiplyPretransitive G α t] (u : Fin t ↪ α) :
    (stabilizer G u).index = (Nat.card α).descFactorial t := by
  rw [Subgroup.index_eq_card, Nat.card_congr (quotientStabilizerFinEmbEquiv G u),
    Function.Embedding.natCard_fin_eq_descFactorial]

/-- On a `Fintype` carrier $\alpha$, `(stabilizer G u).index = (Fintype.card α).descFactorial t`
whenever $G$ acts $t$-pretransitively on $\alpha$. -/
theorem index_stabilizer_finEmb_fintype [Fintype α] [IsMultiplyPretransitive G α t]
    (u : Fin t ↪ α) :
    (stabilizer G u).index = (Fintype.card α).descFactorial t := by
  rw [index_stabilizer_finEmb, Nat.card_eq_fintype_card]

/-- Under $t$-pretransitivity with $t \le \mathrm{Nat.card}\,\alpha$, the index of `stabilizer G u`
equals $|\alpha|! / (|\alpha| - t)!$. -/
theorem index_stabilizer_finEmb_eq_factorial_div [IsMultiplyPretransitive G α t] (u : Fin t ↪ α)
    (ht : t ≤ Nat.card α) :
    (stabilizer G u).index = (Nat.card α).factorial / (Nat.card α - t).factorial := by
  rw [index_stabilizer_finEmb, Nat.descFactorial_eq_div ht]

/-- Under $t$-pretransitivity of $G$ on $\alpha$, the subgroup index `(stabilizer G A).index`
equals `(Nat.card α).choose t`. -/
theorem index_stabilizer_powersetCard [DecidableEq α] [IsMultiplyPretransitive G α t]
    (A : Set.powersetCard α t) :
    (stabilizer G A).index = (Nat.card α).choose t := by
  rw [Subgroup.index_eq_card, Nat.card_congr (quotientStabilizerPowersetCardEquiv G A),
    Set.powersetCard.card]

/-- On a `Fintype` carrier $\alpha$, `(stabilizer G A).index = (Fintype.card α).choose t` whenever
$G$ acts $t$-pretransitively on $\alpha$. -/
theorem index_stabilizer_powersetCard_fintype [Fintype α] [DecidableEq α]
    [IsMultiplyPretransitive G α t] (A : Set.powersetCard α t) :
    (stabilizer G A).index = (Fintype.card α).choose t := by
  rw [index_stabilizer_powersetCard, Nat.card_eq_fintype_card]

/-- For a finite group $G$ acting $t$-pretransitively on $\alpha$ with $t \le |\alpha|$, the ratio
of the setwise stabilizer order to the pointwise stabilizer order of $u : \mathrm{Fin}\,t
\hookrightarrow \alpha$ equals $t!$. -/
theorem natCard_stabilizer_underlyingPowersetCard_div [Finite G] [DecidableEq α]
    [IsMultiplyPretransitive G α t] (u : Fin t ↪ α) (ht : t ≤ Nat.card α) :
    Nat.card (stabilizer G u.underlyingPowersetCard) / Nat.card (stabilizer G u) =
      t.factorial := by
  have hrel := Subgroup.relIndex_mul_index
    (stabilizer_finEmb_le_stabilizer_underlyingPowersetCard G u)
  rw [index_stabilizer_finEmb, index_stabilizer_powersetCard,
    Nat.descFactorial_eq_factorial_mul_choose] at hrel
  have hrel_eq : (stabilizer G u).relIndex (stabilizer G u.underlyingPowersetCard) =
      t.factorial := Nat.eq_of_mul_eq_mul_right (Nat.choose_pos ht) hrel
  have hlag := Subgroup.relIndex_mul_card (H := stabilizer G u)
    (K := stabilizer G u.underlyingPowersetCard)
  rw [inf_of_le_left (stabilizer_finEmb_le_stabilizer_underlyingPowersetCard G u),
    hrel_eq] at hlag
  exact (Nat.eq_div_of_mul_eq_left Nat.card_pos.ne' hlag).symm

/-- For a finite group $G$ acting $t$-pretransitively on $\alpha$ with $1 \le t \le |\alpha|$, the
ratio $|\mathrm{Stab}_G(u|_{t-1})| / |\mathrm{Stab}_G(u)|$ equals $|\alpha| - t + 1$. -/
theorem natCard_stabilizer_truncate_pred_div [Finite G] [IsMultiplyPretransitive G α t]
    (u : Fin t ↪ α) (ht1 : 1 ≤ t) (ht : t ≤ Nat.card α) :
    Nat.card (stabilizer G (u.truncate (Nat.sub_le t 1))) / Nat.card (stabilizer G u) =
      Nat.card α - t + 1 := by
  have : Finite α := Nat.finite_of_card_ne_zero (by omega)
  have : IsMultiplyPretransitive G α (t - 1) :=
    isMultiplyPretransitive_of_le (n := t) (Nat.sub_le t 1) ht
  have hrel := Subgroup.relIndex_mul_index (stabilizer_finEmb_le_truncate G (Nat.sub_le t 1) u)
  rw [index_stabilizer_finEmb, index_stabilizer_finEmb] at hrel
  have hdesc : (Nat.card α).descFactorial t =
      (Nat.card α - (t - 1)) * (Nat.card α).descFactorial (t - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    exact Nat.descFactorial_succ (Nat.card α) k
  rw [hdesc] at hrel
  have hpos : 0 < (Nat.card α).descFactorial (t - 1) := Nat.descFactorial_pos.mpr (by omega)
  have hrel_eq : (stabilizer G u).relIndex (stabilizer G (u.truncate (Nat.sub_le t 1))) =
      Nat.card α - (t - 1) := Nat.eq_of_mul_eq_mul_right hpos hrel
  have hlag := Subgroup.relIndex_mul_card (H := stabilizer G u)
    (K := stabilizer G (u.truncate (Nat.sub_le t 1)))
  rw [inf_of_le_left (stabilizer_finEmb_le_truncate G (Nat.sub_le t 1) u), hrel_eq] at hlag
  have hsub : Nat.card α - (t - 1) = Nat.card α - t + 1 := by omega
  rw [← hsub]
  exact (Nat.eq_div_of_mul_eq_left Nat.card_pos.ne' hlag).symm

variable {G} in
/-- If $G$ acts $t$-pretransitively on $\alpha$ with $1 \le t \le \mathrm{Nat.card}\,\alpha$, then
$G$ acts pretransitively on $\alpha$. -/
theorem IsMultiplyPretransitive.isPretransitive [IsMultiplyPretransitive G α t]
    (ht1 : 1 ≤ t) (ht : t ≤ Nat.card α) :
    IsPretransitive G α := by
  have : Finite α := Nat.finite_of_card_ne_zero (by omega)
  exact is_one_pretransitive_iff.mp (isMultiplyPretransitive_of_le (n := t) ht1 ht)

end MulAction

namespace Equiv.Perm

/-- On a finite type $\alpha$ with $t + 2 \le |\alpha|$, the alternating group
`alternatingGroup α` acts $t$-pretransitively on $\alpha$. -/
theorem isMultiplyPretransitive_alternatingGroup {α : Type*} [Fintype α] [DecidableEq α] {t : ℕ}
    (ht : t + 2 ≤ Fintype.card α) :
    MulAction.IsMultiplyPretransitive (alternatingGroup α) α t := by
  have : MulAction.IsMultiplyPretransitive (alternatingGroup α) α (Nat.card α - 2) :=
    alternatingGroup.isMultiplyPretransitive α
  rw [← Nat.card_eq_fintype_card] at ht
  exact MulAction.isMultiplyPretransitive_of_le (n := Nat.card α - 2) (by omega) (by omega)

/-- On `Fin 4`, the alternating group $A_4$ acts $2$-pretransitively. -/
theorem isMultiplyPretransitive_alternating_fin_four_two :
    MulAction.IsMultiplyPretransitive (alternatingGroup (Fin 4)) (Fin 4) 2 :=
  isMultiplyPretransitive_alternatingGroup (by decide)

/-- Sharpness of $t + 2 \le |\alpha|$: on `Fin 4`, the alternating group $A_4$ does not act
$3$-pretransitively. -/
theorem not_isMultiplyPretransitive_alternating_fin_four_three :
    ¬ MulAction.IsMultiplyPretransitive (alternatingGroup (Fin 4)) (Fin 4) 3 := by
  rw [MulAction.isMultiplyPretransitive_iff]; intro hall
  let u : Fin 3 ↪ Fin 4 := Fin.castLEEmb (by decide : 3 ≤ 4)
  let v : Fin 3 ↪ Fin 4 := u.compPerm (Equiv.swap 0 1)
  obtain ⟨g, hg⟩ := hall u v
  have hfalse : ∀ σ : alternatingGroup (Fin 4), ¬ ∀ i : Fin 3, (σ • u) i = v i := by decide
  exact hfalse g fun i ↦ congr_arg (· i) hg

/-- Positive non-vacuity witness: there exists a group acting $2$-pretransitively on a
`[Nontrivial]` carrier with nonempty `Fin 2 ↪ α`. -/
theorem exists_nontrivial_isMultiplyPretransitive :
    ∃ (G α : Type) (_ : Group G) (_ : MulAction G α) (_ : Nontrivial α)
      (_ : Nonempty (Fin 2 ↪ α)),
      MulAction.IsMultiplyPretransitive G α 2 :=
  ⟨alternatingGroup (Fin 4), Fin 4, inferInstance, inferInstance, inferInstance,
    ⟨Fin.castLEEmb (by decide : 2 ≤ 4)⟩, isMultiplyPretransitive_alternating_fin_four_two⟩

/-- Negative non-tautology witness: there exists a group acting faithfully on a `[Nontrivial]`
carrier with nonempty `Fin 3 ↪ α` that is not $3$-pretransitive. -/
theorem exists_nontrivial_not_isMultiplyPretransitive :
    ∃ (G α : Type) (_ : Group G) (_ : MulAction G α) (_ : Nontrivial α)
      (_ : Nonempty (Fin 3 ↪ α)),
      ¬ MulAction.IsMultiplyPretransitive G α 3 :=
  ⟨alternatingGroup (Fin 4), Fin 4, inferInstance, inferInstance, inferInstance,
    ⟨Fin.castLEEmb (by decide : 3 ≤ 4)⟩,
    not_isMultiplyPretransitive_alternating_fin_four_three⟩

end Equiv.Perm

end StabilizersCosetsAndAlternating

section BooleanIncidenceOperators

namespace Finset

variable {α R : Type*} [DecidableEq α] [CommRing R]

/-- Upward Boolean subset incidence operator on `Finset α → R`, sending $f$ to
$B \mapsto \sum_{x \in B} f(B \setminus \{x\})$. -/
def upOp (f : Finset α → R) (B : Finset α) : R :=
  ∑ x ∈ B, f (B.erase x)

/-- Pointwise evaluation of `Finset.upOp` as a sum over erasures from `B`. -/
@[simp, grind =] lemma upOp_apply (f : Finset α → R) (B : Finset α) :
    upOp f B = ∑ x ∈ B, f (B.erase x) := rfl

/-- Downward Boolean subset incidence operator on `Finset α → R` for finite $\alpha$, sending $f$
to $A \mapsto \sum_{y \in A^c} f(A \cup \{y\})$. -/
def downOp [Fintype α] (f : Finset α → R) (A : Finset α) : R :=
  ∑ y ∈ Aᶜ, f (insert y A)

/-- Pointwise evaluation of `Finset.downOp` as a sum over single-element insertions into `A`. -/
@[simp, grind =] lemma downOp_apply [Fintype α] (f : Finset α → R) (A : Finset α) :
    downOp f A = ∑ y ∈ Aᶜ, f (insert y A) := rfl

variable (α R) in
/-- `Finset.upOp` packaged as an $R$-linear endomorphism of `Finset α → R`. -/
def upLinearMap : (Finset α → R) →ₗ[R] (Finset α → R) where
  toFun := upOp
  map_add' f g := by ext B; simp [sum_add_distrib]
  map_smul' c f := by ext B; simp [mul_sum]

/-- Pointwise evaluation of `Finset.upLinearMap` agrees with `Finset.upOp`. -/
@[simp, grind =] lemma upLinearMap_apply (f : Finset α → R) (B : Finset α) :
    upLinearMap α R f B = upOp f B := rfl

variable (α R) in
/-- `Finset.downOp` packaged as an $R$-linear endomorphism of `Finset α → R`. -/
def downLinearMap [Fintype α] : (Finset α → R) →ₗ[R] (Finset α → R) where
  toFun := downOp
  map_add' f g := by ext A; simp [sum_add_distrib]
  map_smul' c f := by ext A; simp [mul_sum]

/-- Pointwise evaluation of `Finset.downLinearMap` agrees with `Finset.downOp`. -/
@[simp, grind =] lemma downLinearMap_apply [Fintype α] (f : Finset α → R) (A : Finset α) :
    downLinearMap α R f A = downOp f A := rfl

variable [Fintype α]

/-- Formal adjointness of `Finset.upOp` and `Finset.downOp` for the standard bilinear pairing on
`Finset α → R`: $\sum_{B} (U f)(B) g(B) = \sum_{A} f(A) (D g)(A)$. -/
theorem sum_upOp_mul (f g : Finset α → R) :
    ∑ B : Finset α, upOp f B * g B = ∑ A : Finset α, f A * downOp g A := by
  simp_rw [upOp_apply, downOp_apply, sum_mul, mul_sum]
  rw [sum_sigma' (univ : Finset (Finset α)) (fun B : Finset α ↦ B)
        (fun B x ↦ f (B.erase x) * g B),
      sum_sigma' (univ : Finset (Finset α)) (fun A : Finset α ↦ Aᶜ)
        (fun A y ↦ f A * g (insert y A))]
  refine sum_bij (fun p _ ↦ ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨B, x⟩ _
    simp only [mem_sigma, mem_univ, mem_compl, mem_erase, ne_eq, not_true_eq_false,
      false_and, not_false_eq_true, and_self]
  · rintro ⟨B₁, x₁⟩ hx₁ ⟨B₂, x₂⟩ hx₂ h
    simp only [Sigma.mk.inj_iff] at h; rcases h with ⟨hB, rfl⟩
    simp only [mem_sigma, mem_univ, true_and] at hx₁ hx₂
    congr 1; rw [← insert_erase hx₁, ← insert_erase hx₂, hB]
  · rintro ⟨A, y⟩ hy
    simp only [mem_sigma, mem_univ, mem_compl, true_and] at hy
    exact ⟨⟨insert y A, y⟩, by simp only [mem_sigma, mem_univ, mem_insert, true_or, and_self],
      by simp only [erase_insert hy]⟩
  · rintro ⟨B, x⟩ hx
    simp only [mem_sigma, mem_univ, true_and] at hx; rw [insert_erase hx]

/-- Pointwise expansion of $D(U(f))(A) = |A^c| f(A) + \sum_{y \in A^c} \sum_{x \in A}
f((A \setminus \{x\}) \cup \{y\})$. -/
theorem downOp_upOp_apply (f : Finset α → R) (A : Finset α) :
    downOp (upOp f) A =
      ((Aᶜ.card : ℕ) : R) * f A + ∑ y ∈ Aᶜ, ∑ x ∈ A, f (insert y (A.erase x)) := by
  simp_rw [downOp_apply, upOp_apply]
  have hterm : ∀ y ∈ Aᶜ, ∑ x ∈ insert y A, f ((insert y A).erase x) =
      f A + ∑ x ∈ A, f (insert y (A.erase x)) := by
    intro y hy
    have hyA : y ∉ A := mem_compl.mp hy
    rw [sum_insert hyA, erase_insert hyA]; congr 1
    refine sum_congr rfl fun x hx ↦ ?_
    have hxy : x ≠ y := fun h ↦ hyA (h ▸ hx)
    rw [erase_insert_of_ne hxy.symm]
  rw [sum_congr rfl hterm, sum_add_distrib, sum_const, nsmul_eq_mul]

/-- Pointwise expansion of $U(D(f))(A) = |A| f(A) + \sum_{y \in A^c} \sum_{x \in A}
f((A \setminus \{x\}) \cup \{y\})$. -/
theorem upOp_downOp_apply (f : Finset α → R) (A : Finset α) :
    upOp (downOp f) A =
      (A.card : R) * f A + ∑ y ∈ Aᶜ, ∑ x ∈ A, f (insert y (A.erase x)) := by
  simp_rw [upOp_apply, downOp_apply]
  have hterm : ∀ x ∈ A, ∑ y ∈ (A.erase x)ᶜ, f (insert y (A.erase x)) =
      f A + ∑ y ∈ Aᶜ, f (insert y (A.erase x)) := by
    intro x hx
    have hcompl : (A.erase x)ᶜ = insert x Aᶜ := by
      ext z; simp only [mem_compl, mem_erase, mem_insert, not_and_or, not_ne_iff]
    have hxAc : x ∉ Aᶜ := by simp only [mem_compl, not_not]; exact hx
    rw [hcompl, sum_insert hxAc, insert_erase hx]
  rw [sum_congr rfl hterm, sum_add_distrib, sum_const, nsmul_eq_mul, sum_comm]

/-- **Boolean Incidence Rank Commutator Identity**: for every $f : \mathrm{Finset}\,\alpha \to R$
and $A \subseteq \alpha$, $(D(U(f)) - U(D(f)))(A) = (|\alpha| - 2|A|) f(A)$. -/
theorem downOp_upOp_sub_upOp_downOp (f : Finset α → R) (A : Finset α) :
    downOp (upOp f) A - upOp (downOp f) A =
      ((Fintype.card α : R) - 2 * (A.card : R)) * f A := by
  rw [downOp_upOp_apply, upOp_downOp_apply, add_sub_add_right_eq_sub, ← sub_mul]
  congr 1
  have hcardR : (Aᶜ.card : R) + (A.card : R) = (Fintype.card α : R) := by
    rw [← Nat.cast_add, card_compl_add_card]
  rw [← hcardR]; ring

/-- Linear-endomorphism form of the rank commutator `(downLinearMap ∘ₗ upLinearMap -
upLinearMap ∘ₗ downLinearMap) f A = (|α| - 2|A|) * f A`. -/
theorem commutator_downLinearMap_upLinearMap_apply (f : Finset α → R) (A : Finset α) :
    ((downLinearMap α R ∘ₗ upLinearMap α R - upLinearMap α R ∘ₗ downLinearMap α R) f) A =
      ((Fintype.card α : R) - 2 * (A.card : R)) * f A :=
  downOp_upOp_sub_upOp_downOp f A

/-- **Quadratic Energy Identity** for `Finset.upOp` and `Finset.downOp` over any commutative ring:
$\sum_B U(f)(B)^2 - \sum_C D(f)(C)^2 = \sum_A (|\alpha| - 2|A|) f(A)^2$. -/
theorem sum_upOp_sq_sub_sum_downOp_sq (f : Finset α → R) :
    (∑ B : Finset α, upOp f B * upOp f B) - (∑ C : Finset α, downOp f C * downOp f C) =
      ∑ A : Finset α, ((Fintype.card α : R) - 2 * (A.card : R)) * (f A * f A) := by
  rw [sum_upOp_mul f (upOp f), ← sum_upOp_mul (downOp f) f, ← sum_sub_distrib]
  refine sum_congr rfl fun A _ ↦ ?_
  have h := downOp_upOp_sub_upOp_downOp f A
  calc f A * downOp (upOp f) A - upOp (downOp f) A * f A
      = f A * (downOp (upOp f) A - upOp (downOp f) A) := by ring
    _ = f A * (((Fintype.card α : R) - 2 * (A.card : R)) * f A) := by rw [h]
    _ = ((Fintype.card α : R) - 2 * (A.card : R)) * (f A * f A) := by ring

end Finset

namespace Finset

variable {α K : Type*} [DecidableEq α] [Fintype α] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Over any linearly ordered field $K$, if $2k < |\alpha|$ and $f : \mathrm{Finset}\,\alpha \to K$
vanishes outside $k$-element subsets with `Finset.upOp f = 0`, then $f = 0$. -/
theorem eq_zero_of_upOp_eq_zero {k : ℕ} (hk : 2 * k < Fintype.card α) {f : Finset α → K}
    (hsupp : ∀ A : Finset α, A.card ≠ k → f A = 0) (hup : upOp f = 0) :
    f = 0 := by
  have hsum_le : ∑ A : Finset α, ((Fintype.card α : K) - 2 * (A.card : K)) * (f A * f A) ≤ 0 := by
    rw [← sum_upOp_sq_sub_sum_downOp_sq]
    have h1 : ∑ B : Finset α, upOp f B * upOp f B = 0 := by
      simp only [hup, Pi.zero_apply, mul_zero, sum_const_zero]
    have h2 : 0 ≤ ∑ C : Finset α, downOp f C * downOp f C :=
      sum_nonneg fun C _ ↦ mul_self_nonneg (downOp f C)
    linarith
  have hterm_nonneg : ∀ A ∈ (univ : Finset (Finset α)),
      0 ≤ ((Fintype.card α : K) - 2 * (A.card : K)) * (f A * f A) := by
    intro A _
    by_cases hA : A.card = k
    · rw [hA]
      have : (2 * k : K) < (Fintype.card α : K) := by exact_mod_cast hk
      exact mul_nonneg (by linarith) (mul_self_nonneg (f A))
    · rw [hsupp A hA, mul_zero, mul_zero]
  have hall := (sum_eq_zero_iff_of_nonneg hterm_nonneg).mp
    (le_antisymm hsum_le (sum_nonneg hterm_nonneg))
  ext A
  by_cases hA : A.card = k
  · have h0 := hall A (mem_univ A)
    rw [hA] at h0
    have hlt : (2 * k : K) < (Fintype.card α : K) := by exact_mod_cast hk
    rcases mul_eq_zero.mp h0 with hcoeff | hsq
    · linarith
    · exact mul_self_eq_zero.mp hsq
  · exact hsupp A hA

/-- Rational specialization of `Finset.eq_zero_of_upOp_eq_zero`: if $2k < |\alpha|$ and
$f : \mathrm{Finset}\,\alpha \to \mathbb{Q}$ is supported on $k$-element subsets with
`Finset.upOp f = 0`, then $f = 0$. -/
theorem eq_zero_of_upOp_eq_zero_rat {k : ℕ} (hk : 2 * k < Fintype.card α) {f : Finset α → ℚ}
    (hsupp : ∀ A : Finset α, A.card ≠ k → f A = 0) (hup : upOp f = 0) :
    f = 0 :=
  eq_zero_of_upOp_eq_zero hk hsupp hup

end Finset

end BooleanIncidenceOperators

section LivingstoneWagnerTheorem

open Finset
open scoped Pointwise

namespace Set.powersetCard

variable {G α : Type*} [Group G] [MulAction G α] [DecidableEq α]

/-- Zero-extended lift of a function $\varphi$ on $G$-orbits of $k$-element subsets of $\alpha$ to
a function on `Finset α` supported at cardinality $k$. -/
def liftOrbitFun (k : ℕ) (φ : MulAction.orbitRel.Quotient G (Set.powersetCard α k) → ℚ)
    (A : Finset α) : ℚ :=
  if h : A.card = k then φ ⟦⟨A, h⟩⟧ else 0

/-- Pointwise evaluation of `Set.powersetCard.liftOrbitFun` on a finite subset `A`. -/
@[simp, grind =] lemma liftOrbitFun_apply (k : ℕ)
    (φ : MulAction.orbitRel.Quotient G (Set.powersetCard α k) → ℚ) (A : Finset α) :
    liftOrbitFun k φ A = if h : A.card = k then φ ⟦⟨A, h⟩⟧ else 0 := rfl

/-- `Set.powersetCard.liftOrbitFun k φ` vanishes on finite subsets of cardinality different
from $k$. -/
lemma liftOrbitFun_of_card_ne {k : ℕ}
    (φ : MulAction.orbitRel.Quotient G (Set.powersetCard α k) → ℚ) {A : Finset α}
    (h : A.card ≠ k) :
    liftOrbitFun k φ A = 0 := by
  simp only [liftOrbitFun_apply, h, ↓reduceDIte]

/-- On a finite subset `A` of cardinality $k$, `Set.powersetCard.liftOrbitFun k φ` evaluates to
$\varphi(\llbracket A \rrbracket)$. -/
lemma liftOrbitFun_of_card_eq {k : ℕ}
    (φ : MulAction.orbitRel.Quotient G (Set.powersetCard α k) → ℚ) {A : Finset α}
    (h : A.card = k) :
    liftOrbitFun k φ A = φ ⟦⟨A, h⟩⟧ := by
  simp only [liftOrbitFun_apply, h, ↓reduceDIte]

/-- The zero-extended orbit lift `Set.powersetCard.liftOrbitFun` is invariant under the pointwise
action of $G$ on `Finset α`. -/
theorem liftOrbitFun_smul {k : ℕ}
    (φ : MulAction.orbitRel.Quotient G (Set.powersetCard α k) → ℚ) (g : G) (A : Finset α) :
    liftOrbitFun k φ (g • A) = liftOrbitFun k φ A := by
  by_cases hA : A.card = k
  · have hAg : (g • A).card = k := by rw [card_smul_finset, hA]
    rw [liftOrbitFun_of_card_eq φ hAg, liftOrbitFun_of_card_eq φ hA]
    exact congrArg φ (Quotient.sound ⟨g, rfl⟩)
  · have hAg : (g • A).card ≠ k := by rwa [card_smul_finset]
    rw [liftOrbitFun_of_card_ne φ hAg, liftOrbitFun_of_card_ne φ hA]

/-- Applying `Finset.upOp` to `Set.powersetCard.liftOrbitFun` yields a function invariant along
$G$-orbits on `Set.powersetCard α (k + 1)`. -/
theorem upOp_liftOrbitFun_smul {k : ℕ}
    (φ : MulAction.orbitRel.Quotient G (Set.powersetCard α k) → ℚ) (g : G)
    (B : Set.powersetCard α (k + 1)) :
    upOp (liftOrbitFun k φ) (g • B).val = upOp (liftOrbitFun k φ) B.val := by
  rw [Set.powersetCard.coe_smul]
  simp_rw [upOp_apply]
  refine sum_bij (fun y _ ↦ g⁻¹ • y) ?_ ?_ ?_ ?_
  · intro y hy; rcases mem_smul_finset.mp hy with ⟨x, hx, rfl⟩; simpa only [inv_smul_smul] using hx
  · intro y₁ _ y₂ _ h; exact (MulAction.injective g⁻¹) h
  · intro x hx; exact ⟨g • x, mem_smul_finset.mpr ⟨x, hx, rfl⟩, inv_smul_smul g x⟩
  · intro y hy
    rcases mem_smul_finset.mp hy with ⟨x, hx, rfl⟩
    rw [inv_smul_smul]
    have herase : (g • B.val).erase (g • x) = g • (B.val.erase x) := by
      ext z; simp only [mem_erase, mem_smul_finset, ne_eq]
      constructor
      · rintro ⟨hne, a, ha, rfl⟩
        exact ⟨a, ⟨fun hax ↦ hne (congrArg _ hax), ha⟩, rfl⟩
      · rintro ⟨a, ⟨hne, ha⟩, rfl⟩
        exact ⟨fun h ↦ hne ((MulAction.injective g) h), a, ha, rfl⟩
    rw [herase, liftOrbitFun_smul]

/-- The Livingstone–Wagner $\mathbb{Q}$-linear upward orbit operator from functions on $G$-orbits of
$k$-element subsets of $\alpha$ to functions on $G$-orbits of $(k + 1)$-element subsets. -/
def orbitUpLinearMap (k : ℕ) :
    (MulAction.orbitRel.Quotient G (Set.powersetCard α k) → ℚ) →ₗ[ℚ]
      (MulAction.orbitRel.Quotient G (Set.powersetCard α (k + 1)) → ℚ) where
  toFun φ := Quotient.lift
    (fun B : Set.powersetCard α (k + 1) ↦ upOp (liftOrbitFun k φ) B.val)
    (fun _ _ ⟨g, hg⟩ ↦ hg ▸ upOp_liftOrbitFun_smul φ g _)
  map_add' φ ψ := by
    ext q; obtain ⟨B, rfl⟩ := Quotient.exists_rep q
    simp only [Pi.add_apply, Quotient.lift_mk]
    simp_rw [upOp_apply]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    by_cases h : (B.val.erase x).card = k
    · simp only [liftOrbitFun_of_card_eq _ h, Pi.add_apply]
    · simp only [liftOrbitFun_of_card_ne _ h, add_zero]
  map_smul' c φ := by
    ext q; obtain ⟨B, rfl⟩ := Quotient.exists_rep q
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Quotient.lift_mk]
    simp_rw [upOp_apply]
    rw [mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    by_cases h : (B.val.erase x).card = k
    · simp only [liftOrbitFun_of_card_eq _ h, Pi.smul_apply, smul_eq_mul]
    · simp only [liftOrbitFun_of_card_ne _ h, mul_zero]

/-- Pointwise evaluation of `Set.powersetCard.orbitUpLinearMap` as a quotient lift of
`Finset.upOp` applied to `Set.powersetCard.liftOrbitFun`. -/
lemma orbitUpLinearMap_apply (k : ℕ)
    (φ : MulAction.orbitRel.Quotient G (Set.powersetCard α k) → ℚ)
    (q : MulAction.orbitRel.Quotient G (Set.powersetCard α (k + 1))) :
    orbitUpLinearMap k φ q = Quotient.lift (s := MulAction.orbitRel G (Set.powersetCard α (k + 1)))
      (fun B : Set.powersetCard α (k + 1) ↦ upOp (liftOrbitFun k φ) B.val)
      (fun _ _ ⟨g, hg⟩ ↦ hg ▸ upOp_liftOrbitFun_smul φ g _) q := rfl

/-- On an orbit class `⟦B⟧`, `Set.powersetCard.orbitUpLinearMap k φ` evaluates to
`Finset.upOp (liftOrbitFun k φ) B.1`. -/
@[simp, grind =] lemma orbitUpLinearMap_mk {k : ℕ}
    (φ : MulAction.orbitRel.Quotient G (Set.powersetCard α k) → ℚ)
    (B : Set.powersetCard α (k + 1)) :
    orbitUpLinearMap k φ ⟦B⟧ = upOp (liftOrbitFun k φ) B.val := rfl

/-- Whenever $2k < |\alpha|$, `Set.powersetCard.orbitUpLinearMap` at rank $k$ is injective. -/
theorem orbitUpLinearMap_injective [Fintype α] {k : ℕ} (hk : 2 * k < Fintype.card α) :
    Function.Injective (orbitUpLinearMap (G := G) (α := α) k) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro φ hφ; rw [LinearMap.mem_ker] at hφ
  have hup : upOp (liftOrbitFun k φ) = 0 := by
    ext B
    by_cases hB : B.card = k + 1
    · exact (orbitUpLinearMap_mk φ ⟨B, hB⟩).symm.trans (congrFun hφ ⟦⟨B, hB⟩⟧)
    · simp_rw [upOp_apply]
      refine sum_eq_zero fun x hx ↦ liftOrbitFun_of_card_ne φ ?_
      have hpos : 1 ≤ B.card := card_pos.mpr ⟨x, hx⟩
      rw [card_erase_of_mem hx]; omega
  have hzero := eq_zero_of_upOp_eq_zero hk (fun _ ↦ liftOrbitFun_of_card_ne φ) hup
  ext q; obtain ⟨⟨A, hA⟩, rfl⟩ := Quotient.exists_rep q
  have hA0 : liftOrbitFun k φ A = 0 := congrFun hzero A
  rwa [liftOrbitFun_of_card_eq φ hA] at hA0

section ComplementAndMonotonicity

variable (G α)

/-- **Complement Orbit Bijection**: for $m + k = |\alpha|$, complementation of finite subsets
induces a canonical bijection between $G$-orbits on $k$-element subsets and $G$-orbits on
$m$-element subsets of $\alpha$. -/
def orbitRelQuotientComplEquiv [Fintype α] {m k : ℕ} (hm : m + k = Fintype.card α) :
    MulAction.orbitRel.Quotient G (Set.powersetCard α k) ≃
      MulAction.orbitRel.Quotient G (Set.powersetCard α m) where
  toFun := Quotient.map (mulActionHom_compl G α hm) fun A B ⟨g, hg⟩ ↦
    ⟨g, by
      have hg' : g • B = A := hg
      change g • mulActionHom_compl G α hm B = mulActionHom_compl G α hm A
      rw [← hg', MulActionHom.map_smul]⟩
  invFun := Quotient.map (mulActionHom_compl G α ((Nat.add_comm k m).trans hm)) fun A B ⟨g, hg⟩ ↦
    ⟨g, by
      have hg' : g • B = A := hg
      change g • mulActionHom_compl G α ((Nat.add_comm k m).trans hm) B =
        mulActionHom_compl G α ((Nat.add_comm k m).trans hm) A
      rw [← hg', MulActionHom.map_smul]⟩
  left_inv q := by
    obtain ⟨A, rfl⟩ := Quotient.exists_rep q
    exact congrArg (Quotient.mk _)
      (DFunLike.congr_fun (mulActionHom_compl_mulActionHom_compl G α hm) A)
  right_inv q := by
    obtain ⟨A, rfl⟩ := Quotient.exists_rep q
    exact congrArg (Quotient.mk _)
      (DFunLike.congr_fun (mulActionHom_compl_mulActionHom_compl G α
        ((Nat.add_comm k m).trans hm)) A)

/-- Forward evaluation of `Set.powersetCard.orbitRelQuotientComplEquiv` on an orbit class `⟦A⟧`. -/
@[simp, grind =] lemma orbitRelQuotientComplEquiv_mk [Fintype α] {m k : ℕ}
    (hm : m + k = Fintype.card α) (A : Set.powersetCard α k) :
    orbitRelQuotientComplEquiv G α hm ⟦A⟧ = ⟦mulActionHom_compl G α hm A⟧ := rfl

/-- Inverse evaluation of `Set.powersetCard.orbitRelQuotientComplEquiv` on an orbit class `⟦B⟧`. -/
@[simp, grind =] lemma orbitRelQuotientComplEquiv_symm_mk [Fintype α] {m k : ℕ}
    (hm : m + k = Fintype.card α) (B : Set.powersetCard α m) :
    (orbitRelQuotientComplEquiv G α hm).symm ⟦B⟧ =
      ⟦mulActionHom_compl G α ((Nat.add_comm k m).trans hm) B⟧ := rfl

/-- Complement symmetry of set-orbit counts: $n_k(G) = n_m(G)$ whenever $m + k = |\alpha|$. -/
theorem natCard_orbitRel_quotient_compl [Fintype α] {m k : ℕ} (hm : m + k = Fintype.card α) :
    Nat.card (MulAction.orbitRel.Quotient G (Set.powersetCard α k)) =
      Nat.card (MulAction.orbitRel.Quotient G (Set.powersetCard α m)) :=
  Nat.card_congr (orbitRelQuotientComplEquiv G α hm)

/-- Complement symmetry $n_k(G) = n_{|\alpha| - k}(G)$ for $k \le |\alpha|$. -/
theorem natCard_orbitRel_quotient_sub_card [Fintype α] {k : ℕ} (hk : k ≤ Fintype.card α) :
    Nat.card (MulAction.orbitRel.Quotient G (Set.powersetCard α k)) =
      Nat.card (MulAction.orbitRel.Quotient G (Set.powersetCard α (Fintype.card α - k))) :=
  natCard_orbitRel_quotient_compl G α (Nat.sub_add_cancel hk)

/-- **Livingstone–Wagner Stepwise Monotonicity**: if $2k < |\alpha|$, then $G$ has at least as many
orbits on $(k + 1)$-element subsets of $\alpha$ as on $k$-element subsets:
$n_k(G) \le n_{k+1}(G)$. -/
theorem natCard_orbitRel_quotient_le_succ [Fintype α] {k : ℕ} (hk : 2 * k < Fintype.card α) :
    Nat.card (MulAction.orbitRel.Quotient G (Set.powersetCard α k)) ≤
      Nat.card (MulAction.orbitRel.Quotient G (Set.powersetCard α (k + 1))) := by
  classical
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hinj := orbitUpLinearMap_injective (G := G) (α := α) hk
  simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hinj

/-- Lower-half Livingstone–Wagner monotonicity: if $k \le m$ and $2m \le |\alpha|$, then
$n_k(G) \le n_m(G)$. -/
theorem natCard_orbitRel_quotient_le_of_two_mul_le [Fintype α] {k m : ℕ} (hkm : k ≤ m)
    (hm : 2 * m ≤ Fintype.card α) :
    Nat.card (MulAction.orbitRel.Quotient G (Set.powersetCard α k)) ≤
      Nat.card (MulAction.orbitRel.Quotient G (Set.powersetCard α m)) := by
  induction m, hkm using Nat.le_induction with
  | base => exact le_rfl
  | succ d _ ih =>
    exact (ih (by omega)).trans (natCard_orbitRel_quotient_le_succ G α (by omega))

/-- **Livingstone–Wagner Theorem** (full symmetric-range form): whenever $k \le m$ and
$k + m \le |\alpha|$, the set-orbit counts satisfy $n_k(G) \le n_m(G)$. -/
theorem natCard_orbitRel_quotient_le [Fintype α] {k m : ℕ} (hkm : k ≤ m)
    (hsum : k + m ≤ Fintype.card α) :
    Nat.card (MulAction.orbitRel.Quotient G (Set.powersetCard α k)) ≤
      Nat.card (MulAction.orbitRel.Quotient G (Set.powersetCard α m)) := by
  by_cases hm : 2 * m ≤ Fintype.card α
  · exact natCard_orbitRel_quotient_le_of_two_mul_le G α hkm hm
  · have hle := natCard_orbitRel_quotient_le_of_two_mul_le G α
      (by omega : k ≤ Fintype.card α - m) (by omega : 2 * (Fintype.card α - m) ≤ Fintype.card α)
    rwa [← natCard_orbitRel_quotient_sub_card G α (by omega : m ≤ Fintype.card α)] at hle

/-- **Homogeneity Descent**: if $G$ acts $m$-homogeneously (pretransitively on
`Set.powersetCard α m`) on a finite set $\alpha$ and $k \le m$ with $2m \le |\alpha|$, then $G$
acts $k$-homogeneously (pretransitively on `Set.powersetCard α k`). -/
theorem isPretransitive_of_le [Finite α] {k m : ℕ} (hkm : k ≤ m) (hm : 2 * m ≤ Nat.card α)
    [MulAction.IsPretransitive G (Set.powersetCard α m)] :
    MulAction.IsPretransitive G (Set.powersetCard α k) := by
  cases nonempty_fintype α
  rw [Nat.card_eq_fintype_card] at hm
  have hsub_m : Subsingleton (MulAction.orbitRel.Quotient G (Set.powersetCard α m)) :=
    (MulAction.pretransitive_iff_subsingleton_quotient G (Set.powersetCard α m)).mp inferInstance
  have hcard_k : Nat.card (MulAction.orbitRel.Quotient G (Set.powersetCard α k)) ≤ 1 :=
    (natCard_orbitRel_quotient_le_of_two_mul_le G α hkm hm).trans
      (Finite.card_le_one_iff_subsingleton.mpr hsub_m)
  exact (MulAction.pretransitive_iff_subsingleton_quotient G (Set.powersetCard α k)).mpr
    (Finite.card_le_one_iff_subsingleton.mp hcard_k)

/-- Symmetric-range homogeneity descent: if $G$ acts pretransitively on `Set.powersetCard α m` and
$k \le m$ with $k + m \le |\alpha|$, then $G$ acts pretransitively on `Set.powersetCard α k`. -/
theorem isPretransitive_of_add_le [Fintype α] {k m : ℕ} (hkm : k ≤ m)
    (hsum : k + m ≤ Fintype.card α)
    [MulAction.IsPretransitive G (Set.powersetCard α m)] :
    MulAction.IsPretransitive G (Set.powersetCard α k) := by
  have hsub_m : Subsingleton (MulAction.orbitRel.Quotient G (Set.powersetCard α m)) :=
    (MulAction.pretransitive_iff_subsingleton_quotient G (Set.powersetCard α m)).mp inferInstance
  have hcard_k : Nat.card (MulAction.orbitRel.Quotient G (Set.powersetCard α k)) ≤ 1 :=
    (natCard_orbitRel_quotient_le G α hkm hsum).trans
      (Finite.card_le_one_iff_subsingleton.mpr hsub_m)
  exact (MulAction.pretransitive_iff_subsingleton_quotient G (Set.powersetCard α k)).mpr
    (Finite.card_le_one_iff_subsingleton.mp hcard_k)

end ComplementAndMonotonicity

end Set.powersetCard

end LivingstoneWagnerTheorem

section SharpnessWitnesses

namespace Set.powersetCard

/-- For the trivial subgroup $\bot \le \mathrm{Perm}(\alpha)$ on a finite set $\alpha$, the number
of $\bot$-orbits on $k$-element subsets equals $\binom{|\alpha|}{k}$. -/
theorem natCard_orbitRel_quotient_bot_eq_choose (α : Type*) [Fintype α] [DecidableEq α] (k : ℕ) :
    Nat.card (MulAction.orbitRel.Quotient (⊥ : Subgroup (Equiv.Perm α))
      (Set.powersetCard α k)) = (Fintype.card α).choose k := by
  have hbij : Function.Bijective
      (Quotient.mk (MulAction.orbitRel (⊥ : Subgroup (Equiv.Perm α)) (Set.powersetCard α k))) := by
    refine ⟨fun X Y hXY ↦ ?_, Quotient.exists_rep⟩
    obtain ⟨g, hgX⟩ := Quotient.exact hXY
    have hg : g = 1 := Subtype.ext (Subgroup.mem_bot.mp g.property)
    have hsmul : g • Y = X := hgX
    rw [← hsmul, hg, one_smul]
  rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Set.powersetCard.card, Nat.card_eq_fintype_card]

/-- Strict orbit growth witness on the nontrivial carrier `Fin 4`: the trivial subgroup
$\bot \le \mathrm{Perm}(\mathrm{Fin}\,4)$ has strictly fewer orbits at rank $1$ ($4$) than at
rank $2$ ($6$). -/
theorem card_orbitRel_quotient_bot_fin_four_one_lt_two :
    Nat.card (MulAction.orbitRel.Quotient (⊥ : Subgroup (Equiv.Perm (Fin 4)))
      (Set.powersetCard (Fin 4) 1)) <
    Nat.card (MulAction.orbitRel.Quotient (⊥ : Subgroup (Equiv.Perm (Fin 4)))
      (Set.powersetCard (Fin 4) 2)) := by
  rw [natCard_orbitRel_quotient_bot_eq_choose, natCard_orbitRel_quotient_bot_eq_choose]
  decide

/-- Middle-rank sharpness witness on `Fin 4` ($2k = |\mathrm{Fin}\,4| = 4$): the upward orbit
linear map `Set.powersetCard.orbitUpLinearMap` at $k = 2$ for
$\bot \le \mathrm{Perm}(\mathrm{Fin}\,4)$ is not injective. -/
theorem not_injective_orbitUpLinearMap_bot_fin_four_two :
    ¬ Function.Injective
      (orbitUpLinearMap (G := (⊥ : Subgroup (Equiv.Perm (Fin 4)))) (α := Fin 4) 2) := by
  classical
  intro hinj
  have hrank := LinearMap.finrank_le_finrank_of_injective hinj
  simp only [Module.finrank_pi] at hrank
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at hrank
  have hrank' : (Fintype.card (Fin 4)).choose 2 ≤ (Fintype.card (Fin 4)).choose 3 := by
    calc (Fintype.card (Fin 4)).choose 2
      _ = Nat.card (MulAction.orbitRel.Quotient (⊥ : Subgroup (Equiv.Perm (Fin 4)))
            (Set.powersetCard (Fin 4) 2)) :=
          (natCard_orbitRel_quotient_bot_eq_choose (Fin 4) 2).symm
      _ ≤ Nat.card (MulAction.orbitRel.Quotient (⊥ : Subgroup (Equiv.Perm (Fin 4)))
            (Set.powersetCard (Fin 4) 3)) := hrank
      _ = (Fintype.card (Fin 4)).choose 3 :=
          natCard_orbitRel_quotient_bot_eq_choose (Fin 4) 3
  revert hrank'
  decide

/-- Positive homogeneity witness on `Fin 4`: $A_4$ acts pretransitively on $2$-element subsets of
`Fin 4`. -/
theorem isPretransitive_alternating_fin_four_two :
    MulAction.IsPretransitive (alternatingGroup (Fin 4)) (Set.powersetCard (Fin 4) 2) :=
  isPretransitive_of_isMultiplyPretransitive (alternatingGroup (Fin 4))
    Equiv.Perm.isMultiplyPretransitive_alternating_fin_four_two

/-- Negative homogeneity witness on `Fin 4`: $\bot \le \mathrm{Perm}(\mathrm{Fin}\,4)$ does not act
pretransitively on $2$-element subsets of `Fin 4`. -/
theorem not_isPretransitive_bot_fin_four_two :
    ¬ MulAction.IsPretransitive (⊥ : Subgroup (Equiv.Perm (Fin 4)))
      (Set.powersetCard (Fin 4) 2) := by
  intro htr
  have hsub : Subsingleton (MulAction.orbitRel.Quotient (⊥ : Subgroup (Equiv.Perm (Fin 4)))
      (Set.powersetCard (Fin 4) 2)) :=
    (MulAction.pretransitive_iff_subsingleton_quotient _ _).mp htr
  have hle : Nat.card (MulAction.orbitRel.Quotient (⊥ : Subgroup (Equiv.Perm (Fin 4)))
      (Set.powersetCard (Fin 4) 2)) ≤ 1 :=
    Finite.card_le_one_iff_subsingleton.mpr hsub
  rw [natCard_orbitRel_quotient_bot_eq_choose] at hle
  revert hle
  decide

end Set.powersetCard

end SharpnessWitnesses
