module

public import Mathlib.GroupTheory.Perm.Fin
public import TauCeti.Algebra.Group.NormalizerQuotient.Conjugation
public import TauCeti.Algebra.Group.Subgroup.Conjugates

/-!
# Subgroup Conjugacy, Weyl Groups, Orbit Types, and Isotropy Stratification

This module develops subgroup conjugacy and subconjugacy, the Weyl group $W(H) = N_G(H) / H$ built
on `Subgroup.normalizerQuotient`, the poset of orbit types $\Phi(G)$ and its finite-Weyl subset
$\Phi_0(G)$, equivariant maps, subgroup fixed-point sets $X^L$, exact isotropy sets $X_H$, and
homogeneous-space isotropy bridges identifying $(G/H)_H \simeq W(H)$.

## Main declarations

- `Subgroup.IsConjugate`, `Subgroup.conjSetoid`, `Subgroup.IsSubconjugate`: subgroup conjugacy
  $g H_1 g^{-1} = H_2$, its equivalence setoid, its bridge to `TauCeti.mem_orbit_conjAct_iff`, and
  subconjugacy $g H_1 g^{-1} \le H_2$.
- `Subgroup.WeylGroup`, `Subgroup.WeylGroup.mk`, `Subgroup.botWeylGroupEquiv`,
  `Subgroup.instUniqueTopWeylGroup`, `Subgroup.IsConjugate.weylCard_eq`: the Weyl group
  $N_G(H) / H$ as `Subgroup.normalizerQuotient`, the trivial-subgroup isomorphism
  $G \simeq^* W(\bot)$, uniqueness of $W(\top)$, and conjugacy invariance of $|W(H)|$.
- `OrbitType`, `OrbitType.mk`, `OrbitType.card`, `OrbitType.weylCard`,
  `OrbitType.HasFiniteWeylGroup`, `OrbitType.finiteWeylOrbitTypes`: the quotient $\Phi(G)$ of
  subgroups modulo conjugacy, its subconjugacy preorder (and partial order on finite groups),
  subgroup and Weyl-group cardinalities, and the finite-Weyl subset $\Phi_0(G)$.
- `MulAction.IsEquivariant`, `MulAction.fixedPointsSet`, `MulAction.exactIsotropySet`,
  `MulAction.exactIsotropySetEquivOfConj`, `MulAction.orbitType_stabilizer_quotient`,
  `MulAction.stabilizer_orbitEquivQuotientStabilizer_symm`,
  `MulAction.weylGroupEquivExactIsotropyQuotient`: $G$-equivariance of maps, fixed-point and exact
  isotropy subsets, conjugation transport of exact isotropy sets, orbit-stabilizer compatibility,
  and the canonical bijection $W(H) \simeq (G/H)_H$.

## References

* Marius T arn auceanu, *On CLT and non-CLT groups*, arXiv:2403.05774 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise

namespace Subgroup

section ConjugacyAndSubconjugacy

variable {G : Type*} [Group G]

/-- Two subgroups $H_1, H_2 \le G$ are conjugate in $G$ if $g H_1 g^{-1} = H_2$ for some
$g \in G$. -/
def IsConjugate (H₁ H₂ : Subgroup G) : Prop :=
  ∃ g : G, MulAut.conj g • H₁ = H₂

/-- Unfolding characterization of `Subgroup.IsConjugate`. -/
@[simp, grind =]
lemma isConjugate_iff {H₁ H₂ : Subgroup G} :
    IsConjugate H₁ H₂ ↔ ∃ g : G, MulAut.conj g • H₁ = H₂ :=
  Iff.rfl

/-- Subgroup conjugacy coincides with membership in the `ConjAct G`-orbit (bridging to
`TauCeti.mem_orbit_conjAct_iff`). -/
theorem isConjugate_iff_mem_orbit_conjAct {H₁ H₂ : Subgroup G} :
    IsConjugate H₁ H₂ ↔ H₂ ∈ MulAction.orbit (ConjAct G) H₁ := by
  rw [TauCeti.mem_orbit_conjAct_iff, isConjugate_iff]
  refine exists_congr fun g ↦ ?_
  rw [Subgroup.pointwise_smul_def]
  rfl

/-- Subgroup conjugacy is reflexive. -/
lemma isConjugate_refl (H : Subgroup G) : IsConjugate H H :=
  ⟨1, by simp⟩

/-- Subgroup conjugacy is symmetric. -/
lemma isConjugate_symm {H₁ H₂ : Subgroup G} (h : IsConjugate H₁ H₂) : IsConjugate H₂ H₁ := by
  rcases h with ⟨g, rfl⟩
  exact ⟨g⁻¹, by simp [← mul_smul]⟩

/-- Subgroup conjugacy is transitive. -/
lemma isConjugate_trans {H₁ H₂ H₃ : Subgroup G} (h₁ : IsConjugate H₁ H₂)
    (h₂ : IsConjugate H₂ H₃) : IsConjugate H₁ H₃ := by
  rcases h₁ with ⟨g₁, rfl⟩
  rcases h₂ with ⟨g₂, rfl⟩
  exact ⟨g₂ * g₁, by simp [mul_smul]⟩

/-- Conjugate subgroups have equal `Nat.card`. -/
theorem IsConjugate.card_eq {H₁ H₂ : Subgroup G} (h : IsConjugate H₁ H₂) :
    Nat.card H₁ = Nat.card H₂ := by
  rcases h with ⟨g, rfl⟩
  exact Nat.card_congr (Subgroup.equivSMul (MulAut.conj g) H₁).toEquiv

/-- In a nontrivial group $G$, the trivial subgroup $\bot$ is not conjugate to the whole group
$\top$. -/
theorem not_isConjugate_bot_top [Nontrivial G] :
    ¬ IsConjugate (⊥ : Subgroup G) ⊤ := by
  rintro ⟨g, hg⟩
  rw [Subgroup.smul_bot] at hg
  exact bot_ne_top hg

/-- A subgroup $H_1 \le G$ is subconjugate to $H_2 \le G$ if $g H_1 g^{-1} \le H_2$ for some
$g \in G$. -/
def IsSubconjugate (H₁ H₂ : Subgroup G) : Prop :=
  ∃ g : G, MulAut.conj g • H₁ ≤ H₂

/-- Unfolding characterization of `Subgroup.IsSubconjugate`. -/
@[simp, grind =]
lemma isSubconjugate_iff {H₁ H₂ : Subgroup G} :
    IsSubconjugate H₁ H₂ ↔ ∃ g : G, MulAut.conj g • H₁ ≤ H₂ :=
  Iff.rfl

/-- Subconjugacy of subgroups is reflexive. -/
lemma isSubconjugate_refl (H : Subgroup G) : IsSubconjugate H H :=
  ⟨1, by simp⟩

/-- Subconjugacy of subgroups is transitive. -/
lemma isSubconjugate_trans {H₁ H₂ H₃ : Subgroup G} (h₁ : IsSubconjugate H₁ H₂)
    (h₂ : IsSubconjugate H₂ H₃) : IsSubconjugate H₁ H₃ := by
  rcases h₁ with ⟨g₁, hg₁⟩
  rcases h₂ with ⟨g₂, hg₂⟩
  refine ⟨g₂ * g₁, ?_⟩
  rw [map_mul, mul_smul]
  exact (Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr hg₁).trans hg₂

/-- Conjugate subgroups are mutually subconjugate. -/
lemma IsConjugate.isSubconjugate {H₁ H₂ : Subgroup G} (h : IsConjugate H₁ H₂) :
    IsSubconjugate H₁ H₂ := by
  rcases h with ⟨g, rfl⟩
  exact ⟨g, le_rfl⟩

end ConjugacyAndSubconjugacy

section ConjSetoid

variable (G : Type*) [Group G]

/-- The equivalence setoid on `Subgroup G` given by conjugation in $G$. -/
def conjSetoid : Setoid (Subgroup G) where
  r := IsConjugate
  iseqv := ⟨isConjugate_refl, isConjugate_symm, isConjugate_trans⟩

/-- Explicit structure unfolding lemma for `Subgroup.conjSetoid`. -/
lemma conjSetoid_def :
    conjSetoid G = ⟨IsConjugate, ⟨isConjugate_refl, isConjugate_symm, isConjugate_trans⟩⟩ :=
  rfl

end ConjSetoid

section WeylGroupImplicit

variable {G : Type*} [Group G]

/-- The Weyl group $W(H) = N_G(H) / H$ of a subgroup $H \le G$, defined directly as
`Subgroup.normalizerQuotient`. -/
abbrev WeylGroup (H : Subgroup G) : Type _ :=
  H.normalizerQuotient

/-- The canonical quotient homomorphism $N_G(H) \to^* W(H)$, defined directly as
`Subgroup.normalizerQuotientMk`. -/
abbrev WeylGroup.mk {H : Subgroup G} :
    Subgroup.normalizer (H : Set G) →* H.WeylGroup :=
  H.normalizerQuotientMk

/-- Conjugate subgroups have Weyl groups of equal cardinality, proved via
`Subgroup.normalizerQuotientEquivMap`. -/
theorem IsConjugate.weylCard_eq {H₁ H₂ : Subgroup G} (h : IsConjugate H₁ H₂) :
    Nat.card H₁.WeylGroup = Nat.card H₂.WeylGroup := by
  obtain ⟨g, rfl⟩ := h
  have hmap : MulAut.conj g • H₁ = H₁.map (MulAut.conj g : G →* G) :=
    Subgroup.pointwise_smul_def H₁
  rw [hmap]
  exact Nat.card_congr (H₁.normalizerQuotientEquivMap (MulAut.conj g)).toEquiv

end WeylGroupImplicit

section WeylGroupExplicit

variable (G : Type*) [Group G]

/-- For the trivial subgroup $\bot \le G$, the canonical projection $g \mapsto g \bot$ defines a
group isomorphism $G \simeq^* W(\bot)$ between $G$ and the Weyl group of $\bot$. -/
def botWeylGroupEquiv : G ≃* (⊥ : Subgroup G).WeylGroup where
  toFun g := WeylGroup.mk ⟨g, Subgroup.mem_normalizer_iff.mpr (by simp)⟩
  invFun w :=
    Quotient.liftOn' w (fun n : Subgroup.normalizer ((⊥ : Subgroup G) : Set G) ↦ (n : G))
      (fun a b hab ↦ by
        have hab' : (a : G)⁻¹ * (b : G) ∈ (⊥ : Subgroup G) :=
          Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp hab)
        exact inv_mul_eq_one.mp (Subgroup.mem_bot.mp hab'))
  left_inv _ := rfl
  right_inv w := by
    induction w using Quotient.inductionOn with | h n => ?_
    exact Quotient.sound' (QuotientGroup.leftRel_apply.mpr
      (Subgroup.mem_subgroupOf.mpr (by simp)))
  map_mul' _ _ := rfl

/-- Explicit structure unfolding lemma for `Subgroup.botWeylGroupEquiv`. -/
lemma botWeylGroupEquiv_def :
    botWeylGroupEquiv G =
      { toFun := fun g ↦ WeylGroup.mk ⟨g, Subgroup.mem_normalizer_iff.mpr (by simp)⟩
        invFun := fun w ↦
          Quotient.liftOn' w (fun n : Subgroup.normalizer ((⊥ : Subgroup G) : Set G) ↦ (n : G))
            (fun a b hab ↦ by
              have hab' : (a : G)⁻¹ * (b : G) ∈ (⊥ : Subgroup G) :=
                Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp hab)
              exact inv_mul_eq_one.mp (Subgroup.mem_bot.mp hab'))
        left_inv := fun _ ↦ rfl
        right_inv := fun w ↦ by
          induction w using Quotient.inductionOn with | h n => ?_
          exact Quotient.sound' (QuotientGroup.leftRel_apply.mpr
            (Subgroup.mem_subgroupOf.mpr (by simp)))
        map_mul' := fun _ _ ↦ rfl } :=
  rfl

variable {G} in
/-- Applying `Subgroup.botWeylGroupEquiv` sends $g \in G$ to its class in $W(\bot)$. -/
@[simp, grind =]
lemma botWeylGroupEquiv_apply (g : G) :
    botWeylGroupEquiv G g =
      WeylGroup.mk ⟨g, Subgroup.mem_normalizer_iff.mpr (by simp)⟩ :=
  rfl

variable {G} in
/-- Applying `(Subgroup.botWeylGroupEquiv G).symm` to the Weyl group class of $n \in N_G(\bot)$
yields $n$. -/
@[simp, grind =]
lemma botWeylGroupEquiv_symm_apply_mk (n : Subgroup.normalizer ({1} : Set G)) :
    (botWeylGroupEquiv G).symm
      (QuotientGroup.mk (s := (⊥ : Subgroup G).subgroupOf (Subgroup.normalizer ({1} : Set G))) n) =
      ↑n :=
  rfl

/-- The Weyl group $W(\top) = N_G(\top) / \top$ of the whole group $\top \le G$ has a unique
element. -/
instance instUniqueTopWeylGroup : Unique (⊤ : Subgroup G).WeylGroup where
  default := 1
  uniq w := by
    obtain ⟨n, rfl⟩ := (⊤ : Subgroup G).normalizerQuotientMk_surjective w
    exact ((⊤ : Subgroup G).normalizerQuotientMk_eq_one_iff n).mpr (Subgroup.mem_top _)

end WeylGroupExplicit

end Subgroup

/-- The type $\Phi(G)$ of orbit types (conjugacy classes of subgroups) of a group $G$. -/
def OrbitType (G : Type*) [Group G] : Type _ :=
  Quotient (Subgroup.conjSetoid G)

namespace OrbitType

section PosetAndCardinalities

variable {G : Type*} [Group G]

/-- Quotient projection sending a subgroup $H \le G$ to its orbit type $(H) \in \Phi(G)$. -/
def mk (H : Subgroup G) : OrbitType G :=
  Quotient.mk (Subgroup.conjSetoid G) H

/-- Unfolding lemma for `OrbitType.mk`. -/
lemma mk_def (H : Subgroup G) :
    mk H = Quotient.mk (Subgroup.conjSetoid G) H :=
  rfl

/-- Quotient induction principle for `OrbitType G`. -/
@[elab_as_elim]
lemma ind {motive : OrbitType G → Prop} (h : ∀ H : Subgroup G, motive (mk H)) (o : OrbitType G) :
    motive o :=
  Quotient.ind h o

/-- Two subgroups define the same orbit type if and only if they are conjugate in $G$. -/
@[simp, grind =]
lemma mk_eq_mk_iff {H₁ H₂ : Subgroup G} :
    mk H₁ = mk H₂ ↔ Subgroup.IsConjugate H₁ H₂ :=
  Quotient.eq (r := Subgroup.conjSetoid G)

/-- Conjugating a subgroup by $g \in G$ preserves its orbit type. -/
@[simp, grind =]
lemma mk_conj_smul (g : G) (H : Subgroup G) :
    mk (MulAut.conj g • H) = mk H :=
  mk_eq_mk_iff.mpr (Subgroup.isConjugate_symm ⟨g, rfl⟩)

/-- The orbit type of the chosen representative `o.out` equals `o`. -/
@[simp]
lemma mk_out (o : OrbitType G) : mk o.out = o :=
  Quotient.out_eq o

/-- Subconjugacy preorder on orbit types $\Phi(G)$: $(H_1) \le (H_2)$ if and only if $H_1$ is
subconjugate to $H_2$. -/
instance instPreorder : Preorder (OrbitType G) where
  le := Quotient.lift₂ Subgroup.IsSubconjugate fun _ _ _ _ h₁ h₂ ↦ propext
    ⟨fun h ↦ Subgroup.isSubconjugate_trans (Subgroup.isConjugate_symm h₁).isSubconjugate
      (Subgroup.isSubconjugate_trans h h₂.isSubconjugate),
     fun h ↦ Subgroup.isSubconjugate_trans h₁.isSubconjugate
      (Subgroup.isSubconjugate_trans h (Subgroup.isConjugate_symm h₂).isSubconjugate)⟩
  le_refl o := ind Subgroup.isSubconjugate_refl o
  le_trans o₁ o₂ o₃ :=
    ind (fun _ ↦ ind (fun _ ↦ ind (fun _ ↦ Subgroup.isSubconjugate_trans) o₃) o₂) o₁

/-- On subgroup representatives, $(H_1) \le (H_2)$ holds if and only if $g H_1 g^{-1} \le H_2$ for
some $g \in G$. -/
@[simp, grind =]
lemma mk_le_mk_iff {H₁ H₂ : Subgroup G} :
    mk H₁ ≤ mk H₂ ↔ ∃ g : G, MulAut.conj g • H₁ ≤ H₂ :=
  Subgroup.isSubconjugate_iff

/-- Bottom orbit type $\bot = (\{1\}) \in \Phi(G)$, represented by the trivial subgroup. -/
instance instBot : Bot (OrbitType G) where
  bot := mk ⊥

/-- Unfolding lemma for the bottom orbit type $\bot = (\bot) \in \Phi(G)$. -/
lemma bot_def : (⊥ : OrbitType G) = mk ⊥ :=
  rfl

/-- Top orbit type $\top = (G) \in \Phi(G)$, represented by the whole group. -/
instance instTop : Top (OrbitType G) where
  top := mk ⊤

/-- Unfolding lemma for the top orbit type $\top = (\top) \in \Phi(G)$. -/
lemma top_def : (⊤ : OrbitType G) = mk ⊤ :=
  rfl

/-- Every orbit type contains the bottom orbit type $\bot = (\{1\})$ up to conjugacy. -/
instance instOrderBot : OrderBot (OrbitType G) where
  bot_le := ind fun _ ↦ mk_le_mk_iff.mpr ⟨1, by simp⟩

/-- Every orbit type is subconjugate to the top orbit type $\top = (G)$. -/
instance instOrderTop : OrderTop (OrbitType G) where
  le_top := ind fun _ ↦ mk_le_mk_iff.mpr ⟨1, le_top⟩

/-- Bounded order structure on $\Phi(G)$ with $\bot = (\{1\})$ and $\top = (G)$. -/
instance instBoundedOrder : BoundedOrder (OrbitType G) :=
  { OrbitType.instOrderBot, OrbitType.instOrderTop with }

/-- When $G$ is nontrivial, $\Phi(G)$ is nontrivial since $\bot \neq \top$. -/
instance instNontrivial [Nontrivial G] : Nontrivial (OrbitType G) where
  exists_pair_ne := ⟨⊥, ⊤, fun h ↦ Subgroup.not_isConjugate_bot_top (mk_eq_mk_iff.mp h)⟩

/-- When $G$ is finite, the type $\Phi(G)$ of orbit types is finite. -/
instance instFinite [Finite G] : Finite (OrbitType G) :=
  Finite.of_surjective mk fun o ↦ ind (fun H ↦ ⟨H, rfl⟩) o

/-- When $G$ is finite, the set of orbit types $\Phi(G)$ is canonically a `Fintype`. -/
noncomputable instance instFintype [Finite G] : Fintype (OrbitType G) :=
  Fintype.ofFinite (OrbitType G)

/-- Conjugacy-invariant subgroup cardinality $|H|$ associated to an orbit type
$o = (H) \in \Phi(G)$. -/
noncomputable def card (o : OrbitType G) : ℕ :=
  Quotient.lift (s := Subgroup.conjSetoid G) (fun H : Subgroup G ↦ Nat.card H)
    (fun _ _ h ↦ h.card_eq) o

/-- Unfolding lemma for `OrbitType.card`. -/
lemma card_def (o : OrbitType G) :
    o.card = Quotient.lift (s := Subgroup.conjSetoid G) (fun H : Subgroup G ↦ Nat.card H)
      (fun _ _ h ↦ h.card_eq) o :=
  rfl

/-- Evaluating `OrbitType.card` on $(H)$ gives `Nat.card H`. -/
@[simp, grind =]
lemma card_mk (H : Subgroup G) : (mk H).card = Nat.card H :=
  rfl

/-- The subgroup cardinality of the bottom orbit type $\bot = (\{1\})$ is $1$. -/
@[simp, grind =]
lemma card_bot : (⊥ : OrbitType G).card = 1 := by
  rw [bot_def, card_mk]
  exact Nat.card_unique

/-- The subgroup cardinality of the top orbit type $\top = (G)$ is $|G|$. -/
@[simp, grind =]
lemma card_top : (⊤ : OrbitType G).card = Nat.card G := by
  rw [top_def, card_mk]
  exact Nat.card_congr Subgroup.topEquiv.toEquiv

/-- In a finite group $G$, every orbit type has positive subgroup cardinality. -/
lemma card_pos [Finite G] (o : OrbitType G) : 0 < o.card :=
  ind (fun _ ↦ Nat.card_pos) o

/-- In a finite group $G$, the subgroup cardinality of any orbit type is at most $|G|$. -/
lemma card_le_card_group [Finite G] (o : OrbitType G) : o.card ≤ Nat.card G :=
  ind (fun H ↦ Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card H)) o

/-- In a finite group $G$, subconjugacy on $\Phi(G)$ is antisymmetric, making $\Phi(G)$ a partial
order. -/
instance instPartialOrder [Finite G] : PartialOrder (OrbitType G) where
  le_antisymm := ind fun H₁ ↦ ind fun H₂ h₁₂ h₂₁ ↦ by
    rcases mk_le_mk_iff.mp h₁₂ with ⟨g₁, hg₁⟩
    rcases mk_le_mk_iff.mp h₂₁ with ⟨g₂, hg₂⟩
    let K₁ : Subgroup G := MulAut.conj g₁ • H₁
    let K₂ : Subgroup G := MulAut.conj g₂ • H₂
    have hc₁ : Nat.card H₁ = Nat.card K₁ := Subgroup.IsConjugate.card_eq ⟨g₁, rfl⟩
    have hc₂ : Nat.card H₂ = Nat.card K₂ := Subgroup.IsConjugate.card_eq ⟨g₂, rfl⟩
    have hle₂ : Nat.card H₂ ≤ Nat.card K₁ := by
      rw [hc₂, ← hc₁]
      exact Subgroup.card_le_of_le hg₂
    have heq : K₁ = H₂ := Subgroup.eq_of_le_of_card_ge hg₁ hle₂
    exact mk_eq_mk_iff.mpr ⟨g₁, heq⟩

/-- In a finite group $G$, strict subconjugacy $o_1 < o_2$ implies strict inequality of subgroup
cardinalities $o_1.\mathrm{card} < o_2.\mathrm{card}$. -/
lemma card_lt_of_lt [Finite G] {o₁ o₂ : OrbitType G} (h : o₁ < o₂) :
    o₁.card < o₂.card := by
  induction o₁ using ind with | h H₁ => ?_
  induction o₂ using ind with | h H₂ => ?_
  rcases mk_le_mk_iff.mp h.le with ⟨g, hg⟩
  let K₁ : Subgroup G := MulAut.conj g • H₁
  have hcard_conj : Nat.card K₁ = Nat.card H₁ :=
    (Subgroup.IsConjugate.card_eq ⟨g, rfl⟩).symm
  have hle : Nat.card K₁ ≤ Nat.card H₂ := Subgroup.card_le_of_le hg
  rw [card_mk, card_mk, ← hcard_conj]
  refine lt_of_le_of_ne hle fun heq ↦ h.ne ?_
  exact mk_eq_mk_iff.mpr ⟨g, Subgroup.eq_of_le_of_card_ge hg heq.ge⟩

/-- Conjugacy-invariant Weyl group cardinality $|W(H)| = |N_G(H) / H|$ of an orbit type
$o = (H) \in \Phi(G)$. -/
noncomputable def weylCard (o : OrbitType G) : ℕ :=
  Quotient.lift (s := Subgroup.conjSetoid G) (fun H : Subgroup G ↦ Nat.card H.WeylGroup)
    (fun _ _ h ↦ h.weylCard_eq) o

/-- Unfolding lemma for `OrbitType.weylCard`. -/
lemma weylCard_def (o : OrbitType G) :
    o.weylCard = Quotient.lift (s := Subgroup.conjSetoid G)
      (fun H : Subgroup G ↦ Nat.card H.WeylGroup) (fun _ _ h ↦ h.weylCard_eq) o :=
  rfl

/-- Evaluating `OrbitType.weylCard` on $(H)$ gives `Nat.card H.WeylGroup`. -/
@[simp, grind =]
lemma weylCard_mk (H : Subgroup G) : (mk H).weylCard = Nat.card H.WeylGroup :=
  rfl

/-- The Weyl group cardinality of the top orbit type $\top = (G)$ is $1$. -/
@[simp, grind =]
lemma weylCard_top : (⊤ : OrbitType G).weylCard = 1 := by
  rw [top_def, weylCard_mk]
  exact Nat.card_unique

/-- The Weyl group cardinality of the bottom orbit type $\bot = (\{1\})$ equals $|G|$. -/
@[simp, grind =]
lemma weylCard_bot : (⊥ : OrbitType G).weylCard = Nat.card G := by
  rw [bot_def, weylCard_mk]
  exact (Nat.card_congr (Subgroup.botWeylGroupEquiv G).toEquiv).symm

/-- In a finite group $G$, every orbit type has positive Weyl group cardinality. -/
lemma weylCard_pos [Finite G] (o : OrbitType G) : 0 < o.weylCard :=
  ind (fun _ ↦ Nat.card_pos) o

/-- Predicate asserting that an orbit type $o = (H) \in \Phi(G)$ has a finite Weyl group $W(H)$. -/
def HasFiniteWeylGroup (o : OrbitType G) : Prop :=
  Quotient.lift (s := Subgroup.conjSetoid G) (fun H : Subgroup G ↦ Finite H.WeylGroup)
    (fun H₁ H₂ h ↦ propext <| by
      rcases Subgroup.isConjugate_iff.mp h with ⟨g, rfl⟩
      have hmap : MulAut.conj g • H₁ = H₁.map (MulAut.conj g : G →* G) :=
        Subgroup.pointwise_smul_def H₁
      rw [hmap]
      exact (H₁.normalizerQuotientEquivMap (MulAut.conj g)).toEquiv.finite_iff) o

/-- An orbit type $(H)$ has finite Weyl group if and only if `Finite H.WeylGroup`. -/
@[simp, grind =]
lemma hasFiniteWeylGroup_mk_iff {H : Subgroup G} :
    HasFiniteWeylGroup (mk H) ↔ Finite H.WeylGroup :=
  Iff.rfl

/-- The top orbit type $\top = (G)$ always has a finite Weyl group. -/
lemma hasFiniteWeylGroup_top : HasFiniteWeylGroup (⊤ : OrbitType G) := by
  rw [top_def, hasFiniteWeylGroup_mk_iff]
  exact inferInstance

/-- In a finite group $G$, every orbit type has a finite Weyl group. -/
lemma hasFiniteWeylGroup_of_finite [Finite G] (o : OrbitType G) :
    HasFiniteWeylGroup o :=
  ind (fun _ ↦ hasFiniteWeylGroup_mk_iff.mpr inferInstance) o

/-- In the infinite cyclic group $\mathrm{Multiplicative}\,\mathbb{Z}$, the bottom orbit type
$\bot = (\{1\})$ does not have a finite Weyl group. -/
theorem not_hasFiniteWeylGroup_bot_mulInt :
    ¬ HasFiniteWeylGroup (⊥ : OrbitType (Multiplicative ℤ)) := by
  rw [bot_def, hasFiniteWeylGroup_mk_iff]
  intro hfin
  have hZ : Finite (Multiplicative ℤ) :=
    Finite.of_equiv _ (Subgroup.botWeylGroupEquiv (Multiplicative ℤ)).symm.toEquiv
  exact not_finite (Multiplicative ℤ)

end PosetAndCardinalities

section FiniteWeylOrbitTypes

variable (G : Type*) [Group G]

/-- The set $\Phi_0(G) \subseteq \Phi(G)$ of orbit types having finite Weyl group. -/
def finiteWeylOrbitTypes : Set (OrbitType G) :=
  {o : OrbitType G | HasFiniteWeylGroup o}

/-- Unfolding lemma for `OrbitType.finiteWeylOrbitTypes`. -/
lemma finiteWeylOrbitTypes_def :
    finiteWeylOrbitTypes G = {o : OrbitType G | HasFiniteWeylGroup o} :=
  rfl

variable {G} in
/-- Membership in `OrbitType.finiteWeylOrbitTypes` is `OrbitType.HasFiniteWeylGroup`. -/
@[simp, grind =]
lemma mem_finiteWeylOrbitTypes_iff {o : OrbitType G} :
    o ∈ finiteWeylOrbitTypes G ↔ HasFiniteWeylGroup o :=
  Iff.rfl

variable {G} in
/-- When $G$ is finite, $\Phi_0(G) = \Phi(G)$. -/
@[simp]
lemma finiteWeylOrbitTypes_eq_univ [Finite G] :
    finiteWeylOrbitTypes G = Set.univ :=
  Set.eq_univ_of_forall hasFiniteWeylGroup_of_finite

end FiniteWeylOrbitTypes

end OrbitType

namespace MulAction

section IsotropyAndHomogeneousSpaces

/-- A map $f : X \to Y$ between types carrying actions of $G$ is $G$-equivariant if
$f(g \cdot x) = g \cdot f(x)$ for all $g \in G$ and $x \in X$. -/
def IsEquivariant (G : Type*) {X Y : Type*} [SMul G X] [SMul G Y] (f : X → Y) : Prop :=
  ∀ (g : G) (x : X), f (g • x) = g • f x

/-- Unfolding characterization of `MulAction.IsEquivariant`. -/
@[simp, grind =]
lemma isEquivariant_iff {G X Y : Type*} [SMul G X] [SMul G Y] {f : X → Y} :
    IsEquivariant G f ↔ ∀ (g : G) (x : X), f (g • x) = g • f x :=
  Iff.rfl

/-- The identity map on a $G$-action is $G$-equivariant. -/
lemma IsEquivariant.id (G X : Type*) [SMul G X] :
    IsEquivariant G (id : X → X) :=
  fun _ _ ↦ rfl

/-- Composition of $G$-equivariant maps is $G$-equivariant. -/
lemma IsEquivariant.comp {G X Y Z : Type*} [SMul G X] [SMul G Y] [SMul G Z]
    {g : Y → Z} {f : X → Y} (hg : IsEquivariant G g) (hf : IsEquivariant G f) :
    IsEquivariant G (g ∘ f) :=
  fun a x ↦ by simp only [Function.comp_apply, hf a x, hg a (f x)]

/-- The inverse of a $G$-equivariant bijection is $G$-equivariant. -/
lemma IsEquivariant.symm {G X Y : Type*} [SMul G X] [SMul G Y] {e : X ≃ Y}
    (he : IsEquivariant G e) : IsEquivariant G e.symm :=
  fun g y ↦ e.injective (by rw [e.apply_symm_apply, he g (e.symm y), e.apply_symm_apply])

variable {G : Type*} [Group G]

/-- The $L$-fixed-point subset $X^L = \{x \in X \mid \forall g \in L,\, g \cdot x = x\}$ of a
$G$-set $X$ for a subgroup $L \le G$. -/
def fixedPointsSet (L : Subgroup G) (X : Type*) [MulAction G X] : Set X :=
  {x : X | ∀ g ∈ L, g • x = x}

/-- Unfolding lemma for `MulAction.fixedPointsSet`. -/
lemma fixedPointsSet_def (L : Subgroup G) (X : Type*) [MulAction G X] :
    fixedPointsSet L X = {x : X | ∀ g ∈ L, g • x = x} :=
  rfl

/-- An element $x \in X$ lies in `MulAction.fixedPointsSet` if and only if every $g \in L$ fixes
$x$. -/
@[simp, grind =]
lemma mem_fixedPointsSet_iff {L : Subgroup G} {X : Type*} [MulAction G X] {x : X} :
    x ∈ fixedPointsSet L X ↔ ∀ g ∈ L, g • x = x :=
  Iff.rfl

/-- An element $x \in X$ is fixed by $L$ if and only if $L \le G_x$. -/
lemma mem_fixedPointsSet_iff_le_stabilizer {L : Subgroup G} {X : Type*} [MulAction G X] {x : X} :
    x ∈ fixedPointsSet L X ↔ L ≤ stabilizer G x :=
  Iff.rfl

/-- `MulAction.fixedPointsSet` coincides as a set with `MulAction.fixedPoints` of the restricted
subgroup action. -/
lemma fixedPointsSet_eq_fixedPoints (L : Subgroup G) (X : Type*) [MulAction G X] :
    fixedPointsSet L X = fixedPoints L X := by
  ext x
  exact ⟨fun hx ⟨g, hg⟩ ↦ hx g hg, fun hx g hg ↦ hx ⟨g, hg⟩⟩

/-- The exact isotropy subset $X_H = \{x \in X \mid G_x = H\}$ of points in a $G$-set $X$ whose
stabilizer equals $H$. -/
def exactIsotropySet (H : Subgroup G) (X : Type*) [MulAction G X] : Set X :=
  {x : X | stabilizer G x = H}

/-- Unfolding lemma for `MulAction.exactIsotropySet`. -/
lemma exactIsotropySet_def (H : Subgroup G) (X : Type*) [MulAction G X] :
    exactIsotropySet H X = {x : X | stabilizer G x = H} :=
  rfl

/-- Membership in `MulAction.exactIsotropySet` holds if and only if `stabilizer G x = H`. -/
@[simp, grind =]
lemma mem_exactIsotropySet_iff {H : Subgroup G} {X : Type*} [MulAction G X] {x : X} :
    x ∈ exactIsotropySet H X ↔ stabilizer G x = H :=
  Iff.rfl

/-- Pointwise-action form of stabilizer conjugation: $G_{g \cdot x} = g G_x g^{-1}$. -/
lemma stabilizer_smul_eq {X : Type*} [MulAction G X] (g : G) (x : X) :
    stabilizer G (g • x) = MulAut.conj g • stabilizer G x := by
  rw [stabilizer_smul_eq_stabilizer_map_conj, Subgroup.pointwise_smul_def]
  rfl

/-- Left action by $g \in G$ restricts to a bijection $X_{H_1} \simeq X_{H_2}$ between exact
isotropy subsets whenever $g H_1 g^{-1} = H_2$. -/
def exactIsotropySetEquivOfConj {H₁ H₂ : Subgroup G} {X : Type*} [MulAction G X] (g : G)
    (h : MulAut.conj g • H₁ = H₂) :
    exactIsotropySet H₁ X ≃ exactIsotropySet H₂ X where
  toFun x := ⟨g • x.val, by rw [mem_exactIsotropySet_iff, stabilizer_smul_eq, x.property, h]⟩
  invFun y := ⟨g⁻¹ • y.val, by
    rw [mem_exactIsotropySet_iff, stabilizer_smul_eq, y.property, ← h, ← mul_smul, ← map_mul,
      inv_mul_cancel, map_one, one_smul]⟩
  left_inv x := Subtype.ext (inv_smul_smul g x.val)
  right_inv y := Subtype.ext (smul_inv_smul g y.val)

/-- Explicit structure unfolding lemma for `MulAction.exactIsotropySetEquivOfConj`. -/
lemma exactIsotropySetEquivOfConj_def {H₁ H₂ : Subgroup G} {X : Type*} [MulAction G X] (g : G)
    (h : MulAut.conj g • H₁ = H₂) :
    exactIsotropySetEquivOfConj (X := X) g h =
      { toFun :=
        fun x ↦ ⟨g • x.val, by rw [mem_exactIsotropySet_iff, stabilizer_smul_eq, x.property,
        h]⟩
        invFun := fun y ↦ ⟨g⁻¹ • y.val, by
          rw [mem_exactIsotropySet_iff, stabilizer_smul_eq, y.property, ← h, ← mul_smul, ← map_mul,
            inv_mul_cancel, map_one, one_smul]⟩
        left_inv := fun x ↦ Subtype.ext (inv_smul_smul g x.val)
        right_inv := fun y ↦ Subtype.ext (smul_inv_smul g y.val) } :=
  rfl

/-- Applying `MulAction.exactIsotropySetEquivOfConj` acts on the underlying element by $g$. -/
@[simp, grind =]
lemma coe_exactIsotropySetEquivOfConj_apply {H₁ H₂ : Subgroup G} {X : Type*} [MulAction G X]
    (g : G) (h : MulAut.conj g • H₁ = H₂) (x : exactIsotropySet H₁ X) :
    (exactIsotropySetEquivOfConj g h x : X) = g • x.val :=
  rfl

/-- Applying the inverse of `MulAction.exactIsotropySetEquivOfConj` acts on the underlying element
by $g^{-1}$. -/
@[simp, grind =]
lemma coe_exactIsotropySetEquivOfConj_symm_apply {H₁ H₂ : Subgroup G} {X : Type*} [MulAction G X]
    (g : G) (h : MulAut.conj g • H₁ = H₂) (y : exactIsotropySet H₂ X) :
    ((exactIsotropySetEquivOfConj g h).symm y : X) = g⁻¹ • y.val :=
  rfl

/-- The stabilizer of the coset $g H$ in the homogeneous space $G/H$ equals $g H g^{-1}$. -/
lemma stabilizer_quotient_mk (H : Subgroup G) (g : G) :
    stabilizer G (g : G ⧸ H) = MulAut.conj g • H := by
  have hsmul : (g : G ⧸ H) = g • ((1 : G) : G ⧸ H) := by simp
  rw [hsmul, stabilizer_smul_eq, stabilizer_quotient]

/-- Every coset $x \in G/H$ has stabilizer in the orbit type $(H)$. -/
@[simp, grind =]
lemma orbitType_stabilizer_quotient (H : Subgroup G) (x : G ⧸ H) :
    OrbitType.mk (stabilizer G x) = OrbitType.mk H := by
  induction x using QuotientGroup.induction_on with | H g => ?_
  rw [stabilizer_quotient_mk, OrbitType.mk_conj_smul]

/-- The inverse of `MulAction.orbitEquivQuotientStabilizer` preserves point stabilizers. -/
@[simp, grind =]
lemma stabilizer_orbitEquivQuotientStabilizer_symm {X : Type*} [MulAction G X] (x₀ : X)
    (y : G ⧸ stabilizer G x₀) :
    stabilizer G ((orbitEquivQuotientStabilizer G x₀).symm y : X) = stabilizer G y := by
  induction y using QuotientGroup.induction_on with | H g => ?_
  rw [orbitEquivQuotientStabilizer_symm_apply, stabilizer_smul_eq, stabilizer_quotient_mk]

/-- A coset $g H \in G/H$ has exact isotropy subgroup $H$ if and only if $g \in N_G(H)$. -/
lemma mk_mem_exactIsotropySet_quotient_iff {H : Subgroup G} {g : G} :
    (g : G ⧸ H) ∈ exactIsotropySet H (G ⧸ H) ↔ g ∈ Subgroup.normalizer (H : Set G) := by
  rw [mem_exactIsotropySet_iff, stabilizer_quotient_mk]
  exact Subgroup.conjAct_pointwise_smul_iff (H := H) (g := g)

/-- Canonical bijection $W(H) = N_G(H)/H \xrightarrow{\sim} (G/H)_H$ identifying the Weyl group of
$H \le G$ with the exact isotropy subset of $H$ in the homogeneous space $G/H$. -/
noncomputable def weylGroupEquivExactIsotropyQuotient (H : Subgroup G) :
    H.WeylGroup ≃ exactIsotropySet H (G ⧸ H) where
  toFun w := Quotient.liftOn' w
    (fun n : Subgroup.normalizer (H : Set G) ↦
      ⟨((n : G) : G ⧸ H), mk_mem_exactIsotropySet_quotient_iff.mpr n.property⟩)
    (fun a b hab ↦ Subtype.ext <| by
      have hab' : (a : G)⁻¹ * (b : G) ∈ H :=
        Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp hab)
      exact QuotientGroup.eq.mpr hab')
  invFun x :=
    Subgroup.WeylGroup.mk
      ⟨Quotient.out x.val,
        mk_mem_exactIsotropySet_quotient_iff.mp (by rw [QuotientGroup.out_eq']; exact x.property)⟩
  left_inv w := by
    induction w using Quotient.inductionOn with | h n => ?_
    have hq : ((Quotient.out ((n : G) : G ⧸ H) : G) : G ⧸ H) = ((n : G) : G ⧸ H) :=
      QuotientGroup.out_eq' _
    have hmem : (Quotient.out ((n : G) : G ⧸ H))⁻¹ * (n : G) ∈ H :=
      QuotientGroup.eq.mp hq
    exact Quotient.sound' (QuotientGroup.leftRel_apply.mpr (Subgroup.mem_subgroupOf.mpr hmem))
  right_inv x := Subtype.ext (QuotientGroup.out_eq' x.val)

/-- Explicit structure unfolding lemma for `MulAction.weylGroupEquivExactIsotropyQuotient`. -/
lemma weylGroupEquivExactIsotropyQuotient_def (H : Subgroup G) :
    weylGroupEquivExactIsotropyQuotient H =
      { toFun := fun w ↦ Quotient.liftOn' w
          (fun n : Subgroup.normalizer (H : Set G) ↦
            ⟨((n : G) : G ⧸ H), mk_mem_exactIsotropySet_quotient_iff.mpr n.property⟩)
          (fun a b hab ↦ Subtype.ext <| by
            have hab' : (a : G)⁻¹ * (b : G) ∈ H :=
              Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp hab)
            exact QuotientGroup.eq.mpr hab')
        invFun := fun x ↦
          Subgroup.WeylGroup.mk
            ⟨Quotient.out x.val,
              mk_mem_exactIsotropySet_quotient_iff.mp
                (by rw [QuotientGroup.out_eq']; exact x.property)⟩
        left_inv := fun w ↦ by
          induction w using Quotient.inductionOn with | h n => ?_
          have hq : ((Quotient.out ((n : G) : G ⧸ H) : G) : G ⧸ H) = ((n : G) : G ⧸ H) :=
            QuotientGroup.out_eq' _
          have hmem : (Quotient.out ((n : G) : G ⧸ H))⁻¹ * (n : G) ∈ H :=
            QuotientGroup.eq.mp hq
          exact Quotient.sound' (QuotientGroup.leftRel_apply.mpr (Subgroup.mem_subgroupOf.mpr hmem))
        right_inv := fun x ↦ Subtype.ext (QuotientGroup.out_eq' x.val) } :=
  rfl

/-- Applying `MulAction.weylGroupEquivExactIsotropyQuotient` sends the class of $n \in N_G(H)$ to
the coset $n H \in G/H$. -/
@[simp, grind =]
lemma coe_weylGroupEquivExactIsotropyQuotient_apply (H : Subgroup G)
    (n : Subgroup.normalizer (H : Set G)) :
    (weylGroupEquivExactIsotropyQuotient H (n : H.WeylGroup) : G ⧸ H) = ((n : G) : G ⧸ H) :=
  rfl

/-- Applying the inverse of `MulAction.weylGroupEquivExactIsotropyQuotient` sends a coset
$x \in (G/H)_H$ to the Weyl group class of its chosen representative `Quotient.out x.1`. -/
@[simp, grind =]
lemma weylGroupEquivExactIsotropyQuotient_symm_apply (H : Subgroup G)
    (x : exactIsotropySet H (G ⧸ H)) :
    (weylGroupEquivExactIsotropyQuotient H).symm x =
      Subgroup.WeylGroup.mk
        ⟨Quotient.out x.val,
          mk_mem_exactIsotropySet_quotient_iff.mp (by rw [QuotientGroup.out_eq']; exact x.property)⟩
            :=
  rfl

end IsotropyAndHomogeneousSpaces

section Witnesses

/-- Non-vacuity and non-tautology witness on $S_3 = \mathrm{Perm}(\mathrm{Fin}\,3)$: the bottom
and top orbit types satisfy $\bot < \top$, have Weyl cardinalities $6$ and $1$, and both have
finite Weyl groups, whereas $\bot \in \Phi(\mathrm{Multiplicative}\,\mathbb{Z})$ does not. -/
theorem orbitType_bot_lt_top_perm_fin_three :
    (⊥ : OrbitType (Equiv.Perm (Fin 3))) < ⊤ ∧
      (⊥ : OrbitType (Equiv.Perm (Fin 3))).weylCard = 6 ∧
      (⊤ : OrbitType (Equiv.Perm (Fin 3))).weylCard = 1 ∧
      OrbitType.HasFiniteWeylGroup (⊥ : OrbitType (Equiv.Perm (Fin 3))) ∧
      ¬ OrbitType.HasFiniteWeylGroup (⊥ : OrbitType (Multiplicative ℤ)) := by
  refine ⟨bot_lt_top, ?_, OrbitType.weylCard_top, OrbitType.hasFiniteWeylGroup_of_finite _,
    OrbitType.not_hasFiniteWeylGroup_bot_mulInt⟩
  rw [OrbitType.weylCard_bot, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  rfl

/-- Non-vacuity and non-tautology witness for `MulAction.IsEquivariant` on $S_3$ acting on
$\mathrm{Fin}\,3$: the identity map is $S_3$-equivariant, whereas the constant map sending every
point to $0$ is not. -/
theorem isEquivariant_id_and_not_const_perm_fin_three :
    IsEquivariant (Equiv.Perm (Fin 3)) (id : Fin 3 → Fin 3) ∧
      ¬ IsEquivariant (Equiv.Perm (Fin 3)) (fun _ : Fin 3 ↦ (0 : Fin 3)) := by
  refine ⟨IsEquivariant.id _ _, fun h ↦ ?_⟩
  have h01 := h (Equiv.swap 0 1) 0
  simp at h01

end Witnesses

end MulAction

namespace Subgroup

/-- In a nontrivial group $G$, the whole group $\top$ is not subconjugate to the trivial subgroup
$\bot$. -/
theorem not_isSubconjugate_top_bot {G : Type*} [Group G] [Nontrivial G] :
    ¬ IsSubconjugate (⊤ : Subgroup G) ⊥ := by
  rintro ⟨g, hg⟩
  obtain ⟨x, hx⟩ := exists_ne (1 : G)
  have hmem : MulAut.conj g x ∈ MulAut.conj g • (⊤ : Subgroup G) :=
    Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mpr (by simp)
  have hbot : MulAut.conj g x = 1 := Subgroup.mem_bot.mp (hg hmem)
  exact hx ((MulAut.conj g).injective (hbot.trans (map_one _).symm))

/-- Non-vacuity witness on $S_3 = \mathrm{Perm}(\mathrm{Fin}\,3)$: the cyclic subgroups generated
by transpositions `(0 1)` and `(0 2)` are distinct yet conjugate (hence subconjugate), whereas
`⊤` is not subconjugate to `⊥`. -/
theorem isConjugate_zpowers_swap_perm_fin_three :
    let H₁ := Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)
    let H₂ := Subgroup.zpowers (Equiv.swap (0 : Fin 3) 2)
    H₁ ≠ H₂ ∧ IsConjugate H₁ H₂ ∧ IsSubconjugate H₁ H₂ ∧
      ¬ IsSubconjugate (⊤ : Subgroup (Equiv.Perm (Fin 3))) ⊥ := by
  have hconj : IsConjugate (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1))
      (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 2)) := by
    refine ⟨Equiv.swap (1 : Fin 3) 2, ?_⟩
    have hconj_swap :
        (MulAut.conj (Equiv.swap (1 : Fin 3) 2))⁻¹ (Equiv.swap 0 2) = Equiv.swap 0 1 := by
      decide
    ext y
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, Subgroup.mem_zpowers_iff,
      Subgroup.mem_zpowers_iff]
    constructor <;> rintro ⟨k, hk⟩ <;> refine ⟨k, ?_⟩
    · have hk' : MulAut.conj (Equiv.swap (1 : Fin 3) 2) ((Equiv.swap (0 : Fin 3) 1) ^ k) =
          MulAut.conj (Equiv.swap (1 : Fin 3) 2)
            ((MulAut.conj (Equiv.swap (1 : Fin 3) 2))⁻¹ • y) :=
        congr_arg (MulAut.conj (Equiv.swap (1 : Fin 3) 2)) hk
      rw [MulAut.smul_def, MulAut.apply_inv_self] at hk'
      rw [← hk', map_zpow]
      congr 1
      decide
    · rw [← hk]
      symm
      change (MulAut.conj (Equiv.swap (1 : Fin 3) 2))⁻¹ ((Equiv.swap 0 2) ^ k) =
        (Equiv.swap 0 1) ^ k
      rw [map_zpow, hconj_swap]
  refine ⟨?_, hconj, hconj.isSubconjugate, not_isSubconjugate_top_bot⟩
  intro heq
  have hmem : Equiv.swap (0 : Fin 3) 1 ∈ Subgroup.zpowers (Equiv.swap (0 : Fin 3) 2) :=
    heq ▸ Subgroup.mem_zpowers _
  rw [Subgroup.mem_zpowers_iff] at hmem
  rcases hmem with ⟨k, hk⟩
  have h2 : Equiv.swap (0 : Fin 3) 2 ^ k = 1 ∨
      Equiv.swap (0 : Fin 3) 2 ^ k = Equiv.swap 0 2 := by
    rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · left; rw [hm, ← two_mul, zpow_mul, zpow_two, Equiv.swap_mul_self, one_zpow]
    · right; rw [hm, zpow_add, zpow_mul, zpow_two, Equiv.swap_mul_self, one_zpow, one_mul,
        zpow_one]
  rw [hk] at h2
  rcases h2 with h | h
  · exact (by decide : Equiv.swap (0 : Fin 3) 1 ≠ 1) h
  · exact (by decide : Equiv.swap (0 : Fin 3) 1 ≠ Equiv.swap 0 2) h

end Subgroup
