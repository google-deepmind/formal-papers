module

public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic

import PaperLib.GroupTheory.QuotientGroup.CentralQuotient

/-!
# Two-Step Nilpotent Groups and Central Commutator Calculus

A group $G$ is **two-step nilpotent** (nilpotent of class at most two), written
`PaperLib.Group.IsTwoStepNilpotent G`, if its commutator subgroup $[G, G]$ is contained in its
center $Z(G)$. Equivalently, every commutator $[x, y]$ is central, every threefold commutator
$[[x, y], z]$ is trivial, the second term $\gamma_2(G)$ of the lower central series vanishes, the
second term $Z_2(G)$ of the upper central series equals $G$, the central quotient $G / Z(G)$ is
abelian, $G$ is a central extension of an abelian group, or $G$ is nilpotent of nilpotency class at
most $2$.

Because all commutators in a two-step nilpotent group lie in the center, the commutator bracket
$[\cdot, \cdot] : G \times G \to Z(G)$ is bimultiplicative and descends from central cosets, and
products obey the Gauss–Malcev integral power law
$
  (x y)^n = x^n y^n [y, x]^{n(n - 1) / 2}
$
for all natural and integer exponents $n$. In particular, whenever $m$ is odd and $[y, x]^m = 1$,
raising to the $m$-th power is multiplicative on $x$ and $y$, so $g \mapsto g^m$ defines a group
endomorphism when $[G, G]$ has odd exponent dividing $m$.

We also integrate `TauCeti.HeisenbergGroup R` with `PaperLib.Group.IsTwoStepNilpotent`, identify its
center and commutator subgroup with the $z$-axis over any ring $R$, prove that it has nilpotency
class exactly $2$ whenever $R$ is nontrivial, and exhibit `Equiv.Perm (Fin 3)` as a nontrivial
non-nilpotent witness illustrating why Mathlib's totalized inequality `Group.nilpotencyClass G ≤ 2`
requires the explicit `Group.IsNilpotent G` guard.

## Main declarations

- `PaperLib.Group.IsTwoStepNilpotent`: typeclass asserting `commutator G ≤ Subgroup.center G`.
- `PaperLib.Group.isTwoStepNilpotent_iff_commutator_le_center`,
  `PaperLib.Group.isTwoStepNilpotent_iff_forall_commutatorElement_mem_center`,
  `PaperLib.Group.isTwoStepNilpotent_iff_forall_commutatorElement_commutatorElement_eq_one`,
  `PaperLib.Group.isTwoStepNilpotent_iff_lowerCentralSeries_two_eq_bot`,
  `PaperLib.Group.isTwoStepNilpotent_iff_upperCentralSeries_two_eq_top`,
  `PaperLib.Group.isTwoStepNilpotent_iff_isMulCommutative_quotient_center`,
  `PaperLib.Group.isTwoStepNilpotent_of_le_center_of_isMulCommutative_quotient`,
  `PaperLib.Group.isTwoStepNilpotent_iff_exists_normal_le_center_quotient_comm`,
  `PaperLib.Group.isTwoStepNilpotent_iff_isNilpotent_and_nilpotencyClass_le_two`,
  `PaperLib.Group.nilpotencyClass_eq_two_iff`,
  `PaperLib.Group.nilpotencyClass_eq_two_iff_commutator_ne_bot`: equivalent characterizations of
  two-step nilpotency and exact nilpotency class $2$.
- `PaperLib.Group.IsTwoStepNilpotent.of_surjective`,
  `PaperLib.Group.IsTwoStepNilpotent.of_injective`,
  `PaperLib.MulEquiv.isTwoStepNilpotent_iff`: permanence under homomorphisms, subgroups, quotients,
  isomorphisms, opposite groups, and binary/arbitrary direct products.
- `PaperLib.Group.IsTwoStepNilpotent.commutatorElement_mul_left`,
  `PaperLib.Group.IsTwoStepNilpotent.commutatorElement_mul_right`,
  `PaperLib.Group.IsTwoStepNilpotent.commutatorElement_zpow_left`,
  `PaperLib.Group.IsTwoStepNilpotent.commutatorElement_zpow_right`,
  `PaperLib.Group.IsTwoStepNilpotent.mul_pow`, `PaperLib.Group.IsTwoStepNilpotent.mul_zpow`,
  `PaperLib.Group.IsTwoStepNilpotent.oddPowEndomorphism`: central commutator bimultiplicativity,
  integral Gauss–Malcev power calculus, and odd-power endomorphisms.
- `PaperLib.HeisenbergGroup.center_eq_zAxis`, `PaperLib.HeisenbergGroup.commutator_eq_center`,
  `PaperLib.HeisenbergGroup.isMulCommutative_iff_subsingleton`,
  `PaperLib.HeisenbergGroup.nilpotencyClass_eq_two`,
  `PaperLib.Group.exists_nontrivial_isTwoStepNilpotent_not_comm`,
  `PaperLib.Group.not_isNilpotent_perm_fin_three`,
  `PaperLib.Group.not_isTwoStepNilpotent_perm_fin_three`,
  `PaperLib.Group.nilpotencyClass_perm_fin_three_eq_zero`: Heisenberg group structure and
  nontrivial positive and negative witnesses.

## References

- Derek J. S. Robinson, *A Course in the Theory of Groups*, Springer, 1996,
  DOI `10.1007/978-1-4419-8594-1`.
- Robert B. Warfield, *Nilpotent Groups*, Springer, 1976, DOI `10.1007/bfb0080152`.
- P. Hall, *A Contribution to the Theory of Groups of Prime-Power Order*, Proceedings of the London
  Mathematical Society (1934), DOI `10.1112/plms/s2-36.1.29`.
- Reinhold Baer, *Groups with Abelian Central Quotient Group*, Transactions of the American
  Mathematical Society (1938), DOI `10.1090/s0002-9947-1938-1501972-1`.
* Vitaly Roman'kov, *Undecidability of the submonoid membership problem for a sufficiently large
  finite direct power of the Heisenberg group*, arXiv:2209.14786 (2022) (source licensed under
  CC0 1.0).
-/

public section

namespace PaperLib

open scoped commutatorElement

namespace Group

/-- A group $G$ is **two-step nilpotent** (nilpotent of class at most two) if its commutator
subgroup $[G, G]$ is contained in its center $Z(G)$. -/
class IsTwoStepNilpotent (G : Type*) [Group G] : Prop where
  /-- The commutator subgroup $[G, G]$ lies inside the center $Z(G)$. -/
  commutator_le_center : commutator G ≤ Subgroup.center G

section Characterizations

variable {G : Type*} [Group G]

/-- Unfolding characterization of `PaperLib.Group.IsTwoStepNilpotent G` as the inclusion
`commutator G ≤ Subgroup.center G`. -/
theorem isTwoStepNilpotent_iff_commutator_le_center :
    IsTwoStepNilpotent G ↔ commutator G ≤ Subgroup.center G :=
  ⟨fun h ↦ h.commutator_le_center, fun h ↦ ⟨h⟩⟩

/-- Construct `PaperLib.Group.IsTwoStepNilpotent G` from the inclusion
`commutator G ≤ Subgroup.center G`. -/
theorem isTwoStepNilpotent_of_commutator_le_center (h : commutator G ≤ Subgroup.center G) :
    IsTwoStepNilpotent G :=
  ⟨h⟩

/-- A group $G$ is two-step nilpotent if and only if every commutator $[x, y]$ belongs to the
center $Z(G)$. -/
theorem isTwoStepNilpotent_iff_forall_commutatorElement_mem_center :
    IsTwoStepNilpotent G ↔ ∀ x y : G, ⁅x, y⁆ ∈ Subgroup.center G := by
  rw [isTwoStepNilpotent_iff_commutator_le_center, commutator_def, Subgroup.commutator_le]
  exact ⟨fun h x y ↦ h x (Subgroup.mem_top x) y (Subgroup.mem_top y),
    fun h x _ y _ ↦ h x y⟩

/-- A group $G$ is two-step nilpotent if and only if every threefold commutator $[[x, y], z]$ is
equal to $1$. -/
theorem isTwoStepNilpotent_iff_forall_commutatorElement_commutatorElement_eq_one :
    IsTwoStepNilpotent G ↔ ∀ x y z : G, ⁅⁅x, y⁆, z⁆ = 1 := by
  rw [isTwoStepNilpotent_iff_forall_commutatorElement_mem_center]
  refine forall_congr' fun x ↦ forall_congr' fun y ↦ ?_
  rw [Subgroup.mem_center_iff]
  refine forall_congr' fun z ↦ ?_
  rw [commutatorElement_eq_one_iff_mul_comm, eq_comm]

/-- A group $G$ is two-step nilpotent if and only if the second term $\gamma_2(G)$ of its lower
central series is trivial. -/
theorem isTwoStepNilpotent_iff_lowerCentralSeries_two_eq_bot :
    IsTwoStepNilpotent G ↔ (⊤ : Subgroup G).lowerCentralSeries 2 = ⊥ := by
  rw [isTwoStepNilpotent_iff_commutator_le_center]
  change commutator G ≤ Subgroup.center G ↔ ⁅(⊤ : Subgroup G).lowerCentralSeries 1, ⊤⁆ = ⊥
  rw [Subgroup.top_lowerCentralSeries_one, Subgroup.commutator_top_right_eq_bot_iff_le_center]

/-- A group $G$ is two-step nilpotent if and only if the second term $Z_2(G)$ of its upper central
series equals $G$. -/
theorem isTwoStepNilpotent_iff_upperCentralSeries_two_eq_top :
    IsTwoStepNilpotent G ↔ Subgroup.upperCentralSeries G 2 = ⊤ := by
  rw [isTwoStepNilpotent_iff_lowerCentralSeries_two_eq_bot,
    Subgroup.lowerCentralSeries_eq_bot_iff_upperCentralSeries_eq_top]

/-- A group $G$ is two-step nilpotent if and only if its central quotient $G / Z(G)$ is
commutative. -/
theorem isTwoStepNilpotent_iff_isMulCommutative_quotient_center :
    IsTwoStepNilpotent G ↔ IsMulCommutative (G ⧸ Subgroup.center G) := by
  rw [isTwoStepNilpotent_iff_forall_commutatorElement_mem_center, isMulCommutative_iff,
    QuotientGroup.forall_mk]
  refine forall_congr' fun x ↦ ?_
  rw [QuotientGroup.forall_mk]
  refine forall_congr' fun y ↦ ?_
  rw [← commute_iff_eq, QuotientGroup.commute_mk_iff]

/-- Construct `PaperLib.Group.IsTwoStepNilpotent G` from centrality of all commutator elements. -/
theorem isTwoStepNilpotent_of_forall_commutatorElement_mem_center
    (h : ∀ x y : G, ⁅x, y⁆ ∈ Subgroup.center G) : IsTwoStepNilpotent G :=
  isTwoStepNilpotent_iff_forall_commutatorElement_mem_center.mpr h

/-- In a two-step nilpotent group, every threefold commutator $[[x, y], z]$ is trivial. -/
@[simp]
theorem IsTwoStepNilpotent.commutatorElement_commutatorElement_eq_one [IsTwoStepNilpotent G]
    (x y z : G) : ⁅⁅x, y⁆, z⁆ = 1 :=
  isTwoStepNilpotent_iff_forall_commutatorElement_commutatorElement_eq_one.mp ‹_› x y z

/-- Construct `PaperLib.Group.IsTwoStepNilpotent G` from vanishing of all threefold commutators. -/
theorem isTwoStepNilpotent_of_forall_commutatorElement_commutatorElement_eq_one
    (h : ∀ x y z : G, ⁅⁅x, y⁆, z⁆ = 1) : IsTwoStepNilpotent G :=
  isTwoStepNilpotent_iff_forall_commutatorElement_commutatorElement_eq_one.mpr h

/-- In a two-step nilpotent group, the second term of the lower central series is trivial. -/
theorem IsTwoStepNilpotent.lowerCentralSeries_two_eq_bot [IsTwoStepNilpotent G] :
    (⊤ : Subgroup G).lowerCentralSeries 2 = ⊥ :=
  isTwoStepNilpotent_iff_lowerCentralSeries_two_eq_bot.mp ‹_›

/-- Construct `PaperLib.Group.IsTwoStepNilpotent G` from
`(⊤ : Subgroup G).lowerCentralSeries 2 = ⊥`. -/
theorem isTwoStepNilpotent_of_lowerCentralSeries_two_eq_bot
    (h : (⊤ : Subgroup G).lowerCentralSeries 2 = ⊥) : IsTwoStepNilpotent G :=
  isTwoStepNilpotent_iff_lowerCentralSeries_two_eq_bot.mpr h

/-- In a two-step nilpotent group, the second term of the upper central series equals `⊤`. -/
@[simp]
theorem IsTwoStepNilpotent.upperCentralSeries_two_eq_top [IsTwoStepNilpotent G] :
    Subgroup.upperCentralSeries G 2 = ⊤ :=
  isTwoStepNilpotent_iff_upperCentralSeries_two_eq_top.mp ‹_›

/-- Construct `PaperLib.Group.IsTwoStepNilpotent G` from
`Subgroup.upperCentralSeries G 2 = ⊤`. -/
theorem isTwoStepNilpotent_of_upperCentralSeries_two_eq_top
    (h : Subgroup.upperCentralSeries G 2 = ⊤) : IsTwoStepNilpotent G :=
  isTwoStepNilpotent_iff_upperCentralSeries_two_eq_top.mpr h

/-- For any two-step nilpotent group $G$, the central quotient $G / Z(G)$ is commutative. -/
scoped instance IsTwoStepNilpotent.instIsMulCommutativeQuotientCenter
    [IsTwoStepNilpotent G] :
    IsMulCommutative (G ⧸ Subgroup.center G) :=
  isTwoStepNilpotent_iff_isMulCommutative_quotient_center.mp ‹_›

/-- Central extension criterion: if $N$ is a normal subgroup of $G$ contained in $Z(G)$ whose
quotient $G / N$ is commutative, then $G$ is two-step nilpotent. -/
theorem isTwoStepNilpotent_of_le_center_of_isMulCommutative_quotient
    {N : Subgroup G} [N.Normal] (hN : N ≤ Subgroup.center G) [IsMulCommutative (G ⧸ N)] :
    IsTwoStepNilpotent G := by
  rw [isTwoStepNilpotent_iff_forall_commutatorElement_mem_center]
  intro x y
  exact hN (QuotientGroup.commute_mk_iff.mp (mul_comm' (x : G ⧸ N) (y : G ⧸ N)))

/-- A group $G$ is two-step nilpotent if and only if it admits a normal subgroup $N \le Z(G)$ with
commutative quotient $G / N$. -/
theorem isTwoStepNilpotent_iff_exists_normal_le_center_quotient_comm :
    IsTwoStepNilpotent G ↔
      ∃ N : Subgroup G, ∃ _ : N.Normal, N ≤ Subgroup.center G ∧ IsMulCommutative (G ⧸ N) := by
  refine ⟨fun h ↦ ⟨Subgroup.center G, inferInstance, le_rfl,
      isTwoStepNilpotent_iff_isMulCommutative_quotient_center.mp h⟩, ?_⟩
  rintro ⟨N, _, hNle, _⟩
  exact isTwoStepNilpotent_of_le_center_of_isMulCommutative_quotient hNle

/-- Every two-step nilpotent group is nilpotent. -/
scoped instance instIsNilpotentOfIsTwoStepNilpotent [IsTwoStepNilpotent G] :
    _root_.Group.IsNilpotent G :=
  ⟨2, isTwoStepNilpotent_iff_upperCentralSeries_two_eq_top.mp ‹_›⟩

/-- Every two-step nilpotent group has nilpotency class at most $2$. -/
theorem nilpotencyClass_le_two [IsTwoStepNilpotent G] : _root_.Group.nilpotencyClass G ≤ 2 :=
  Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le.mp
    (isTwoStepNilpotent_iff_upperCentralSeries_two_eq_top.mp ‹_›)

/-- Guarded `nilpotencyClass` characterization: a group $G$ is two-step nilpotent if and only if
$G$ is nilpotent and `Group.nilpotencyClass G ≤ 2` (guarding against the totalized value `0` on
non-nilpotent groups). -/
theorem isTwoStepNilpotent_iff_isNilpotent_and_nilpotencyClass_le_two :
    IsTwoStepNilpotent G ↔ _root_.Group.IsNilpotent G ∧ _root_.Group.nilpotencyClass G ≤ 2 := by
  refine ⟨fun _ ↦ ⟨inferInstance, nilpotencyClass_le_two⟩, fun ⟨_, hle⟩ ↦ ?_⟩
  rw [isTwoStepNilpotent_iff_upperCentralSeries_two_eq_top]
  exact Subgroup.upperCentralSeries_eq_top_iff_nilpotencyClass_le.mpr hle

/-- A two-step nilpotent group has nilpotency class equal to $2$ if and only if it is
non-abelian. -/
theorem nilpotencyClass_eq_two_iff [IsTwoStepNilpotent G] :
    _root_.Group.nilpotencyClass G = 2 ↔ ¬ IsMulCommutative G := by
  rw [← _root_.Group.IsNilpotent.nilpotencyClass_le_one_iff]
  have hle : _root_.Group.nilpotencyClass G ≤ 2 := nilpotencyClass_le_two (G := G)
  omega

/-- A two-step nilpotent group has nilpotency class equal to $2$ if and only if its commutator
subgroup is nontrivial. -/
theorem nilpotencyClass_eq_two_iff_commutator_ne_bot [IsTwoStepNilpotent G] :
    _root_.Group.nilpotencyClass G = 2 ↔ commutator G ≠ ⊥ := by
  rw [nilpotencyClass_eq_two_iff, ← commutator_eq_bot_iff]

end Characterizations

section Permanence

/-- Every commutative group is two-step nilpotent. -/
instance instIsTwoStepNilpotentOfIsMulCommutative {G : Type*} [Group G] [IsMulCommutative G] :
    IsTwoStepNilpotent G where
  commutator_le_center := by
    rw [commutator_eq_bot G]
    exact bot_le

/-- Two-step nilpotency transfers along surjective group homomorphisms. -/
theorem IsTwoStepNilpotent.of_surjective {G H : Type*} [Group G] [Group H] [IsTwoStepNilpotent G]
    (f : G →* H) (hf : Function.Surjective f) : IsTwoStepNilpotent H where
  commutator_le_center := by
    have hmap : (commutator G).map f = commutator H := by
      rw [commutator_def, commutator_def, Subgroup.map_commutator,
        Subgroup.map_top_of_surjective f hf]
    rw [← hmap]
    exact (Subgroup.map_mono IsTwoStepNilpotent.commutator_le_center).trans
      (Subgroup.map_center_le_center hf)

/-- Two-step nilpotency pulls back along injective group homomorphisms. -/
theorem IsTwoStepNilpotent.of_injective {G H : Type*} [Group G] [Group H] [IsTwoStepNilpotent H]
    (f : G →* H) (hf : Function.Injective f) : IsTwoStepNilpotent G where
  commutator_le_center := by
    rw [commutator_def, Subgroup.commutator_le]
    intro x _ y _
    rw [Subgroup.mem_center_iff]
    intro z
    apply hf
    simp only [map_mul, map_commutatorElement]
    exact Subgroup.mem_center_iff.mp
      (IsTwoStepNilpotent.commutator_le_center
        (Subgroup.commutator_mem_commutator (Subgroup.mem_top (f x)) (Subgroup.mem_top (f y))))
      (f z)

/-- Every subgroup of a two-step nilpotent group is two-step nilpotent. -/
instance instIsTwoStepNilpotentSubgroup {G : Type*} [Group G] [IsTwoStepNilpotent G]
    (H : Subgroup G) : IsTwoStepNilpotent H :=
  IsTwoStepNilpotent.of_injective H.subtype H.subtype_injective

/-- Every quotient of a two-step nilpotent group by a normal subgroup is two-step nilpotent. -/
instance instIsTwoStepNilpotentQuotient {G : Type*} [Group G] [IsTwoStepNilpotent G]
    (N : Subgroup G) [N.Normal] : IsTwoStepNilpotent (G ⧸ N) :=
  IsTwoStepNilpotent.of_surjective (QuotientGroup.mk' N) QuotientGroup.mk_surjective

end Permanence

end Group

namespace MulEquiv

/-- Multiplicative group isomorphisms preserve two-step nilpotency. -/
theorem isTwoStepNilpotent_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Group.IsTwoStepNilpotent G ↔ Group.IsTwoStepNilpotent H :=
  ⟨fun _ ↦ Group.IsTwoStepNilpotent.of_surjective e.toMonoidHom e.surjective,
   fun _ ↦ Group.IsTwoStepNilpotent.of_injective e.toMonoidHom e.injective⟩

end MulEquiv

namespace Group

section Permanence

/-- The multiplicative opposite $G^{\mathrm{op}}$ of a two-step nilpotent group $G$ is two-step
nilpotent. -/
instance instIsTwoStepNilpotentMulOpposite {G : Type*} [Group G] [IsTwoStepNilpotent G] :
    IsTwoStepNilpotent Gᵐᵒᵖ where
  commutator_le_center := by
    rw [commutator_def, Subgroup.commutator_le]
    intro x _ y _
    rw [Subgroup.mem_center_iff]
    intro z
    apply MulOpposite.unop_injective
    simp only [MulOpposite.unop_mul, commutatorElement_def, MulOpposite.unop_inv]
    have hxy : ⁅y.unop⁻¹, x.unop⁻¹⁆ ∈ Subgroup.center G :=
      IsTwoStepNilpotent.commutator_le_center
        (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
    have hz := (Subgroup.mem_center_iff.mp hxy z.unop).symm
    rw [commutatorElement_def] at hz
    simp only [inv_inv] at hz
    calc
      (y.unop⁻¹ * (x.unop⁻¹ * (y.unop * x.unop))) * z.unop
          = y.unop⁻¹ * x.unop⁻¹ * y.unop * x.unop * z.unop := by group
      _ = z.unop * (y.unop⁻¹ * x.unop⁻¹ * y.unop * x.unop) := hz
      _ = z.unop * (y.unop⁻¹ * (x.unop⁻¹ * (y.unop * x.unop))) := by group

/-- The direct product of two two-step nilpotent groups is two-step nilpotent. -/
instance instIsTwoStepNilpotentProd {G H : Type*} [Group G] [Group H]
    [IsTwoStepNilpotent G] [IsTwoStepNilpotent H] : IsTwoStepNilpotent (G × H) where
  commutator_le_center := by
    rw [commutator_def, ← Subgroup.top_prod_top, Subgroup.commutator_prod_prod,
      Subgroup.center_prod]
    exact Subgroup.prod_mono IsTwoStepNilpotent.commutator_le_center
      IsTwoStepNilpotent.commutator_le_center

/-- An arbitrary direct product $\prod_{i : \iota} G_i$ of two-step nilpotent groups is two-step
nilpotent. -/
instance instIsTwoStepNilpotentPi {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    [∀ i, IsTwoStepNilpotent (G i)] : IsTwoStepNilpotent (∀ i, G i) where
  commutator_le_center := by
    rw [commutator_def, ← Subgroup.pi_top Set.univ, Subgroup.center_pi]
    exact (Subgroup.commutator_pi_pi_le _ _).trans
      fun _ hf i hi ↦ IsTwoStepNilpotent.commutator_le_center (hf i hi)

end Permanence

namespace IsTwoStepNilpotent

section Conjugation

/-- In any group $G$, conjugating $y$ by $x$ multiplies $y$ on the left by $[x, y]$. -/
theorem conj_eq_commutatorElement_mul {G : Type*} [Group G] (x y : G) :
    x * y * x⁻¹ = ⁅x, y⁆ * y := by
  rw [commutatorElement_def]
  group

end Conjugation

section Calculus

variable {G : Type*} [Group G] [IsTwoStepNilpotent G]

/-- In a two-step nilpotent group, every commutator $[x, y]$ belongs to the center $Z(G)$. -/
theorem commutatorElement_mem_center (x y : G) : ⁅x, y⁆ ∈ Subgroup.center G :=
  IsTwoStepNilpotent.commutator_le_center
    (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y))

/-- In a two-step nilpotent group, every commutator $[x, y]$ commutes on the left with any element
$z \in G$. -/
theorem commute_commutatorElement_left (x y z : G) : Commute ⁅x, y⁆ z :=
  (Subgroup.mem_center_iff.mp (commutatorElement_mem_center x y) z).symm

/-- In a two-step nilpotent group, any element $z \in G$ commutes with every commutator
$[x, y]$. -/
theorem commute_commutatorElement_right (x y z : G) : Commute z ⁅x, y⁆ :=
  Subgroup.mem_center_iff.mp (commutatorElement_mem_center x y) z

/-- In a two-step nilpotent group, conjugating $y$ by $x$ multiplies $y$ on the right by the
central commutator $[x, y]$. -/
theorem conj_eq_mul_commutatorElement (x y : G) : x * y * x⁻¹ = y * ⁅x, y⁆ := by
  rw [conj_eq_commutatorElement_mul, (commute_commutatorElement_left x y y).eq]

/-- Left multiplicativity of the commutator bracket in a two-step nilpotent group:
$[x_1 x_2, y] = [x_1, y] [x_2, y]$. -/
theorem commutatorElement_mul_left (x₁ x₂ y : G) : ⁅x₁ * x₂, y⁆ = ⁅x₁, y⁆ * ⁅x₂, y⁆ := by
  rw [commutatorElement_mul_left_eq_conj_mul, (commute_commutatorElement_right x₂ y x₁).eq,
    mul_inv_cancel_right, (commute_commutatorElement_left x₂ y ⁅x₁, y⁆).eq]

/-- Right multiplicativity of the commutator bracket in a two-step nilpotent group:
$[x, y_1 y_2] = [x, y_1] [x, y_2]$. -/
theorem commutatorElement_mul_right (x y₁ y₂ : G) : ⁅x, y₁ * y₂⁆ = ⁅x, y₁⁆ * ⁅x, y₂⁆ := by
  rw [commutatorElement_mul_right_eq_mul_conj, mul_assoc ⁅x, y₁⁆ y₁ ⁅x, y₂⁆,
    (commute_commutatorElement_right x y₂ y₁).eq, ← mul_assoc, mul_inv_cancel_right]

/-- Left inversion in the commutator bracket of a two-step nilpotent group:
$[x^{-1}, y] = [x, y]^{-1}$. -/
theorem commutatorElement_inv_left (x y : G) : ⁅x⁻¹, y⁆ = ⁅x, y⁆⁻¹ := by
  apply mul_left_cancel (a := ⁅x, y⁆)
  rw [← commutatorElement_mul_left, mul_inv_cancel, commutatorElement_one_left, mul_inv_cancel]

/-- Right inversion in the commutator bracket of a two-step nilpotent group:
$[x, y^{-1}] = [x, y]^{-1}$. -/
theorem commutatorElement_inv_right (x y : G) : ⁅x, y⁻¹⁆ = ⁅x, y⁆⁻¹ := by
  apply mul_left_cancel (a := ⁅x, y⁆)
  rw [← commutatorElement_mul_right, mul_inv_cancel, commutatorElement_one_right, mul_inv_cancel]

/-- Left natural-power linearity of the commutator bracket in a two-step nilpotent group:
$[x^n, y] = [x, y]^n$ for all $n \in \mathbb{N}$. -/
theorem commutatorElement_pow_left (x y : G) (n : ℕ) : ⁅x ^ n, y⁆ = ⁅x, y⁆ ^ n :=
  ((commute_commutatorElement_right x y x).commutatorElement_pow_left n).symm

/-- Right natural-power linearity of the commutator bracket in a two-step nilpotent group:
$[x, y^n] = [x, y]^n$ for all $n \in \mathbb{N}$. -/
theorem commutatorElement_pow_right (x y : G) (n : ℕ) : ⁅x, y ^ n⁆ = ⁅x, y⁆ ^ n :=
  ((commute_commutatorElement_right x y y).commutatorElement_pow_right n).symm

/-- Left integer-power linearity of the commutator bracket in a two-step nilpotent group:
$[x^n, y] = [x, y]^n$ for all $n \in \mathbb{Z}$. -/
theorem commutatorElement_zpow_left (x y : G) (n : ℤ) : ⁅x ^ n, y⁆ = ⁅x, y⁆ ^ n := by
  cases n with
  | ofNat m => simp [commutatorElement_pow_left]
  | negSucc m =>
    simp only [zpow_negSucc, commutatorElement_inv_left, commutatorElement_pow_left]

/-- Right integer-power linearity of the commutator bracket in a two-step nilpotent group:
$[x, y^n] = [x, y]^n$ for all $n \in \mathbb{Z}$. -/
theorem commutatorElement_zpow_right (x y : G) (n : ℤ) : ⁅x, y ^ n⁆ = ⁅x, y⁆ ^ n := by
  cases n with
  | ofNat m => simp [commutatorElement_pow_right]
  | negSucc m =>
    simp only [zpow_negSucc, commutatorElement_inv_right, commutatorElement_pow_right]

/-- Multiplying the left entry of a commutator by a central element leaves the commutator
unchanged. -/
theorem commutatorElement_mul_center_left {z : G} (hz : z ∈ Subgroup.center G) (x y : G) :
    ⁅x * z, y⁆ = ⁅x, y⁆ := by
  rw [commutatorElement_mul_left,
    commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hz y).symm, mul_one]

/-- Multiplying the right entry of a commutator by a central element leaves the commutator
unchanged. -/
theorem commutatorElement_mul_center_right {z : G} (hz : z ∈ Subgroup.center G) (x y : G) :
    ⁅x, y * z⁆ = ⁅x, y⁆ := by
  rw [commutatorElement_mul_right,
    commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hz x), mul_one]

/-- **Gauss–Malcev natural power formula**: in a two-step nilpotent group,
$(x y)^n = x^n y^n [y, x]^{\binom{n}{2}}$ for every $n \in \mathbb{N}$. -/
theorem mul_pow (x y : G) (n : ℕ) :
    (x * y) ^ n = x ^ n * y ^ n * ⁅y, x⁆ ^ n.choose 2 :=
  Commute.mul_pow_eq_pow_mul_pow_mul_commutatorElement_pow_choose_two
    (commute_commutatorElement_right y x x) (commute_commutatorElement_right y x y) n

private lemma nat_mul_pred_div_two_eq (n q : ℕ) (hq : n * (n - 1) = 2 * q) :
    n * (n - 1) / 2 = q := by
  rw [hq, Nat.mul_div_cancel_left _ two_pos]

private lemma int_ediv_two_choose_natCast (n : ℕ) :
    (n : ℤ) * ((n : ℤ) - 1) / 2 = (n.choose 2 : ℤ) := by
  rw [Nat.choose_two_right]
  cases n with
  | zero => simp
  | succ m =>
    have hdvd : 2 ∣ (m + 1) * m := by
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨(k + k + 1) * k, by ring⟩
      · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
    obtain ⟨q, hq⟩ := hdvd
    rw [nat_mul_pred_div_two_eq (m + 1) q hq]
    have h2 : ((m + 1 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) - 1) = 2 * (q : ℤ) := by
      have hq' : ((m + 1 : ℕ) : ℤ) * (m : ℤ) = 2 * (q : ℤ) := by exact_mod_cast hq
      calc
        ((m + 1 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) - 1)
            = ((m + 1 : ℕ) : ℤ) * (m : ℤ) := by push_cast; ring
        _ = 2 * (q : ℤ) := hq'
    rw [h2, Int.mul_ediv_cancel_left _ (by decide)]

private lemma int_ediv_two_choose_negSucc (m : ℕ) :
    (Int.negSucc m) * (Int.negSucc m - 1) / 2 = ((m + 2).choose 2 : ℤ) := by
  have h : (Int.negSucc m) * (Int.negSucc m - 1) =
      ((m + 2 : ℕ) : ℤ) * (((m + 2 : ℕ) : ℤ) - 1) := by
    rw [Int.negSucc_eq]
    push_cast
    ring
  rw [h, int_ediv_two_choose_natCast]

private lemma choose_two_add_choose_two_succ (n : ℕ) :
    n * n = n.choose 2 + (n + 1).choose 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hstep : (m + 2).choose 2 = (m + 1) + (m + 1).choose 2 := by
      simpa using Nat.choose_succ_succ' (m + 1) 1
    rw [hstep]
    calc
      (m + 1) * (m + 1) = m * m + 2 * m + 1 := by ring
      _ = (m.choose 2 + (m + 1).choose 2) + 2 * m + 1 := by rw [ih]
      _ = ((m.choose 2 + m) + (m + 1).choose 2) + (m + 1) := by ring
      _ = (m + 1).choose 2 + (m + 1 + (m + 1).choose 2) := by
        have hstep0 : (m + 1).choose 2 = m + m.choose 2 := by
          simpa using Nat.choose_succ_succ' m 1
        rw [hstep0]
        ring

/-- **Gauss–Malcev integer power formula**: in a two-step nilpotent group,
$(x y)^n = x^n y^n [y, x]^{n(n - 1) / 2}$ for every integer $n \in \mathbb{Z}$. -/
theorem mul_zpow (x y : G) (n : ℤ) :
    (x * y) ^ n = x ^ n * y ^ n * ⁅y, x⁆ ^ (n * (n - 1) / 2) := by
  cases n with
  | ofNat m =>
    change (x * y) ^ (m : ℤ) = x ^ (m : ℤ) * y ^ (m : ℤ) * ⁅y, x⁆ ^ ((m : ℤ) * ((m : ℤ) - 1) / 2)
    rw [int_ediv_two_choose_natCast, zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast,
      mul_pow]
  | negSucc m =>
    rw [int_ediv_two_choose_negSucc, zpow_negSucc, zpow_negSucc, zpow_negSucc, zpow_natCast]
    have hinv : ((x * y) ^ (m + 1))⁻¹ = (y⁻¹ * x⁻¹) ^ (m + 1) := by
      rw [← inv_pow, mul_inv_rev]
    rw [hinv, mul_pow, inv_pow, inv_pow, commutatorElement_inv_left, commutatorElement_inv_right,
      inv_inv, ← commutatorElement_inv y x, inv_pow]
    have hswap : ∀ a b : G, b * a = a * b * ⁅b, a⁆ := fun a b ↦ by
      calc
        b * a = (b * a * b⁻¹) * b := by group
        _ = a * ⁅b, a⁆ * b := by rw [conj_eq_mul_commutatorElement]
        _ = a * b * ⁅b, a⁆ := by
          rw [mul_assoc, (commute_commutatorElement_left b a b).eq, ← mul_assoc]
    have hcomm_pow : ⁅(y ^ (m + 1))⁻¹, (x ^ (m + 1))⁻¹⁆ = ⁅y, x⁆ ^ ((m + 1) * (m + 1)) := by
      rw [commutatorElement_inv_left, commutatorElement_inv_right, inv_inv,
        commutatorElement_pow_left, commutatorElement_pow_right, ← pow_mul]
    rw [hswap (x ^ (m + 1))⁻¹ (y ^ (m + 1))⁻¹, hcomm_pow,
      choose_two_add_choose_two_succ (m + 1), pow_add ⁅y, x⁆]
    group

/-- In a two-step nilpotent group, if $m$ is odd and $[y, x]^m = 1$, then $(x y)^m = x^m y^m$. -/
theorem mul_pow_of_odd_of_commutatorElement_pow_eq_one {x y : G} {m : ℕ} (hm : Odd m)
    (hxy : ⁅y, x⁆ ^ m = 1) : (x * y) ^ m = x ^ m * y ^ m := by
  obtain ⟨k, rfl⟩ := hm
  have hchoose : (2 * k + 1).choose 2 = (2 * k + 1) * k := by
    rw [Nat.choose_two_right]
    exact nat_mul_pred_div_two_eq (2 * k + 1) ((2 * k + 1) * k) (by
      change (2 * k + 1) * (2 * k) = 2 * ((2 * k + 1) * k)
      ring)
  rw [mul_pow, hchoose, pow_mul, hxy, one_pow, mul_one]

end Calculus

section OddPowEndomorphism

/-- When $G$ is two-step nilpotent, $m$ is odd, and every commutator in $G$ has $m$-th power equal
to $1$, the $m$-th power map $g \mapsto g^m$ is a group endomorphism of $G$. -/
def oddPowEndomorphism (G : Type*) [Group G] [IsTwoStepNilpotent G] (m : ℕ) (hm : Odd m)
    (hexp : ∀ x y : G, ⁅y, x⁆ ^ m = 1) : G →* G where
  toFun g := g ^ m
  map_one' := one_pow m
  map_mul' x y := mul_pow_of_odd_of_commutatorElement_pow_eq_one hm (hexp x y)

/-- Explicit function-level formula for `PaperLib.Group.IsTwoStepNilpotent.oddPowEndomorphism`. -/
theorem oddPowEndomorphism_def (G : Type*) [Group G] [IsTwoStepNilpotent G] (m : ℕ) (hm : Odd m)
    (hexp : ∀ x y : G, ⁅y, x⁆ ^ m = 1) :
    (oddPowEndomorphism G m hm hexp : G → G) = fun g ↦ g ^ m :=
  by rfl

/-- Applying `PaperLib.Group.IsTwoStepNilpotent.oddPowEndomorphism` sends $g$ to $g^m$. -/
@[simp, grind =]
theorem oddPowEndomorphism_apply {G : Type*} [Group G] [IsTwoStepNilpotent G] (m : ℕ) (hm : Odd m)
    (hexp : ∀ x y : G, ⁅y, x⁆ ^ m = 1) (g : G) :
    oddPowEndomorphism G m hm hexp g = g ^ m :=
  by rfl

end OddPowEndomorphism

end IsTwoStepNilpotent

end Group

namespace HeisenbergGroup

open TauCeti.HeisenbergGroup

/-- Over any ring $R$, the Heisenberg group `TauCeti.HeisenbergGroup R` is two-step nilpotent. -/
instance instIsTwoStepNilpotent {R : Type*} [Ring R] :
    Group.IsTwoStepNilpotent (TauCeti.HeisenbergGroup R) where
  commutator_le_center := commutator_eq_zAxis.le.trans zAxis_le_center

/-- Over any ring $R$, the center of `TauCeti.HeisenbergGroup R` coincides with its $z$-axis
`{(0, 0, z)}`. -/
theorem center_eq_zAxis {R : Type*} [Ring R] :
    Subgroup.center (TauCeti.HeisenbergGroup R) = zAxis := by
  refine le_antisymm (fun a ha ↦ ?_) zAxis_le_center
  rw [mem_zAxis_iff]
  have hx : a.x = 0 := by
    have h1 := congrArg TauCeti.HeisenbergGroup.z
      (Subgroup.mem_center_iff.mp ha ⟨0, 1, 0⟩)
    simpa using h1.symm
  have hy : a.y = 0 := by
    have h2 := congrArg TauCeti.HeisenbergGroup.z
      (Subgroup.mem_center_iff.mp ha ⟨1, 0, 0⟩)
    simpa using h2
  exact ⟨hx, hy⟩

/-- Over any ring $R$, the commutator subgroup of `TauCeti.HeisenbergGroup R` equals its center. -/
theorem commutator_eq_center {R : Type*} [Ring R] :
    commutator (TauCeti.HeisenbergGroup R) = Subgroup.center (TauCeti.HeisenbergGroup R) :=
  commutator_eq_zAxis.trans center_eq_zAxis.symm

/-- Over a ring $R$, the Heisenberg group `TauCeti.HeisenbergGroup R` is commutative if and only if
$R$ is a subsingleton. -/
theorem isMulCommutative_iff_subsingleton {R : Type*} [Ring R] :
    IsMulCommutative (TauCeti.HeisenbergGroup R) ↔ Subsingleton R := by
  rw [← commutator_eq_bot_iff, commutator_eq_zAxis]
  refine ⟨fun h ↦ ⟨fun r s ↦ ?_⟩, fun _ ↦ ?_⟩
  · have hr : (⟨0, 0, r⟩ : TauCeti.HeisenbergGroup R) ∈
        (⊥ : Subgroup (TauCeti.HeisenbergGroup R)) := by
      rw [← h, mem_zAxis_iff]
      exact ⟨rfl, rfl⟩
    have hs : (⟨0, 0, s⟩ : TauCeti.HeisenbergGroup R) ∈
        (⊥ : Subgroup (TauCeti.HeisenbergGroup R)) := by
      rw [← h, mem_zAxis_iff]
      exact ⟨rfl, rfl⟩
    rw [Subgroup.mem_bot] at hr hs
    have hr' : r = 0 := congrArg TauCeti.HeisenbergGroup.z hr
    have hs' : s = 0 := congrArg TauCeti.HeisenbergGroup.z hs
    exact hr'.trans hs'.symm
  · have : Subsingleton (TauCeti.HeisenbergGroup R) := equivProd.subsingleton
    exact Subsingleton.elim _ _

/-- Over any nontrivial ring $R$, the Heisenberg group `TauCeti.HeisenbergGroup R` is
non-abelian. -/
theorem not_isMulCommutative (R : Type*) [Ring R] [Nontrivial R] :
    ¬ IsMulCommutative (TauCeti.HeisenbergGroup R) := by
  rw [isMulCommutative_iff_subsingleton]
  exact not_subsingleton R

/-- Over any nontrivial ring $R$, `TauCeti.HeisenbergGroup R` has nilpotency class exactly $2$. -/
@[simp]
theorem nilpotencyClass_eq_two (R : Type*) [Ring R] [Nontrivial R] :
    _root_.Group.nilpotencyClass (TauCeti.HeisenbergGroup R) = 2 :=
  Group.nilpotencyClass_eq_two_iff.mpr (not_isMulCommutative R)

end HeisenbergGroup

namespace Group

/-- Positive non-abelian `[Nontrivial]` witness: the integral Heisenberg group
`TauCeti.HeisenbergGroup ℤ` is nontrivial, two-step nilpotent, and non-commutative. -/
theorem exists_nontrivial_isTwoStepNilpotent_not_comm :
    Nontrivial (TauCeti.HeisenbergGroup ℤ) ∧
      IsTwoStepNilpotent (TauCeti.HeisenbergGroup ℤ) ∧
      ¬ IsMulCommutative (TauCeti.HeisenbergGroup ℤ) :=
  ⟨⟨⟨1, 0, 0⟩, 1, fun h ↦ one_ne_zero (congrArg TauCeti.HeisenbergGroup.x h)⟩,
   inferInstance, HeisenbergGroup.not_isMulCommutative ℤ⟩

/-- The symmetric group $S_3 = \mathrm{Perm}(\mathrm{Fin}\, 3)$ is not nilpotent. -/
theorem not_isNilpotent_perm_fin_three : ¬ _root_.Group.IsNilpotent (Equiv.Perm (Fin 3)) :=
  Equiv.Perm.not_isNilpotent_fin_three

/-- Negative `[Nontrivial]` witness: the symmetric group $S_3 = \mathrm{Perm}(\mathrm{Fin}\, 3)$ is
not two-step nilpotent. -/
theorem not_isTwoStepNilpotent_perm_fin_three : ¬ IsTwoStepNilpotent (Equiv.Perm (Fin 3)) :=
  fun _ ↦ Equiv.Perm.not_isNilpotent_fin_three inferInstance

/-- Because $S_3 = \mathrm{Perm}(\mathrm{Fin}\, 3)$ is not nilpotent, Mathlib's totalized
`Group.nilpotencyClass` assigns it the junk value $0 \le 2$, demonstrating that
`Group.nilpotencyClass G ≤ 2` does not imply `Group.IsTwoStepNilpotent G` without the
`Group.IsNilpotent G` guard. -/
theorem nilpotencyClass_perm_fin_three_eq_zero :
    _root_.Group.nilpotencyClass (Equiv.Perm (Fin 3)) = 0 :=
  _root_.Group.nilpotencyClass_of_not_nilpotent Equiv.Perm.not_isNilpotent_fin_three

end Group

end PaperLib
