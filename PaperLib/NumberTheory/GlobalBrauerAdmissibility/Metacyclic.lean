module

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import TauCeti.NumberTheory.LocalField.RamificationGroup

import Mathlib.GroupTheory.SpecificGroups.Alternating
import TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField
import TauCeti.NumberTheory.LocalField.ResidueCorrespondence
import TauCeti.NumberTheory.LocalField.TamelyRamified.Basic
import TauCeti.NumberTheory.LocalField.UnitFiltration.RamificationGroup

/-!
# Metacyclic Groups and Local Ramification Quotients

This module develops the group-theoretic permanence, solvability, and prime-exponent cardinality
theory of metacyclic groups together with its arithmetic realization in the ramification filtration
of finite extensions of nonarchimedean local fields.

A group $G$ is **metacyclic** (`Group.IsMetacyclic`) if it admits a normal cyclic subgroup $N$ whose
quotient $G / N$ is also cyclic, or equivalently fits into a short exact sequence
$1 \to A \to G \to B \to 1$ with $A$ and $B$ cyclic. We prove that the class of metacyclic groups
contains all cyclic groups, transfers across multiplicative equivalences, is closed under subgroups
(injective homomorphisms), quotients (surjective homomorphisms), products of cyclic groups, and
coprime finite direct products, and consists entirely of metabelian (hence solvable) groups with
cyclic commutator subgroup. Any metacyclic group of nonzero exponent dividing $n$ is automatically
finite of order dividing $n^2$; in particular, at a prime $p$, exponent dividing $p$ forces
$|G| \mid p^2$ and $|G| \le p^2$, obstructing $(\mathbb{Z}/p\mathbb{Z})^3$ while admitting
$(\mathbb{Z}/p\mathbb{Z})^2$, all dihedral groups $D_n$, and $S_3$.

For any finite extension $L/K$ of nonarchimedean local fields with residue characteristic $p$, the
filtration $G_1 \trianglelefteq G_0 \trianglelefteq \mathrm{Aut}_K(L)$ presents the tame quotient
$\mathrm{Aut}_K(L) / G_1$ as an extension of the cyclic quotient $\mathrm{Aut}_K(L) / G_0$
by the cyclic tame inertia quotient $G_0 / G_1$, making $\mathrm{Aut}_K(L) / G_1$ metacyclic. Since
wild inertia $G_1$ is a finite $p$-group (and vanishes whenever $L/K$ is tamely ramified or
$p \nmid |\mathrm{Aut}_K(L)|$), the full automorphism group $\mathrm{Aut}_K(L)$ is metacyclic in the
tamely ramified and prime-to-$p$ cases, and for every prime $\ell \ne p$ every $\ell$-subgroup and
every Sylow $\ell$-subgroup of $\mathrm{Aut}_K(L)$ embeds into $\mathrm{Aut}_K(L) / G_1$ and is
therefore metacyclic (ruling out $(\mathbb{Z}/\ell\mathbb{Z})^3 \hookrightarrow \mathrm{Aut}_K(L)$).

## Main declarations

- `Group.IsMetacyclic`, `Group.isMetacyclic_iff`, `Group.IsMetacyclic.of_ker_le_range`,
  `Group.isMetacyclic_iff_exists_monoidHom`: predicate class for metacyclic groups and
  characterizations via normal cyclic subgroups and exact sequences of cyclic groups.
- `Group.IsMetacyclic.of_isCyclic`, `Group.IsMetacyclic.of_subsingleton`,
  `Group.IsMetacyclic.of_injective`, `Group.IsMetacyclic.subgroup`,
  `Group.IsMetacyclic.of_mulEquiv`, `MulEquiv.isMetacyclic_iff`, `Subgroup.isMetacyclic_top_iff`,
  `Group.IsMetacyclic.of_surjective`, `Group.IsMetacyclic.quotient`,
  `Group.IsMetacyclic.isCyclic_commutator`, `Group.IsMetacyclic.derivedSeries_two_eq_bot`,
  `Group.IsMetacyclic.isSolvable`, `Group.IsMetacyclic.prod_of_isCyclic`,
  `Group.IsMetacyclic.prod_of_coprime`, `Group.isMetacyclic_prod_iff_of_coprime`: permanence
  properties, cyclic commutator subgroup, derived length at most $2$, solvability, and coprime
  finite direct products.
- `Group.IsMetacyclic.finite_of_pow_eq_one`, `Group.IsMetacyclic.natCard_dvd_sq_of_pow_eq_one`,
  `Group.IsMetacyclic.natCard_le_sq_of_pow_eq_one`,
  `Group.IsMetacyclic.finite_of_pow_prime_eq_one`,
  `Group.IsMetacyclic.natCard_dvd_sq_of_pow_prime_eq_one`,
  `Group.IsMetacyclic.natCard_le_sq_of_pow_prime_eq_one`,
  `Group.IsMetacyclic.finite_of_exponent_dvd_prime`,
  `Group.IsMetacyclic.natCard_dvd_sq_of_exponent_dvd_prime`,
  `Group.IsMetacyclic.natCard_le_sq_of_exponent_dvd_prime`: finiteness and $p^2$ cardinality bounds
  under prime exponent, together with positive witnesses
  (`Group.isMetacyclic_multiplicative_zmod_prod`, `Group.instIsMetacyclicDihedralGroup`,
  `Group.instIsMetacyclicPermFinThree`) and negative witnesses
  (`Group.not_isMetacyclic_multiplicative_zmod_cube`, `Group.not_isMetacyclic_perm_fin_five`,
  `Group.not_isMetacyclic_perm`).
- `TauCeti.LocalFieldsRamification.isMetacyclic_quotient_lowerRamificationGroup_one`,
  `TauCeti.LocalFieldsRamification.lowerRamificationGroup_one_eq_bot_of_isTamelyRamified`,
  `TauCeti.LocalFieldsRamification.isMetacyclic_algEquiv_of_isTamelyRamified`,
  `TauCeti.LocalFieldsRamification.isPGroup_lowerRamificationGroup`,
  `TauCeti.LocalFieldsRamification.inf_lowerRamificationGroup_one_eq_bot_of_ne_ringChar`,
  `TauCeti.LocalFieldsRamification.isMetacyclic_of_isPGroup_of_ne_ringChar`,
  `TauCeti.LocalFieldsRamification.isMetacyclic_of_isPGroup_of_ne_ringChar'`,
  `TauCeti.LocalFieldsRamification.isMetacyclic_sylow_of_ne_ringChar`,
  `TauCeti.LocalFieldsRamification.isMetacyclic_sylow_of_ne_ringChar'`,
  `TauCeti.LocalFieldsRamification.lowerRamificationGroup_one_eq_bot_of_not_dvd_natCard_algEquiv`,
  `TauCeti.LocalFieldsRamification.isMetacyclic_algEquiv_of_not_dvd_natCard`,
  `TauCeti.LocalFieldsRamification.natCard_dvd_sq_of_pow_prime_eq_one_of_ne_ringChar`,
  `TauCeti.LocalFieldsRamification.natCard_le_sq_of_pow_prime_eq_one_of_ne_ringChar`,
  `TauCeti.LocalFieldsRamification.not_injective_multiplicative_zmod_cube_algEquiv_of_ne_ringChar`:
  metacyclicity of local tame quotients, tamely ramified extensions, and prime-to-$p$ subgroups and
  Sylow $\ell$-subgroups.

## References

* Jiawei He, *Skew-product groups of finite abelian $p$-groups*, arXiv:2609.38250 (2026) (source
  licensed under CC BY 4.0).
-/

public section

namespace Group

/-! ### Definition and exact-extension characterizations -/

/-- A group `G` is **metacyclic** if it admits a normal cyclic subgroup `N` whose quotient
`G ⧸ N` is also cyclic. -/
class IsMetacyclic (G : Type*) [Group G] : Prop where
  /-- Existence of a normal cyclic subgroup with cyclic quotient. -/
  exists_normal_isCyclic_quotient :
    ∃ (N : Subgroup G) (_ : N.Normal), IsCyclic N ∧ IsCyclic (G ⧸ N)

/-- Unfolded existential characterization of `Group.IsMetacyclic`. -/
theorem isMetacyclic_iff {G : Type*} [Group G] :
    IsMetacyclic G ↔ ∃ (N : Subgroup G) (_ : N.Normal), IsCyclic N ∧ IsCyclic (G ⧸ N) :=
  ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

/-- Construct `Group.IsMetacyclic G` directly from a normal cyclic subgroup `N` with cyclic
quotient `G ⧸ N`. -/
theorem IsMetacyclic.of_normal_isCyclic_quotient {G : Type*} [Group G] (N : Subgroup G)
    [N.Normal] [IsCyclic N] [IsCyclic (G ⧸ N)] : IsMetacyclic G :=
  ⟨⟨N, inferInstance, inferInstance, inferInstance⟩⟩

/-- **Exact-sequence constructor for metacyclic groups** (universe-polymorphic): if `f : A →* G`
and `g : G →* B` are homomorphisms with `A` and `B` cyclic and `g.ker ≤ f.range`, then `G` is
metacyclic, witnessed by the normal subgroup `g.ker`. -/
theorem IsMetacyclic.of_ker_le_range {A G B : Type*} [Group A] [Group G] [Group B]
    [IsCyclic A] [IsCyclic B] (f : A →* G) (g : G →* B) (hfg : g.ker ≤ f.range) :
    IsMetacyclic G := by
  have hRangeF : IsCyclic f.range :=
    isCyclic_of_surjective f.rangeRestrict f.rangeRestrict_surjective
  have hKerG : IsCyclic g.ker :=
    isCyclic_of_injective (Subgroup.inclusion hfg) (Subgroup.inclusion_injective hfg)
  have hRangeG : IsCyclic g.range :=
    isCyclic_of_injective g.range.subtype g.range.subtype_injective
  have hQuotG : IsCyclic (G ⧸ g.ker) :=
    (QuotientGroup.quotientKerEquivRange g).isCyclic.mpr hRangeG
  exact ⟨⟨g.ker, inferInstance, hKerG, hQuotG⟩⟩

universe u in
/-- A group `G : Type u` is metacyclic if and only if it fits into a short exact sequence
`1 → A → G → B → 1` of groups in `Type u` with `A` and `B` cyclic. -/
theorem isMetacyclic_iff_exists_monoidHom (G : Type u) [Group G] :
    IsMetacyclic G ↔
      ∃ (A B : Type u) (_ : Group A) (_ : Group B) (_ : IsCyclic A) (_ : IsCyclic B)
        (f : A →* G) (g : G →* B),
        Function.Injective f ∧ Function.Surjective g ∧ f.range = g.ker := by
  refine ⟨fun ⟨⟨N, hN_norm, hN_cyc, hQ_cyc⟩⟩ ↦ ?_, ?_⟩
  · refine ⟨N, G ⧸ N, inferInstance, inferInstance, hN_cyc, hQ_cyc,
      N.subtype, QuotientGroup.mk' N, N.subtype_injective, QuotientGroup.mk'_surjective N, ?_⟩
    rw [Subgroup.range_subtype, QuotientGroup.ker_mk']
  · rintro ⟨A, B, grpA, grpB, cycA, cycB, f, g, -, -, hfg⟩
    exact IsMetacyclic.of_ker_le_range f g hfg.symm.le

/-! ### Permanence properties, cyclic commutator, and solvability -/

/-- Every cyclic group is metacyclic, witnessed by the trivial normal subgroup `⊥`. -/
instance (priority := 100) IsMetacyclic.of_isCyclic {G : Type*} [Group G] [IsCyclic G] :
    IsMetacyclic G := by
  have hQuot : IsCyclic (G ⧸ (⊥ : Subgroup G)) :=
    (QuotientGroup.quotientBot (G := G)).isCyclic.mpr ‹IsCyclic G›
  exact ⟨⟨⊥, inferInstance, inferInstance, hQuot⟩⟩

/-- Every subsingleton group is metacyclic. -/
theorem IsMetacyclic.of_subsingleton {G : Type*} [Group G] [Subsingleton G] : IsMetacyclic G :=
  inferInstance

/-- Any group admitting an injective homomorphism into a metacyclic group is metacyclic. -/
theorem IsMetacyclic.of_injective {H G : Type*} [Group H] [Group G] [IsMetacyclic G]
    (f : H →* G) (hf : Function.Injective f) : IsMetacyclic H := by
  obtain ⟨N, hN_norm, hN_cyc, hGN_cyc⟩ := IsMetacyclic.exists_normal_isCyclic_quotient (G := G)
  let M : Subgroup H := N.comap f
  have hM_norm : M.Normal := hN_norm.comap f
  let φ : M →* N :=
    { toFun := fun x ↦ ⟨f x.val, x.property⟩
      map_one' := Subtype.ext f.map_one
      map_mul' := fun x y ↦ Subtype.ext (f.map_mul x.val y.val) }
  have hφ_inj : Function.Injective φ := fun x y hxy ↦
    Subtype.ext (hf (congrArg Subtype.val hxy))
  have hM_cyc : IsCyclic M := isCyclic_of_injective φ hφ_inj
  let ψ : H →* G ⧸ N := (QuotientGroup.mk' N).comp f
  have hker : ψ.ker = M := by
    ext x
    simp [ψ, M]
  have hRangeΨ : IsCyclic ψ.range :=
    isCyclic_of_injective ψ.range.subtype ψ.range.subtype_injective
  have hQuotH : IsCyclic (H ⧸ M) :=
    ((QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivRange ψ)).isCyclic.mpr hRangeΨ
  exact ⟨⟨M, hM_norm, hM_cyc, hQuotH⟩⟩

/-- Every subgroup of a metacyclic group is metacyclic. -/
instance IsMetacyclic.subgroup {G : Type*} [Group G] [IsMetacyclic G] (H : Subgroup G) :
    IsMetacyclic H :=
  IsMetacyclic.of_injective H.subtype H.subtype_injective

/-- Metacyclicity transfers across universe-polymorphic multiplicative equivalences. -/
theorem IsMetacyclic.of_mulEquiv {G H : Type*} [Group G] [Group H] [IsMetacyclic G]
    (e : G ≃* H) : IsMetacyclic H :=
  IsMetacyclic.of_injective e.symm.toMonoidHom e.symm.injective

/-- Multiplicative equivalences preserve `Group.IsMetacyclic`. -/
theorem _root_.MulEquiv.isMetacyclic_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    IsMetacyclic G ↔ IsMetacyclic H :=
  ⟨fun _ ↦ IsMetacyclic.of_mulEquiv e, fun _ ↦ IsMetacyclic.of_mulEquiv e.symm⟩

/-- The top subgroup `⊤ : Subgroup G` is metacyclic if and only if `G` is metacyclic. -/
@[simp]
theorem _root_.Subgroup.isMetacyclic_top_iff {G : Type*} [Group G] :
    IsMetacyclic (⊤ : Subgroup G) ↔ IsMetacyclic G :=
  Subgroup.topEquiv.isMetacyclic_iff

/-- Any surjective homomorphic image of a metacyclic group is metacyclic. -/
theorem IsMetacyclic.of_surjective {G Q : Type*} [Group G] [Group Q] [IsMetacyclic G]
    (f : G →* Q) (hf : Function.Surjective f) : IsMetacyclic Q := by
  obtain ⟨N, hN_norm, hN_cyc, hGN_cyc⟩ := IsMetacyclic.exists_normal_isCyclic_quotient (G := G)
  let M : Subgroup Q := N.map f
  have hM_norm : M.Normal := hN_norm.map f hf
  have hM_cyc : IsCyclic M :=
    isCyclic_of_surjective (f.subgroupMap N) (f.subgroupMap_surjective N)
  let π : G →* Q ⧸ M := (QuotientGroup.mk' M).comp f
  have hN_le : ∀ n ∈ N, π n = 1 := fun n hn ↦ by
    rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact Subgroup.mem_map_of_mem f hn
  let barPi : G ⧸ N →* Q ⧸ M := QuotientGroup.lift N π hN_le
  have hbar_surj : Function.Surjective barPi := by
    intro y
    obtain ⟨q, rfl⟩ := QuotientGroup.mk'_surjective M y
    obtain ⟨g, rfl⟩ := hf q
    exact ⟨QuotientGroup.mk g, rfl⟩
  have hQuotQ : IsCyclic (Q ⧸ M) := isCyclic_of_surjective barPi hbar_surj
  exact ⟨⟨M, hM_norm, hM_cyc, hQuotQ⟩⟩

/-- Every quotient of a metacyclic group by a normal subgroup is metacyclic. -/
instance IsMetacyclic.quotient {G : Type*} [Group G] [IsMetacyclic G] (K : Subgroup G)
    [K.Normal] : IsMetacyclic (G ⧸ K) :=
  IsMetacyclic.of_surjective (QuotientGroup.mk' K) (QuotientGroup.mk'_surjective K)

/-- The commutator subgroup `[G, G]` of a metacyclic group `G` is cyclic, since `G ⧸ N` is
commutative and therefore `[G, G]` embeds into the cyclic normal subgroup `N`. -/
theorem IsMetacyclic.isCyclic_commutator (G : Type*) [Group G] [IsMetacyclic G] :
    IsCyclic (commutator G) := by
  obtain ⟨N, hN_norm, hN_cyc, hGN_cyc⟩ := IsMetacyclic.exists_normal_isCyclic_quotient (G := G)
  have : IsMulCommutative (G ⧸ N) := hGN_cyc.isMulCommutative
  have hle : commutator G ≤ N := by
    rw [← QuotientGroup.ker_mk' N]
    exact Group.Abelianization.commutator_le_ker (QuotientGroup.mk' N)
  exact isCyclic_of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)

/-- Every metacyclic group is metabelian: its second derived subgroup vanishes. -/
theorem IsMetacyclic.derivedSeries_two_eq_bot (G : Type*) [Group G] [IsMetacyclic G] :
    Subgroup.derivedSeries G 2 = ⊥ := by
  have hcyc : IsCyclic (commutator G) := IsMetacyclic.isCyclic_commutator G
  have hcomm : IsMulCommutative (commutator G) := hcyc.isMulCommutative
  rw [show (2 : ℕ) = 1 + 1 from rfl, Subgroup.derivedSeries_succ, Subgroup.derivedSeries_one,
    eq_bot_iff, Subgroup.commutator_le]
  intro a ha b hb
  rw [Subgroup.mem_bot, commutatorElement_def]
  have hab : (⟨a, ha⟩ : commutator G) * ⟨b, hb⟩ = ⟨b, hb⟩ * ⟨a, ha⟩ :=
    hcomm.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩
  have hab' : a * b = b * a := congrArg Subtype.val hab
  rw [hab', mul_inv_cancel_right, mul_inv_cancel]

/-- Every metacyclic group is solvable. -/
instance (priority := 100) IsMetacyclic.isSolvable {G : Type*} [Group G] [IsMetacyclic G] :
    IsSolvable G :=
  ⟨⟨2, IsMetacyclic.derivedSeries_two_eq_bot G⟩⟩

/-- The direct product of any two cyclic groups is metacyclic. -/
instance IsMetacyclic.prod_of_isCyclic {A B : Type*} [Group A] [Group B]
    [IsCyclic A] [IsCyclic B] : IsMetacyclic (A × B) :=
  IsMetacyclic.of_ker_le_range (MonoidHom.inl A B) (MonoidHom.snd A B) fun x hx ↦
    ⟨x.1, Prod.ext rfl hx.symm⟩

/-- **Coprime direct product closure**: if `G₁` and `G₂` are metacyclic groups with
`Nat.Coprime (Nat.card G₁) (Nat.card G₂)` (either both finite of coprime orders, or one infinite
and the other trivial), then `G₁ × G₂` is metacyclic. -/
theorem IsMetacyclic.prod_of_coprime {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    [IsMetacyclic G₁] [IsMetacyclic G₂]
    (hcop : Nat.Coprime (Nat.card G₁) (Nat.card G₂)) : IsMetacyclic (G₁ × G₂) := by
  obtain ⟨N₁, hN₁_norm, hN₁_cyc, hQ₁_cyc⟩ := IsMetacyclic.exists_normal_isCyclic_quotient (G := G₁)
  obtain ⟨N₂, hN₂_norm, hN₂_cyc, hQ₂_cyc⟩ := IsMetacyclic.exists_normal_isCyclic_quotient (G := G₂)
  have hcopN : (Nat.card N₁).Coprime (Nat.card N₂) :=
    hcop.of_dvd (Subgroup.card_subgroup_dvd_card N₁) (Subgroup.card_subgroup_dvd_card N₂)
  have hcopQ : (Nat.card (G₁ ⧸ N₁)).Coprime (Nat.card (G₂ ⧸ N₂)) :=
    hcop.of_dvd (Subgroup.card_quotient_dvd_card N₁) (Subgroup.card_quotient_dvd_card N₂)
  have hN_prod : IsCyclic (N₁ × N₂) :=
    isCyclic_prod_iff.mpr ⟨hN₁_cyc, hN₂_cyc, hcopN⟩
  have hQ_prod : IsCyclic ((G₁ ⧸ N₁) × (G₂ ⧸ N₂)) :=
    isCyclic_prod_iff.mpr ⟨hQ₁_cyc, hQ₂_cyc, hcopQ⟩
  let f : N₁ × N₂ →* G₁ × G₂ := N₁.subtype.prodMap N₂.subtype
  let g : G₁ × G₂ →* (G₁ ⧸ N₁) × (G₂ ⧸ N₂) :=
    (QuotientGroup.mk' N₁).prodMap (QuotientGroup.mk' N₂)
  refine IsMetacyclic.of_ker_le_range f g fun x hx ↦ ?_
  rw [MonoidHom.mem_ker] at hx
  have hx₁ : x.1 ∈ N₁ := by
    rw [← QuotientGroup.ker_mk' N₁, MonoidHom.mem_ker]
    exact congrArg Prod.fst hx
  have hx₂ : x.2 ∈ N₂ := by
    rw [← QuotientGroup.ker_mk' N₂, MonoidHom.mem_ker]
    exact congrArg Prod.snd hx
  exact ⟨(⟨x.1, hx₁⟩, ⟨x.2, hx₂⟩), rfl⟩

/-- For groups `G₁` and `G₂` with `Nat.Coprime (Nat.card G₁) (Nat.card G₂)`, the product
`G₁ × G₂` is metacyclic if and only if both `G₁` and `G₂` are metacyclic. -/
theorem isMetacyclic_prod_iff_of_coprime {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (hcop : Nat.Coprime (Nat.card G₁) (Nat.card G₂)) :
    IsMetacyclic (G₁ × G₂) ↔ IsMetacyclic G₁ ∧ IsMetacyclic G₂ :=
  ⟨fun _ ↦ ⟨IsMetacyclic.of_surjective (MonoidHom.fst G₁ G₂) Prod.fst_surjective,
      IsMetacyclic.of_surjective (MonoidHom.snd G₁ G₂) Prod.snd_surjective⟩,
    fun ⟨_, _⟩ ↦ IsMetacyclic.prod_of_coprime hcop⟩

/-! ### Exponent bounds and concrete witnesses -/

private lemma IsMetacyclic.finite_and_natCard_dvd_sq_of_pow_eq_one {G : Type*} [Group G]
    [IsMetacyclic G] {n : ℕ} (hn : n ≠ 0) (hpow : ∀ g : G, g ^ n = 1) :
    Finite G ∧ Nat.card G ∣ n ^ 2 := by
  obtain ⟨N, hN_norm, hN_cyc, hGN_cyc⟩ := IsMetacyclic.exists_normal_isCyclic_quotient (G := G)
  have hN : Nat.card N ∣ n := IsCyclic.exponent_eq_card (α := N) ▸
    Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr fun x ↦ Subtype.ext (by simpa using hpow x.val)
  have hQ : Nat.card (G ⧸ N) ∣ n := IsCyclic.exponent_eq_card (α := G ⧸ N) ▸
    Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr fun q ↦ by
      induction q using QuotientGroup.induction_on with
      | _ g => rw [← QuotientGroup.mk_pow, hpow g, QuotientGroup.mk_one]
  have hdvd : Nat.card G ∣ n ^ 2 := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup N, sq]
    exact mul_dvd_mul hQ hN
  exact ⟨Nat.finite_of_card_ne_zero (ne_zero_of_dvd_ne_zero (pow_ne_zero 2 hn) hdvd), hdvd⟩

/-- Any metacyclic group satisfying `g ^ n = 1` for all `g` and some nonzero `n` is finite. -/
theorem IsMetacyclic.finite_of_pow_eq_one {G : Type*} [Group G] [IsMetacyclic G]
    {n : ℕ} (hn : n ≠ 0) (hpow : ∀ g : G, g ^ n = 1) : Finite G :=
  (IsMetacyclic.finite_and_natCard_dvd_sq_of_pow_eq_one hn hpow).1

/-- Any metacyclic group satisfying `g ^ n = 1` for all `g` and some nonzero `n` has cardinality
dividing `n ^ 2`. -/
theorem IsMetacyclic.natCard_dvd_sq_of_pow_eq_one {G : Type*} [Group G] [IsMetacyclic G]
    {n : ℕ} (hn : n ≠ 0) (hpow : ∀ g : G, g ^ n = 1) : Nat.card G ∣ n ^ 2 :=
  (IsMetacyclic.finite_and_natCard_dvd_sq_of_pow_eq_one hn hpow).2

/-- Any metacyclic group satisfying `g ^ n = 1` for all `g` and some nonzero `n` has cardinality
at most `n ^ 2`. -/
theorem IsMetacyclic.natCard_le_sq_of_pow_eq_one {G : Type*} [Group G] [IsMetacyclic G]
    {n : ℕ} (hn : n ≠ 0) (hpow : ∀ g : G, g ^ n = 1) : Nat.card G ≤ n ^ 2 :=
  Nat.le_of_dvd (pow_pos (Nat.pos_of_ne_zero hn) 2)
    (IsMetacyclic.natCard_dvd_sq_of_pow_eq_one hn hpow)

/-- For a prime `p`, any metacyclic group satisfying `g ^ p = 1` for all `g` is finite. -/
theorem IsMetacyclic.finite_of_pow_prime_eq_one {G : Type*} [Group G] [IsMetacyclic G]
    {p : ℕ} (hp : p.Prime) (hpow : ∀ g : G, g ^ p = 1) : Finite G :=
  IsMetacyclic.finite_of_pow_eq_one hp.ne_zero hpow

/-- For a prime `p`, any metacyclic group satisfying `g ^ p = 1` for all `g` has order dividing
`p ^ 2` (so its order is `1`, `p`, or `p ^ 2`). -/
theorem IsMetacyclic.natCard_dvd_sq_of_pow_prime_eq_one {G : Type*} [Group G] [IsMetacyclic G]
    {p : ℕ} (hp : p.Prime) (hpow : ∀ g : G, g ^ p = 1) : Nat.card G ∣ p ^ 2 :=
  IsMetacyclic.natCard_dvd_sq_of_pow_eq_one hp.ne_zero hpow

/-- For a prime `p`, any metacyclic group satisfying `g ^ p = 1` for all `g` has order at most
`p ^ 2`. -/
theorem IsMetacyclic.natCard_le_sq_of_pow_prime_eq_one {G : Type*} [Group G] [IsMetacyclic G]
    {p : ℕ} (hp : p.Prime) (hpow : ∀ g : G, g ^ p = 1) : Nat.card G ≤ p ^ 2 :=
  IsMetacyclic.natCard_le_sq_of_pow_eq_one hp.ne_zero hpow

/-- For a prime `p`, if `Monoid.exponent G ∣ p` on a metacyclic group `G` (which automatically
forces `Monoid.ExponentExists G` since `¬ 0 ∣ p`), then `G` is finite. -/
theorem IsMetacyclic.finite_of_exponent_dvd_prime {G : Type*} [Group G] [IsMetacyclic G]
    {p : ℕ} (hp : p.Prime) (hexp : Monoid.exponent G ∣ p) : Finite G :=
  IsMetacyclic.finite_of_pow_prime_eq_one hp (Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hexp)

/-- For a prime `p`, if `Monoid.exponent G ∣ p` on a metacyclic group `G` (which automatically
forces `Monoid.ExponentExists G` since `¬ 0 ∣ p`), then `Nat.card G ∣ p ^ 2`. -/
theorem IsMetacyclic.natCard_dvd_sq_of_exponent_dvd_prime {G : Type*} [Group G] [IsMetacyclic G]
    {p : ℕ} (hp : p.Prime) (hexp : Monoid.exponent G ∣ p) : Nat.card G ∣ p ^ 2 :=
  IsMetacyclic.natCard_dvd_sq_of_pow_prime_eq_one hp
    (Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hexp)

/-- For a prime `p`, if `Monoid.exponent G ∣ p` on a metacyclic group `G` (which automatically
forces `Monoid.ExponentExists G` since `¬ 0 ∣ p`), then `Nat.card G ≤ p ^ 2`. -/
theorem IsMetacyclic.natCard_le_sq_of_exponent_dvd_prime {G : Type*} [Group G] [IsMetacyclic G]
    {p : ℕ} (hp : p.Prime) (hexp : Monoid.exponent G ∣ p) : Nat.card G ≤ p ^ 2 :=
  IsMetacyclic.natCard_le_sq_of_pow_prime_eq_one hp
    (Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hexp)

/-- For all natural numbers `m` and `n` (including `0`, where `ZMod 0 = ℤ`), the multiplicative
group `Multiplicative (ZMod m × ZMod n)` is metacyclic. -/
instance isMetacyclic_multiplicative_zmod_prod (m n : ℕ) :
    IsMetacyclic (Multiplicative (ZMod m × ZMod n)) :=
  (MulEquiv.prodMultiplicative (ZMod m) (ZMod n)).isMetacyclic_iff.mpr inferInstance

/-- For every prime `p`, `Multiplicative (ZMod p × ZMod p)` is not cyclic, witnessing that
`Group.IsMetacyclic` strictly contains `IsCyclic` and attains the `p ^ 2` bound at exponent `p`. -/
theorem not_isCyclic_multiplicative_zmod_prod_prime {p : ℕ} (hp : p.Prime) :
    ¬ IsCyclic (Multiplicative (ZMod p × ZMod p)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [(MulEquiv.prodMultiplicative (ZMod p) (ZMod p)).isCyclic, isCyclic_prod_iff]
  rintro ⟨-, -, hcop⟩
  have hcard : Nat.card (Multiplicative (ZMod p)) = p := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  rw [hcard, Nat.coprime_self] at hcop
  exact hp.ne_one hcop

/-- Every dihedral group `DihedralGroup n` (including the infinite dihedral group at `n = 0`) is
metacyclic, as an extension of `ZMod 2` by its cyclic rotation subgroup `ZMod n`. -/
instance instIsMetacyclicDihedralGroup (n : ℕ) : IsMetacyclic (DihedralGroup n) := by
  let rot : Multiplicative (ZMod n) →* DihedralGroup n :=
    { toFun := fun x ↦ DihedralGroup.r (Multiplicative.toAdd x)
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  let sgn : DihedralGroup n →* Multiplicative (ZMod 2) :=
    { toFun := fun
        | DihedralGroup.r _ => Multiplicative.ofAdd 0
        | DihedralGroup.sr _ => Multiplicative.ofAdd 1
      map_one' := rfl
      map_mul' := by
        rintro (i | i) (j | j)
        · exact Multiplicative.toAdd.injective (by decide : (0 : ZMod 2) = 0 + 0)
        · exact Multiplicative.toAdd.injective (by decide : (1 : ZMod 2) = 0 + 1)
        · exact Multiplicative.toAdd.injective (by decide : (1 : ZMod 2) = 1 + 0)
        · exact Multiplicative.toAdd.injective (by decide : (0 : ZMod 2) = 1 + 1) }
  refine IsMetacyclic.of_ker_le_range rot sgn fun x hx ↦ ?_
  rcases x with i | i
  · exact ⟨Multiplicative.ofAdd i, rfl⟩
  · rw [MonoidHom.mem_ker] at hx
    have h01 : (1 : ZMod 2) = 0 := Multiplicative.ofAdd.injective hx
    exact absurd h01 (by decide)

/-- For any finite type `α` of cardinality at most `3`, the symmetric group `Equiv.Perm α` is
metacyclic, as an extension of `ℤˣ` (order `2`) by the cyclic alternating group. -/
theorem isMetacyclic_perm_of_natCard_le_three {α : Type*} [Finite α]
    (hα : Nat.card α ≤ 3) : IsMetacyclic (Equiv.Perm α) := by
  classical
  let _ := Fintype.ofFinite α
  have hAlt : IsCyclic (alternatingGroup α) := alternatingGroup.isCyclic_of_card_le_three hα
  have hcard : Nat.card ℤˣ = 2 := by
    rw [Nat.card_eq_fintype_card]
    decide
  have hUnits : IsCyclic ℤˣ := @isCyclic_of_prime_card ℤˣ _ 2 ⟨Nat.prime_two⟩ hcard
  refine IsMetacyclic.of_ker_le_range (alternatingGroup α).subtype Equiv.Perm.sign fun σ hσ ↦ ?_
  rw [MonoidHom.mem_ker, ← Equiv.Perm.mem_alternatingGroup] at hσ
  exact ⟨⟨σ, hσ⟩, rfl⟩

/-- The symmetric group `Equiv.Perm (Fin 3)` of order `6` is metacyclic. -/
instance instIsMetacyclicPermFinThree : IsMetacyclic (Equiv.Perm (Fin 3)) :=
  isMetacyclic_perm_of_natCard_le_three (by simp)

/-- **Rank-three elementary abelian obstruction**: for any prime `p`, the elementary abelian group
`Multiplicative (ZMod p × ZMod p × ZMod p)` of order `p ^ 3` and exponent `p` is not metacyclic. -/
theorem not_isMetacyclic_multiplicative_zmod_cube {p : ℕ} (hp : p.Prime) :
    ¬ IsMetacyclic (Multiplicative (ZMod p × ZMod p × ZMod p)) := by
  intro hmeta
  have : NeZero p := ⟨hp.ne_zero⟩
  have hpow : ∀ g : Multiplicative (ZMod p × ZMod p × ZMod p), g ^ p = 1 := fun g ↦ by
    change Multiplicative.ofAdd (p • Multiplicative.toAdd g) = Multiplicative.ofAdd 0
    congr 1
    rcases Multiplicative.toAdd g with ⟨a, b, c⟩
    exact Prod.ext (by simp) (Prod.ext (by simp) (by simp))
  have hle : Nat.card (Multiplicative (ZMod p × ZMod p × ZMod p)) ≤ p ^ 2 :=
    IsMetacyclic.natCard_le_sq_of_pow_prime_eq_one hp hpow
  have hcard : Nat.card (Multiplicative (ZMod p × ZMod p × ZMod p)) = p ^ 3 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_prod, Nat.card_zmod]
    ring
  rw [hcard] at hle
  exact (Nat.pow_lt_pow_right hp.one_lt (by omega : 2 < 3)).not_ge hle

/-- The symmetric group `Equiv.Perm X` on any type of cardinality at least `5` is not metacyclic,
since every metacyclic group is solvable whereas `Equiv.Perm X` is not solvable. -/
theorem not_isMetacyclic_perm {X : Type*} (hX : 5 ≤ Cardinal.mk X) :
    ¬ IsMetacyclic (Equiv.Perm X) := fun _ ↦
  Equiv.Perm.not_isSolvable X hX inferInstance

/-- The symmetric group `Equiv.Perm (Fin 5)` of order `120` is not metacyclic. -/
theorem not_isMetacyclic_perm_fin_five : ¬ IsMetacyclic (Equiv.Perm (Fin 5)) := fun _ ↦
  Equiv.Perm.not_isSolvable_fin_5 inferInstance

/-- Non-vacuity witness: there exists a finite nontrivial metacyclic group that is neither
abelian nor cyclic (`Equiv.Perm (Fin 3)`). -/
theorem exists_nontrivial_isMetacyclic_not_isCyclic :
    ∃ (G : Type) (_ : Group G), Finite G ∧ Nontrivial G ∧ IsMetacyclic G ∧ ¬ IsCyclic G := by
  refine ⟨Equiv.Perm (Fin 3), inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  intro hcyc
  have hcomm := hcyc.isMulCommutative.is_comm.comm (Equiv.swap (0 : Fin 3) 1) (Equiv.swap 1 2)
  exact absurd hcomm (by decide)

/-- Non-tautology witness: there exists a finite nontrivial abelian group that is not metacyclic
(`Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)`). -/
theorem exists_nontrivial_not_isMetacyclic :
    ∃ (G : Type) (_ : CommGroup G), Finite G ∧ Nontrivial G ∧ ¬ IsMetacyclic G :=
  ⟨Multiplicative (ZMod 2 × ZMod 2 × ZMod 2), inferInstance, inferInstance, inferInstance,
    not_isMetacyclic_multiplicative_zmod_cube Nat.prime_two⟩

end Group

/-! ### Metacyclicity in the local ramification filtration -/

open ValuativeRel TauCeti.IsLocalRing

namespace TauCeti.LocalFieldsRamification

variable (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [Module.Finite K L]

/-- Every positive-depth lower ramification group `G_i` (`i > 0`) of a finite extension `L/K` of
nonarchimedean local fields is a `p`-group for the base residue characteristic
`p = ringChar 𝓀[K]`. -/
theorem isPGroup_lowerRamificationGroup {i : ℤ} (hi : 0 < i) :
    IsPGroup (ringChar 𝓀[K]) (lowerRamificationGroup K L i) := by
  have : CharP 𝓀[L] (ringChar 𝓀[K]) := Algebra.ringChar_eq 𝓀[K] 𝓀[L] ▸ ringChar.charP 𝓀[L]
  rw [lowerRamificationGroup_def]
  exact isPGroup_ramificationGroup (L ≃ₐ[K] L) (ringChar 𝓀[K]) hi

/-- **The tame ramification quotient `(L ≃ₐ[K] L) ⧸ G_1` is metacyclic**: it is an extension of
the cyclic unramified quotient `(L ≃ₐ[K] L) ⧸ G_0` by the cyclic tame inertia quotient
`G_0 / G_1`. -/
instance isMetacyclic_quotient_lowerRamificationGroup_one :
    Group.IsMetacyclic ((L ≃ₐ[K] L) ⧸ lowerRamificationGroup K L 1) := by
  have hCycTame : IsCyclic (RamificationGroupGraded (L ≃ₐ[K] L) 𝒪[L] 0) :=
    isCyclic_ramificationGroupGraded_zero L (L ≃ₐ[K] L)
  have hCycUnram : IsCyclic ((L ≃ₐ[K] L) ⧸ lowerRamificationGroup K L 0) :=
    isCyclic_quotient_lowerRamificationGroup_zero K L
  let φ : ramificationGroup (L ≃ₐ[K] L) 𝒪[L] 0 →*
      (L ≃ₐ[K] L) ⧸ lowerRamificationGroup K L 1 :=
    (QuotientGroup.mk' (lowerRamificationGroup K L 1)).comp
      (ramificationGroup (L ≃ₐ[K] L) 𝒪[L] 0).subtype
  have hφ_ker : ∀ σ ∈ (ramificationGroup (L ≃ₐ[K] L) 𝒪[L] (0 + 1)).subgroupOf
      (ramificationGroup (L ≃ₐ[K] L) 𝒪[L] 0), φ σ = 1 := by
    intro σ hσ
    rw [Subgroup.mem_subgroupOf, zero_add, ← lowerRamificationGroup_def K L 1] at hσ
    simpa [φ] using hσ
  let f : RamificationGroupGraded (L ≃ₐ[K] L) 𝒪[L] 0 →*
      (L ≃ₐ[K] L) ⧸ lowerRamificationGroup K L 1 :=
    QuotientGroup.lift _ φ hφ_ker
  let g : (L ≃ₐ[K] L) ⧸ lowerRamificationGroup K L 1 →*
      (L ≃ₐ[K] L) ⧸ lowerRamificationGroup K L 0 :=
    QuotientGroup.map (lowerRamificationGroup K L 1) (lowerRamificationGroup K L 0)
      (MonoidHom.id (L ≃ₐ[K] L))
      (Subgroup.comap_id (lowerRamificationGroup K L 0) ▸
        lowerRamificationGroup_antitone K L (by omega : (0 : ℤ) ≤ 1))
  refine Group.IsMetacyclic.of_ker_le_range f g fun x hx ↦ ?_
  induction x using QuotientGroup.induction_on with
  | _ σ =>
    rw [MonoidHom.mem_ker] at hx
    change QuotientGroup.mk σ = (1 : (L ≃ₐ[K] L) ⧸ lowerRamificationGroup K L 0) at hx
    rw [QuotientGroup.eq_one_iff, lowerRamificationGroup_def] at hx
    exact ⟨QuotientGroup.mk ⟨σ, hx⟩, rfl⟩

/-- For any tamely ramified finite extension `L/K` of nonarchimedean local fields (without assuming
`L/K` is Galois), the wild inertia group `lowerRamificationGroup K L 1` is trivial. -/
theorem lowerRamificationGroup_one_eq_bot_of_isTamelyRamified (ht : IsTamelyRamified K L) :
    lowerRamificationGroup K L 1 = ⊥ := by
  let E : IntermediateField K L := IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[K] L))
  let _ := finiteIntermediateFieldValuativeRel K L E
  let _ := finiteIntermediateFieldTopology K L E
  have := finiteIntermediateField_valuativeExtension K L E
  have := finiteIntermediateField_isNonarchimedeanLocalField K L E
  have hgal : IsGalois E L := by
    let F := FixedPoints.subfield (⊤ : Subgroup (L ≃ₐ[K] L)) L
    let eFE : F ≃+* E := RingEquiv.subringCongr rfl
    exact IsGalois.of_equiv_equiv (F := F) (E := L) (M := E) (N := L)
      (f := eFE) (g := RingEquiv.refl L) (by ext x; rfl)
  have htE : IsTamelyRamified E L :=
    ((isTamelyRamified_tower_iff (K := K) (L := E) L).mp ht).2
  have hbotE : lowerRamificationGroup E L 1 = ⊥ :=
    (lowerRamificationGroup_one_eq_bot_iff_isTamelyRamified E L).mpr htE
  have hcomap := comap_restrictScalarsHom_lowerRamificationGroup K L E 1
  rw [hbotE] at hcomap
  rw [eq_bot_iff]
  intro σ hσ
  let τ : L ≃ₐ[E] L := AlgEquiv.ofCommutes (σ : L ≃+* L) fun x ↦ x.property ⟨σ, Subgroup.mem_top σ⟩
  have hτ_eq : AlgEquiv.restrictScalarsHom K τ = σ := by
    ext y
    rfl
  have hτ_mem : τ ∈ (lowerRamificationGroup K L 1).comap (AlgEquiv.restrictScalarsHom K) := by
    simpa [hτ_eq] using hσ
  rw [hcomap, Subgroup.mem_bot] at hτ_mem
  rw [← hτ_eq, hτ_mem, map_one, Subgroup.mem_bot]

/-- **Tamely ramified local automorphism groups are metacyclic**: if `L/K` is a tamely ramified
finite extension of nonarchimedean local fields, then `L ≃ₐ[K] L` is metacyclic. -/
theorem isMetacyclic_algEquiv_of_isTamelyRamified (ht : IsTamelyRamified K L) :
    Group.IsMetacyclic (L ≃ₐ[K] L) := by
  have hbot := lowerRamificationGroup_one_eq_bot_of_isTamelyRamified K L ht
  let e : ((L ≃ₐ[K] L) ⧸ lowerRamificationGroup K L 1) ≃* (L ≃ₐ[K] L) :=
    (QuotientGroup.quotientMulEquivOfEq hbot).trans QuotientGroup.quotientBot
  exact Group.IsMetacyclic.of_mulEquiv e

/-- For any prime `ℓ ≠ ringChar 𝓀[K]`, every `ℓ`-subgroup `H` of `L ≃ₐ[K] L` intersects the wild
inertia `p`-group `lowerRamificationGroup K L 1` trivially. -/
theorem inf_lowerRamificationGroup_one_eq_bot_of_ne_ringChar {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hne : ℓ ≠ ringChar 𝓀[K]) (H : Subgroup (L ≃ₐ[K] L)) (hH : IsPGroup ℓ H) :
    H ⊓ lowerRamificationGroup K L 1 = ⊥ := by
  have hp : (ringChar 𝓀[K]).Prime := CharP.prime_ringChar 𝓀[K]
  have hcop : Nat.Coprime ℓ (ringChar 𝓀[K]) := (Nat.coprime_primes hℓ hp).mpr hne
  have hG₁ : IsPGroup (ringChar 𝓀[K]) (lowerRamificationGroup K L 1) :=
    isPGroup_lowerRamificationGroup K L one_pos
  rw [eq_bot_iff]
  rintro σ ⟨hσH, hσG₁⟩
  obtain ⟨a, ha⟩ := hH ⟨σ, hσH⟩
  obtain ⟨b, hb⟩ := hG₁ ⟨σ, hσG₁⟩
  have hdvd₁ : orderOf σ ∣ ℓ ^ a :=
    orderOf_dvd_of_pow_eq_one (by simpa [Subtype.ext_iff] using ha)
  have hdvd₂ : orderOf σ ∣ (ringChar 𝓀[K]) ^ b :=
    orderOf_dvd_of_pow_eq_one (by simpa [Subtype.ext_iff] using hb)
  have hcop_pow : Nat.Coprime (ℓ ^ a) ((ringChar 𝓀[K]) ^ b) := hcop.pow a b
  have hdvd_one : orderOf σ ∣ 1 :=
    hcop_pow.gcd_eq_one ▸ Nat.dvd_gcd hdvd₁ hdvd₂
  rw [Subgroup.mem_bot, ← orderOf_eq_one_iff]
  exact Nat.eq_one_of_dvd_one hdvd_one

/-- **Every prime-to-`p` `ℓ`-subgroup of a local Galois/automorphism group is metacyclic**: for
any prime `ℓ ≠ ringChar 𝓀[K]`, any `ℓ`-subgroup `H` of `L ≃ₐ[K] L` embeds into the tame quotient
`(L ≃ₐ[K] L) ⧸ G_1` and is therefore metacyclic. -/
theorem isMetacyclic_of_isPGroup_of_ne_ringChar {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hne : ℓ ≠ ringChar 𝓀[K]) (H : Subgroup (L ≃ₐ[K] L)) (hH : IsPGroup ℓ H) :
    Group.IsMetacyclic H := by
  have hinf := inf_lowerRamificationGroup_one_eq_bot_of_ne_ringChar K L hℓ hne H hH
  let φ : H →* (L ≃ₐ[K] L) ⧸ lowerRamificationGroup K L 1 :=
    (QuotientGroup.mk' (lowerRamificationGroup K L 1)).comp H.subtype
  have hφ_inj : Function.Injective φ := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro x hx
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff] at hx
    have hx_inf : (x : L ≃ₐ[K] L) ∈ H ⊓ lowerRamificationGroup K L 1 := ⟨x.property, hx⟩
    rw [hinf, Subgroup.mem_bot] at hx_inf
    exact Subtype.ext hx_inf
  exact Group.IsMetacyclic.of_injective φ hφ_inj

/-- Typeclass-convenience wrapper for `isMetacyclic_of_isPGroup_of_ne_ringChar` under
`[Fact ℓ.Prime]`. -/
theorem isMetacyclic_of_isPGroup_of_ne_ringChar' {ℓ : ℕ} [Fact ℓ.Prime]
    (hne : ℓ ≠ ringChar 𝓀[K]) (H : Subgroup (L ≃ₐ[K] L)) (hH : IsPGroup ℓ H) :
    Group.IsMetacyclic H :=
  isMetacyclic_of_isPGroup_of_ne_ringChar K L Fact.out hne H hH

/-- **Every Sylow `ℓ`-subgroup of `L ≃ₐ[K] L` for a prime `ℓ ≠ ringChar 𝓀[K]` is metacyclic.** -/
theorem isMetacyclic_sylow_of_ne_ringChar {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hne : ℓ ≠ ringChar 𝓀[K]) (P : Sylow ℓ (L ≃ₐ[K] L)) :
    Group.IsMetacyclic P :=
  isMetacyclic_of_isPGroup_of_ne_ringChar K L hℓ hne P.toSubgroup P.isPGroup

/-- Typeclass-convenience wrapper for `isMetacyclic_sylow_of_ne_ringChar` under
`[Fact ℓ.Prime]`. -/
theorem isMetacyclic_sylow_of_ne_ringChar' {ℓ : ℕ} [Fact ℓ.Prime]
    (hne : ℓ ≠ ringChar 𝓀[K]) (P : Sylow ℓ (L ≃ₐ[K] L)) :
    Group.IsMetacyclic P :=
  isMetacyclic_sylow_of_ne_ringChar K L Fact.out hne P

/-- If the base residue characteristic `ringChar 𝓀[K]` does not divide `Nat.card (L ≃ₐ[K] L)`,
then the wild inertia group `lowerRamificationGroup K L 1` is trivial. -/
theorem lowerRamificationGroup_one_eq_bot_of_not_dvd_natCard_algEquiv
    (hndvd : ¬ ringChar 𝓀[K] ∣ Nat.card (L ≃ₐ[K] L)) :
    lowerRamificationGroup K L 1 = ⊥ := by
  have hp : (ringChar 𝓀[K]).Prime := CharP.prime_ringChar 𝓀[K]
  have : Fact (ringChar 𝓀[K]).Prime := ⟨hp⟩
  have hG₁ : IsPGroup (ringChar 𝓀[K]) (lowerRamificationGroup K L 1) :=
    isPGroup_lowerRamificationGroup K L one_pos
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hG₁
  have hdvd : Nat.card (lowerRamificationGroup K L 1) ∣ Nat.card (L ≃ₐ[K] L) :=
    Subgroup.card_subgroup_dvd_card _
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [pow_zero] at hk
    exact (Subgroup.eq_bot_iff_card _).mpr hk
  · exfalso
    exact hndvd ((dvd_pow_self (ringChar 𝓀[K]) hk0).trans (hk ▸ hdvd))

/-- If the base residue characteristic `ringChar 𝓀[K]` does not divide `Nat.card (L ≃ₐ[K] L)`,
then `L ≃ₐ[K] L` is metacyclic. -/
theorem isMetacyclic_algEquiv_of_not_dvd_natCard
    (hndvd : ¬ ringChar 𝓀[K] ∣ Nat.card (L ≃ₐ[K] L)) :
    Group.IsMetacyclic (L ≃ₐ[K] L) := by
  have hbot := lowerRamificationGroup_one_eq_bot_of_not_dvd_natCard_algEquiv K L hndvd
  let e : ((L ≃ₐ[K] L) ⧸ lowerRamificationGroup K L 1) ≃* (L ≃ₐ[K] L) :=
    (QuotientGroup.quotientMulEquivOfEq hbot).trans QuotientGroup.quotientBot
  exact Group.IsMetacyclic.of_mulEquiv e

/-- For any prime `ℓ ≠ ringChar 𝓀[K]`, every subgroup `H` of `L ≃ₐ[K] L` satisfying `h ^ ℓ = 1`
for all `h : H` has cardinality dividing `ℓ ^ 2`. -/
theorem natCard_dvd_sq_of_pow_prime_eq_one_of_ne_ringChar {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hne : ℓ ≠ ringChar 𝓀[K]) (H : Subgroup (L ≃ₐ[K] L)) (hpow : ∀ h : H, h ^ ℓ = 1) :
    Nat.card H ∣ ℓ ^ 2 := by
  have hP : IsPGroup ℓ H := fun h ↦ ⟨1, by simpa using hpow h⟩
  have : Group.IsMetacyclic H := isMetacyclic_of_isPGroup_of_ne_ringChar K L hℓ hne H hP
  exact Group.IsMetacyclic.natCard_dvd_sq_of_pow_prime_eq_one hℓ hpow

/-- For any prime `ℓ ≠ ringChar 𝓀[K]`, every subgroup `H` of `L ≃ₐ[K] L` satisfying `h ^ ℓ = 1`
for all `h : H` has cardinality at most `ℓ ^ 2` (so the `ℓ`-rank of `L ≃ₐ[K] L` is at most `2`). -/
theorem natCard_le_sq_of_pow_prime_eq_one_of_ne_ringChar {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hne : ℓ ≠ ringChar 𝓀[K]) (H : Subgroup (L ≃ₐ[K] L)) (hpow : ∀ h : H, h ^ ℓ = 1) :
    Nat.card H ≤ ℓ ^ 2 :=
  Nat.le_of_dvd (pow_pos hℓ.pos 2)
    (natCard_dvd_sq_of_pow_prime_eq_one_of_ne_ringChar K L hℓ hne H hpow)

/-- **Local rank-three obstruction away from the residue characteristic**: for any prime
`ℓ ≠ ringChar 𝓀[K]`, the elementary abelian group `Multiplicative (ZMod ℓ × ZMod ℓ × ZMod ℓ)`
admits no injective homomorphism into `L ≃ₐ[K] L`. -/
theorem not_injective_multiplicative_zmod_cube_algEquiv_of_ne_ringChar {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hne : ℓ ≠ ringChar 𝓀[K])
    (f : Multiplicative (ZMod ℓ × ZMod ℓ × ZMod ℓ) →* (L ≃ₐ[K] L)) :
    ¬ Function.Injective f := by
  intro hinj
  have hP : IsPGroup ℓ f.range := by
    rintro ⟨_, g, rfl⟩
    have : NeZero ℓ := ⟨hℓ.ne_zero⟩
    refine ⟨1, Subtype.ext ?_⟩
    rw [pow_one, Subgroup.coe_pow, ← map_pow]
    have hg : g ^ ℓ = 1 := by
      change Multiplicative.ofAdd (ℓ • Multiplicative.toAdd g) = Multiplicative.ofAdd 0
      congr 1
      rcases Multiplicative.toAdd g with ⟨a, b, c⟩
      exact Prod.ext (by simp) (Prod.ext (by simp) (by simp))
    rw [hg, map_one, OneMemClass.coe_one]
  have : Group.IsMetacyclic f.range :=
    isMetacyclic_of_isPGroup_of_ne_ringChar K L hℓ hne f.range hP
  have hmeta : Group.IsMetacyclic (Multiplicative (ZMod ℓ × ZMod ℓ × ZMod ℓ)) :=
    Group.IsMetacyclic.of_injective f.rangeRestrict (f.rangeRestrict_injective_iff.mpr hinj)
  exact Group.not_isMetacyclic_multiplicative_zmod_cube hℓ hmeta

end TauCeti.LocalFieldsRamification
