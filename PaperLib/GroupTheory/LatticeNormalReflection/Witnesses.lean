module

public import PaperLib.GroupTheory.LatticeNormalReflection.LatticeReflection
public import PaperLib.GroupTheory.LatticeNormalReflection.NormalLattice

import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Normal-Sublattice Reflection Bridges and Quaternion–Dihedral Separation Witnesses

This module completes the theory of normal subgroup reflection, Dedekind subgroup lattices, and
concrete finite separation witnesses connecting `Subgroup.normalSublattice`,
`Order.IsModularElement`, `Subgroup.IsPermutable`, `Group.IsDedekind`, and `Group.IsHamiltonian`:

- **Quotient and surjective pushforward of normal cores**: for any surjective group homomorphism
  $f: G \to G'$ and kernel-saturated subgroup $H \le G$ ($\ker f \le H$), direct image commutes
  with `Subgroup.normalCore` (`Subgroup.normalCore_map_of_surjective_of_ker_le`), specializing to
  `QuotientGroup.normalCore_map_mk'_of_le` for $N \trianglelefteq G$ with $N \le H$, together with
  commutation of `(QuotientGroup.normalSublatticeOrderIsoIci N).symm` with
  `Subgroup.normalClosureSubgroup` and `Subgroup.normalCoreSubgroup`.
- **Normal-sublattice Dedekind characterization, preimage reflection, and projectivities**: a group
  $G$ is Dedekind if and only if `Subgroup.normalSublattice G = ⊤`
  (`Group.isDedekind_iff_normalSublattice_eq_top`), Dedekind subgroups pull back to Dedekind
  subgroups along injective group homomorphisms (`Group.IsDedekind.comap_of_injective`), subgroup
  lattice embeddings into Dedekind groups reflect elementwise modularity
  (`Group.isModularElement_subgroup_of_injective_latticeHom_of_isDedekind`), and every
  normality-preserving projectivity $\Phi: \mathrm{Subgroup}\,G \simeq_o \mathrm{Subgroup}\,G'$
  restricts to an explicit order isomorphism `Subgroup.normalSublatticeOrderIsoOfOrderIso` between
  normal sublattices intertwining `Subgroup.normalClosureSubgroup` and
  `Subgroup.normalCoreSubgroup`.
- **Quaternion group $Q_8$ (`QuaternionGroup 2`, order $8$)**: explicit conjugation dichotomy
  $g y g^{-1} \in \{y, y^{-1}\}$ (`QuaternionGroup.conj_eq_self_or_inv`), non-commutativity, full
  normal sublattice `Subgroup.normalSublattice (QuaternionGroup 2) = ⊤`, and existential
  non-vacuity of finite nontrivial Hamiltonian groups (`Group.exists_isHamiltonian`).
- **Dihedral groups $D_3$ (`DihedralGroup 3`, order $6$) and $D_4$ (`DihedralGroup 4`, order $8$)**:
  in $D_3$, `Subgroup (DihedralGroup 3)` is a modular lattice (`instIsModularLatticeSubgroupThree`)
  even though $D_3$ is non-Dedekind and $H = \langle sr_0 \rangle$ is neither normal nor permutable
  with $\langle sr_1 \rangle$ and exhibits the maximal strict normal sandwich
  $\mathrm{core}_{D_3}(H) = \bot < H < \top = \mathrm{ncl}_{D_3}(H)$; in $D_4$,
  $H = \langle sr_0 \rangle$ is neither normal, nor permutable, nor modular, realizing the pentagon
  sublattice $N_5$ via $U = \langle sr_1 \rangle < V = \langle sr_1, r_2 \rangle$ with
  $U \sqcup (H \sqcap V) = U < V = (U \sqcup H) \sqcap V$ (`DihedralGroup.pentagon_lt_four`) and the
  strict sandwich $\mathrm{core}_{D_4}(H) = \bot < H < \langle r_2, sr_0 \rangle =
  \mathrm{ncl}_{D_4}(H) < \top$.

## Main declarations

- `Subgroup.normalCore_map_of_surjective_of_ker_le`, `QuotientGroup.normalCore_map_mk'_of_le`,
  `QuotientGroup.normalSublatticeOrderIsoIci_symm_normalClosureSubgroup`,
  `QuotientGroup.normalSublatticeOrderIsoIci_symm_normalCoreSubgroup`: pushforward exactness for
  `Subgroup.normalCore` and quotient `normalSublattice` adjoint commutation.
- `Group.isDedekind_iff_normalSublattice_eq_top`, `Group.IsDedekind.normalSublattice_eq_top`,
  `Group.IsDedekind.comap_of_injective`,
  `Group.isModularElement_subgroup_of_injective_latticeHom_of_isDedekind`: normal-sublattice
  characterization, injective preimage hereditary closure, and elementwise modular reflection for
  Dedekind groups.
- `Subgroup.normalSublatticeOrderIsoOfOrderIso`,
  `Subgroup.normalSublatticeOrderIsoOfOrderIso_normalClosureSubgroup`,
  `Subgroup.normalSublatticeOrderIsoOfOrderIso_normalCoreSubgroup`: restriction of a
  normality-intertwining subgroup-lattice projectivity to `Subgroup.normalSublattice`.
- `QuaternionGroup.card_two`, `QuaternionGroup.not_isMulCommutative_two`,
  `QuaternionGroup.conj_eq_self_or_inv`, `Group.normalSublattice_quaternionGroup_two_eq_top`,
  `Group.exists_isHamiltonian`: structural conjugation law and Hamiltonian witness on $Q_8$.
- `DihedralGroup.not_normal_zpowers_sr_zero_three`, `DihedralGroup.not_isDedekind_three`,
  `DihedralGroup.not_isPermutable_zpowers_sr_zero_three`,
  `DihedralGroup.normalCore_zpowers_sr_zero_three`,
  `DihedralGroup.normalClosure_zpowers_sr_zero_three`,
  `DihedralGroup.instIsModularLatticeSubgroupThree`,
  `DihedralGroup.isModularElement_zpowers_sr_zero_three`,
  `Group.exists_isModularLattice_subgroup_not_isDedekind`,
  `Subgroup.exists_isModularElement_not_isPermutable`: modular non-Dedekind subgroup lattice and
  maximal strict normal sandwich in $D_3$.
- `DihedralGroup.not_normal_zpowers_sr_zero_four`,
  `DihedralGroup.not_isPermutable_zpowers_sr_zero_four`, `DihedralGroup.pentagon_lt_four`,
  `DihedralGroup.pentagon_sup_inf_lt_four`, `DihedralGroup.normalCore_zpowers_sr_zero_four`,
  `DihedralGroup.normalClosure_zpowers_sr_zero_four`: pentagon $N_5$ modularity failure and normal
  sandwich in $D_4$.

## Source correspondence

-
  `Subgroup.normalCore_map_of_surjective_of_ker_le`.
-
  `QuotientGroup.normalCore_map_mk'_of_le`,
  `QuotientGroup.normalSublatticeOrderIsoIci_symm_normalClosureSubgroup`,
  `QuotientGroup.normalSublatticeOrderIsoIci_symm_normalCoreSubgroup`.
-
  `Group.isDedekind_iff_normalSublattice_eq_top`, `Group.IsDedekind.normalSublattice_eq_top`,
  `Group.IsDedekind.comap_of_injective`.
-
  `Group.isModularElement_subgroup_of_injective_latticeHom_of_isDedekind`,
  `Subgroup.normalSublatticeOrderIsoOfOrderIso`,
  `Subgroup.normalSublatticeOrderIsoOfOrderIso_def`,
  `Subgroup.coe_normalSublatticeOrderIsoOfOrderIso_apply`,
  `Subgroup.coe_normalSublatticeOrderIsoOfOrderIso_symm_apply`,
  `Subgroup.normalSublatticeOrderIsoOfOrderIso_refl`,
  `Subgroup.normalSublatticeOrderIsoOfOrderIso_trans`,
  `Subgroup.normalSublatticeOrderIsoOfOrderIso_symm`,
  `Subgroup.normalSublatticeOrderIsoOfOrderIso_normalClosureSubgroup`,
  `Subgroup.normalSublatticeOrderIsoOfOrderIso_normalCoreSubgroup`.
-
  `QuaternionGroup.card_two`, `QuaternionGroup.not_isMulCommutative_two`,
  `QuaternionGroup.conj_eq_self_or_inv`, `Group.normalSublattice_quaternionGroup_two_eq_top`,
  `Group.exists_isHamiltonian`.
-
  `DihedralGroup.bot_lt_zpowers_sr`, `DihedralGroup.not_normal_zpowers_sr_zero_three`,
  `DihedralGroup.not_isDedekind_three`,
  `DihedralGroup.not_mem_normalSublattice_zpowers_sr_zero_three`,
  `DihedralGroup.mul_zpowers_sr_zero_sr_one_ne_comm_three`,
  `DihedralGroup.not_isPermutable_zpowers_sr_zero_three`,
  `DihedralGroup.normalCore_zpowers_sr_zero_three`,
  `DihedralGroup.normalClosure_zpowers_sr_zero_three`,
  `DihedralGroup.bot_lt_zpowers_sr_zero_three`, `DihedralGroup.zpowers_sr_zero_lt_top_three`,
  `DihedralGroup.instIsModularLatticeSubgroupThree`,
  `DihedralGroup.isModularElement_zpowers_sr_zero_three`,
  `Group.exists_isModularLattice_subgroup_not_isDedekind`,
  `Subgroup.exists_isModularElement_not_isPermutable`,
  `DihedralGroup.not_normal_zpowers_sr_zero_four`,
  `DihedralGroup.not_mem_normalSublattice_zpowers_sr_zero_four`,
  `DihedralGroup.mul_zpowers_sr_zero_sr_one_ne_comm_four`,
  `DihedralGroup.not_isPermutable_zpowers_sr_zero_four`,
  `DihedralGroup.pentagon_lt_four`, `DihedralGroup.pentagon_sup_inf_lt_four`,
  `DihedralGroup.normalCore_zpowers_sr_zero_four`,
  `DihedralGroup.normalClosure_zpowers_sr_zero_four`,
  `DihedralGroup.bot_lt_zpowers_sr_zero_four`,
  `DihedralGroup.zpowers_sr_zero_lt_normalClosure_four`,
  `DihedralGroup.normalClosure_zpowers_sr_zero_lt_top_four`.
-/

public section

open scoped Pointwise

/-! ### 1. Quotient Normal-Core Pushforward and Normal-Sublattice Bridges -/

namespace Subgroup

section SurjectiveNormalCore

variable {G G' : Type*} [Group G] [Group G']

/-- Direct image along a surjective group homomorphism `f : G →* G'` commutes with taking the
normal core on any kernel-saturated subgroup `H` (`f.ker ≤ H`). -/
theorem normalCore_map_of_surjective_of_ker_le {f : G →* G'} (hf : Function.Surjective f)
    {H : Subgroup G} (hker : f.ker ≤ H) :
    (H.map f).normalCore = H.normalCore.map f := by
  have hcomap : (H.map f).normalCore.comap f = H.normalCore := by
    rw [comap_normalCore_of_surjective hf, comap_map_eq_self hker]
  rw [← hcomap, map_comap_eq_self_of_surjective hf]

end SurjectiveNormalCore

section ProjectivityRestriction

variable {G G' G'' : Type*} [Group G] [Group G'] [Group G'']

/-- A subgroup-lattice projectivity `Φ : Subgroup G ≃o Subgroup G'` that preserves and reflects
normality restricts to an order isomorphism between `Subgroup.normalSublattice G` and
`Subgroup.normalSublattice G'`. -/
def normalSublatticeOrderIsoOfOrderIso (Φ : Subgroup G ≃o Subgroup G')
    (hΦ : ∀ H : Subgroup G, H.Normal ↔ (Φ H).Normal) :
    normalSublattice G ≃o normalSublattice G' where
  toFun N := ⟨Φ (N : Subgroup G), mem_normalSublattice_iff.mpr ((hΦ (N : Subgroup G)).mp
    (instNormalCoeNormalSublattice N))⟩
  invFun N' := ⟨Φ.symm (N' : Subgroup G'), mem_normalSublattice_iff.mpr
    ((hΦ (Φ.symm (N' : Subgroup G'))).mpr (by
      rw [Φ.apply_symm_apply]
      exact instNormalCoeNormalSublattice N'))⟩
  left_inv N := Subtype.ext (Φ.symm_apply_apply (N : Subgroup G))
  right_inv N' := Subtype.ext (Φ.apply_symm_apply (N' : Subgroup G'))
  map_rel_iff' := @fun A B ↦ Φ.map_rel_iff (a := (A : Subgroup G)) (b := (B : Subgroup G))

/-- Definitional expansion of `Subgroup.normalSublatticeOrderIsoOfOrderIso` on elements. -/
theorem normalSublatticeOrderIsoOfOrderIso_def (Φ : Subgroup G ≃o Subgroup G')
    (hΦ : ∀ H : Subgroup G, H.Normal ↔ (Φ H).Normal) (N : normalSublattice G) :
    normalSublatticeOrderIsoOfOrderIso Φ hΦ N =
      ⟨Φ (N : Subgroup G), mem_normalSublattice_iff.mpr ((hΦ (N : Subgroup G)).mp
        (instNormalCoeNormalSublattice N))⟩ := by
  rfl

/-- Coercing `Subgroup.normalSublatticeOrderIsoOfOrderIso Φ hΦ N` to `Subgroup G'` yields
`Φ (N : Subgroup G)`. -/
@[simp, grind =]
theorem coe_normalSublatticeOrderIsoOfOrderIso_apply (Φ : Subgroup G ≃o Subgroup G')
    (hΦ : ∀ H : Subgroup G, H.Normal ↔ (Φ H).Normal) (N : normalSublattice G) :
    (normalSublatticeOrderIsoOfOrderIso Φ hΦ N : Subgroup G') = Φ (N : Subgroup G) := by
  rfl

/-- Coercing `(Subgroup.normalSublatticeOrderIsoOfOrderIso Φ hΦ).symm N'` to `Subgroup G` yields
`Φ.symm (N' : Subgroup G')`. -/
@[simp, grind =]
theorem coe_normalSublatticeOrderIsoOfOrderIso_symm_apply (Φ : Subgroup G ≃o Subgroup G')
    (hΦ : ∀ H : Subgroup G, H.Normal ↔ (Φ H).Normal) (N' : normalSublattice G') :
    ((normalSublatticeOrderIsoOfOrderIso Φ hΦ).symm N' : Subgroup G) =
      Φ.symm (N' : Subgroup G') := by
  rfl

/-- Restricting the identity projectivity `OrderIso.refl (Subgroup G)` yields
`OrderIso.refl (normalSublattice G)`. -/
@[simp]
theorem normalSublatticeOrderIsoOfOrderIso_refl :
    normalSublatticeOrderIsoOfOrderIso (OrderIso.refl (Subgroup G)) (fun _ ↦ Iff.rfl) =
      OrderIso.refl (normalSublattice G) :=
  OrderIso.ext (funext fun _ ↦ Subtype.ext rfl)

/-- Restricting a composite of normality-intertwining projectivities agrees with composing their
restrictions on `Subgroup.normalSublattice`. -/
@[simp]
theorem normalSublatticeOrderIsoOfOrderIso_trans (Φ : Subgroup G ≃o Subgroup G')
    (hΦ : ∀ H : Subgroup G, H.Normal ↔ (Φ H).Normal) (Ψ : Subgroup G' ≃o Subgroup G'')
    (hΨ : ∀ H' : Subgroup G', H'.Normal ↔ (Ψ H').Normal) :
    normalSublatticeOrderIsoOfOrderIso (Φ.trans Ψ) (fun H ↦ (hΦ H).trans (hΨ (Φ H))) =
      (normalSublatticeOrderIsoOfOrderIso Φ hΦ).trans
        (normalSublatticeOrderIsoOfOrderIso Ψ hΨ) :=
  OrderIso.ext (funext fun _ ↦ Subtype.ext rfl)

/-- The inverse of `Subgroup.normalSublatticeOrderIsoOfOrderIso Φ hΦ` is the restriction of
`Φ.symm`. -/
theorem normalSublatticeOrderIsoOfOrderIso_symm (Φ : Subgroup G ≃o Subgroup G')
    (hΦ : ∀ H : Subgroup G, H.Normal ↔ (Φ H).Normal) :
    (normalSublatticeOrderIsoOfOrderIso Φ hΦ).symm =
      normalSublatticeOrderIsoOfOrderIso Φ.symm
        (fun H' ↦ ((hΦ (Φ.symm H')).trans (by rw [Φ.apply_symm_apply])).symm) :=
  OrderIso.ext (funext fun _ ↦ Subtype.ext rfl)

/-- A normality-intertwining projectivity commutes with `Subgroup.normalClosureSubgroup`. -/
theorem normalSublatticeOrderIsoOfOrderIso_normalClosureSubgroup (Φ : Subgroup G ≃o Subgroup G')
    (hΦ : ∀ H : Subgroup G, H.Normal ↔ (Φ H).Normal) (H : Subgroup G) :
    normalSublatticeOrderIsoOfOrderIso Φ hΦ H.normalClosureSubgroup =
      (Φ H).normalClosureSubgroup := by
  apply Subtype.ext
  rw [coe_normalSublatticeOrderIsoOfOrderIso_apply, coe_normalClosureSubgroup,
    coe_normalClosureSubgroup]
  exact (Group.orderIso_normal_iff_normalClosure Φ).mp hΦ H

/-- A normality-intertwining projectivity commutes with `Subgroup.normalCoreSubgroup`. -/
theorem normalSublatticeOrderIsoOfOrderIso_normalCoreSubgroup (Φ : Subgroup G ≃o Subgroup G')
    (hΦ : ∀ H : Subgroup G, H.Normal ↔ (Φ H).Normal) (H : Subgroup G) :
    normalSublatticeOrderIsoOfOrderIso Φ hΦ H.normalCoreSubgroup =
      (Φ H).normalCoreSubgroup := by
  apply Subtype.ext
  rw [coe_normalSublatticeOrderIsoOfOrderIso_apply, coe_normalCoreSubgroup,
    coe_normalCoreSubgroup]
  exact (Group.orderIso_normal_iff_normalCore Φ).mp hΦ H

end ProjectivityRestriction

end Subgroup

namespace QuotientGroup

section QuotientNormalCore

variable {G : Type*} [Group G]

/-- For a normal subgroup `N` of `G` and any subgroup `H` with `N ≤ H`, pushing forward along
`QuotientGroup.mk' N` commutes with `Subgroup.normalCore`. -/
theorem normalCore_map_mk'_of_le (N : Subgroup G) [N.Normal] {H : Subgroup G} (hNH : N ≤ H) :
    (H.map (mk' N)).normalCore = H.normalCore.map (mk' N) :=
  Subgroup.normalCore_map_of_surjective_of_ker_le (mk'_surjective N)
    ((ker_mk' N).trans_le hNH)

/-- For `N` normal in `G` and `N ≤ H`, the inverse of `QuotientGroup.normalSublatticeOrderIsoIci N`
sends `H.normalClosureSubgroup` to `(H.map (mk' N)).normalClosureSubgroup`. -/
theorem normalSublatticeOrderIsoIci_symm_normalClosureSubgroup (N : Subgroup G) [N.Normal]
    {H : Subgroup G} (hNH : N ≤ H) :
    (normalSublatticeOrderIsoIci N).symm
        ⟨H.normalClosureSubgroup, Set.mem_Ici.mpr
          (show N ≤ (H.normalClosureSubgroup : Subgroup G) from
            (Subgroup.coe_normalClosureSubgroup H).symm ▸
              hNH.trans Subgroup.le_normalClosure)⟩ =
      (H.map (mk' N)).normalClosureSubgroup := by
  apply Subtype.ext
  rw [coe_normalSublatticeOrderIsoIci_symm_apply, Subgroup.coe_normalClosureSubgroup,
    Subgroup.coe_normalClosureSubgroup, map_mk'_normalClosure]

/-- For `N` normal in `G` and `N ≤ H`, the inverse of `QuotientGroup.normalSublatticeOrderIsoIci N`
sends `H.normalCoreSubgroup` to `(H.map (mk' N)).normalCoreSubgroup`. -/
theorem normalSublatticeOrderIsoIci_symm_normalCoreSubgroup (N : Subgroup G) [N.Normal]
    {H : Subgroup G} (hNH : N ≤ H) :
    (normalSublatticeOrderIsoIci N).symm
        ⟨H.normalCoreSubgroup,
          Set.mem_Ici.mpr (Subgroup.coe_le_iff_le_normalCoreSubgroup.mp hNH)⟩ =
      (H.map (mk' N)).normalCoreSubgroup := by
  apply Subtype.ext
  rw [coe_normalSublatticeOrderIsoIci_symm_apply, Subgroup.coe_normalCoreSubgroup,
    Subgroup.coe_normalCoreSubgroup, normalCore_map_mk'_of_le N hNH]

end QuotientNormalCore

end QuotientGroup

namespace Group

section DedekindBridges

variable {G H G' F : Type*} [Group G] [Group H] [Group G']

/-- A group `G` is a Dedekind group if and only if its complete sublattice of normal subgroups
`Subgroup.normalSublattice G` is `⊤`. -/
theorem isDedekind_iff_normalSublattice_eq_top :
    IsDedekind G ↔ Subgroup.normalSublattice G = ⊤ := by
  rw [isDedekind_iff, SetLike.ext_iff]
  refine ⟨fun h K ↦ ⟨fun _ ↦ Set.mem_univ K, fun _ ↦ Subgroup.mem_normalSublattice_iff.mpr (h K)⟩,
    fun h K ↦ Subgroup.mem_normalSublattice_iff.mp ((h K).mpr (Set.mem_univ K))⟩

/-- In a Dedekind group `G`, `Subgroup.normalSublattice G = ⊤`. -/
theorem IsDedekind.normalSublattice_eq_top [IsDedekind G] :
    Subgroup.normalSublattice G = ⊤ :=
  isDedekind_iff_normalSublattice_eq_top.mp inferInstance

/-- If `ψ : H →* G'` is an injective group homomorphism and `D' : Subgroup G'` is a Dedekind
subgroup, then its preimage `D'.comap ψ` is a Dedekind group. -/
theorem IsDedekind.comap_of_injective {ψ : H →* G'} (hψ : Function.Injective ψ)
    (D' : Subgroup G') [IsDedekind D'] :
    IsDedekind ↥(D'.comap ψ) := by
  let ψ' : ↥(D'.comap ψ) →* ↥D' :=
    { toFun := fun x ↦ ⟨ψ x.val, x.property⟩
      map_one' := Subtype.ext ψ.map_one
      map_mul' := fun x y ↦ Subtype.ext (ψ.map_mul x.val y.val) }
  have hψ' : Function.Injective ψ' := fun x y hxy ↦
    Subtype.ext (hψ (congrArg Subtype.val hxy))
  exact IsDedekind.of_injective hψ'

/-- If `G'` is a Dedekind group and `f : Subgroup G → Subgroup G'` is an injective lattice
homomorphism, then every subgroup of `G` is a Kurosh–Schmidt modular element of `Subgroup G`. -/
theorem isModularElement_subgroup_of_injective_latticeHom_of_isDedekind
    [FunLike F (Subgroup G) (Subgroup G')] [LatticeHomClass F (Subgroup G) (Subgroup G')]
    {f : F} (hf : Function.Injective f) [IsDedekind G'] (K : Subgroup G) :
    Order.IsModularElement K := by
  have : IsModularLattice (Subgroup G) :=
    isModularLattice_subgroup_of_injective_latticeHom_of_isDedekind hf
  exact Order.IsModularElement.of_isModularLattice K

end DedekindBridges

end Group

/-! ### 2. Quaternion Group $Q_8$ (`QuaternionGroup 2`) Structural Witnesses -/

namespace QuaternionGroup

/-- The quaternion group `QuaternionGroup 2` has cardinality `8`. -/
theorem card_two : Fintype.card (QuaternionGroup 2) = 8 := by
  rw [card]

/-- The quaternion group `QuaternionGroup 2` is non-abelian. -/
theorem not_isMulCommutative_two : ¬ IsMulCommutative (QuaternionGroup 2) := by
  intro h
  have hcomm : (a 1 : QuaternionGroup 2) * xa 0 = xa 0 * a 1 := h.is_comm.comm (a 1) (xa 0)
  revert hcomm
  decide

/-- In `QuaternionGroup 2`, conjugating any element `y` by any element `g` yields either `y` or
`y⁻¹`. -/
theorem conj_eq_self_or_inv (g y : QuaternionGroup 2) :
    g * y * g⁻¹ = y ∨ g * y * g⁻¹ = y⁻¹ :=
  (by decide : ∀ u v : QuaternionGroup 2, u * v * u⁻¹ = v ∨ u * v * u⁻¹ = v⁻¹) g y

end QuaternionGroup

namespace Group

/-- Every subgroup of `QuaternionGroup 2` belongs to `Subgroup.normalSublattice`, i.e.
`Subgroup.normalSublattice (QuaternionGroup 2) = ⊤`. -/
theorem normalSublattice_quaternionGroup_two_eq_top :
    Subgroup.normalSublattice (QuaternionGroup 2) = ⊤ :=
  IsDedekind.normalSublattice_eq_top

/-- Non-vacuity witness for `Group.IsHamiltonian`: there exists a finite nontrivial Hamiltonian
group (`QuaternionGroup 2`). -/
theorem exists_isHamiltonian :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G), Nontrivial G ∧ IsHamiltonian G :=
  ⟨QuaternionGroup 2, inferInstance, inferInstance, inferInstance, inferInstance⟩

end Group

/-! ### 3. Dihedral Groups $D_3$ (`DihedralGroup 3`) and $D_4$ (`DihedralGroup 4`) Witnesses -/

namespace DihedralGroup

section ReflectionHelpers

/-- For any `n : ℕ` and `i : ZMod n`, the cyclic reflection subgroup `Subgroup.zpowers (sr i)` is
strictly larger than `⊥`. -/
theorem bot_lt_zpowers_sr {n : ℕ} (i : ZMod n) :
    ⊥ < Subgroup.zpowers (sr i : DihedralGroup n) :=
  bot_lt_iff_ne_bot.mpr (Subgroup.zpowers_ne_bot.mpr (TauCeti.dihedralSr_ne_one i))

private lemma not_normal_zpowers_sr_zero_of_ne {n : ℕ}
    (h1 : (r 1 * sr 0 * (r 1)⁻¹ : DihedralGroup n) ≠ 1)
    (h2 : (r 1 * sr 0 * (r 1)⁻¹ : DihedralGroup n) ≠ sr 0) :
    ¬ (Subgroup.zpowers (sr 0 : DihedralGroup n)).Normal := by
  intro hN
  rcases TauCeti.mem_zpowers_dihedralSr_iff.mp
      (hN.conj_mem _ (Subgroup.mem_zpowers _) (r 1)) with h | h
  · exact h1 h
  · exact h2 h

private lemma normalCore_zpowers_sr_zero_of_ne {n : ℕ}
    (h1 : (r 1 * sr 0 * (r 1)⁻¹ : DihedralGroup n) ≠ 1)
    (h2 : (r 1 * sr 0 * (r 1)⁻¹ : DihedralGroup n) ≠ sr 0) :
    (Subgroup.zpowers (sr 0 : DihedralGroup n)).normalCore = ⊥ := by
  refine eq_bot_iff.mpr fun x hx ↦ Subgroup.mem_bot.mpr ?_
  rcases TauCeti.mem_zpowers_dihedralSr_iff.mp
      ((Subgroup.zpowers (sr 0)).normalCore_le hx) with rfl | rfl
  · rfl
  · exfalso
    rcases TauCeti.mem_zpowers_dihedralSr_iff.mp (hx (r 1)) with h | h
    · exact h1 h
    · exact h2 h

private lemma mul_zpowers_sr_zero_sr_one_ne_comm_of_ne {n : ℕ}
    (h1 : (sr 0 * sr 1 : DihedralGroup n) ≠ 1)
    (h0 : (sr 0 * sr 1 : DihedralGroup n) ≠ sr 0)
    (h1' : (sr 0 * sr 1 : DihedralGroup n) ≠ sr 1)
    (hcomm : (sr 0 * sr 1 : DihedralGroup n) ≠ sr 1 * sr 0) :
    ((Subgroup.zpowers (sr 0 : DihedralGroup n) : Subgroup (DihedralGroup n)) :
        Set (DihedralGroup n)) *
      ((Subgroup.zpowers (sr 1 : DihedralGroup n) : Subgroup (DihedralGroup n)) :
        Set (DihedralGroup n)) ≠
    ((Subgroup.zpowers (sr 1 : DihedralGroup n) : Subgroup (DihedralGroup n)) :
        Set (DihedralGroup n)) *
      ((Subgroup.zpowers (sr 0 : DihedralGroup n) : Subgroup (DihedralGroup n)) :
        Set (DihedralGroup n)) := by
  intro heq
  have hmem :
      (sr 0 * sr 1 : DihedralGroup n) ∈
        ((Subgroup.zpowers (sr 0 : DihedralGroup n) : Subgroup (DihedralGroup n)) :
          Set (DihedralGroup n)) *
        ((Subgroup.zpowers (sr 1 : DihedralGroup n) : Subgroup (DihedralGroup n)) :
          Set (DihedralGroup n)) :=
    Set.mul_mem_mul (Subgroup.mem_zpowers _) (Subgroup.mem_zpowers _)
  rw [heq] at hmem
  rcases Set.mem_mul.mp hmem with ⟨a, ha, b, hb, hab⟩
  rcases TauCeti.mem_zpowers_dihedralSr_iff.mp ha with rfl | rfl <;>
    rcases TauCeti.mem_zpowers_dihedralSr_iff.mp hb with rfl | rfl
  · exact h1 (hab.symm.trans (one_mul 1))
  · exact h0 (hab.symm.trans (one_mul _))
  · exact h1' (hab.symm.trans (mul_one _))
  · exact hcomm hab.symm

end ReflectionHelpers

/-! #### Part (1): `DihedralGroup 3` (Order 6) — Modular Subgroup Lattice Without Normality -/

section DihedralThree

/-- In `DihedralGroup 3` (order `6`), the reflection subgroup `Subgroup.zpowers (sr 0)` is not
normal. -/
theorem not_normal_zpowers_sr_zero_three :
    ¬ (Subgroup.zpowers (sr 0 : DihedralGroup 3)).Normal :=
  not_normal_zpowers_sr_zero_of_ne (by decide) (by decide)

/-- The dihedral group `DihedralGroup 3` of order `6` is not a Dedekind group. -/
theorem not_isDedekind_three : ¬ Group.IsDedekind (DihedralGroup 3) :=
  fun h ↦ not_normal_zpowers_sr_zero_three (@Group.IsDedekind.normal _ _ h _)

/-- In `DihedralGroup 3`, `Subgroup.zpowers (sr 0)` does not belong to
`Subgroup.normalSublattice (DihedralGroup 3)`. -/
theorem not_mem_normalSublattice_zpowers_sr_zero_three :
    Subgroup.zpowers (sr 0 : DihedralGroup 3) ∉ Subgroup.normalSublattice (DihedralGroup 3) := by
  rw [Subgroup.mem_normalSublattice_iff]
  exact not_normal_zpowers_sr_zero_three

/-- In `DihedralGroup 3`, the reflection subgroups `Subgroup.zpowers (sr 0)` and
`Subgroup.zpowers (sr 1)` do not commute setwise. -/
theorem mul_zpowers_sr_zero_sr_one_ne_comm_three :
    ((Subgroup.zpowers (sr 0 : DihedralGroup 3) : Subgroup (DihedralGroup 3)) :
        Set (DihedralGroup 3)) *
      ((Subgroup.zpowers (sr 1 : DihedralGroup 3) : Subgroup (DihedralGroup 3)) :
        Set (DihedralGroup 3)) ≠
    ((Subgroup.zpowers (sr 1 : DihedralGroup 3) : Subgroup (DihedralGroup 3)) :
        Set (DihedralGroup 3)) *
      ((Subgroup.zpowers (sr 0 : DihedralGroup 3) : Subgroup (DihedralGroup 3)) :
        Set (DihedralGroup 3)) :=
  mul_zpowers_sr_zero_sr_one_ne_comm_of_ne (by decide) (by decide) (by decide) (by decide)

/-- In `DihedralGroup 3`, the reflection subgroup `Subgroup.zpowers (sr 0)` is not permutable. -/
theorem not_isPermutable_zpowers_sr_zero_three :
    ¬ (Subgroup.zpowers (sr 0 : DihedralGroup 3)).IsPermutable :=
  fun h ↦ mul_zpowers_sr_zero_sr_one_ne_comm_three (h.mul_comm_subgroup _)

/-- In `DihedralGroup 3`, the normal core of `Subgroup.zpowers (sr 0)` is `⊥`. -/
theorem normalCore_zpowers_sr_zero_three :
    (Subgroup.zpowers (sr 0 : DihedralGroup 3)).normalCore = ⊥ :=
  normalCore_zpowers_sr_zero_of_ne (by decide) (by decide)

/-- In `DihedralGroup 3`, the normal closure of `Subgroup.zpowers (sr 0)` is `⊤`. -/
theorem normalClosure_zpowers_sr_zero_three :
    Subgroup.normalClosure
        ((Subgroup.zpowers (sr 0 : DihedralGroup 3) : Subgroup (DihedralGroup 3)) :
          Set (DihedralGroup 3)) = ⊤ := by
  refine top_unique fun x _ ↦ ?_
  let N := Subgroup.normalClosure
    ((Subgroup.zpowers (sr 0 : DihedralGroup 3) : Subgroup (DihedralGroup 3)) :
      Set (DihedralGroup 3))
  have hs0 : (sr 0 : DihedralGroup 3) ∈ N := Subgroup.le_normalClosure (Subgroup.mem_zpowers _)
  have hs1 : (sr 1 : DihedralGroup 3) ∈ N := by
    have hconj : (r 1 * sr 0 * (r 1)⁻¹ : DihedralGroup 3) = sr 1 := by decide
    exact hconj ▸ Subgroup.normalClosure_normal.conj_mem _ hs0 (r 1)
  have hr1 : (r 1 : DihedralGroup 3) ∈ N := by
    have hmul : (sr 0 * sr 1 : DihedralGroup 3) = r 1 := by decide
    exact hmul ▸ N.mul_mem hs0 hs1
  have hr2 : (r 2 : DihedralGroup 3) ∈ N := by
    have hmul : (r 1 * r 1 : DihedralGroup 3) = r 2 := by decide
    exact hmul ▸ N.mul_mem hr1 hr1
  have hs2 : (sr 2 : DihedralGroup 3) ∈ N := by
    have hmul : (sr 0 * r 2 : DihedralGroup 3) = sr 2 := by decide
    exact hmul ▸ N.mul_mem hs0 hr2
  have hall :
      ∀ y : DihedralGroup 3,
        y = 1 ∨ y = r 1 ∨ y = r 2 ∨ y = sr 0 ∨ y = sr 1 ∨ y = sr 2 := by
    decide
  rcases hall x with rfl | rfl | rfl | rfl | rfl | rfl
  · exact N.one_mem
  · exact hr1
  · exact hr2
  · exact hs0
  · exact hs1
  · exact hs2

/-- In `DihedralGroup 3`, `⊥ < Subgroup.zpowers (sr 0)`. -/
theorem bot_lt_zpowers_sr_zero_three :
    ⊥ < Subgroup.zpowers (sr 0 : DihedralGroup 3) :=
  bot_lt_zpowers_sr 0

/-- In `DihedralGroup 3`, `Subgroup.zpowers (sr 0) < ⊤`. -/
theorem zpowers_sr_zero_lt_top_three :
    Subgroup.zpowers (sr 0 : DihedralGroup 3) < ⊤ := by
  rw [lt_top_iff_ne_top]
  intro h
  have hmem : (r 1 : DihedralGroup 3) ∈ Subgroup.zpowers (sr 0) := by
    rw [h]
    exact Subgroup.mem_top _
  rcases TauCeti.mem_zpowers_dihedralSr_iff.mp hmem with h1 | h1 <;> revert h1 <;> decide

/-- The subgroup lattice `Subgroup (DihedralGroup 3)` is modular: since `|DihedralGroup 3| = 6` is
a product of two distinct primes, every comparable pair `X ≤ Z` satisfies `X = ⊥`, `Z = ⊤`, or
`X = Z` by Lagrange's theorem. -/
instance instIsModularLatticeSubgroupThree : IsModularLattice (Subgroup (DihedralGroup 3)) where
  sup_inf_le_assoc_of_le := fun {X} Y {Z} hXZ ↦ by
    have hcardG : Nat.card (DihedralGroup 3) = 6 := nat_card
    have hXpos : 0 < Nat.card X := Nat.card_pos
    obtain ⟨k, hk⟩ := Subgroup.card_dvd_of_le hXZ
    obtain ⟨m, hm⟩ := hcardG ▸ Subgroup.card_subgroup_dvd_card Z
    have hcases : Nat.card X = 1 ∨ Nat.card Z = 6 ∨ Nat.card X = Nat.card Z := by
      have h6 : Nat.card X * (k * m) = 6 := by rw [← mul_assoc, ← hk, hm]
      have hkpos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | hk0
        · simp only [zero_mul, mul_zero, OfNat.zero_ne_ofNat] at h6
        · exact hk0
      have hmpos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with rfl | hm0
        · simp only [mul_zero, OfNat.zero_ne_ofNat] at h6
        · exact hm0
      have hXle : Nat.card X ≤ 6 := by
        calc Nat.card X
            ≤ Nat.card X * (k * m) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hkpos hmpos)
          _ = 6 := h6
      have hkle : k ≤ 6 := by
        calc k ≤ k * m := Nat.le_mul_of_pos_right _ hmpos
          _ ≤ Nat.card X * (k * m) := Nat.le_mul_of_pos_left _ hXpos
          _ = 6 := h6
      interval_cases hX : Nat.card X <;> interval_cases hk' : k <;> omega
    rcases hcases with hX1 | hZ6 | hXZeq
    · have hXbot : X = ⊥ :=
        (Subgroup.eq_of_le_of_card_ge bot_le (by rw [hX1]; exact Nat.card_pos)).symm
      rw [hXbot, bot_sup_eq, bot_sup_eq]
    · have hZtop : Z = ⊤ := Subgroup.eq_top_of_card_eq Z (hZ6.trans hcardG.symm)
      rw [hZtop, inf_top_eq, inf_top_eq]
    · have hXZ' : X = Z := Subgroup.eq_of_le_of_card_ge hXZ hXZeq.symm.le
      rw [← hXZ']
      exact inf_le_right.trans le_sup_left

/-- In `DihedralGroup 3`, the non-normal, non-permutable reflection subgroup
`Subgroup.zpowers (sr 0)` is nevertheless a Kurosh–Schmidt modular element of
`Subgroup (DihedralGroup 3)`. -/
theorem isModularElement_zpowers_sr_zero_three :
    Order.IsModularElement (Subgroup.zpowers (sr 0 : DihedralGroup 3)) :=
  Order.IsModularElement.of_isModularLattice _

end DihedralThree

/-! #### Part (2): `DihedralGroup 4` (Order 8) — Pentagon $N_5$ and Normal Sandwich -/

section DihedralFour

private def evenReflHomFour : DihedralGroup 4 →* Multiplicative (ZMod 2) where
  toFun
    | r i => Multiplicative.ofAdd (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) i)
    | sr i => Multiplicative.ofAdd (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) i)
  map_one' := by decide
  map_mul' := by decide

private def oddReflHomFour : DihedralGroup 4 →* Multiplicative (ZMod 2) where
  toFun
    | r i => Multiplicative.ofAdd (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) i)
    | sr i => Multiplicative.ofAdd (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (i - 1))
  map_one' := by decide
  map_mul' := by decide

/-- In `DihedralGroup 4` (order `8`), the reflection subgroup `Subgroup.zpowers (sr 0)` is not
normal. -/
theorem not_normal_zpowers_sr_zero_four :
    ¬ (Subgroup.zpowers (sr 0 : DihedralGroup 4)).Normal :=
  not_normal_zpowers_sr_zero_of_ne (by decide) (by decide)

/-- In `DihedralGroup 4`, `Subgroup.zpowers (sr 0)` does not belong to
`Subgroup.normalSublattice (DihedralGroup 4)`. -/
theorem not_mem_normalSublattice_zpowers_sr_zero_four :
    Subgroup.zpowers (sr 0 : DihedralGroup 4) ∉ Subgroup.normalSublattice (DihedralGroup 4) := by
  rw [Subgroup.mem_normalSublattice_iff]
  exact not_normal_zpowers_sr_zero_four

/-- In `DihedralGroup 4`, the reflection subgroups `Subgroup.zpowers (sr 0)` and
`Subgroup.zpowers (sr 1)` do not commute setwise. -/
theorem mul_zpowers_sr_zero_sr_one_ne_comm_four :
    ((Subgroup.zpowers (sr 0 : DihedralGroup 4) : Subgroup (DihedralGroup 4)) :
        Set (DihedralGroup 4)) *
      ((Subgroup.zpowers (sr 1 : DihedralGroup 4) : Subgroup (DihedralGroup 4)) :
        Set (DihedralGroup 4)) ≠
    ((Subgroup.zpowers (sr 1 : DihedralGroup 4) : Subgroup (DihedralGroup 4)) :
        Set (DihedralGroup 4)) *
      ((Subgroup.zpowers (sr 0 : DihedralGroup 4) : Subgroup (DihedralGroup 4)) :
        Set (DihedralGroup 4)) :=
  mul_zpowers_sr_zero_sr_one_ne_comm_of_ne (by decide) (by decide) (by decide) (by decide)

/-- In `DihedralGroup 4`, the reflection subgroup `Subgroup.zpowers (sr 0)` is not permutable. -/
theorem not_isPermutable_zpowers_sr_zero_four :
    ¬ (Subgroup.zpowers (sr 0 : DihedralGroup 4)).IsPermutable :=
  fun h ↦ mul_zpowers_sr_zero_sr_one_ne_comm_four (h.mul_comm_subgroup _)

/-- Explicit pentagon $N_5$ identities in `Subgroup (DihedralGroup 4)` for
$H = \langle sr_0 \rangle$, $U = \langle sr_1 \rangle$, and $V = \langle sr_1, r_2 \rangle$:
$U < V$, $U \sqcup (H \sqcap V) = U$, and $(U \sqcup H) \sqcap V = V$. -/
theorem pentagon_lt_four :
    Subgroup.zpowers (sr 1 : DihedralGroup 4) <
        Subgroup.zpowers (sr 1) ⊔ Subgroup.zpowers (r 2) ∧
      Subgroup.zpowers (sr 1 : DihedralGroup 4) ⊔
          (Subgroup.zpowers (sr 0) ⊓ (Subgroup.zpowers (sr 1) ⊔ Subgroup.zpowers (r 2))) =
        Subgroup.zpowers (sr 1) ∧
      (Subgroup.zpowers (sr 1 : DihedralGroup 4) ⊔ Subgroup.zpowers (sr 0)) ⊓
          (Subgroup.zpowers (sr 1) ⊔ Subgroup.zpowers (r 2)) =
        Subgroup.zpowers (sr 1) ⊔ Subgroup.zpowers (r 2) := by
  let H : Subgroup (DihedralGroup 4) := Subgroup.zpowers (sr 0)
  let U : Subgroup (DihedralGroup 4) := Subgroup.zpowers (sr 1)
  let V : Subgroup (DihedralGroup 4) := Subgroup.zpowers (sr 1) ⊔ Subgroup.zpowers (r 2)
  have hUV : U < V := by
    refine lt_of_le_of_ne le_sup_left fun h ↦ ?_
    have hr2 : (r 2 : DihedralGroup 4) ∈ U := h.symm ▸ Subgroup.mem_sup_right
      (Subgroup.mem_zpowers _)
    rcases TauCeti.mem_zpowers_dihedralSr_iff.mp hr2 with h1 | h1 <;> revert h1 <;> decide
  have hHV : H ⊓ V = ⊥ := by
    refine eq_bot_iff.mpr fun x ⟨hxH, hxV⟩ ↦ Subgroup.mem_bot.mpr ?_
    rcases TauCeti.mem_zpowers_dihedralSr_iff.mp hxH with rfl | rfl
    · rfl
    · exfalso
      have hVker : V ≤ oddReflHomFour.ker := by
        refine sup_le ?_ ?_ <;> rw [Subgroup.zpowers_le] <;> decide
      have h0 : (sr 0 : DihedralGroup 4) ∈ oddReflHomFour.ker := hVker hxV
      revert h0
      decide
  have hUH : U ⊔ H = ⊤ := by
    refine top_unique fun x _ ↦ ?_
    have hs1 : (sr 1 : DihedralGroup 4) ∈ U ⊔ H := Subgroup.mem_sup_left (Subgroup.mem_zpowers _)
    have hs0 : (sr 0 : DihedralGroup 4) ∈ U ⊔ H := Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
    have hr1 : (r 1 : DihedralGroup 4) ∈ U ⊔ H := by
      have hmul : (sr 0 * sr 1 : DihedralGroup 4) = r 1 := by decide
      exact hmul ▸ (U ⊔ H).mul_mem hs0 hs1
    have hr2 : (r 2 : DihedralGroup 4) ∈ U ⊔ H := by
      have hmul : (r 1 * r 1 : DihedralGroup 4) = r 2 := by decide
      exact hmul ▸ (U ⊔ H).mul_mem hr1 hr1
    have hr3 : (r 3 : DihedralGroup 4) ∈ U ⊔ H := by
      have hmul : (r 2 * r 1 : DihedralGroup 4) = r 3 := by decide
      exact hmul ▸ (U ⊔ H).mul_mem hr2 hr1
    have hs2 : (sr 2 : DihedralGroup 4) ∈ U ⊔ H := by
      have hmul : (sr 0 * r 2 : DihedralGroup 4) = sr 2 := by decide
      exact hmul ▸ (U ⊔ H).mul_mem hs0 hr2
    have hs3 : (sr 3 : DihedralGroup 4) ∈ U ⊔ H := by
      have hmul : (sr 0 * r 3 : DihedralGroup 4) = sr 3 := by decide
      exact hmul ▸ (U ⊔ H).mul_mem hs0 hr3
    have hall :
        ∀ y : DihedralGroup 4,
          y = 1 ∨ y = r 1 ∨ y = r 2 ∨ y = r 3 ∨
            y = sr 0 ∨ y = sr 1 ∨ y = sr 2 ∨ y = sr 3 := by
      decide
    rcases hall x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (U ⊔ H).one_mem
    · exact hr1
    · exact hr2
    · exact hr3
    · exact hs0
    · exact hs1
    · exact hs2
    · exact hs3
  refine ⟨hUV, ?_, ?_⟩
  · change U ⊔ (H ⊓ V) = U
    rw [hHV, sup_bot_eq]
  · change (U ⊔ H) ⊓ V = V
    rw [hUH, top_inf_eq]

/-- Strict pentagon inequality $U \sqcup (H \sqcap V) < (U \sqcup H) \sqcap V$ in
`Subgroup (DihedralGroup 4)` for $H = \langle sr_0 \rangle$, $U = \langle sr_1 \rangle$, and
$V = \langle sr_1, r_2 \rangle$. -/
theorem pentagon_sup_inf_lt_four :
    Subgroup.zpowers (sr 1 : DihedralGroup 4) ⊔
        (Subgroup.zpowers (sr 0) ⊓ (Subgroup.zpowers (sr 1) ⊔ Subgroup.zpowers (r 2))) <
      (Subgroup.zpowers (sr 1) ⊔ Subgroup.zpowers (sr 0)) ⊓
        (Subgroup.zpowers (sr 1) ⊔ Subgroup.zpowers (r 2)) := by
  obtain ⟨hUV, h1, h2⟩ := pentagon_lt_four
  rwa [h1, h2]

/-- In `DihedralGroup 4`, the normal core of `Subgroup.zpowers (sr 0)` is `⊥`. -/
theorem normalCore_zpowers_sr_zero_four :
    (Subgroup.zpowers (sr 0 : DihedralGroup 4)).normalCore = ⊥ :=
  normalCore_zpowers_sr_zero_of_ne (by decide) (by decide)

/-- In `DihedralGroup 4`, the normal closure of `Subgroup.zpowers (sr 0)` is the Klein four
subgroup `Subgroup.zpowers (r 2) ⊔ Subgroup.zpowers (sr 0)`. -/
theorem normalClosure_zpowers_sr_zero_four :
    Subgroup.normalClosure
        ((Subgroup.zpowers (sr 0 : DihedralGroup 4) : Subgroup (DihedralGroup 4)) :
          Set (DihedralGroup 4)) =
      Subgroup.zpowers (r 2) ⊔ Subgroup.zpowers (sr 0) := by
  let W : Subgroup (DihedralGroup 4) := Subgroup.zpowers (r 2) ⊔ Subgroup.zpowers (sr 0)
  have hWker : W = evenReflHomFour.ker := by
    refine le_antisymm ?_ (fun x hx ↦ ?_)
    · refine sup_le ?_ ?_ <;> rw [Subgroup.zpowers_le] <;> decide
    · have hmem :
          ∀ y : DihedralGroup 4,
            y ∈ evenReflHomFour.ker → y = 1 ∨ y = r 2 ∨ y = sr 0 ∨ y = sr 2 := by
        decide
      have hr2 : (r 2 : DihedralGroup 4) ∈ W := Subgroup.mem_sup_left (Subgroup.mem_zpowers _)
      have hs0 : (sr 0 : DihedralGroup 4) ∈ W := Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
      rcases hmem x hx with rfl | rfl | rfl | rfl
      · exact W.one_mem
      · exact hr2
      · exact hs0
      · have hmul : (sr 0 * r 2 : DihedralGroup 4) = sr 2 := by decide
        exact hmul ▸ W.mul_mem hs0 hr2
  have hWnorm : W.Normal := hWker.symm ▸ evenReflHomFour.normal_ker
  refine le_antisymm (Subgroup.normalClosure_le_normal (le_sup_right : _ ≤ W)) ?_
  let N := Subgroup.normalClosure
    ((Subgroup.zpowers (sr 0 : DihedralGroup 4) : Subgroup (DihedralGroup 4)) :
      Set (DihedralGroup 4))
  have hs0 : (sr 0 : DihedralGroup 4) ∈ N := Subgroup.le_normalClosure (Subgroup.mem_zpowers _)
  have hs2 : (sr 2 : DihedralGroup 4) ∈ N := by
    have hconj : (r 1 * sr 0 * (r 1)⁻¹ : DihedralGroup 4) = sr 2 := by decide
    exact hconj ▸ Subgroup.normalClosure_normal.conj_mem _ hs0 (r 1)
  have hr2 : (r 2 : DihedralGroup 4) ∈ N := by
    have hmul : (sr 0 * sr 2 : DihedralGroup 4) = r 2 := by decide
    exact hmul ▸ N.mul_mem hs0 hs2
  exact sup_le (Subgroup.zpowers_le.mpr hr2) (Subgroup.zpowers_le.mpr hs0)

/-- In `DihedralGroup 4`, `⊥ < Subgroup.zpowers (sr 0)`. -/
theorem bot_lt_zpowers_sr_zero_four :
    ⊥ < Subgroup.zpowers (sr 0 : DihedralGroup 4) :=
  bot_lt_zpowers_sr 0

/-- In `DihedralGroup 4`, `Subgroup.zpowers (sr 0)` is strictly contained in its normal closure
`Subgroup.zpowers (r 2) ⊔ Subgroup.zpowers (sr 0)`. -/
theorem zpowers_sr_zero_lt_normalClosure_four :
    Subgroup.zpowers (sr 0 : DihedralGroup 4) <
      Subgroup.zpowers (r 2) ⊔ Subgroup.zpowers (sr 0) := by
  refine lt_of_le_of_ne le_sup_right fun h ↦ ?_
  have hr2 : (r 2 : DihedralGroup 4) ∈ Subgroup.zpowers (sr 0) :=
    h.symm ▸ Subgroup.mem_sup_left (Subgroup.mem_zpowers _)
  rcases TauCeti.mem_zpowers_dihedralSr_iff.mp hr2 with h1 | h1 <;> revert h1 <;> decide

/-- In `DihedralGroup 4`, the normal closure `Subgroup.zpowers (r 2) ⊔ Subgroup.zpowers (sr 0)` of
`Subgroup.zpowers (sr 0)` is a proper subgroup (`< ⊤`). -/
theorem normalClosure_zpowers_sr_zero_lt_top_four :
    Subgroup.zpowers (r 2 : DihedralGroup 4) ⊔ Subgroup.zpowers (sr 0) < ⊤ := by
  rw [lt_top_iff_ne_top]
  intro h
  have hker :
      Subgroup.zpowers (r 2 : DihedralGroup 4) ⊔ Subgroup.zpowers (sr 0) ≤
        evenReflHomFour.ker := by
    refine sup_le ?_ ?_ <;> rw [Subgroup.zpowers_le] <;> decide
  have hr1 : (r 1 : DihedralGroup 4) ∈ evenReflHomFour.ker := hker (h ▸ Subgroup.mem_top _)
  revert hr1
  decide

end DihedralFour

end DihedralGroup

/-! ### 4. Combined Existential Separation Theorems -/

namespace Group

/-- There exists a finite nontrivial group (`DihedralGroup 3`) whose subgroup lattice is modular
even though the group is not Dedekind. -/
theorem exists_isModularLattice_subgroup_not_isDedekind :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G),
      Nontrivial G ∧ IsModularLattice (Subgroup G) ∧ ¬ IsDedekind G :=
  ⟨DihedralGroup 3, inferInstance, inferInstance, inferInstance, inferInstance,
    DihedralGroup.not_isDedekind_three⟩

end Group

namespace Subgroup

/-- There exists a finite nontrivial group (`DihedralGroup 3`) and a subgroup
(`Subgroup.zpowers (sr 0)`) that is a Kurosh–Schmidt modular element of the subgroup lattice yet
is not permutable. -/
theorem exists_isModularElement_not_isPermutable :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (H : Subgroup G),
      Nontrivial G ∧ Order.IsModularElement H ∧ ¬ H.IsPermutable :=
  ⟨DihedralGroup 3, inferInstance, inferInstance, Subgroup.zpowers (DihedralGroup.sr 0),
    inferInstance, DihedralGroup.isModularElement_zpowers_sr_zero_three,
    DihedralGroup.not_isPermutable_zpowers_sr_zero_three⟩

end Subgroup
