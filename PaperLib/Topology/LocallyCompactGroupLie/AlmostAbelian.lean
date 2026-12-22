module

public import PaperLib.GroupTheory.ArithmeticLattice.Cocompact
public import PaperLib.GroupTheory.AsymptoticRigidity.LowerCentralRank
public import PaperLib.GroupTheory.SubgroupGrowth.PolynomialGrowth
public import PaperLib.Topology.LocallyCompactGroupLie.Basic
public import PaperLib.Topology.LocallyCompactGroupLie.Unimodularity

import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-!
# Almost Abelian Locally Compact Groups and Commensurated Subgroups

This module develops compactly generated and almost abelian locally compact topological groups
together with well-definedness and closed-subgroup monotonicity of the almost abelian rank
(`[Cav23-GHTD, Lemmas 3.2 and 3.4]`), the (under standard Lean axioms) compact-commutator criterion
(`lemma-almost-commutator`), and commensurated vs almost commensurated subgroups together with
abelian rank invariants, a compiling counterexample to the unrestricted generator criterion
(`lemma-commensurability-generators`), and its sharp repaired theorems.

## Main declarations

- `TopologicalGroup.IsCompactlyGenerated`, `Group.IsFGVirtuallyAbelian`,
  `Group.IsFGVirtuallyAbelianOfRank`, `Group.IsFGVirtuallyAbelianOfRank.subgroup_le`,
  `Group.IsFGVirtuallyAbelianOfRank.unique`, `Group.isFGVirtuallyAbelianOfRank_iff_of_finiteIndex`,
  `Group.isFGVirtuallyAbelianOfRank_quotient_iff_of_finite`:
  compactly generated groups and rank theory of finitely generated virtually abelian groups.
- `TopologicalGroup.IsAlmostAbelian`, `TopologicalGroup.IsAlmostAbelianOfRank`,
  `TopologicalGroup.almostAbelianRank`, `TopologicalGroup.IsAlmostAbelianOfRank.eq_of_t2`,
  `TopologicalGroup.IsAlmostAbelianOfRank.le_of_dense_closure_fin`,
  `TopologicalGroup.IsAlmostAbelianOfRank.exists_rank_of_isClosed`,
  `TopologicalGroup.isAlmostAbelian_of_isCompact_closure_commutator`:
  almost abelian groups, rank invariance, dense $k$-generator rank bound, closed-subgroup
  rank/cocompactness characterization, and the (under standard Lean axioms) compact commutator
  closure theorem.
- `Subgroup.IsCommensurated`, `Subgroup.IsAlmostCommensurated`,
  `Subgroup.isCommensurated_of_closure_eq_top`,
  `Subgroup.isAlmostCommensurated_of_closure_eq_top_of_isOpen`,
  `TopologicalGroup.HasBoundedAbRank`, `TopologicalGroup.abRank`, `TopologicalGroup.commAbRank`,
  `TopologicalGroup.exists_not_isAlmostCommensurated_of_closure_eq_top`:
  commensurated and almost commensurated subgroups, abelian rank invariants, the shear semidirect
  counterexample to unrestricted generator commensurability, and sharp repaired criteria.

## References

* Nicola Cavallucci, *GH-convergence of CAT$(0)$-spaces: stability of the Euclidean factor*,
  arXiv:2309.14762 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set Topology TauCeti
open scoped ENNReal NNReal Pointwise TensorProduct commutatorElement

/-! ### Compactly Generated, FG Virtually Abelian, and Almost Abelian Groups -/

namespace TopologicalGroup
/-- A topological group $G$ is **compactly generated** if some compact subset generates $G$. -/
def IsCompactlyGenerated (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∃ K : Set G, IsCompact K ∧ Subgroup.closure K = ⊤

/-- Definitional characterization of `TopologicalGroup.IsCompactlyGenerated`. -/
lemma isCompactlyGenerated_def (G : Type*) [Group G] [TopologicalSpace G] :
    IsCompactlyGenerated G = (∃ K : Set G, IsCompact K ∧ Subgroup.closure K = ⊤) := rfl

/-- Unfolding equivalence for `TopologicalGroup.IsCompactlyGenerated`. -/
@[simp, grind =]
theorem isCompactlyGenerated_iff (G : Type*) [Group G] [TopologicalSpace G] :
    IsCompactlyGenerated G ↔ ∃ K : Set G, IsCompact K ∧ Subgroup.closure K = ⊤ := Iff.rfl

/-- Every finitely generated group is compactly generated under any group topology. -/
theorem isCompactlyGenerated_of_fg (G : Type*) [Group G] [TopologicalSpace G] [Group.FG G] :
    IsCompactlyGenerated G :=
  let ⟨S, hS_cl, hS_fin⟩ := Group.fg_iff.mp ‹Group.FG G›; ⟨S, hS_fin.isCompact, hS_cl⟩

/-- Every compact topological group is compactly generated. -/
theorem isCompactlyGenerated_of_compactSpace (G : Type*) [Group G] [TopologicalSpace G]
    [CompactSpace G] : IsCompactlyGenerated G := ⟨Set.univ, isCompact_univ, Subgroup.closure_univ⟩

/-- Continuous surjective homomorphisms push forward `IsCompactlyGenerated`. -/
theorem IsCompactlyGenerated.of_surjective {G H : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] {f : G →* H} (hf_cont : Continuous f) (hf_surj : Surjective f)
    (hG : IsCompactlyGenerated G) : IsCompactlyGenerated H :=
  let ⟨K, hK_comp, hK_cl⟩ := hG
  ⟨f '' K, hK_comp.image hf_cont, by
    rw [← MonoidHom.map_closure, hK_cl, Subgroup.map_top_of_surjective f hf_surj]⟩

/-- In a discrete group, `IsCompactlyGenerated` is equivalent to `Group.FG`. -/
theorem isCompactlyGenerated_iff_fg_of_discreteTopology (G : Type*) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] : IsCompactlyGenerated G ↔ Group.FG G :=
  ⟨fun ⟨K, hK_comp, hK_cl⟩ ↦ Group.fg_iff.mpr ⟨K, hK_cl, hK_comp.finite_of_discrete⟩,
    fun _ ↦ isCompactlyGenerated_of_fg G⟩
end TopologicalGroup

namespace Group
open PaperLib.Group
/-- A group $G$ is **finitely generated and virtually abelian** if it is FG and virtually
commutative. -/
def IsFGVirtuallyAbelian (G : Type*) [Group G] : Prop := Group.FG G ∧ Group.IsVirtuallyCommutative G

/-- Definitional characterization of `Group.IsFGVirtuallyAbelian`. -/
lemma isFGVirtuallyAbelian_def (G : Type*) [Group G] :
    IsFGVirtuallyAbelian G = (Group.FG G ∧ Group.IsVirtuallyCommutative G) := rfl

/-- Unfolding equivalence for `Group.IsFGVirtuallyAbelian`. -/
@[simp, grind =]
theorem isFGVirtuallyAbelian_iff (G : Type*) [Group G] :
    IsFGVirtuallyAbelian G ↔ Group.FG G ∧ Group.IsVirtuallyCommutative G := Iff.rfl

/-- A group $G$ is **finitely generated and virtually abelian of rank $k$** if it has a
finite-index subgroup isomorphic to `Fin k → Multiplicative ℤ`. -/
def IsFGVirtuallyAbelianOfRank (G : Type*) [Group G] (k : ℕ) : Prop :=
  ∃ A : Subgroup G, A.FiniteIndex ∧ Nonempty (A ≃* (Fin k → Multiplicative ℤ))

/-- Definitional characterization of `Group.IsFGVirtuallyAbelianOfRank`. -/
lemma isFGVirtuallyAbelianOfRank_def (G : Type*) [Group G] (k : ℕ) :
    IsFGVirtuallyAbelianOfRank G k =
      (∃ A : Subgroup G, A.FiniteIndex ∧ Nonempty (A ≃* (Fin k → Multiplicative ℤ))) := rfl

/-- Unfolding equivalence for `Group.IsFGVirtuallyAbelianOfRank`. -/
@[simp, grind =]
theorem isFGVirtuallyAbelianOfRank_iff (G : Type*) [Group G] (k : ℕ) :
    IsFGVirtuallyAbelianOfRank G k ↔
      ∃ A : Subgroup G, A.FiniteIndex ∧ Nonempty (A ≃* (Fin k → Multiplicative ℤ)) := Iff.rfl

private lemma isPolycyclic_pi_multiplicative_int (k : ℕ) :
    IsPolycyclic (Fin k → Multiplicative ℤ) := instIsPolycyclicPi

private lemma clearDenoms {r : ℕ} (v : Fin r → ℚ) :
    ∃ (d : ℕ) (w : Fin r → ℤ), 0 < d ∧ ∀ j : Fin r, (w j : ℚ) = (d : ℚ) * v j := by
  refine ⟨∏ j : Fin r, (v j).den, fun j ↦ (v j).num * ↑(∏ j' ∈ Finset.univ.erase j, (v j').den),
    Finset.prod_pos fun j _ ↦ (v j).pos, fun j ↦ ?_⟩
  have hprod := (Finset.mul_prod_erase Finset.univ (fun j' ↦ ((v j').den : ℚ))
    (Finset.mem_univ j)).symm
  calc (((v j).num * ↑(∏ j' ∈ Finset.univ.erase j, (v j').den) : ℤ) : ℚ)
      = (v j * ((v j).den : ℚ)) * ∏ j' ∈ Finset.univ.erase j, ((v j').den : ℚ) := by
        simp [Rat.mul_den_eq_num]
    _ = ((∏ j' : Fin r, (v j').den : ℕ) : ℚ) * v j := by simp only [Nat.cast_prod, hprod]; ring

private def ratLinearOfPiIntHom {r k : ℕ}
    (ψ : (Fin r → Multiplicative ℤ) →* (Fin k → Multiplicative ℤ)) :
    (Fin r → ℚ) →ₗ[ℚ] (Fin k → ℚ) where
  toFun v i := ∑ j : Fin r, v j *
    Int.cast (Multiplicative.toAdd (ψ (Pi.mulSingle j (Multiplicative.ofAdd 1)) i))
  map_add' u v := funext fun i ↦ by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c v := funext fun i ↦ by simp [mul_assoc, Finset.mul_sum]

private lemma ratLinearOfPiIntHom_int {r k : ℕ}
    (ψ : (Fin r → Multiplicative ℤ) →* (Fin k → Multiplicative ℤ)) (w : Fin r → ℤ) (i : Fin k) :
    ratLinearOfPiIntHom ψ (fun j ↦ (w j : ℚ)) i =
      Int.cast (Multiplicative.toAdd (ψ (fun j ↦ Multiplicative.ofAdd (w j)) i)) := by
  have hw : (fun j : Fin r ↦ Multiplicative.ofAdd (w j)) =
      ∏ j : Fin r, (Pi.mulSingle j (Multiplicative.ofAdd 1)) ^ (w j) := by
    ext j; rw [Finset.prod_apply, Finset.prod_eq_single j]
    · simp
    · intro j' _ hjj'; simp [Pi.mulSingle_eq_of_ne hjj'.symm]
    · exact fun hj ↦ (hj (Finset.mem_univ j)).elim
  have hmap : ψ (fun j ↦ Multiplicative.ofAdd (w j)) i =
      ∏ j : Fin r, (ψ (Pi.mulSingle j (Multiplicative.ofAdd 1)) i) ^ (w j) := by
    rw [hw, map_prod, Finset.prod_apply]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [map_zpow]; rfl
  simp only [ratLinearOfPiIntHom, LinearMap.coe_mk, AddHom.coe_mk, hmap]
  symm; induction (Finset.univ : Finset (Fin r)) using Finset.cons_induction with
  | empty => simp
  | cons j s _ ih =>
    rw [Finset.prod_cons, Finset.sum_cons, toAdd_mul, Int.cast_add, ih, toAdd_zpow, zsmul_eq_mul,
      Int.cast_mul]; rfl

private lemma pi_int_eq_one_of_pow_eq_one {k m : ℕ} (hm : 0 < m)
    {x : Fin k → Multiplicative ℤ} (hx : x ^ m = 1) : x = 1 := funext fun i ↦ by
  have hadd : (m : ℤ) * Multiplicative.toAdd (x i) = 0 := by
    simpa [toAdd_pow, nsmul_eq_mul] using congrArg Multiplicative.toAdd (congrFun hx i)
  exact Multiplicative.toAdd.injective
    ((mul_eq_zero.mp hadd).resolve_left (Int.natCast_ne_zero.mpr hm.ne'))

private lemma torsionFreeRank_subgroup_le_and_eq_iff {k : ℕ}
    (B : Subgroup (Fin k → Multiplicative ℤ)) :
    ∃ r : ℕ, Nonempty (B ≃* (Fin r → Multiplicative ℤ)) ∧ r ≤ k ∧ (r = k ↔ B.FiniteIndex) := by
  have : IsPolycyclic (Fin k → Multiplicative ℤ) := isPolycyclic_pi_multiplicative_int k
  have : IsPolycyclic B := IsPolycyclic.subgroup B
  have : Group.FG B := IsPolycyclic.fg
  obtain ⟨T, _, _, ⟨eB⟩⟩ := exists_mulEquiv_pi_int_prod_finite B
  set r : ℕ := mulTorsionFreeRank B
  have hT_sub : Subsingleton T := (subsingleton_iff_forall_eq 1).mpr fun t ↦ by
    let b : B := eB.symm (1, t)
    have hbm' : b ^ Nat.card T = 1 := eB.injective (by
      rw [map_pow, eB.apply_symm_apply, Prod.pow_mk, one_pow, pow_card_eq_one', map_one]; rfl)
    have hb1 : b = 1 := Subtype.ext (pi_int_eq_one_of_pow_eq_one Nat.card_pos
      (by simpa using congrArg Subtype.val hbm'))
    have hpair : (1, t) = ((1 : Fin r → Multiplicative ℤ), (1 : T)) := by
      calc (1, t) = eB b := (eB.apply_symm_apply (1, t)).symm
        _ = (1, 1) := by rw [hb1, map_one]; rfl
    exact (Prod.mk.inj hpair).2
  let eB' : B ≃* (Fin r → Multiplicative ℤ) := eB.trans
    { toFun := Prod.fst, invFun := fun f ↦ (f, 1),
      left_inv := fun ⟨f, t⟩ ↦ Prod.ext rfl (Subsingleton.elim 1 t),
      right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }
  let ι : (Fin r → Multiplicative ℤ) →* (Fin k → Multiplicative ℤ) :=
    B.subtype.comp eB'.symm.toMonoidHom
  let L := ratLinearOfPiIntHom ι
  have hL_inj : Injective L := LinearMap.ker_eq_bot.mp <| eq_bot_iff.mpr fun v hv ↦ by
    rw [LinearMap.mem_ker] at hv
    obtain ⟨d, w, hd_pos, hw_eq⟩ := clearDenoms v
    have hLw : L (fun j ↦ (w j : ℚ)) = 0 := by
      rw [show (fun j ↦ (w j : ℚ)) = (d : ℚ) • v from funext hw_eq, map_smul, hv, smul_zero]
    have hι0 : ι (fun j ↦ Multiplicative.ofAdd (w j)) = 1 := funext fun i ↦
      Multiplicative.toAdd.injective
        (Int.cast_eq_zero.mp ((ratLinearOfPiIntHom_int ι w i).symm.trans (congrFun hLw i)))
    have hw0 : (fun j ↦ Multiplicative.ofAdd (w j)) = 1 :=
      eB'.symm.injective (B.subtype_injective (hι0.trans (map_one ι).symm))
    ext j
    have hwj : (w j : ℚ) = 0 := by
      simpa using congrArg (fun x : Multiplicative ℤ ↦ Int.cast (R := ℚ) (Multiplicative.toAdd x))
        (congrFun hw0 j)
    exact (mul_eq_zero.mp (hw_eq j ▸ hwj)).resolve_left (Nat.cast_ne_zero.mpr hd_pos.ne')
  refine ⟨r, ⟨eB'⟩, by simpa [Module.finrank_fin_fun] using
    LinearMap.finrank_le_finrank_of_injective hL_inj, ⟨fun hrk ↦ ?_, fun hFI ↦ ?_⟩⟩
  · have hsurj : Surjective L :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hrk])).mp hL_inj
    have : Group.FG (Fin k → Multiplicative ℤ) := IsPolycyclic.fg
    have : Group.FG ((Fin k → Multiplicative ℤ) ⧸ B) :=
      Group.fg_of_surjective (QuotientGroup.mk'_surjective B)
    have : Finite ((Fin k → Multiplicative ℤ) ⧸ B) := (finite_iff_mulTorsionFreeRank_eq_zero _).mpr
      <| PaperLib.AddCommGroup.torsionFreeRank_eq_zero_of_isAddTorsion fun a ↦ by
        obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective B (Additive.toMul a)
        obtain ⟨v, hv⟩ := hsurj (fun i ↦ Int.cast (Multiplicative.toAdd (x i)))
        obtain ⟨d, w, hd_pos, hw_eq⟩ := clearDenoms v
        have hxd : x ^ d = ι (fun j ↦ Multiplicative.ofAdd (w j)) := funext fun i ↦ by
          have hi := ratLinearOfPiIntHom_int ι w i
          rw [show (fun j ↦ (w j : ℚ)) = (d : ℚ) • v from funext hw_eq, map_smul, hv] at hi
          have hcast : Int.cast (R := ℚ) (Multiplicative.toAdd (x i ^ d)) =
              Int.cast (R := ℚ) (Multiplicative.toAdd (ι (fun j ↦ Multiplicative.ofAdd (w j)) i)) :=
            by rw [toAdd_pow, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]; exact hi
          exact Multiplicative.toAdd.injective (Int.cast_injective hcast)
        refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨d, hd_pos, Additive.toMul.injective ?_⟩
        rw [toMul_nsmul, toMul_zero, ← hx, ← map_pow]
        exact (QuotientGroup.eq_one_iff (x ^ d)).mpr (hxd ▸ (eB'.symm _).property)
    exact Subgroup.finiteIndex_of_finite_quotient
  · have : B.FiniteIndex := hFI
    have : Finite ((Fin k → Multiplicative ℤ) ⧸ B.subtype.range) := by
      rw [Subgroup.range_subtype]; exact Subgroup.finite_quotient_of_finiteIndex
    simpa [r] using mulTorsionFreeRank_eq_of_injective_of_finite_quotient B.subtype
      B.subtype_injective

/-- A group is finitely generated and virtually abelian if and only if it is finitely generated and
virtually abelian of rank $k$ for some $k \in \mathbb{N}$. -/
theorem isFGVirtuallyAbelian_iff_exists_rank (G : Type*) [Group G] :
    IsFGVirtuallyAbelian G ↔ ∃ k : ℕ, IsFGVirtuallyAbelianOfRank G k := by
  refine ⟨fun ⟨hfg, ⟨B, hB_fi, hB_comm⟩⟩ ↦ ?_, fun ⟨k, A, hA_fi, ⟨eA⟩⟩ ↦ ?_⟩
  · have : Group.FG G := hfg
    have : B.FiniteIndex := hB_fi
    have : Group.FG B := (fg_iff_fg_of_finiteIndex B).mp hfg
    let instComm : CommGroup B := { (inferInstance : Group B) with mul_comm :=
        hB_comm.is_comm.comm }
    obtain ⟨T, _, _, ⟨eB⟩⟩ := @exists_mulEquiv_pi_int_prod_finite B instComm inferInstance
    let r := @mulTorsionFreeRank B instComm
    let π₂ : B →* T := (MonoidHom.snd (Fin r → Multiplicative ℤ) T).comp eB.toMonoidHom
    let A₀ : Subgroup B := π₂.ker
    let e₀ : A₀ ≃* (Fin r → Multiplicative ℤ) :=
      { toFun := fun a ↦ (eB a.val).1
        invFun := fun f ↦ ⟨eB.symm (f, 1), MonoidHom.mem_ker.mpr (by simp [π₂])⟩
        left_inv := fun a ↦ Subtype.ext <| eB.injective <| Prod.ext (by simp) <| by
          have ha : (eB a.val).2 = 1 := MonoidHom.mem_ker.mp a.property
          simp [ha]
        right_inv := fun _ ↦ by simp, map_mul' := fun _ _ ↦ by simp }
    exact ⟨r, A₀.map B.subtype, PaperLib.Subgroup.finiteIndex_map_subtype B A₀,
      ⟨(Subgroup.equivMapOfInjective A₀ B.subtype B.subtype_injective).symm.trans e₀⟩⟩
  · have : A.FiniteIndex := hA_fi
    have : IsPolycyclic (Fin k → Multiplicative ℤ) := isPolycyclic_pi_multiplicative_int k
    have : IsPolycyclic A := (isPolycyclic_congr eA).mpr inferInstance
    have : Group.FG A := IsPolycyclic.fg
    exact ⟨(fg_iff_fg_of_finiteIndex A).mpr inferInstance,
      ⟨⟨A, hA_fi, ⟨⟨fun a b ↦ eA.injective (by rw [map_mul, map_mul, mul_comm])⟩⟩⟩⟩⟩

/-- Every subgroup $H \le G$ of a group $G$ with `IsFGVirtuallyAbelianOfRank G k` satisfies
`IsFGVirtuallyAbelianOfRank H r` for some $r \le k$, with $r = k$ iff $H$ has finite index. -/
theorem IsFGVirtuallyAbelianOfRank.subgroup_le {G : Type*} [Group G] {k : ℕ}
    (hG : IsFGVirtuallyAbelianOfRank G k) (H : Subgroup G) :
    ∃ r : ℕ, IsFGVirtuallyAbelianOfRank H r ∧ r ≤ k ∧ (r = k ↔ H.FiniteIndex) := by
  obtain ⟨A, hA_fi, ⟨eA⟩⟩ := hG
  have : A.FiniteIndex := hA_fi
  let AH : Subgroup H := A.subgroupOf H
  let HA : Subgroup A := H.subgroupOf A
  let B : Subgroup (Fin k → Multiplicative ℤ) := HA.map eA.toMonoidHom
  obtain ⟨r, ⟨eB⟩, hr_le, hr_eq_iff⟩ := torsionFreeRank_subgroup_le_and_eq_iff B
  let eAH_B : AH ≃* B :=
    (A.subgroupOfSymmMulEquiv H).trans (HA.equivMapOfInjective eA.toMonoidHom eA.injective)
  have hB_fi_iff : B.FiniteIndex ↔ H.FiniteIndex := by
    have hHA_B : HA.FiniteIndex ↔ B.FiniteIndex :=
      ⟨fun h ↦ @Subgroup.FiniteIndex.map_of_surjective _ _ _ _ HA eA.toMonoidHom h eA.surjective,
        fun h ↦ by
          have hpre : (B.comap eA.toMonoidHom).FiniteIndex := inferInstance
          rwa [Subgroup.comap_map_eq_self_of_injective eA.injective] at hpre⟩
    rw [← hHA_B]
    refine ⟨fun hHA ↦ ?_, fun hH ↦ inferInstance⟩
    have : (H ⊓ A).FiniteIndex := by
      rw [show H ⊓ A = HA.map A.subtype by ext x; simp [HA]]
      exact PaperLib.Subgroup.finiteIndex_map_subtype A HA
    exact Subgroup.finiteIndex_of_le (inf_le_left : H ⊓ A ≤ H)
  exact ⟨r, ⟨AH, inferInstance, ⟨eAH_B.trans eB⟩⟩, hr_le, hr_eq_iff.trans hB_fi_iff⟩

/-- Uniqueness of rank for finitely generated virtually abelian groups. -/
theorem IsFGVirtuallyAbelianOfRank.unique {G : Type*} [Group G] {k₁ k₂ : ℕ}
    (h₁ : IsFGVirtuallyAbelianOfRank G k₁) (h₂ : IsFGVirtuallyAbelianOfRank G k₂) : k₁ = k₂ := by
  obtain ⟨A₁, hA₁_fi, ⟨e₁⟩⟩ := h₁
  have : A₁.FiniteIndex := hA₁_fi
  obtain ⟨r, ⟨B, hB_fi, ⟨eB⟩⟩, _, hr_iff⟩ := h₂.subgroup_le A₁
  obtain rfl : r = k₂ := hr_iff.mpr hA₁_fi
  let B' : Subgroup (Fin k₁ → Multiplicative ℤ) := B.map e₁.toMonoidHom
  have hB'_fi : B'.FiniteIndex :=
    @Subgroup.FiniteIndex.map_of_surjective _ _ _ _ B e₁.toMonoidHom hB_fi e₁.surjective
  obtain ⟨s, ⟨eB'⟩, _, hs_iff⟩ := torsionFreeRank_subgroup_le_and_eq_iff B'
  obtain rfl : s = k₁ := hs_iff.mpr hB'_fi
  simpa using (mulTorsionFreeRank_congr
    (eB.symm.trans ((B.equivMapOfInjective e₁.toMonoidHom e₁.injective).trans eB'))).symm

/-- Transporting `IsFGVirtuallyAbelianOfRank` along a multiplicative equivalence. -/
theorem IsFGVirtuallyAbelianOfRank.of_mulEquiv {G H : Type*} [Group G] [Group H] {k : ℕ}
    (e : G ≃* H) (hG : IsFGVirtuallyAbelianOfRank G k) : IsFGVirtuallyAbelianOfRank H k := by
  obtain ⟨A, hA_fi, ⟨eA⟩⟩ := hG; have : A.FiniteIndex := hA_fi
  exact ⟨A.map e.toMonoidHom, Subgroup.FiniteIndex.map_of_surjective A e.surjective,
    ⟨(A.equivMapOfInjective e.toMonoidHom e.injective).symm.trans eA⟩⟩

/-- Isomorphism invariance of `IsFGVirtuallyAbelianOfRank`. -/
theorem isFGVirtuallyAbelianOfRank_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) (k : ℕ) :
    IsFGVirtuallyAbelianOfRank G k ↔ IsFGVirtuallyAbelianOfRank H k :=
  ⟨fun h ↦ h.of_mulEquiv e, fun h ↦ h.of_mulEquiv e.symm⟩

/-- Finite-index subgroup invariance of `IsFGVirtuallyAbelianOfRank`. -/
theorem isFGVirtuallyAbelianOfRank_iff_of_finiteIndex {G : Type*} [Group G] (H : Subgroup G)
    [H.FiniteIndex] (k : ℕ) : IsFGVirtuallyAbelianOfRank G k ↔ IsFGVirtuallyAbelianOfRank H k := by
  refine ⟨fun hG ↦ ?_, fun ⟨A, hA_fi, ⟨eA⟩⟩ ↦ ?_⟩
  · obtain ⟨r, hr, _, hr_iff⟩ := hG.subgroup_le H; rwa [hr_iff.mpr ‹H.FiniteIndex›] at hr
  · have : A.FiniteIndex := hA_fi
    exact ⟨A.map H.subtype, PaperLib.Subgroup.finiteIndex_map_subtype H A,
      ⟨(A.equivMapOfInjective H.subtype H.subtype_injective).symm.trans eA⟩⟩

/-- Finite normal quotient invariance of `IsFGVirtuallyAbelianOfRank`. -/
theorem isFGVirtuallyAbelianOfRank_quotient_iff_of_finite {G : Type*} [Group G]
    (F : Subgroup G) [F.Normal] [Finite F] (k : ℕ) :
    IsFGVirtuallyAbelianOfRank (G ⧸ F) k ↔ IsFGVirtuallyAbelianOfRank G k := by
  let π := QuotientGroup.mk' F
  have hπ : Surjective π := QuotientGroup.mk'_surjective F
  refine ⟨fun ⟨AQ, hAQ_fi, ⟨eAQ⟩⟩ ↦ ?_, fun ⟨A, hA_fi, ⟨eA⟩⟩ ↦ ?_⟩
  · have : AQ.FiniteIndex := hAQ_fi
    let B : Subgroup G := AQ.comap π
    have : B.FiniteIndex := inferInstance
    let FB : Subgroup B := F.subgroupOf B
    have : FB.Normal := Subgroup.normal_subgroupOf
    have : Finite FB := Finite.of_injective (fun x : FB ↦ (⟨x.val.val, x.property⟩ : F))
      fun x y h ↦ Subtype.ext (Subtype.ext (congrArg (fun u : F ↦ (u : G)) h))
    let ψ : B →* AQ :=
      { toFun := fun b ↦ ⟨π b.val, b.property⟩
        map_one' := Subtype.ext (map_one π)
        map_mul' := fun x y ↦ Subtype.ext (map_mul π x.val y.val) }
    have hψ_surj : Surjective ψ := fun y ↦ by
      obtain ⟨g, hg⟩ := hπ y.val
      exact ⟨⟨g, by change π g ∈ AQ; rw [hg]; exact y.property⟩, Subtype.ext hg⟩
    have hker : ψ.ker = FB := by
      ext b; simp [ψ, FB, MonoidHom.mem_ker, Subgroup.mem_subgroupOf, π, QuotientGroup.eq_one_iff]
    have : IsPolycyclic (Fin k → Multiplicative ℤ) := isPolycyclic_pi_multiplicative_int k
    have : IsPolycyclic AQ := (isPolycyclic_congr eAQ).mpr inferInstance
    have : Group.FG AQ := IsPolycyclic.fg
    have : Group.FG B := by
      obtain ⟨SA, hSA_cl, hSA_fin⟩ := Group.fg_iff.mp ‹Group.FG AQ›
      choose sec hsec using hψ_surj
      refine Group.fg_iff.mpr ⟨(sec '' SA) ∪ (FB : Set B), top_unique fun b _ ↦ ?_,
        (hSA_fin.image sec).union (Set.toFinite (FB : Set B))⟩
      have hex : ∃ c ∈ Subgroup.closure (sec '' SA), ψ c = ψ b :=
        Subgroup.closure_induction
          (p := fun y _ ↦ ∃ c ∈ Subgroup.closure (sec '' SA), ψ c = y)
          (fun y hy ↦ ⟨sec y, Subgroup.subset_closure ⟨y, hy, rfl⟩, hsec y⟩)
          ⟨1, one_mem _, map_one ψ⟩
          (fun _ _ _ _ ⟨c₁, hc₁, h₁⟩ ⟨c₂, hc₂, h₂⟩ ↦
            ⟨c₁ * c₂, mul_mem hc₁ hc₂, by rw [map_mul, h₁, h₂]⟩)
          (fun _ _ ⟨c, hc, h₁⟩ ↦ ⟨c⁻¹, inv_mem hc, by rw [map_inv, h₁]⟩)
          (hSA_cl.symm ▸ Subgroup.mem_top (ψ b))
      obtain ⟨c, hc, hψc⟩ := hex
      have hcb : c⁻¹ * b ∈ FB := hker ▸ MonoidHom.mem_ker.mpr
        (by rw [map_mul, map_inv, hψc, inv_mul_cancel])
      simpa [mul_inv_cancel_left] using mul_mem (Subgroup.closure_mono Set.subset_union_left hc)
        (Subgroup.subset_closure (Set.mem_union_right _ hcb))
    have hcomm_le : lowerCentralSeriesOne B 2 ≤ FB := by
      rw [lowerCentralSeriesOne_two_eq_commutator, ← hker, _root_.commutator_def,
        Subgroup.commutator_le]
      rintro b₁ - b₂ -; rw [MonoidHom.mem_ker, map_commutatorElement]
      have hcomm : ψ b₁ * ψ b₂ = ψ b₂ * ψ b₁ :=
        eAQ.injective (by rw [map_mul, map_mul, mul_comm])
      simp [commutatorElement_def, hcomm]
    obtain ⟨A₀, hA₀_fi, ⟨eA₀⟩⟩ :=
      exists_finiteIndex_mulEquiv_pi_int_of_finite_lowerCentralSeriesOne_two
        (Finite.of_injective (Subgroup.inclusion hcomm_le) (Subgroup.inclusion_injective hcomm_le))
    have : A₀.FiniteIndex := hA₀_fi
    let φA : A₀ →* Fin k → Multiplicative ℤ := eAQ.toMonoidHom.comp (ψ.comp A₀.subtype)
    have hφA_inj : Injective φA := (MonoidHom.ker_eq_bot_iff φA).mp <| eq_bot_iff.mpr fun a ha ↦ by
      have haFB : a.val ∈ FB := hker ▸ MonoidHom.mem_ker.mpr
        (eAQ.injective (by simpa [φA] using MonoidHom.mem_ker.mp ha))
      have hpowFB : (⟨a.val, haFB⟩ : FB) ^ Nat.card FB = 1 := pow_card_eq_one'
      have hpowa : a ^ Nat.card FB = 1 :=
        Subtype.ext (Subtype.ext (congrArg (fun u : FB ↦ (u.val : G)) hpowFB))
      exact Subgroup.mem_bot.mpr <| eA₀.injective <| (pi_int_eq_one_of_pow_eq_one Nat.card_pos
        (by rw [← map_pow, hpowa, map_one])).trans (map_one eA₀).symm
    have hφA_fi : φA.range.FiniteIndex := by
      have : (A₀.map ψ).FiniteIndex := Subgroup.FiniteIndex.map_of_surjective A₀ hψ_surj
      rw [show φA.range = (A₀.map ψ).map eAQ.toMonoidHom by
        ext v; simp only [φA, MonoidHom.mem_range, Subgroup.mem_map, MonoidHom.coe_comp,
          Function.comp_apply, Subgroup.coe_subtype, MulEquiv.coe_toMonoidHom]
        exact ⟨fun ⟨a, ha⟩ ↦ ⟨ψ a.val, ⟨a.val, a.property, rfl⟩, ha⟩,
          fun ⟨y, ⟨b, hb, hy⟩, hv⟩ ↦ ⟨⟨b, hb⟩, by rw [hy, hv]⟩⟩]
      exact Subgroup.FiniteIndex.map_of_surjective (A₀.map ψ) eAQ.surjective
    obtain ⟨s, ⟨eRange⟩, _, hs_iff⟩ := torsionFreeRank_subgroup_le_and_eq_iff φA.range
    obtain rfl : s = k := hs_iff.mpr hφA_fi
    exact (isFGVirtuallyAbelianOfRank_iff_of_finiteIndex B s).mpr ⟨A₀, hA₀_fi,
      ⟨(MulEquiv.ofBijective φA.rangeRestrict ⟨fun x y h ↦ hφA_inj (congrArg Subtype.val h),
        φA.rangeRestrict_surjective⟩).trans eRange⟩⟩
  · have : A.FiniteIndex := hA_fi
    let AQ : Subgroup (G ⧸ F) := A.map π
    have hAF_bot : F.subgroupOf A = ⊥ := eq_bot_iff.mpr fun a ha ↦ by
      have hpowF : (⟨a.val, ha⟩ : F) ^ Nat.card F = 1 := pow_card_eq_one'
      have hpowa : a ^ Nat.card F = 1 := Subtype.ext (congrArg (fun u : F ↦ (u : G)) hpowF)
      exact Subgroup.mem_bot.mpr <| eA.injective <| (pi_int_eq_one_of_pow_eq_one Nat.card_pos
        (by rw [← map_pow, hpowa, map_one])).trans (map_one eA).symm
    have hinj : Injective (π.comp A.subtype) := (MonoidHom.ker_eq_bot_iff _).mp <| by
      ext a; simp only [MonoidHom.mem_ker, MonoidHom.coe_comp, Function.comp_apply,
        Subgroup.coe_subtype, π, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      rw [← Subgroup.mem_subgroupOf, hAF_bot]
    exact ⟨AQ, Subgroup.FiniteIndex.map_of_surjective A hπ,
      ⟨((MulEquiv.ofBijective (π.comp A.subtype).rangeRestrict
        ⟨fun x y h ↦ hinj (congrArg Subtype.val h), (π.comp A.subtype).rangeRestrict_surjective⟩)
        |>.trans (MulEquiv.subgroupCongr (by ext q; simp [AQ]))).symm.trans eA⟩⟩

end Group

namespace TopologicalGroup

/-- A topological group $G$ is **almost abelian** (`[Cav23-GHTD, §3]`) if it admits a compact open
normal subgroup $N \trianglelefteq G$ with `Group.IsFGVirtuallyAbelian (G ⧸ N)`. -/
def IsAlmostAbelian (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∃ (N : Subgroup G) (_ : N.Normal), IsCompact (N : Set G) ∧ IsOpen (N : Set G) ∧
    Group.IsFGVirtuallyAbelian (G ⧸ N)

/-- Definitional characterization of `TopologicalGroup.IsAlmostAbelian`. -/
lemma isAlmostAbelian_def (G : Type*) [Group G] [TopologicalSpace G] :
    IsAlmostAbelian G = (∃ (N : Subgroup G) (_ : N.Normal), IsCompact (N : Set G) ∧
      IsOpen (N : Set G) ∧ Group.IsFGVirtuallyAbelian (G ⧸ N)) := rfl

/-- Unfolding equivalence for `TopologicalGroup.IsAlmostAbelian`. -/
@[simp, grind =]
theorem isAlmostAbelian_iff (G : Type*) [Group G] [TopologicalSpace G] :
    IsAlmostAbelian G ↔ ∃ (N : Subgroup G) (_ : N.Normal), IsCompact (N : Set G) ∧
      IsOpen (N : Set G) ∧ Group.IsFGVirtuallyAbelian (G ⧸ N) := Iff.rfl

/-- A topological group $G$ is **almost abelian of rank $k$** if it admits a compact open normal
subgroup $N \trianglelefteq G$ with `Group.IsFGVirtuallyAbelianOfRank (G ⧸ N) k`. -/
def IsAlmostAbelianOfRank (G : Type*) [Group G] [TopologicalSpace G] (k : ℕ) : Prop :=
  ∃ (N : Subgroup G) (_ : N.Normal), IsCompact (N : Set G) ∧ IsOpen (N : Set G) ∧
    Group.IsFGVirtuallyAbelianOfRank (G ⧸ N) k

/-- Definitional characterization of `TopologicalGroup.IsAlmostAbelianOfRank`. -/
lemma isAlmostAbelianOfRank_def (G : Type*) [Group G] [TopologicalSpace G] (k : ℕ) :
    IsAlmostAbelianOfRank G k = (∃ (N : Subgroup G) (_ : N.Normal), IsCompact (N : Set G) ∧
      IsOpen (N : Set G) ∧ Group.IsFGVirtuallyAbelianOfRank (G ⧸ N) k) := rfl

/-- Unfolding equivalence for `TopologicalGroup.IsAlmostAbelianOfRank`. -/
@[simp, grind =]
theorem isAlmostAbelianOfRank_iff (G : Type*) [Group G] [TopologicalSpace G] (k : ℕ) :
    IsAlmostAbelianOfRank G k ↔ ∃ (N : Subgroup G) (_ : N.Normal), IsCompact (N : Set G) ∧
      IsOpen (N : Set G) ∧ Group.IsFGVirtuallyAbelianOfRank (G ⧸ N) k := Iff.rfl

/-- The **almost abelian rank** $\mathrm{rk}(G)$ of a topological group $G$, defaulting to $0$ when
$G$ is not almost abelian. -/
noncomputable def almostAbelianRank (G : Type*) [Group G] [TopologicalSpace G] : ℕ :=
  @dite ℕ (∃ k, IsAlmostAbelianOfRank G k) (Classical.propDecidable _) (fun h ↦ h.choose) fun _ ↦ 0

/-- Definitional characterization of `TopologicalGroup.almostAbelianRank`. -/
lemma almostAbelianRank_def (G : Type*) [Group G] [TopologicalSpace G] :
    almostAbelianRank G = @dite ℕ (∃ k, IsAlmostAbelianOfRank G k)
      (Classical.propDecidable _) (fun h ↦ h.choose) fun _ ↦ 0 := rfl

/-- A topological group is almost abelian iff it is almost abelian of rank $k$ for some $k$. -/
theorem isAlmostAbelian_iff_exists_rank (G : Type*) [Group G] [TopologicalSpace G] :
    IsAlmostAbelian G ↔ ∃ k : ℕ, IsAlmostAbelianOfRank G k := by
  refine ⟨fun ⟨N, hN_norm, hN_comp, hN_open, hQ⟩ ↦ ?_, fun ⟨k, N, hN_norm, hN_comp, hN_open, hQ⟩ ↦
    ⟨N, hN_norm, hN_comp, hN_open, (Group.isFGVirtuallyAbelian_iff_exists_rank _).mpr ⟨k, hQ⟩⟩⟩
  obtain ⟨k, hk⟩ := (Group.isFGVirtuallyAbelian_iff_exists_rank (G ⧸ N)).mp hQ
  exact ⟨k, N, hN_norm, hN_comp, hN_open, hk⟩

private lemma isFGVirtuallyAbelianOfRank_quotient_of_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {M N : Subgroup G} [M.Normal] [N.Normal] (hMN : M ≤ N)
    (hM_open : IsOpen (M : Set G)) (hN_comp : IsCompact (N : Set G)) {k : ℕ} :
    Group.IsFGVirtuallyAbelianOfRank (G ⧸ M) k ↔ Group.IsFGVirtuallyAbelianOfRank (G ⧸ N) k := by
  let K : Subgroup (G ⧸ M) := N.map (QuotientGroup.mk' M)
  have : K.Normal := Subgroup.Normal.map ‹N.Normal› _ (QuotientGroup.mk'_surjective M)
  have : DiscreteTopology (G ⧸ M) := QuotientGroup.discreteTopology hM_open
  have hK_comp : IsCompact (K : Set (G ⧸ M)) :=
    (show (K : Set (G ⧸ M)) = QuotientGroup.mk' M '' (N : Set G) from rfl) ▸
      hN_comp.image QuotientGroup.continuous_mk
  have : Finite K := hK_comp.finite_of_discrete
  rw [← Group.isFGVirtuallyAbelianOfRank_congr
    (QuotientGroup.quotientQuotientEquivQuotient M N hMN) k,
    Group.isFGVirtuallyAbelianOfRank_quotient_iff_of_finite K k]

/-- **Well-definedness of the almost abelian rank**: any two ranks witnessed by compact open normal
subgroups of a topological group coincide. -/
theorem IsAlmostAbelianOfRank.eq_of_t2 {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {k₁ k₂ : ℕ} (h₁ : IsAlmostAbelianOfRank G k₁)
    (h₂ : IsAlmostAbelianOfRank G k₂) : k₁ = k₂ := by
  obtain ⟨N₁, _, hN₁_comp, hN₁_open, hQ₁⟩ := h₁
  obtain ⟨N₂, _, hN₂_comp, hN₂_open, hQ₂⟩ := h₂
  have : (N₁ ⊓ N₂).Normal := Subgroup.normal_inf_normal N₁ N₂
  exact ((isFGVirtuallyAbelianOfRank_quotient_of_le inf_le_left (hN₁_open.inter hN₂_open)
    hN₁_comp).mpr hQ₁).unique
    ((isFGVirtuallyAbelianOfRank_quotient_of_le inf_le_right (hN₁_open.inter hN₂_open)
      hN₂_comp).mpr hQ₂)

/-- Evaluating `TopologicalGroup.almostAbelianRank` on an almost abelian topological group. -/
theorem IsAlmostAbelianOfRank.almostAbelianRank_eq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {k : ℕ} (h : IsAlmostAbelianOfRank G k) :
    almostAbelianRank G = k := by
  have hex : ∃ r, IsAlmostAbelianOfRank G r := ⟨k, h⟩
  rw [almostAbelianRank_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact hex.choose_spec.eq_of_t2 h

/-- Every compact open normal subgroup of an almost abelian group witnesses its exact rank. -/
theorem IsAlmostAbelianOfRank.isFGVirtuallyAbelianOfRank_quotient {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {k : ℕ} (hG : IsAlmostAbelianOfRank G k)
    (N : Subgroup G) [N.Normal] (hN_comp : IsCompact (N : Set G)) (hN_open : IsOpen (N : Set G)) :
    Group.IsFGVirtuallyAbelianOfRank (G ⧸ N) k := by
  obtain ⟨N₀, _, hN₀_comp, hN₀_open, hQ₀⟩ := hG
  have : (N₀ ⊓ N).Normal := Subgroup.normal_inf_normal N₀ N
  exact (isFGVirtuallyAbelianOfRank_quotient_of_le inf_le_right (hN₀_open.inter hN_open) hN_comp).mp
    ((isFGVirtuallyAbelianOfRank_quotient_of_le inf_le_left (hN₀_open.inter hN_open)
      hN₀_comp).mpr hQ₀)

/-- Transporting `IsAlmostAbelianOfRank` along a continuous multiplicative equivalence. -/
theorem IsAlmostAbelianOfRank.of_continuousMulEquiv {G H : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] {k : ℕ} (e : G ≃ₜ* H) (hG : IsAlmostAbelianOfRank G k) :
    IsAlmostAbelianOfRank H k := by
  obtain ⟨N, _, hN_comp, hN_open, hQ⟩ := hG
  let NH : Subgroup H := N.map e.toMonoidHom
  have : NH.Normal := Subgroup.Normal.map ‹N.Normal› e.toMonoidHom e.surjective
  let φ : G →* H ⧸ NH := (QuotientGroup.mk' NH).comp e.toMonoidHom
  have hker : N = φ.ker := by
    ext g; simp only [φ, MonoidHom.mem_ker, MonoidHom.coe_comp, Function.comp_apply,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact ⟨fun hg ↦ ⟨g, hg, rfl⟩, fun ⟨x, hx, hxg⟩ ↦ e.injective hxg ▸ hx⟩
  exact ⟨NH, inferInstance, hN_comp.image e.continuous, e.toHomeomorph.isOpenMap _ hN_open,
    hQ.of_mulEquiv ((QuotientGroup.quotientMulEquivOfEq hker).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ
        ((QuotientGroup.mk'_surjective NH).comp e.surjective)))⟩

/-- Isomorphism invariance of `IsAlmostAbelianOfRank` under `G ≃ₜ* H`. -/
theorem isAlmostAbelianOfRank_congr {G H : Type*} [Group G] [TopologicalSpace G] [Group H]
    [TopologicalSpace H] (e : G ≃ₜ* H) (k : ℕ) :
    IsAlmostAbelianOfRank G k ↔ IsAlmostAbelianOfRank H k :=
  ⟨fun h ↦ h.of_continuousMulEquiv e, fun h ↦ h.of_continuousMulEquiv e.symm⟩

/-- Transporting `IsAlmostAbelian` along a continuous multiplicative equivalence. -/
theorem IsAlmostAbelian.of_continuousMulEquiv {G H : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] (e : G ≃ₜ* H) (hG : IsAlmostAbelian G) : IsAlmostAbelian H :=
  let ⟨k, hk⟩ := (isAlmostAbelian_iff_exists_rank G).mp hG
  (isAlmostAbelian_iff_exists_rank H).mpr ⟨k, hk.of_continuousMulEquiv e⟩

/-- Isomorphism invariance of `IsAlmostAbelian` under `G ≃ₜ* H`. -/
theorem isAlmostAbelian_congr {G H : Type*} [Group G] [TopologicalSpace G] [Group H]
    [TopologicalSpace H] (e : G ≃ₜ* H) : IsAlmostAbelian G ↔ IsAlmostAbelian H :=
  ⟨fun h ↦ h.of_continuousMulEquiv e, fun h ↦ h.of_continuousMulEquiv e.symm⟩

/-- Invariance of `almostAbelianRank` under continuous multiplicative equivalences. -/
theorem almostAbelianRank_congr {G H : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (e : G ≃ₜ* H) : almostAbelianRank G = almostAbelianRank H := by
  by_cases h : ∃ k, IsAlmostAbelianOfRank G k
  · obtain ⟨k, hk⟩ := h
    rw [hk.almostAbelianRank_eq, (hk.of_continuousMulEquiv e).almostAbelianRank_eq]
  · have h' : ¬ ∃ k, IsAlmostAbelianOfRank H k := fun ⟨k, hk⟩ ↦
      h ⟨k, hk.of_continuousMulEquiv e.symm⟩
    simp only [almostAbelianRank, dite_eq_right_of_eq_false (eq_false h),
      dite_eq_right_of_eq_false (eq_false h')]

/-- A continuous surjective homomorphism onto `Fin k → Multiplicative ℤ` with compact kernel
witnesses `IsAlmostAbelianOfRank G k`. -/
theorem isAlmostAbelianOfRank_of_continuous_surjective_pi_int {G : Type*} [Group G]
    [TopologicalSpace G] {k : ℕ} (f : G →* Fin k → Multiplicative ℤ) (hf_cont : Continuous f)
    (hf_surj : Surjective f) (hker : IsCompact (f.ker : Set G)) : IsAlmostAbelianOfRank G k :=
  ⟨f.ker, f.normal_ker, hker, (isOpen_discrete {(1 : Fin k → Multiplicative ℤ)}).preimage hf_cont,
    ⊤, inferInstance, ⟨Subgroup.topEquiv.trans (QuotientGroup.quotientKerEquivOfSurjective f
      hf_surj)⟩⟩

/-- **Surjective integer-power criterion**: a compact open normal subgroup $N \trianglelefteq G$
with $(\mathrm{Fin}\,k \to \mathrm{Multiplicative}\,\mathbb{Z}) \simeq^* G / N$ witnesses
`IsAlmostAbelianOfRank G k`. -/
theorem isAlmostAbelianOfRank_of_surjective_zpow {G : Type*} [Group G] [TopologicalSpace G]
    {k : ℕ} {N : Subgroup G} [N.Normal] (hN_comp : IsCompact (N : Set G))
    (hN_open : IsOpen (N : Set G)) (e : (Fin k → Multiplicative ℤ) ≃* G ⧸ N) :
    IsAlmostAbelianOfRank G k :=
  ⟨N, inferInstance, hN_comp, hN_open, ⊤, inferInstance, ⟨Subgroup.topEquiv.trans e.symm⟩⟩

private lemma exists_open_compact_normal_comm_sup {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (U : Subgroup G) (hU_comp : IsCompact (U : Set G))
    (hU_open : IsOpen (U : Set G)) (hcomm : IsCompact (closure (commutator G : Set G))) :
    ∃ (M : Subgroup G) (_ : M.Normal), U ≤ M ∧ IsCompact (M : Set G) ∧ IsOpen (M : Set G) ∧
      IsMulCommutative (G ⧸ M) := by
  let C : Subgroup G := (commutator G).topologicalClosure
  have hC_comp : IsCompact (C : Set G) :=
    (Subgroup.topologicalClosure_coe (s := commutator G)).symm ▸ hcomm
  let π : G →* TopologicalAbelianization G := QuotientGroup.mk' C
  let K : Subgroup (TopologicalAbelianization G) := U.map π
  let M : Subgroup G := K.comap π
  have : K.Normal := inferInstance
  have : M.Normal := Subgroup.Normal.comap ‹K.Normal› π
  have hM_set : (M : Set G) = (U : Set G) * (C : Set G) := by
    ext g; simp only [M, K, Subgroup.mem_comap, Subgroup.mem_map, SetLike.mem_coe, Set.mem_mul,
      π, QuotientGroup.mk'_apply, QuotientGroup.eq]
    exact ⟨fun ⟨u, hu, hug⟩ ↦ ⟨u, hu, u⁻¹ * g, hug, mul_inv_cancel_left u g⟩,
      fun ⟨u, hu, c, hc, hgc⟩ ↦ ⟨u, hu, by subst hgc; simpa using hc⟩⟩
  have hCM : C ≤ M := fun x hx ↦ by
    change QuotientGroup.mk (s := C) x ∈ K
    rw [(QuotientGroup.eq_one_iff x).mpr hx]; exact one_mem K
  exact ⟨M, inferInstance, fun x hx ↦ ⟨x, hx, rfl⟩, hM_set ▸ hU_comp.mul hC_comp,
    (QuotientGroup.isOpenMap_coe _ hU_open).preimage QuotientGroup.continuous_mk,
    ⟨⟨fun x y ↦ Quotient.inductionOn₂ x y fun a b ↦ Quotient.sound' <|
      QuotientGroup.leftRel_apply.mpr <| hCM <| Subgroup.le_topologicalClosure _ <| by
        rw [show (a * b)⁻¹ * (b * a) = ⁅b⁻¹, a⁻¹⁆ by group]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)⟩⟩⟩

/-- **Dense $k$-generator rank bound**: if $G$ is a topological group with compact commutator
closure $\overline{[G, G]}$, satisfies `IsAlmostAbelianOfRank G r`, and admits a dense
$k$-generated subgroup, then $r \le k$. -/
theorem IsAlmostAbelianOfRank.le_of_dense_closure_fin {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {r k : ℕ}
    (hcomm : IsCompact (closure (commutator G : Set G)))
    (hr : IsAlmostAbelianOfRank G r) (v : Fin k → G)
    (hdense : Dense (Subgroup.closure (Set.range v) : Set G)) : r ≤ k := by
  obtain ⟨N, _, hN_comp, hN_open, hQ⟩ := hr
  obtain ⟨M, _, hNM, hM_comp, hM_open, hM_comm⟩ :=
    exists_open_compact_normal_comm_sup N hN_comp hN_open hcomm
  have hQM_rank : Group.IsFGVirtuallyAbelianOfRank (G ⧸ M) r :=
    (isFGVirtuallyAbelianOfRank_quotient_of_le hNM hN_open hM_comp).mp hQ
  let instCommQM : CommGroup (G ⧸ M) :=
    { (inferInstance : Group (G ⧸ M)) with mul_comm := hM_comm.is_comm.comm }
  have : DiscreteTopology (G ⧸ M) := QuotientGroup.discreteTopology hM_open
  let πM := QuotientGroup.mk' M
  have hmap_top : (Subgroup.closure (Set.range v)).map πM = ⊤ := eq_top_iff.mpr fun q _ ↦ by
    obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective M q
    obtain ⟨x, hx_pre, hx_cl⟩ := hdense.inter_open_nonempty (πM ⁻¹' {q})
      ((isOpen_discrete {q}).preimage QuotientGroup.continuous_mk) ⟨g, hg⟩
    exact ⟨x, hx_cl, hx_pre⟩
  let Φ : (Fin k → Multiplicative ℤ) →* G ⧸ M :=
    { toFun := fun f ↦ ∏ i : Fin k, πM (v i) ^ Multiplicative.toAdd (f i), map_one' := by simp,
      map_mul' := fun _ _ ↦ by simp only [Pi.mul_apply, toAdd_mul, zpow_add,
        Finset.prod_mul_distrib] }
  have hΦ_surj : Surjective Φ := fun q ↦ by
    refine Subgroup.closure_induction
      (fun y ⟨i, hi⟩ ↦ ⟨Pi.mulSingle i (Multiplicative.ofAdd 1), ?_⟩) ⟨1, map_one Φ⟩
      (fun _ _ _ _ ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ ↦ ⟨f₁ * f₂, by rw [map_mul, hf₁, hf₂]⟩)
      (fun _ _ ⟨f, hf⟩ ↦ ⟨f⁻¹, by rw [map_inv, hf]⟩)
      (by rw [Set.range_comp, ← MonoidHom.map_closure, hmap_top]; trivial :
        q ∈ Subgroup.closure (Set.range (πM ∘ v)))
    simp only [Φ, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [Finset.prod_eq_single i]
    · simpa using hi
    · intro j _ hji; simp [Pi.mulSingle_eq_of_ne hji]
    · exact fun hi' ↦ (hi' (Finset.mem_univ i)).elim
  obtain ⟨AQ, hAQ_fi, ⟨eAQ⟩⟩ := hQM_rank
  have : AQ.FiniteIndex := hAQ_fi
  let K : Subgroup (Fin k → Multiplicative ℤ) := AQ.comap Φ
  obtain ⟨s, ⟨eK⟩, _, hs_iff⟩ := Group.torsionFreeRank_subgroup_le_and_eq_iff K
  obtain rfl : s = k := hs_iff.mpr inferInstance
  let ψ : K →* Fin r → Multiplicative ℤ := eAQ.toMonoidHom.comp
    { toFun := fun x ↦ ⟨Φ x.val, x.property⟩, map_one' := Subtype.ext (map_one Φ),
      map_mul' := fun x y ↦ Subtype.ext (map_mul Φ x.val y.val) }
  have hψ_surj : Surjective ψ := fun w ↦ by
    obtain ⟨x, hx⟩ := hΦ_surj (eAQ.symm w).val
    exact ⟨⟨x, by change Φ x ∈ AQ; rw [hx]; exact (eAQ.symm w).property⟩, by simp [ψ, hx]⟩
  have hψ'_surj : Surjective (ψ.comp eK.symm.toMonoidHom) := hψ_surj.comp eK.symm.surjective
  have hL_surj : Surjective (Group.ratLinearOfPiIntHom (ψ.comp eK.symm.toMonoidHom)) := fun u ↦ by
    obtain ⟨d, w_u, hd_pos, hw_u⟩ := Group.clearDenoms u
    obtain ⟨f, hf⟩ := hψ'_surj (fun i ↦ Multiplicative.ofAdd (w_u i))
    refine ⟨(d : ℚ)⁻¹ • fun j : Fin s ↦ Int.cast (Multiplicative.toAdd (f j)), funext fun i ↦ ?_⟩
    have hLi := Group.ratLinearOfPiIntHom_int (ψ.comp eK.symm.toMonoidHom)
      (fun j ↦ Multiplicative.toAdd (f j)) i
    have hof : (fun j ↦ Multiplicative.ofAdd (Multiplicative.toAdd (f j))) = f := rfl
    rw [map_smul, Pi.smul_apply, smul_eq_mul, hLi, hof, hf, toAdd_ofAdd]
    change (d : ℚ)⁻¹ * (w_u i : ℚ) = u i
    rw [hw_u i, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hd_pos.ne')]
  simpa [Module.finrank_fin_fun] using LinearMap.finrank_le_finrank_of_surjective hL_surj

/-- **Closed-subgroup rank monotonicity and cocompactness characterization**: every closed subgroup
$H \le G$ of an almost abelian group $G$ of rank $k$ is almost abelian of some rank $r \le k$, with
$H$ cocompact in $G$ if and only if $r = k$. -/
theorem IsAlmostAbelianOfRank.exists_rank_of_isClosed {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {k : ℕ} (hG : IsAlmostAbelianOfRank G k) {H : Subgroup G}
    (hH_closed : IsClosed (H : Set G)) :
    ∃ r : ℕ, IsAlmostAbelianOfRank H r ∧ r ≤ k ∧ (H.IsCocompact ↔ r = k) := by
  obtain ⟨N, _, hN_comp, hN_open, hQ⟩ := hG
  let NH : Subgroup H := N.subgroupOf H
  have : NH.Normal := Subgroup.normal_subgroupOf
  let π := QuotientGroup.mk' N
  let φ : H →* G ⧸ N := π.comp H.subtype
  have hker : φ.ker = NH := by
    ext x; simp [φ, NH, MonoidHom.mem_ker, Subgroup.mem_subgroupOf, π, QuotientGroup.eq_one_iff]
  let eQH : H ⧸ NH ≃* H.map π := (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    ((QuotientGroup.quotientKerEquivRange φ).trans (MulEquiv.subgroupCongr (by ext q; simp [φ])))
  obtain ⟨r, hr_map, hr_le, hr_fi_iff⟩ := hQ.subgroup_le (H.map π)
  refine ⟨r, ⟨NH, inferInstance, hH_closed.isClosedEmbedding_subtypeVal.isCompact_preimage hN_comp,
    hN_open.preimage continuous_subtypeVal, hr_map.of_mulEquiv eQH.symm⟩, hr_le, ?_⟩
  rw [hr_fi_iff]
  let HN : Subgroup G := (H.map π).comap π
  have hH_le_HN : H ≤ HN := fun x hx ↦ ⟨x, hx, rfl⟩
  have hN_le_HN : N ≤ HN := fun x hx ↦ by
    change QuotientGroup.mk (s := N) x ∈ H.map π
    rw [(QuotientGroup.eq_one_iff x).mpr hx]; exact one_mem _
  have hHN_open : IsOpen (HN : Set G) := isOpen_iff_mem_nhds.mpr fun g hg ↦
    Filter.mem_of_superset
      ((Homeomorph.mulLeft g).isOpenMap _ hN_open |>.mem_nhds ⟨1, N.one_mem, mul_one g⟩)
      (by rintro _ ⟨n, hn, rfl⟩; exact mul_mem hg (hN_le_HN hn))
  have : DiscreteTopology (G ⧸ HN) := QuotientGroup.discreteTopology hHN_open
  have hHN_set : (HN : Set G) = (N : Set G) * (H : Set G) := by
    ext g; simp only [HN, Subgroup.mem_comap, Subgroup.mem_map, SetLike.mem_coe, Set.mem_mul, π,
      QuotientGroup.mk'_apply, QuotientGroup.eq]
    refine ⟨fun ⟨h, hh, hhg⟩ ↦ ⟨g * h⁻¹, by simpa [mul_assoc] using ‹N.Normal›.conj_mem _ hhg h,
      h, hh, inv_mul_cancel_right g h⟩, fun ⟨n, hn, h, hh, hnh⟩ ↦ ⟨h, hh, ?_⟩⟩
    subst hnh; simpa [mul_assoc] using ‹N.Normal›.conj_mem _ hn h⁻¹
  refine ⟨fun hH_co ↦ ?_, fun hfi ↦ ?_⟩
  · have : CompactSpace (G ⧸ HN) := (hH_co.mono hH_le_HN).compactSpace_quotient
    have : Finite (G ⧸ HN) := Set.finite_univ_iff.mp isCompact_univ.finite_of_discrete
    have : HN.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    rw [← Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N) (H.map π)]
    exact Subgroup.FiniteIndex.map_of_surjective HN (QuotientGroup.mk'_surjective N)
  · have : (H.map π).FiniteIndex := hfi
    have : Finite (G ⧸ HN) := Subgroup.finite_quotient_of_finiteIndex
    choose sec hsec using (QuotientGroup.mk_surjective (s := HN))
    refine Subgroup.IsCocompact.of_isCompact_mul_eq_univ
      ((Set.finite_range sec).isCompact.mul hN_comp) ?_
    rw [mul_assoc, ← hHN_set]
    ext g; simp only [Set.mem_univ, iff_true, Set.mem_mul]
    exact ⟨sec (QuotientGroup.mk (s := HN) g), ⟨_, rfl⟩,
      (sec (QuotientGroup.mk (s := HN) g))⁻¹ * g, QuotientGroup.eq.mp (hsec _),
      mul_inv_cancel_left _ g⟩

/-- Closed subgroups of almost abelian topological groups are almost abelian. -/
theorem IsAlmostAbelian.of_isClosed {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (hG : IsAlmostAbelian G) {H : Subgroup G}
    (hH_closed : IsClosed (H : Set G)) : IsAlmostAbelian H :=
  let ⟨_, hk⟩ := (isAlmostAbelian_iff_exists_rank G).mp hG
  let ⟨r, hr, _, _⟩ := hk.exists_rank_of_isClosed hH_closed
  (isAlmostAbelian_iff_exists_rank H).mpr ⟨r, hr⟩

/-- **Compact commutator closure criterion**: every locally compact, Hausdorff, totally
disconnected, compactly generated group $G$ whose commutator subgroup has compact closure
$\overline{[G, G]}$ is almost abelian. -/
theorem isAlmostAbelian_of_isCompact_closure_commutator {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (hcg : IsCompactlyGenerated G) (hcomm : IsCompact (closure (commutator G : Set G))) :
    IsAlmostAbelian G := by
  obtain ⟨U, hU_comp, _⟩ :=
    exists_compact_openSubgroup_subset_of_totallyDisconnectedSpace (G := G) Filter.univ_mem
  obtain ⟨N, _, _, hN_comp, hN_open, _⟩ := exists_open_compact_normal_comm_sup U.toSubgroup
    (isCompact_iff_compactSpace.mpr hU_comp) U.isOpen hcomm
  have : DiscreteTopology (G ⧸ N) := QuotientGroup.discreteTopology hN_open
  exact ⟨N, inferInstance, hN_comp, hN_open,
    (isCompactlyGenerated_iff_fg_of_discreteTopology (G ⧸ N)).mp
      (hcg.of_surjective QuotientGroup.continuous_mk (QuotientGroup.mk'_surjective N)),
    ⟨⟨⊤, inferInstance, inferInstance⟩⟩⟩

end TopologicalGroup

/-! ### Commensurated & Almost Commensurated Subgroups, Abelian Rank, Counterexample & Repairs -/

namespace Subgroup

/-- A subgroup $H \le G$ is **commensurated** in $G$ if $H$ and $g H g^{-1}$ are commensurable for
every $g \in G$. -/
def IsCommensurated {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  ∀ g : G, Commensurable H (MulAut.conj g • H)

/-- Definitional characterization of `Subgroup.IsCommensurated`. -/
lemma isCommensurated_def {G : Type*} [Group G] (H : Subgroup G) :
    H.IsCommensurated = ∀ g : G, Commensurable H (MulAut.conj g • H) := rfl

/-- Unfolding equivalence for `Subgroup.IsCommensurated`. -/
@[simp, grind =]
theorem isCommensurated_iff {G : Type*} [Group G] (H : Subgroup G) :
    H.IsCommensurated ↔ ∀ g : G, Commensurable H (MulAut.conj g • H) := Iff.rfl

/-- Every normal subgroup is commensurated. -/
theorem IsCommensurated.of_normal {G : Type*} [Group G] (H : Subgroup G) [H.Normal] :
    H.IsCommensurated := fun g ↦ by
  rw [show MulAut.conj g • H = H by
    ext x; simp only [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def,
      MulAut.conj_inv_apply]
    exact ⟨fun hx ↦ by simpa [mul_assoc] using ‹H.Normal›.conj_mem _ hx g,
      fun hx ↦ by simpa [mul_assoc] using ‹H.Normal›.conj_mem _ hx g⁻¹⟩]

/-- **Generator criterion for abstract commensuration**: if $S \subseteq G$ generates $G$ and $H$
is commensurable with $s H s^{-1}$ for every $s \in S$, then $H$ is commensurated in $G$. -/
theorem isCommensurated_of_closure_eq_top {G : Type*} [Group G] {H : Subgroup G} {S : Set G}
    (hS : Subgroup.closure S = ⊤) (hgen : ∀ s ∈ S, Commensurable H (MulAut.conj s • H)) :
    H.IsCommensurated := by
  have htop : Commensurable.commensurator H = ⊤ :=
    top_unique (hS ▸ (Subgroup.closure_le (Commensurable.commensurator H)).mpr fun s hs ↦
      (Commensurable.commensurator_mem_iff H s).mpr (hgen s hs).symm)
  exact fun g ↦ ((Commensurable.commensurator_mem_iff H g).mp (htop.symm ▸ Subgroup.mem_top g)).symm

/-- A subgroup $H \le G$ of a topological group $G$ is **almost commensurated** if $H$ is closed
and $H \cap g H g^{-1}$ is cocompact in both $H$ and $g H g^{-1}$ for every $g \in G$. -/
def IsAlmostCommensurated {G : Type*} [Group G] [TopologicalSpace G] (H : Subgroup G) : Prop :=
  IsClosed (H : Set G) ∧ ∀ g : G,
    ((H ⊓ (MulAut.conj g • H)).subgroupOf H).IsCocompact ∧
      ((H ⊓ (MulAut.conj g • H)).subgroupOf (MulAut.conj g • H)).IsCocompact

/-- Definitional characterization of `Subgroup.IsAlmostCommensurated`. -/
lemma isAlmostCommensurated_def {G : Type*} [Group G] [TopologicalSpace G] (H : Subgroup G) :
    H.IsAlmostCommensurated = (IsClosed (H : Set G) ∧ ∀ g : G,
      ((H ⊓ (MulAut.conj g • H)).subgroupOf H).IsCocompact ∧
        ((H ⊓ (MulAut.conj g • H)).subgroupOf (MulAut.conj g • H)).IsCocompact) := rfl

/-- Unfolding equivalence for `Subgroup.IsAlmostCommensurated`. -/
@[simp, grind =]
theorem isAlmostCommensurated_iff {G : Type*} [Group G] [TopologicalSpace G] (H : Subgroup G) :
    H.IsAlmostCommensurated ↔ IsClosed (H : Set G) ∧ ∀ g : G,
      ((H ⊓ (MulAut.conj g • H)).subgroupOf H).IsCocompact ∧
        ((H ⊓ (MulAut.conj g • H)).subgroupOf (MulAut.conj g • H)).IsCocompact := Iff.rfl

/-- Every closed commensurated subgroup of a topological group is almost commensurated. -/
theorem IsCommensurated.isAlmostCommensurated {G : Type*} [Group G] [TopologicalSpace G]
    {H : Subgroup G} (hclosed : IsClosed (H : Set G)) (hcomm : H.IsCommensurated) :
    H.IsAlmostCommensurated := ⟨hclosed, fun g ↦ by
  obtain ⟨h1, h2⟩ := hcomm g
  have hfi1 : ((H ⊓ (MulAut.conj g • H)).subgroupOf H).FiniteIndex := by
    have : (MulAut.conj g • H).IsFiniteRelIndex H := h2
    rw [show (H ⊓ (MulAut.conj g • H)).subgroupOf H = (MulAut.conj g • H).subgroupOf H by
      ext x; simp [Subgroup.mem_subgroupOf]]; exact inferInstance
  have hfi2 : ((H ⊓ (MulAut.conj g • H)).subgroupOf (MulAut.conj g • H)).FiniteIndex := by
    have : H.IsFiniteRelIndex (MulAut.conj g • H) := h1
    rw [show (H ⊓ (MulAut.conj g • H)).subgroupOf (MulAut.conj g • H) =
      H.subgroupOf (MulAut.conj g • H) by ext x; simp [Subgroup.mem_subgroupOf]]
    exact inferInstance
  have : Finite (H ⧸ (H ⊓ (MulAut.conj g • H)).subgroupOf H) :=
    Subgroup.finite_quotient_of_finiteIndex
  have : Finite (↥(MulAut.conj g • H) ⧸
      (H ⊓ (MulAut.conj g • H)).subgroupOf (MulAut.conj g • H)) :=
    Subgroup.finite_quotient_of_finiteIndex
  exact ⟨⟨Finite.compactSpace⟩, ⟨Finite.compactSpace⟩⟩⟩

/-- **Sharp open-intersection generator criterion for almost commensuration**: if $H \le G$ is
closed, $S$ generates $G$, and for every $s \in S$ the intersection $H \cap s H s^{-1}$ is both
open and cocompact in $H$ and in $s H s^{-1}$, then $H$ is commensurated and hence almost
commensurated in $G$. -/
theorem isAlmostCommensurated_of_closure_eq_top_of_isOpen {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {H : Subgroup G} (hH_closed : IsClosed (H : Set G))
    {S : Set G} (hS : Subgroup.closure S = ⊤)
    (hopen : ∀ s ∈ S,
      IsOpen (((H ⊓ (MulAut.conj s • H)).subgroupOf H : Subgroup ↥H) : Set ↥H) ∧
        IsOpen (((H ⊓ (MulAut.conj s • H)).subgroupOf (MulAut.conj s • H) :
          Subgroup ↥(MulAut.conj s • H)) : Set ↥(MulAut.conj s • H)))
    (hcocomp : ∀ s ∈ S,
      ((H ⊓ (MulAut.conj s • H)).subgroupOf H).IsCocompact ∧
        ((H ⊓ (MulAut.conj s • H)).subgroupOf (MulAut.conj s • H)).IsCocompact) :
    H.IsAlmostCommensurated := by
  refine (isCommensurated_of_closure_eq_top hS fun s hs ↦ ?_).isAlmostCommensurated hH_closed
  obtain ⟨hop1, hop2⟩ := hopen s hs
  obtain ⟨hco1, hco2⟩ := hcocomp s hs
  have : DiscreteTopology (H ⧸ (H ⊓ (MulAut.conj s • H)).subgroupOf H) :=
    QuotientGroup.discreteTopology hop1
  have : DiscreteTopology (↥(MulAut.conj s • H) ⧸
      (H ⊓ (MulAut.conj s • H)).subgroupOf (MulAut.conj s • H)) :=
    QuotientGroup.discreteTopology hop2
  have : CompactSpace (H ⧸ (H ⊓ (MulAut.conj s • H)).subgroupOf H) := hco1.compactSpace_quotient
  have : CompactSpace (↥(MulAut.conj s • H) ⧸
      (H ⊓ (MulAut.conj s • H)).subgroupOf (MulAut.conj s • H)) := hco2.compactSpace_quotient
  have : Finite (H ⧸ (H ⊓ (MulAut.conj s • H)).subgroupOf H) :=
    Set.finite_univ_iff.mp isCompact_univ.finite_of_discrete
  have : Finite (↥(MulAut.conj s • H) ⧸
      (H ⊓ (MulAut.conj s • H)).subgroupOf (MulAut.conj s • H)) :=
    Set.finite_univ_iff.mp isCompact_univ.finite_of_discrete
  have hfi1 : ((MulAut.conj s • H).subgroupOf H).FiniteIndex := by
    rw [show (MulAut.conj s • H).subgroupOf H = (H ⊓ (MulAut.conj s • H)).subgroupOf H by
      ext x; simp [Subgroup.mem_subgroupOf]]
    exact Subgroup.finiteIndex_of_finite_quotient
  have hfi2 : (H.subgroupOf (MulAut.conj s • H)).FiniteIndex := by
    rw [show H.subgroupOf (MulAut.conj s • H) =
      (H ⊓ (MulAut.conj s • H)).subgroupOf (MulAut.conj s • H) by
      ext x; simp [Subgroup.mem_subgroupOf]]
    exact Subgroup.finiteIndex_of_finite_quotient
  exact ⟨Subgroup.isFiniteRelIndex_iff_finiteIndex.mpr hfi2,
    Subgroup.isFiniteRelIndex_iff_finiteIndex.mpr hfi1⟩

end Subgroup

namespace TopologicalGroup

/-- Predicate asserting that the ranks of almost abelian, almost commensurated subgroups of $G$ are
bounded above. -/
def HasBoundedAbRank (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  BddAbove {k : ℕ | ∃ H : Subgroup G, H.IsAlmostCommensurated ∧ IsAlmostAbelianOfRank H k}

/-- Definitional characterization of `TopologicalGroup.HasBoundedAbRank`. -/
lemma hasBoundedAbRank_def (G : Type*) [Group G] [TopologicalSpace G] :
    HasBoundedAbRank G =
      BddAbove {k : ℕ | ∃ H : Subgroup G, H.IsAlmostCommensurated ∧ IsAlmostAbelianOfRank H k} :=
  rfl

/-- Unfolding equivalence for `TopologicalGroup.HasBoundedAbRank`. -/
@[simp, grind =]
theorem hasBoundedAbRank_iff (G : Type*) [Group G] [TopologicalSpace G] :
    HasBoundedAbRank G ↔
      BddAbove {k : ℕ | ∃ H : Subgroup G, H.IsAlmostCommensurated ∧ IsAlmostAbelianOfRank H k} :=
  Iff.rfl

/-- The **abelian rank** $\mathrm{Ab\text{-}rk}(G)$ of a topological group $G$, defined as the
supremum of ranks of almost commensurated, almost abelian subgroups of $G$. -/
noncomputable def abRank (G : Type*) [Group G] [TopologicalSpace G] : ℕ :=
  sSup {k : ℕ | ∃ H : Subgroup G, H.IsAlmostCommensurated ∧ IsAlmostAbelianOfRank H k}

/-- Definitional characterization of `TopologicalGroup.abRank`. -/
lemma abRank_def (G : Type*) [Group G] [TopologicalSpace G] :
    abRank G =
      sSup {k : ℕ | ∃ H : Subgroup G, H.IsAlmostCommensurated ∧ IsAlmostAbelianOfRank H k} := rfl

/-- The **commensurated abelian rank** of a topological group $G$, defined as the supremum of ranks
of closed commensurated almost abelian subgroups of $G$. -/
noncomputable def commAbRank (G : Type*) [Group G] [TopologicalSpace G] : ℕ :=
  sSup {k : ℕ | ∃ H : Subgroup G, IsClosed (H : Set G) ∧ H.IsCommensurated ∧
    IsAlmostAbelianOfRank H k}

/-- Definitional characterization of `TopologicalGroup.commAbRank`. -/
lemma commAbRank_def (G : Type*) [Group G] [TopologicalSpace G] :
    commAbRank G = sSup {k : ℕ | ∃ H : Subgroup G, IsClosed (H : Set G) ∧ H.IsCommensurated ∧
      IsAlmostAbelianOfRank H k} := rfl

/-- Every Hausdorff group topology contains $\bot$ as a closed commensurated subgroup of rank
$0$. -/
theorem zero_mem_abRank_set {G : Type*} [Group G] [TopologicalSpace G] [T2Space G] :
    0 ∈ {k : ℕ | ∃ H : Subgroup G, H.IsAlmostCommensurated ∧ IsAlmostAbelianOfRank H k} := by
  have : Subsingleton ((⊥ : Subgroup G) ⧸ (⊤ : Subgroup (⊥ : Subgroup G))) :=
    QuotientGroup.subsingleton_quotient_top
  let e0 : ((⊥ : Subgroup G) ⧸ (⊤ : Subgroup (⊥ : Subgroup G))) ≃* (Fin 0 → Multiplicative ℤ) :=
    { toFun := fun _ ↦ 1, invFun := fun _ ↦ 1, left_inv := fun _ ↦ Subsingleton.elim _ _,
      right_inv := fun _ ↦ Subsingleton.elim _ _, map_mul' := fun _ _ ↦ rfl }
  exact ⟨⊥, (Subgroup.IsCommensurated.of_normal ⊥).isAlmostCommensurated isClosed_singleton,
    ⊤, inferInstance, isCompact_iff_compactSpace.mpr inferInstance, isOpen_univ, ⊤, inferInstance,
    ⟨Subgroup.topEquiv.trans e0⟩⟩

/-! ### Compiling Counterexample to Unrestricted `lemma-commensurability-generators` -/

section Counterexample

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private abbrev BaseAdd := ℤ × ℤ_[2] × ℤ_[2]

private abbrev BaseMul := Multiplicative BaseAdd

private noncomputable def shear0AddEquiv : BaseAdd ≃+ BaseAdd where
  toFun p := (p.1, p.2.1, p.2.2 - p.2.1)
  invFun p := (p.1, p.2.1, p.2.2 + p.2.1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  map_add' p q := by ext <;> simp; ring

private noncomputable def shear1AddEquiv : BaseAdd ≃+ BaseAdd where
  toFun p := (p.1, p.2.1, p.2.2 + p.2.1 + (p.1 : ℤ_[2]))
  invFun p := (p.1, p.2.1, p.2.2 - p.2.1 - (p.1 : ℤ_[2]))
  left_inv p := by ext <;> simp; ring
  right_inv p := by ext <;> simp; ring
  map_add' p q := by ext <;> simp [Int.cast_add]; ring

private noncomputable def freeActHom : FreeGroup (Fin 2) →* MulAut BaseMul :=
  FreeGroup.lift fun i : Fin 2 ↦
    if i = 0 then AddEquiv.toMultiplicative shear0AddEquiv
    else AddEquiv.toMultiplicative shear1AddEquiv

private lemma continuous_mulAut_freeAct (w : FreeGroup (Fin 2)) :
    Continuous fun b : BaseAdd ↦ Multiplicative.toAdd (freeActHom w (Multiplicative.ofAdd b)) := by
  refine (@FreeGroup.induction_on (Fin 2)
    (fun w ↦ Continuous (fun b : BaseAdd ↦
        Multiplicative.toAdd (freeActHom w (Multiplicative.ofAdd b))) ∧
      Continuous (fun b : BaseAdd ↦
        Multiplicative.toAdd ((freeActHom w).symm (Multiplicative.ofAdd b)))) w
    ⟨continuous_id, continuous_id⟩ (fun i ↦ ?_)
    (fun i ⟨hf, hinv⟩ ↦ by simpa only [map_inv] using ⟨hinv, hf⟩)
    (fun u v ⟨hu1, hu2⟩ ⟨hv1, hv2⟩ ↦ by
      simp only [map_mul]; exact ⟨hu1.comp hv1, hv2.comp hu2⟩)).1
  fin_cases i
  · simp only [freeActHom, FreeGroup.lift_apply_of]
    exact ⟨continuous_fst.prodMk (continuous_snd.fst.prodMk
      (continuous_snd.snd.sub continuous_snd.fst)),
      continuous_fst.prodMk (continuous_snd.fst.prodMk (continuous_snd.snd.add continuous_snd.fst))⟩
  · simp only [freeActHom, FreeGroup.lift_apply_of]
    have hcast : Continuous fun p : BaseAdd ↦ (p.1 : ℤ_[2]) :=
      (continuous_of_discreteTopology (f := fun n : ℤ ↦ (n : ℤ_[2]))).comp continuous_fst
    exact ⟨continuous_fst.prodMk (continuous_snd.fst.prodMk
      ((continuous_snd.snd.add continuous_snd.fst).add hcast)),
      continuous_fst.prodMk (continuous_snd.fst.prodMk
        ((continuous_snd.snd.sub continuous_snd.fst).sub hcast))⟩

private abbrev CounterG := BaseMul ⋊[freeActHom] FreeGroup (Fin 2)

private def counterSigmaEquiv : CounterG ≃ Σ _ : FreeGroup (Fin 2), BaseAdd where
  toFun g := ⟨g.right, Multiplicative.toAdd g.left⟩
  invFun s := ⟨Multiplicative.ofAdd s.2, s.1⟩
  left_inv _ := SemidirectProduct.ext rfl rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl

private noncomputable instance : TopologicalSpace CounterG :=
  TopologicalSpace.induced counterSigmaEquiv inferInstance

private noncomputable def counterHomeoSigma : CounterG ≃ₜ Σ _ : FreeGroup (Fin 2), BaseAdd :=
  Equiv.toHomeomorphOfIsInducing counterSigmaEquiv ⟨rfl⟩

private lemma isOpen_right_eq (w : FreeGroup (Fin 2)) : IsOpen {g : CounterG | g.right = w} := by
  have heq : {g : CounterG | g.right = w} =
      counterHomeoSigma ⁻¹' Set.range (@Sigma.mk (FreeGroup (Fin 2)) (fun _ ↦ BaseAdd) w) := by
    ext g; simp [counterHomeoSigma, counterSigmaEquiv, eq_comm]
  exact heq ▸ isOpen_range_sigmaMk.preimage counterHomeoSigma.continuous

private lemma continuous_left_toAdd : Continuous fun g : CounterG ↦ Multiplicative.toAdd g.left :=
  (continuous_sigma (f := fun s : Σ _ : FreeGroup (Fin 2), BaseAdd ↦ s.2) fun _ ↦ continuous_id)
    |>.comp counterHomeoSigma.continuous

private lemma continuous_mk_const_right (w : FreeGroup (Fin 2)) :
    Continuous fun b : BaseAdd ↦ (⟨Multiplicative.ofAdd b, w⟩ : CounterG) :=
  counterHomeoSigma.symm.continuous.comp
    (continuous_sigmaMk (σ := fun _ : FreeGroup (Fin 2) ↦ BaseAdd) (i := w))

private instance : IsTopologicalGroup CounterG where
  continuous_mul := continuous_iff_continuousAt.mpr fun ⟨g₁, g₂⟩ ↦ by
    have hU : ({x : CounterG | x.right = g₁.right} ×ˢ {y : CounterG | y.right = g₂.right}) ∈
        𝓝 (g₁, g₂) :=
      ((isOpen_right_eq g₁.right).prod (isOpen_right_eq g₂.right)).mem_nhds ⟨rfl, rfl⟩
    have hf : Continuous fun p : CounterG × CounterG ↦
        (⟨Multiplicative.ofAdd (Multiplicative.toAdd p.1.left +
          Multiplicative.toAdd (freeActHom g₁.right p.2.left)), g₁.right * g₂.right⟩ : CounterG) :=
      (continuous_mk_const_right (g₁.right * g₂.right)).comp
        ((continuous_left_toAdd.comp continuous_fst).add
          ((continuous_mulAut_freeAct g₁.right).comp (continuous_left_toAdd.comp continuous_snd)))
    refine hf.continuousAt.congr_of_eventuallyEq (Filter.mem_of_superset hU ?_)
    rintro ⟨x, y⟩ ⟨hx : x.right = g₁.right, hy : y.right = g₂.right⟩
    exact (SemidirectProduct.ext (by rw [SemidirectProduct.mul_left, hx]; rfl)
      (by rw [SemidirectProduct.mul_right, hx, hy])).symm
  continuous_inv := continuous_iff_continuousAt.mpr fun g₀ ↦ by
    have hf : Continuous fun g : CounterG ↦
        (⟨Multiplicative.ofAdd (Multiplicative.toAdd
          (freeActHom g₀.right⁻¹ (Multiplicative.ofAdd (-Multiplicative.toAdd g.left)))),
          g₀.right⁻¹⟩ : CounterG) :=
      (continuous_mk_const_right g₀.right⁻¹).comp
        ((continuous_mulAut_freeAct g₀.right⁻¹).comp continuous_left_toAdd.neg)
    refine hf.continuousAt.congr_of_eventuallyEq
      (Filter.mem_of_superset ((isOpen_right_eq g₀.right).mem_nhds rfl) ?_)
    intro x (hx : x.right = g₀.right)
    exact (SemidirectProduct.ext (by rw [SemidirectProduct.inv_left, hx]; rfl)
      (by rw [SemidirectProduct.inv_right, hx])).symm

private instance : T2Space CounterG := counterHomeoSigma.symm.t2Space

private instance : TotallyDisconnectedSpace CounterG :=
  counterHomeoSigma.symm.totallyDisconnectedSpace

private instance : LocallyCompactSpace CounterG where
  local_compact_nhds g U hU := by
    let emb : BaseAdd → CounterG := fun b ↦ ⟨Multiplicative.ofAdd b, g.right⟩
    have hemb : Topology.IsOpenEmbedding emb :=
      counterHomeoSigma.symm.isOpenEmbedding.comp Topology.IsOpenEmbedding.sigmaMk
    have hg_emb : emb (Multiplicative.toAdd g.left) = g := SemidirectProduct.ext rfl rfl
    obtain ⟨K, hK_nhds, hK_sub, hK_comp⟩ :=
      local_compact_nhds (hemb.continuous.continuousAt.preimage_mem_nhds (hg_emb.symm ▸ hU))
    exact ⟨emb '' K, hg_emb ▸ hemb.isOpenMap.image_mem_nhds hK_nhds,
      Set.image_subset_iff.mpr hK_sub, hK_comp.image hemb.continuous⟩

private noncomputable def baseSubgroupH0 : Subgroup BaseMul where
  carrier := {b | (Multiplicative.toAdd b).2.2 = 0}
  one_mem' := rfl
  mul_mem' {a b} ha hb := by
    change (Multiplicative.toAdd a).2.2 + (Multiplicative.toAdd b).2.2 = 0; rw [ha, hb, add_zero]
  inv_mem' {a} ha := by change -(Multiplicative.toAdd a).2.2 = 0; rw [ha, neg_zero]

private noncomputable def shearSubgroupH : Subgroup CounterG :=
  baseSubgroupH0.map SemidirectProduct.inl

private lemma mem_shearSubgroupH_iff (g : CounterG) :
    g ∈ shearSubgroupH ↔ (Multiplicative.toAdd g.left).2.2 = 0 ∧ g.right = 1 := by
  simp only [shearSubgroupH, Subgroup.mem_map, SemidirectProduct.ext_iff,
    SemidirectProduct.left_inl, SemidirectProduct.right_inl, baseSubgroupH0, Subgroup.mem_mk]
  exact ⟨fun ⟨b, hb, hl, hr⟩ ↦ ⟨hl ▸ hb, hr.symm⟩, fun ⟨h0, hr⟩ ↦ ⟨g.left, h0, rfl, hr.symm⟩⟩

private lemma isClosed_shearSubgroupH : IsClosed (shearSubgroupH : Set CounterG) := by
  have heq : (shearSubgroupH : Set CounterG) =
      {g : CounterG | (Multiplicative.toAdd g.left).2.2 = 0} ∩ {g | g.right = 1} := by
    ext g; simp [mem_shearSubgroupH_iff]
  have hcl_right : IsClosed {g : CounterG | g.right = 1} := isOpen_compl_iff.mp <| by
    rw [show {g : CounterG | g.right = 1}ᶜ =
        ⋃ w ∈ ({1}ᶜ : Set (FreeGroup (Fin 2))), {g | g.right = w} by ext g; simp]
    exact isOpen_biUnion fun w _ ↦ isOpen_right_eq w
  exact heq ▸ (isClosed_singleton.preimage
    (continuous_snd.comp (continuous_snd.comp continuous_left_toAdd))).inter hcl_right

private noncomputable def shearSubgroupHEquiv :
    shearSubgroupH ≃ₜ* Multiplicative ℤ × Multiplicative ℤ_[2] where
  toFun h := (Multiplicative.ofAdd (Multiplicative.toAdd h.val.left).1,
    Multiplicative.ofAdd (Multiplicative.toAdd h.val.left).2.1)
  invFun p := ⟨SemidirectProduct.inl (Multiplicative.ofAdd
    (Multiplicative.toAdd p.1, Multiplicative.toAdd p.2, 0)),
    (mem_shearSubgroupH_iff _).mpr ⟨rfl, rfl⟩⟩
  left_inv h := by
    obtain ⟨h0, hr⟩ := (mem_shearSubgroupH_iff h.val).mp h.property
    exact Subtype.ext (SemidirectProduct.ext
      (Multiplicative.toAdd.injective (Prod.ext rfl (Prod.ext rfl h0.symm))) hr.symm)
  right_inv _ := Prod.ext rfl rfl
  map_mul' a _ := by
    obtain ⟨_, ha⟩ := (mem_shearSubgroupH_iff a.val).mp a.property
    ext <;> simp [SemidirectProduct.mul_left, ha]
  continuous_toFun :=
    (continuous_fst.comp (continuous_left_toAdd.comp continuous_subtypeVal)).prodMk
      (continuous_fst.comp
        (continuous_snd.comp (continuous_left_toAdd.comp continuous_subtypeVal)))
  continuous_invFun := Continuous.subtype_mk
    ((continuous_mk_const_right 1).comp
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))) _

private lemma isAlmostAbelianOfRank_shearSubgroupH : IsAlmostAbelianOfRank shearSubgroupH 1 := by
  refine (isAlmostAbelianOfRank_congr shearSubgroupHEquiv 1).mpr ?_
  let f : Multiplicative ℤ × Multiplicative ℤ_[2] →* Fin 1 → Multiplicative ℤ :=
    { toFun := fun p _ ↦ p.1, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  have hker : (f.ker : Set (Multiplicative ℤ × Multiplicative ℤ_[2])) = {1} ×ˢ Set.univ := by
    ext ⟨a, b⟩; simp [f, MonoidHom.mem_ker, funext_iff]
  exact isAlmostAbelianOfRank_of_continuous_surjective_pi_int f
    (continuous_pi fun _ ↦ continuous_fst)
    (fun v ↦ ⟨(v 0, 1), funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl⟩)
    (hker ▸ isCompact_singleton.prod isCompact_univ)

private noncomputable def shearGenSet : Set CounterG :=
  Set.range (SemidirectProduct.inl : BaseMul → CounterG) ∪
    {SemidirectProduct.inr (FreeGroup.of 0), SemidirectProduct.inr (FreeGroup.of 1)}

private lemma closure_shearGenSet_eq_top : Subgroup.closure shearGenSet = ⊤ :=
  eq_top_iff.mpr fun g _ ↦ by
    rw [← SemidirectProduct.inl_left_mul_inr_right g]
    refine mul_mem (Subgroup.subset_closure (Or.inl ⟨g.left, rfl⟩)) ?_
    refine @FreeGroup.induction_on (Fin 2)
      (fun w ↦ SemidirectProduct.inr w ∈ Subgroup.closure shearGenSet) g.right (one_mem _)
      (fun i ↦ by
        fin_cases i
        · exact Subgroup.subset_closure (Or.inr (Or.inl rfl))
        · exact Subgroup.subset_closure (Or.inr (Or.inr rfl)))
      (fun _ hi ↦ by rw [map_inv]; exact inv_mem hi)
      (fun _ _ hu hv ↦ by rw [map_mul]; exact mul_mem hu hv)

private noncomputable def conjSubgroupContinuousMulEquiv {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : Subgroup G) (g : G) : H ≃ₜ* ↥(MulAut.conj g • H) where
  toFun x := ⟨g * x.val * g⁻¹, Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mpr <| by
    simp [MulAut.smul_def, mul_assoc]⟩
  invFun y := ⟨g⁻¹ * y.val * g, by
    simpa [MulAut.smul_def, MulAut.conj_inv_apply, mul_assoc] using
      Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp y.property⟩
  left_inv _ := Subtype.ext (by group)
  right_inv _ := Subtype.ext (by group)
  map_mul' _ _ := Subtype.ext (by simp [mul_assoc])
  continuous_toFun := Continuous.subtype_mk
    ((continuous_const.mul continuous_subtypeVal).mul continuous_const) _
  continuous_invFun := Continuous.subtype_mk
    ((continuous_const.mul continuous_subtypeVal).mul continuous_const) _

private lemma isCocompact_conj_inter_symm {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : Subgroup G) (g : G)
    (hco : ((H ⊓ (MulAut.conj g⁻¹ • H)).subgroupOf H).IsCocompact) :
    ((H ⊓ (MulAut.conj g • H)).subgroupOf (MulAut.conj g • H)).IsCocompact := by
  let e := conjSubgroupContinuousMulEquiv H g
  have hmap : ((H ⊓ (MulAut.conj g⁻¹ • H)).subgroupOf H).map e.toMonoidHom =
      (H ⊓ (MulAut.conj g • H)).subgroupOf (MulAut.conj g • H) := by
    ext ⟨y, hy⟩
    have hy' : g⁻¹ * y * g ∈ H := by
      simpa [MulAut.smul_def, MulAut.conj_inv_apply, mul_assoc] using
        Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp hy
    refine ⟨?_, fun ⟨hyH, _⟩ ↦ ⟨⟨g⁻¹ * y * g, hy'⟩,
      ⟨hy', Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mpr
        (by simpa [MulAut.smul_def, MulAut.conj_inv_apply, mul_assoc] using hyH)⟩,
      Subtype.ext (by change g * (g⁻¹ * y * g) * g⁻¹ = y; group)⟩⟩
    rintro ⟨⟨x, _⟩, ⟨_, hxg⟩, hxy⟩
    have hxy' : g * x * g⁻¹ = y := congrArg Subtype.val hxy
    exact ⟨hxy' ▸ by simpa [MulAut.smul_def, MulAut.conj_inv_apply, mul_assoc] using
      Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp hxg, hy⟩
  exact hmap ▸ (Subgroup.isCocompact_map_continuousMulEquiv_iff e _).mpr hco

private lemma isCocompact_inter_of_gen (s : CounterG) (hs : s ∈ shearGenSet) :
    ((shearSubgroupH ⊓ (MulAut.conj s • shearSubgroupH)).subgroupOf shearSubgroupH).IsCocompact ∧
      ((shearSubgroupH ⊓ (MulAut.conj s • shearSubgroupH)).subgroupOf
        (MulAut.conj s • shearSubgroupH)).IsCocompact := by
  have hmk_mem : ∀ (n : ℤ) (x : ℤ_[2]),
      SemidirectProduct.inl (Multiplicative.ofAdd (n, x, (0 : ℤ_[2]))) ∈ shearSubgroupH :=
    fun _ _ ↦ (mem_shearSubgroupH_iff _).mpr ⟨rfl, rfl⟩
  have cocomp_line : ∀ (c : ℤ → ℤ_[2]) (L : Subgroup shearSubgroupH),
      (∀ n : ℤ, (⟨SemidirectProduct.inl (Multiplicative.ofAdd (n, c n, 0)),
        hmk_mem n (c n)⟩ : shearSubgroupH) ∈ L) → L.IsCocompact := fun c L hL ↦ by
    refine Subgroup.IsCocompact.of_isCompact_mul_eq_univ
      (K := Set.range fun x : ℤ_[2] ↦
        (⟨SemidirectProduct.inl (Multiplicative.ofAdd (0, x, 0)), hmk_mem 0 x⟩ : shearSubgroupH))
      (isCompact_range <| Continuous.subtype_mk ((continuous_mk_const_right 1).comp
        (continuous_const.prodMk (continuous_id.prodMk continuous_const))) _) ?_
    ext h; obtain ⟨h0, hr⟩ := (mem_shearSubgroupH_iff h.val).mp h.property
    let n := (Multiplicative.toAdd h.val.left).1
    let x := (Multiplicative.toAdd h.val.left).2.1
    simp only [Set.mem_univ, iff_true, Set.mem_mul, Set.mem_range]
    refine ⟨⟨_, hmk_mem 0 (x - c n)⟩, ⟨x - c n, rfl⟩, _, hL n, Subtype.ext ?_⟩
    change SemidirectProduct.inl (Multiplicative.ofAdd ((0 : ℤ), x - c n, (0 : ℤ_[2]))) *
      SemidirectProduct.inl (Multiplicative.ofAdd (n, c n, (0 : ℤ_[2]))) = h.val
    rw [← map_mul, ← ofAdd_add, show ((0 : ℤ), x - c n, (0 : ℤ_[2])) + (n, c n, 0) = (n, x, 0) by
      ext <;> simp]
    exact SemidirectProduct.ext (Multiplicative.toAdd.injective
      (Prod.ext rfl (Prod.ext rfl h0.symm))) hr.symm
  have mem_conj_inr : ∀ (w : FreeGroup (Fin 2)) (p : BaseAdd),
      SemidirectProduct.inl (Multiplicative.ofAdd p) ∈
        MulAut.conj (SemidirectProduct.inr w : CounterG) • shearSubgroupH ↔
        (Multiplicative.toAdd (freeActHom w⁻¹ (Multiplicative.ofAdd p))).2.2 = 0 := fun w p ↦ by
    have hrew : (SemidirectProduct.inr w : CounterG)⁻¹ *
        SemidirectProduct.inl (Multiplicative.ofAdd p) * SemidirectProduct.inr w =
        SemidirectProduct.inl (freeActHom w⁻¹ (Multiplicative.ofAdd p)) := by
      rw [← map_inv SemidirectProduct.inr, SemidirectProduct.inl_aut w⁻¹, inv_inv]
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, MulAut.conj_inv_apply,
      hrew, mem_shearSubgroupH_iff]; simp
  rcases hs with ⟨b, rfl⟩ | rfl | rfl
  · have hconj : MulAut.conj (SemidirectProduct.inl b : CounterG) • shearSubgroupH =
        shearSubgroupH := by
      ext x; simp only [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def,
        MulAut.conj_inv_apply, shearSubgroupH, Subgroup.mem_map]
      refine ⟨fun ⟨a, ha, hax⟩ ↦ ⟨a, ha, ?_⟩, fun ⟨a, ha, hax⟩ ↦ ⟨a, ha, ?_⟩⟩
      · calc SemidirectProduct.inl a = SemidirectProduct.inl (b * a * b⁻¹) := by
              rw [mul_comm b a, mul_inv_cancel_right]
          _ = SemidirectProduct.inl b * SemidirectProduct.inl a * (SemidirectProduct.inl b)⁻¹ := by
              rw [map_mul, map_mul, map_inv]
          _ = x := by rw [hax]; group
      · subst hax
        calc SemidirectProduct.inl a = SemidirectProduct.inl (b⁻¹ * a * b) := by
              rw [mul_comm b⁻¹ a, inv_mul_cancel_right]
          _ = (SemidirectProduct.inl b)⁻¹ * SemidirectProduct.inl a * SemidirectProduct.inl b := by
              rw [map_mul, map_mul, map_inv]
    rw [hconj, inf_idem, Subgroup.subgroupOf_self]
    have : CompactSpace (shearSubgroupH ⧸ (⊤ : Subgroup shearSubgroupH)) := Finite.compactSpace
    exact ⟨⟨this⟩, ⟨this⟩⟩
  · refine ⟨cocomp_line (fun _ ↦ 0) _ (fun n ↦ ⟨hmk_mem n 0,
        (mem_conj_inr _ _).mpr (by simp [freeActHom, FreeGroup.lift_apply_of, shear0AddEquiv])⟩),
      isCocompact_conj_inter_symm _ _ <| cocomp_line (fun _ ↦ 0) _ (fun n ↦ ⟨hmk_mem n 0, by
        rw [← map_inv SemidirectProduct.inr]
        exact (mem_conj_inr _ _).mpr
          (by simp [freeActHom, FreeGroup.lift_apply_of, shear0AddEquiv])⟩)⟩
  · refine ⟨cocomp_line (fun n ↦ -(n : ℤ_[2])) _ (fun n ↦ ⟨hmk_mem n (-(n : ℤ_[2])),
        (mem_conj_inr _ _).mpr (by simp [freeActHom, FreeGroup.lift_apply_of, shear1AddEquiv])⟩),
      isCocompact_conj_inter_symm _ _ <| cocomp_line (fun n ↦ -(n : ℤ_[2])) _ (fun n ↦
        ⟨hmk_mem n (-(n : ℤ_[2])), by
          rw [← map_inv SemidirectProduct.inr]
          exact (mem_conj_inr _ _).mpr
            (by simp [freeActHom, FreeGroup.lift_apply_of, shear1AddEquiv])⟩)⟩

private lemma not_isAlmostCommensurated_shearSubgroupH :
    ¬ shearSubgroupH.IsAlmostCommensurated := by
  intro ⟨_, hall⟩
  let w : FreeGroup (Fin 2) := FreeGroup.of 0 * FreeGroup.of 1
  let g : CounterG := SemidirectProduct.inr w
  have hL_n0 : ∀ x ∈ (shearSubgroupH ⊓ (MulAut.conj g • shearSubgroupH)).subgroupOf shearSubgroupH,
      (Multiplicative.toAdd x.val.left).1 = 0 := fun x ⟨hxH, hxg⟩ ↦ by
    obtain ⟨h0, hr⟩ := (mem_shearSubgroupH_iff x.val).mp hxH
    have hinl : x.val = SemidirectProduct.inl x.val.left := SemidirectProduct.ext rfl hr
    have hg' : g⁻¹ * x.val * g ∈ shearSubgroupH := by
      simpa [MulAut.smul_def, MulAut.conj_inv_apply, mul_assoc] using
        Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp hxg
    have hinv : g⁻¹ * SemidirectProduct.inl x.val.left * g =
        SemidirectProduct.inl (freeActHom w⁻¹ x.val.left) := by
      dsimp only [g]; rw [← map_inv SemidirectProduct.inr, SemidirectProduct.inl_aut w⁻¹, inv_inv]
    rw [hinl, hinv, mem_shearSubgroupH_iff] at hg'
    have hx_left : x.val.left = Multiplicative.ofAdd
        ((Multiplicative.toAdd x.val.left).1, (Multiplicative.toAdd x.val.left).2.1, (0 : ℤ_[2])) :=
      Multiplicative.toAdd.injective (Prod.ext rfl (Prod.ext rfl h0))
    have h0' : (Multiplicative.toAdd (freeActHom w⁻¹ x.val.left)).2.2 = 0 := hg'.1
    rw [hx_left] at h0'
    have hcalc : (Multiplicative.toAdd (freeActHom w⁻¹ (Multiplicative.ofAdd
        ((Multiplicative.toAdd x.val.left).1, (Multiplicative.toAdd x.val.left).2.1,
          (0 : ℤ_[2]))))).2.2 = -((Multiplicative.toAdd x.val.left).1 : ℤ_[2]) := by
      simp [w, freeActHom, FreeGroup.lift_apply_of, shear0AddEquiv, shear1AddEquiv]
    exact Int.cast_eq_zero.mp (neg_eq_zero.mp (hcalc ▸ h0'))
  let πZ : shearSubgroupH →* Multiplicative ℤ :=
    (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ_[2])).comp shearSubgroupHEquiv.toMonoidHom
  have hker_co : πZ.ker.IsCocompact := (hall g).1.mono fun x hx ↦
    MonoidHom.mem_ker.mpr (Multiplicative.toAdd.injective (hL_n0 x hx))
  have : DiscreteTopology (shearSubgroupH ⧸ πZ.ker) := QuotientGroup.discreteTopology
    ((isOpen_discrete {(1 : Multiplicative ℤ)}).preimage
      (continuous_fst.comp shearSubgroupHEquiv.continuous))
  have : CompactSpace (shearSubgroupH ⧸ πZ.ker) := hker_co.compactSpace_quotient
  have : Finite (shearSubgroupH ⧸ πZ.ker) :=
    Set.finite_univ_iff.mp isCompact_univ.finite_of_discrete
  have : Finite (Multiplicative ℤ) := Finite.of_equiv _ (QuotientGroup.quotientKerEquivOfSurjective
    πZ (Prod.fst_surjective.comp shearSubgroupHEquiv.surjective)).toEquiv
  exact not_finite (Multiplicative ℤ)

/-- **Counterexample to the unrestricted generator criterion for almost commensurated subgroups**:
there exist a locally compact, Hausdorff, totally disconnected topological group $G$
(`Multiplicative (ℤ × ℤ_[2] × ℤ_[2]) ⋊ FreeGroup (Fin 2)`), a generating subset $S \subseteq G$,
and a closed almost abelian subgroup $H \le G$ of rank $1$ such that $H \cap s H s^{-1}$ is
cocompact in both $H$ and $s H s^{-1}$ for every $s \in S$, yet $H$ is not almost commensurated in
$G$. -/
theorem exists_not_isAlmostCommensurated_of_closure_eq_top :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : LocallyCompactSpace G) (_ : T2Space G) (_ : TotallyDisconnectedSpace G)
      (H : Subgroup G) (S : Set G),
      Subgroup.closure S = ⊤ ∧ IsClosed (H : Set G) ∧ IsAlmostAbelianOfRank H 1 ∧
      (∀ s ∈ S, ((H ⊓ (MulAut.conj s • H)).subgroupOf H).IsCocompact ∧
        ((H ⊓ (MulAut.conj s • H)).subgroupOf (MulAut.conj s • H)).IsCocompact) ∧
      ¬ H.IsAlmostCommensurated :=
  ⟨CounterG, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, shearSubgroupH, shearGenSet, closure_shearGenSet_eq_top, isClosed_shearSubgroupH,
    isAlmostAbelianOfRank_shearSubgroupH, isCocompact_inter_of_gen,
    not_isAlmostCommensurated_shearSubgroupH⟩

end Counterexample

/-! ### Non-Vacuity & Sharpness Witnesses -/

/-- `Multiplicative ℤ` (with the discrete topology) is almost abelian of rank $1$. -/
theorem isAlmostAbelianOfRank_multiplicative_int : IsAlmostAbelianOfRank (Multiplicative ℤ) 1 := by
  let f : Multiplicative ℤ →* Fin 1 → Multiplicative ℤ :=
    { toFun := fun m _ ↦ m, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  have hker : (f.ker : Set (Multiplicative ℤ)) = {1} := by
    ext m; simp [f, MonoidHom.mem_ker, funext_iff]
  exact isAlmostAbelianOfRank_of_continuous_surjective_pi_int f continuous_of_discreteTopology
    (fun v ↦ ⟨v 0, funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl⟩) (hker ▸ isCompact_singleton)

/-- `Multiplicative ℤ` is almost abelian (`[Nontrivial]` positive witness). -/
theorem isAlmostAbelian_multiplicative_int : IsAlmostAbelian (Multiplicative ℤ) :=
  (isAlmostAbelian_iff_exists_rank _).mpr ⟨1, isAlmostAbelianOfRank_multiplicative_int⟩

/-- `Multiplicative ℤ` has bounded abelian rank. -/
theorem hasBoundedAbRank_multiplicative_int : HasBoundedAbRank (Multiplicative ℤ) :=
  ⟨1, fun _ ⟨_, hH_ac, hH_rk⟩ ↦
    let ⟨_, hr, hr_le, _⟩ :=
      isAlmostAbelianOfRank_multiplicative_int.exists_rank_of_isClosed hH_ac.1
    (hH_rk.eq_of_t2 hr).trans_le hr_le⟩

/-- The abelian rank of `Multiplicative ℤ` equals $1$. -/
theorem abRank_multiplicative_int : abRank (Multiplicative ℤ) = 1 := by
  refine le_antisymm
    (csSup_le ⟨0, zero_mem_abRank_set⟩ fun _ ⟨_, hH_ac, hH_rk⟩ ↦
      let ⟨_, hr, hr_le, _⟩ :=
        isAlmostAbelianOfRank_multiplicative_int.exists_rank_of_isClosed hH_ac.1
      (hH_rk.eq_of_t2 hr).trans_le hr_le) ?_
  let eTop : (⊤ : Subgroup (Multiplicative ℤ)) ≃ₜ* Multiplicative ℤ :=
    { Subgroup.topEquiv with
      continuous_toFun := continuous_subtypeVal
      continuous_invFun := Continuous.subtype_mk continuous_id _ }
  exact le_csSup hasBoundedAbRank_multiplicative_int
    ⟨⊤, (Subgroup.IsCommensurated.of_normal ⊤).isAlmostCommensurated isClosed_univ,
      (isAlmostAbelianOfRank_congr eTop 1).mpr isAlmostAbelianOfRank_multiplicative_int⟩

/-- In any discrete group, `IsAlmostAbelian` is equivalent to `Group.IsFGVirtuallyAbelian`. -/
theorem isAlmostAbelian_iff_of_discreteTopology (G : Type*) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] :
    IsAlmostAbelian G ↔ Group.IsFGVirtuallyAbelian G := by
  rw [isAlmostAbelian_iff_exists_rank, Group.isFGVirtuallyAbelian_iff_exists_rank]
  refine ⟨fun ⟨k, N, _, hN_comp, _, hQ⟩ ↦ ?_, fun ⟨k, hG⟩ ↦
    ⟨k, ⊥, inferInstance, isCompact_singleton, isOpen_discrete _,
      hG.of_mulEquiv QuotientGroup.quotientBot.symm⟩⟩
  have : Finite N := hN_comp.finite_of_discrete
  exact ⟨k, (Group.isFGVirtuallyAbelianOfRank_quotient_iff_of_finite N k).mp hQ⟩

/-- `FreeGroup (Fin 2)` equipped with the discrete group topology is not almost abelian
(`[Nontrivial]` negative witness). -/
theorem not_isAlmostAbelian_freeGroup_two : ¬ @IsAlmostAbelian (FreeGroup (Fin 2)) _ ⊥ := by
  let τ : TopologicalSpace (FreeGroup (Fin 2)) := ⊥
  have : DiscreteTopology (FreeGroup (Fin 2)) := ⟨rfl⟩
  rw [isAlmostAbelian_iff_of_discreteTopology]
  exact fun ⟨_, hvirt⟩ ↦ Group.not_isVirtuallyCommutative_freeGroup_two hvirt

end TopologicalGroup
