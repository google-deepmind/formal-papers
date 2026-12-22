module

public import PaperLib.GroupTheory.Quotient.Hopfian
public import PaperLib.GroupTheory.SubgroupGrowth.PolynomialGrowth

/-!
# Noetherian Subgroup Lattices, Hirsch's Residual Finiteness Theorem, and Mal'cev Hopficity

Ascending chain condition (`WellFoundedGT (Subgroup G)`) on the subgroup lattice of a group `G`,
its equivalence with finite generation of every subgroup, stabilization of monotone subgroup
sequences, existence of maximal elements in nonempty subgroup collections, and Noetherian subgroup
lattice instances for polycyclic, finitely generated nilpotent, and virtually polycyclic groups;
together with Hirsch's residual finiteness theorem for cyclic-quotient normal extensions of
finitely generated residually finite groups, two-way finite-index permanence of residual
finiteness, and residual finiteness and Mal'cev Hopficity for cyclic, polycyclic, virtually
polycyclic, finitely generated nilpotent, and finitely generated virtually nilpotent groups, paired
with `[Nontrivial]` infinite separation witnesses on `DihedralGroup 0` and `Multiplicative ℚ`.

## Main declarations

- `Subgroup.wellFoundedGT_iff_forall_fg`, `Subgroup.wellFoundedGT_of_forall_fg`,
  `Subgroup.exists_forall_ge_eq_of_monotone`, `Subgroup.exists_maximal_of_nonempty`,
  `Group.IsPolycyclic.instWellFoundedGTSubgroup`,
  `Subgroup.wellFoundedGT_of_fg_of_isNilpotent`,
  `Group.IsVirtuallyPolycyclic.instWellFoundedGTSubgroup`: Noetherian subgroup lattice
  characterization, ascending chain stabilization, maximal-element principle, and polycyclic /
  nilpotent / virtually polycyclic instances.
- `Group.instResiduallyFiniteOfIsCyclic`,
  `Group.residuallyFinite_of_fg_normal_of_isCyclic_quotient`,
  `Group.IsPolycyclic.instResiduallyFinite`, `Group.IsPolycyclic.isHopfian`: cyclic residual
  finiteness, cyclic-quotient normal extension theorem, and polycyclic residual finiteness and
  Hopficity.
- `Group.residuallyFinite_of_finiteIndex`, `Group.residuallyFinite_iff_of_finiteIndex`,
  `Group.IsVirtuallyPolycyclic.instResiduallyFinite`, `Group.IsVirtuallyPolycyclic.isHopfian`,
  `Group.residuallyFinite_of_fg_of_isNilpotent`, `Group.isHopfian_of_fg_of_isNilpotent`,
  `Group.residuallyFinite_of_fg_of_isVirtuallyNilpotent`,
  `Group.isHopfian_of_fg_of_isVirtuallyNilpotent`: finite-index transfer and virtually polycyclic /
  finitely generated (virtually) nilpotent residual finiteness and Hopficity.
- `DihedralGroup.residuallyFinite_isHopfian_wellFoundedGT_zero`,
  `Group.not_wellFoundedGT_subgroup_multiplicative_rat`,
  `Group.nilpotent_not_residuallyFinite_not_wellFoundedGT_multiplicative_rat`: `[Nontrivial]`
  infinite positive and negative separation witnesses.

## References

* Mohammad Shahryari, *Nullstellensatz for relative existentially closed groups*,
  arXiv:2105.09520 (2021) (source licensed under CC0 1.0).
-/

public section

/-! ### Noetherian Subgroup Lattices -/

section NoetherianSubgroups

namespace Subgroup

section ArbitraryGroup

variable {G : Type*} [Group G]

/-- The subgroup lattice `Subgroup G` of a group `G` satisfies the ascending chain condition
(`WellFoundedGT (Subgroup G)`) if and only if every subgroup `H ≤ G` is finitely generated. -/
theorem wellFoundedGT_iff_forall_fg :
    WellFoundedGT (Subgroup G) ↔ ∀ H : Subgroup G, H.FG := by
  rw [wellFoundedGT_iff_monotone_chain_condition]
  refine ⟨fun hacc H ↦ ?_, fun hfg a ↦ ?_⟩
  · by_contra hnotfg
    have hstep : ∀ K : Subgroup G, K.FG → K ≤ H → ∃ x ∈ H, x ∉ K := fun K hK hKH ↦ by
      by_contra! hsub
      exact hnotfg (le_antisymm hsub hKH ▸ hK)
    choose next hnextH hnextNot using hstep
    let seq : ℕ → Σ' K : Subgroup G, K.FG ∧ K ≤ H :=
      Nat.rec ⟨⊥, Subgroup.FG.bot, bot_le⟩ fun _ s ↦
        ⟨s.1 ⊔ Subgroup.zpowers (next s.1 s.2.1 s.2.2),
          s.2.1.sup ((Subgroup.fg_iff _).mpr ⟨{next s.1 s.2.1 s.2.2},
            (Subgroup.zpowers_eq_closure _).symm, Set.finite_singleton _⟩),
          sup_le s.2.2 (Subgroup.zpowers_le_of_mem (hnextH s.1 s.2.1 s.2.2))⟩
    have hmono : Monotone (fun n ↦ (seq n).1) :=
      monotone_nat_of_le_succ fun _ ↦ le_sup_left
    obtain ⟨N, hN⟩ := hacc ⟨fun n ↦ (seq n).1, hmono⟩
    have heq : (seq N).1 = (seq (N + 1)).1 := hN (N + 1) (Nat.le_succ N)
    have hmem : next (seq N).1 (seq N).2.1 (seq N).2.2 ∈ (seq (N + 1)).1 :=
      Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
    rw [← heq] at hmem
    exact hnextNot (seq N).1 (seq N).2.1 (seq N).2.2 hmem
  · let Hinf : Subgroup G := ⨆ n : ℕ, a n
    obtain ⟨S, hS, hSfin⟩ := (Subgroup.fg_iff Hinf).mp (hfg Hinf)
    have hdirected : Directed (· ≤ ·) a := a.monotone.directed_le
    have hmem : ∀ s ∈ S, ∃ n : ℕ, s ∈ a n := fun s hs ↦ by
      have hsInf : s ∈ (Hinf : Set G) := hS ▸ Subgroup.subset_closure hs
      rw [Subgroup.coe_iSup_of_directed hdirected] at hsInf
      exact Set.mem_iUnion.mp hsInf
    choose idx hidx using hmem
    classical
    let F : Finset G := hSfin.toFinset
    let N : ℕ := F.sup fun x ↦ if hx : x ∈ S then idx x hx else 0
    refine ⟨N, fun m hm ↦ le_antisymm (a.monotone hm) ?_⟩
    have hHinf : Hinf ≤ a N := by
      rw [← hS, Subgroup.closure_le]
      intro s hs
      have hsF : s ∈ F := hSfin.mem_toFinset.mpr hs
      have hle : idx s hs ≤ N := by
        have := Finset.le_sup (f := fun x ↦ if hx : x ∈ S then idx x hx else 0) hsF
        simpa [hs] using this
      exact a.monotone hle (hidx s hs)
    exact (le_iSup a m).trans hHinf

/-- Every group `G` in which every subgroup `H : Subgroup G` satisfies `Group.FG H` has a
Noetherian subgroup lattice (`WellFoundedGT (Subgroup G)`). -/
theorem wellFoundedGT_of_forall_fg (h : ∀ H : Subgroup G, Group.FG H) :
    WellFoundedGT (Subgroup G) :=
  wellFoundedGT_iff_forall_fg.mpr fun H ↦ (Group.fg_iff_subgroup_fg H).mp (h H)

end ArbitraryGroup

section ChainAndMaximal

variable {G : Type*} [Group G] [WellFoundedGT (Subgroup G)]

/-- In a group `G` with a Noetherian subgroup lattice (`[WellFoundedGT (Subgroup G)]`), every
monotone sequence `H : ℕ → Subgroup G` stabilizes at some index `N : ℕ`. -/
theorem exists_forall_ge_eq_of_monotone {H : ℕ → Subgroup G} (hH : Monotone H) :
    ∃ N : ℕ, ∀ n ≥ N, H n = H N := by
  obtain ⟨N, hN⟩ := WellFoundedGT.monotone_chain_condition ⟨H, hH⟩
  exact ⟨N, fun n hn ↦ (hN n hn).symm⟩

/-- In a group `G` with a Noetherian subgroup lattice (`[WellFoundedGT (Subgroup G)]`), every
nonempty collection `𝒮 : Set (Subgroup G)` of subgroups contains a maximal element. -/
theorem exists_maximal_of_nonempty {𝒮 : Set (Subgroup G)} (h𝒮 : 𝒮.Nonempty) :
    ∃ M ∈ 𝒮, Maximal (· ∈ 𝒮) M := by
  obtain ⟨M, hM⟩ := exists_maximal_of_wellFoundedGT (· ∈ 𝒮) h𝒮
  exact ⟨M, hM.prop, hM⟩

end ChainAndMaximal

end Subgroup

namespace Group.IsPolycyclic

/-- Every polycyclic group has a Noetherian subgroup lattice (`WellFoundedGT (Subgroup G)`), since
every subgroup of a polycyclic group is polycyclic and hence finitely generated. -/
instance instWellFoundedGTSubgroup {G : Type*} [Group G]
    [Group.IsPolycyclic G] : WellFoundedGT (Subgroup G) :=
  Subgroup.wellFoundedGT_of_forall_fg fun _ ↦ inferInstance

end Group.IsPolycyclic

/-- Every finitely generated nilpotent group has a Noetherian subgroup lattice
(`WellFoundedGT (Subgroup G)`). -/
theorem Subgroup.wellFoundedGT_of_fg_of_isNilpotent {G : Type*} [Group G] [Group.FG G]
    [Group.IsNilpotent G] : WellFoundedGT (Subgroup G) := by
  have : Group.IsPolycyclic G := Group.IsPolycyclic.of_fg_isNilpotent
  infer_instance

namespace Group.IsVirtuallyPolycyclic

/-- Every virtually polycyclic group has a Noetherian subgroup lattice
(`WellFoundedGT (Subgroup G)`), because every subgroup of a virtually polycyclic group is
virtually polycyclic and hence finitely generated by Schreier's finite-index generation
equivalence. -/
instance instWellFoundedGTSubgroup {G : Type*} [Group G]
    [Group.IsVirtuallyPolycyclic G] : WellFoundedGT (Subgroup G) :=
  Subgroup.wellFoundedGT_of_forall_fg fun H ↦ by
    obtain ⟨P, _, _⟩ := Group.IsVirtuallyPolycyclic.exists_finiteIndex_isPolycyclic (G := H)
    exact (Group.fg_iff_fg_of_finiteIndex P).mpr inferInstance

end Group.IsVirtuallyPolycyclic

end NoetherianSubgroups

/-! ### Hirsch's Residual Finiteness Theorem and Mal'cev Hopficity -/

namespace Group

section CyclicAndExtension

/-- Every cyclic group (finite or infinite cyclic) is residually finite. -/
instance instResiduallyFiniteOfIsCyclic {G : Type*} [Group G] [IsCyclic G] :
    Group.ResiduallyFinite G := by
  by_cases hfin : Finite G
  · infer_instance
  · have : Infinite G := not_finite_iff_infinite.mp hfin
    exact (MulEquiv.residuallyFinite_iff intCyclicMulEquiv).mp inferInstance

/-- If `Nbar` is a finite normal subgroup of `Q` with cyclic quotient `Q ⧸ Nbar`, then `Q` contains
a finite-index subgroup `L ≤ Q` having trivial intersection `L ⊓ Nbar = ⊥` with `Nbar`. -/
private lemma exists_finiteIndex_disjoint_of_finite_normal_isCyclic_quotient
    {Q : Type*} [Group Q] (Nbar : Subgroup Q) [Nbar.Normal] [Finite Nbar]
    [IsCyclic (Q ⧸ Nbar)] :
    ∃ L : Subgroup Q, L.FiniteIndex ∧ L ⊓ Nbar = ⊥ := by
  let Z : Subgroup Q := Subgroup.centralizer (Nbar : Set Q)
  have hker : (MulAut.conjNormal (H := Nbar)).ker = Z := by
    ext q
    simp only [MonoidHom.mem_ker, DFunLike.ext_iff, Subtype.ext_iff, MulAut.conjNormal_apply,
      MulAut.one_apply, mul_inv_eq_iff_eq_mul, Subtype.forall, Z, Subgroup.mem_centralizer_iff,
      SetLike.mem_coe]
    exact forall₂_congr fun _ _ ↦ eq_comm
  have hZ_fi : Z.FiniteIndex := by
    rw [← hker]
    exact Subgroup.finiteIndex_ker (MulAut.conjNormal (H := Nbar))
  let C : Subgroup Z := Nbar.subgroupOf Z
  have hC_fin : Finite C :=
    Finite.of_injective (fun x : C ↦ (⟨x.val.val, x.property⟩ : Nbar)) fun _ _ h ↦
      Subtype.ext (Subtype.ext (congrArg (Subtype.val : Nbar → Q) h))
  let φZ : Z →* Q ⧸ Nbar := (QuotientGroup.mk' Nbar).comp Z.subtype
  have hker_φZ : φZ.ker = C := by
    ext z
    simp [φZ, C, MonoidHom.mem_ker, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  have hZquot_cyc : IsCyclic (Z ⧸ C) := by
    let ι : (Z ⧸ C) →* Q ⧸ Nbar :=
      (QuotientGroup.kerLift φZ).comp (QuotientGroup.quotientMulEquivOfEq hker_φZ.symm).toMonoidHom
    exact isCyclic_of_injective ι ((QuotientGroup.kerLift_injective φZ).comp
      (QuotientGroup.quotientMulEquivOfEq hker_φZ.symm).injective)
  by_cases hfinZQ : Finite (Z ⧸ C)
  · have hC_fi_in_Z : C.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    have hZ_fin : Finite Z :=
      (Subgroup.finite_iff_finite_and_finiteIndex C).mpr ⟨hC_fin, hC_fi_in_Z⟩
    have hQ_fin : Finite Q :=
      (Subgroup.finite_iff_finite_and_finiteIndex Z).mpr ⟨hZ_fin, hZ_fi⟩
    exact ⟨⊥, Subgroup.finiteIndex_bot_iff.mpr hQ_fin, bot_inf_eq Nbar⟩
  · have : Infinite (Z ⧸ C) := not_finite_iff_infinite.mp hfinZQ
    obtain ⟨zbar, hzbar⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hZquot_cyc
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective zbar
    let K₀ : Subgroup Z := Subgroup.zpowers z
    have hdisj_Z : K₀ ⊓ C = ⊥ := by
      rw [eq_bot_iff]
      intro x ⟨hxK₀, hxC⟩
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hxK₀
      have hqk : (intEquivOfZPowersEqTop (z : Z ⧸ C) hzbar) (Multiplicative.ofAdd k) = 1 := by
        change ((z : Z ⧸ C) ^ k) = 1
        rw [← QuotientGroup.mk_zpow]
        exact (QuotientGroup.eq_one_iff _).mpr hxC
      have hk0 : k = 0 := Multiplicative.ofAdd.injective
        ((intEquivOfZPowersEqTop (z : Z ⧸ C) hzbar).injective
          (hqk.trans (map_one _).symm))
      simp [hk0]
    have hC_central : C ≤ Subgroup.center Z := fun c hc ↦
      Subgroup.mem_center_iff.mpr fun y ↦ Subtype.ext (y.property c.val hc).symm
    have : IsMulCommutative Z :=
      (QuotientGroup.mk' C).isMulCommutative_of_isCyclic_of_ker_le_center
        ((QuotientGroup.ker_mk' C).trans_le hC_central)
    let fC : C →* Z ⧸ K₀ := (QuotientGroup.mk' K₀).comp C.subtype
    have hfC_surj : Function.Surjective fC := by
      intro q
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
      have hybar : (y : Z ⧸ C) ∈ Subgroup.zpowers (z : Z ⧸ C) := hzbar ▸ Subgroup.mem_top _
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hybar
      have hrel : (z ^ k)⁻¹ * y ∈ C := QuotientGroup.eq.mp (by simpa using hk)
      refine ⟨⟨y * (z ^ k)⁻¹, by rwa [mul_comm' y (z ^ k)⁻¹]⟩, ?_⟩
      change (((y * (z ^ k)⁻¹ : Z) : Z ⧸ K₀)) = (y : Z ⧸ K₀)
      rw [QuotientGroup.eq]
      have hzk : (y * (z ^ k)⁻¹)⁻¹ * y = z ^ k := by group
      rw [hzk]
      exact Subgroup.zpow_mem_zpowers z k
    have : Finite (Z ⧸ K₀) := Finite.of_surjective fC hfC_surj
    have hK₀_fi : K₀.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    let L : Subgroup Q := K₀.map Z.subtype
    have hL_fi : L.FiniteIndex :=
      ⟨by
        rw [Subgroup.index_map_subtype]
        exact mul_ne_zero hK₀_fi.index_ne_zero hZ_fi.index_ne_zero⟩
    have hL_disj : L ⊓ Nbar = ⊥ := by
      rw [eq_bot_iff]
      rintro x ⟨⟨w, hwK₀, rfl⟩, hxN⟩
      have hw1 : w = 1 := Subgroup.mem_bot.mp (hdisj_Z ▸ ⟨hwK₀, hxN⟩)
      simp [hw1]
    exact ⟨L, hL_fi, hL_disj⟩

/-- **Hirsch's cyclic-quotient extension theorem**: if `N` is a finitely generated residually
finite normal subgroup of `G` with cyclic quotient `G ⧸ N`, then `G` is residually finite. -/
theorem residuallyFinite_of_fg_normal_of_isCyclic_quotient {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] [Group.FG N] [Group.ResiduallyFinite N] [IsCyclic (G ⧸ N)] :
    Group.ResiduallyFinite G := by
  rw [Group.residuallyFinite_iff_exists_finiteIndexNormalSubgroup]
  intro g hg
  let π : G →* G ⧸ N := QuotientGroup.mk' N
  by_cases hgN : g ∈ N
  · have hgN_ne : (⟨g, hgN⟩ : N) ≠ 1 := fun h1 ↦ hg (congrArg Subtype.val h1)
    obtain ⟨K, hK_fi, hgK⟩ :=
      Group.residuallyFinite_iff_exists_finiteIndex.mp ‹Group.ResiduallyFinite N› ⟨g, hgN⟩ hgN_ne
    have hm0 : K.index ≠ 0 := hK_fi.index_ne_zero
    have : Finite ↥(Group.subgroupsOfIndex N K.index) :=
      Group.HasFiniteSubgroupGrowth.finite_subgroupsOfIndex hm0
    let M₀ : Subgroup N := ⨅ H : ↥(Group.subgroupsOfIndex N K.index), H.val
    have : M₀.FiniteIndex := Subgroup.finiteIndex_iInf fun H ↦
      Group.finiteIndex_of_mem_subgroupsOfIndex hm0 H.property
    have : M₀.Characteristic := Subgroup.characteristic_iff_le_comap.mpr fun φ x hx ↦ by
      rw [Subgroup.mem_comap, Subgroup.mem_iInf]
      intro H
      have hmem : H.val.comap φ.toMonoidHom ∈ Group.subgroupsOfIndex N K.index := by
        rw [Group.mem_subgroupsOfIndex_iff,
          Subgroup.index_comap_of_surjective H.val φ.surjective]
        exact Group.mem_subgroupsOfIndex_iff.mp H.property
      exact Subgroup.mem_iInf.mp hx ⟨_, hmem⟩
    have hgM₀ : (⟨g, hgN⟩ : N) ∉ M₀ := fun hmem ↦
      hgK (Subgroup.mem_iInf.mp hmem ⟨K, Group.mem_subgroupsOfIndex_iff.mpr rfl⟩)
    let M : Subgroup G := M₀.map N.subtype
    have hMN : M ≤ N := Subgroup.map_subtype_le M₀
    have hgM : g ∉ M := by
      rintro ⟨n, hnM₀, hng⟩
      exact hgM₀ ((Subtype.ext hng : n = ⟨g, hgN⟩) ▸ hnM₀)
    let πM : G →* G ⧸ M := QuotientGroup.mk' M
    let Nbar : Subgroup (G ⧸ M) := N.map πM
    have : Finite Nbar := by
      have : Finite (N ⧸ M₀) := Subgroup.finite_quotient_of_finiteIndex
      let θ : N →* Nbar := (πM.comp N.subtype).codRestrict Nbar fun n ↦ ⟨n.val, n.property, rfl⟩
      let ψ : N ⧸ M₀ →* Nbar := QuotientGroup.lift M₀ θ fun n hn ↦ Subtype.ext <| by
        change πM n.val = 1
        exact (QuotientGroup.eq_one_iff n.val).mpr ⟨n, hn, rfl⟩
      refine Finite.of_surjective ψ ?_
      rintro ⟨_, ⟨x, hxN, rfl⟩⟩
      exact ⟨QuotientGroup.mk ⟨x, hxN⟩, rfl⟩
    have : IsCyclic ((G ⧸ M) ⧸ Nbar) :=
      isCyclic_of_surjective (QuotientGroup.quotientQuotientEquivQuotient M N hMN).symm.toMonoidHom
        (QuotientGroup.quotientQuotientEquivQuotient M N hMN).symm.surjective
    obtain ⟨L₀, _, hL₀_disj⟩ :=
      exists_finiteIndex_disjoint_of_finite_normal_isCyclic_quotient Nbar
    let Lbar : FiniteIndexNormalSubgroup (G ⧸ M) := .ofSubgroup L₀.normalCore
    refine ⟨Lbar.comap πM, fun hgL ↦ ?_⟩
    have hπMg_L₀ : πM g ∈ L₀ := L₀.normalCore_le hgL
    have hπMg_Nbar : πM g ∈ Nbar := ⟨g, hgN, rfl⟩
    have hπMg_one : πM g = 1 := Subgroup.mem_bot.mp (hL₀_disj ▸ ⟨hπMg_L₀, hπMg_Nbar⟩)
    exact hgM ((QuotientGroup.eq_one_iff g).mp hπMg_one)
  · have hπg : π g ≠ 1 := fun h1 ↦ hgN ((QuotientGroup.eq_one_iff g).mp h1)
    obtain ⟨Lbar, hLbar⟩ := Group.exists_finiteIndexNormalSubgroup_notMem (π g) hπg
    exact ⟨Lbar.comap π, hLbar⟩

end CyclicAndExtension

section PolycyclicAndVirtual

/-- **Hirsch's theorem**: every polycyclic group is residually finite. -/
instance (priority := 100) IsPolycyclic.instResiduallyFinite {G : Type*} [Group G]
    [IsPolycyclic G] : Group.ResiduallyFinite G := by
  obtain ⟨r, S, hS⟩ := IsPolycyclic.exists_isPolycyclicSeries (G := G)
  have hchain : ∀ j : Fin (r + 1), Group.ResiduallyFinite ↥(S j) := fun j ↦ by
    refine Fin.induction ?_ ?_ j
    · have : Subsingleton ↥(S 0) := (MulEquiv.subgroupCongr hS.bot_eq).toEquiv.subsingleton
      infer_instance
    · intro i ih
      let K : Subgroup ↥(S i.succ) := (S i.castSucc).subgroupOf (S i.succ)
      have : K.Normal := hS.normal_subgroupOf i
      have : IsCyclic (↥(S i.succ) ⧸ K) := hS.isCyclic_quotient i
      have : Group.ResiduallyFinite ↥K :=
        (MulEquiv.residuallyFinite_iff (Subgroup.subgroupOfEquivOfLe (hS.castSucc_le_succ i))).mpr
          ih
      exact residuallyFinite_of_fg_normal_of_isCyclic_quotient K
  exact (MulEquiv.residuallyFinite_iff
    ((MulEquiv.subgroupCongr hS.last_eq).trans Subgroup.topEquiv)).mp (hchain (Fin.last r))

/-- Every polycyclic group is Hopfian (by Hirsch's residual finiteness theorem and Mal'cev's
theorem). -/
theorem IsPolycyclic.isHopfian {G : Type*} [Group G] [IsPolycyclic G] : Group.IsHopfian G :=
  inferInstance

/-- Upward finite-index permanence of residual finiteness: if `P ≤ G` is a finite-index subgroup
that is residually finite, then `G` is residually finite. -/
theorem residuallyFinite_of_finiteIndex {G : Type*} [Group G] {P : Subgroup G}
    [hP : P.FiniteIndex] [Group.ResiduallyFinite P] : Group.ResiduallyFinite G := by
  rw [Group.residuallyFinite_iff_exists_finiteIndex]
  intro g hg
  let N : Subgroup G := P.normalCore
  by_cases hgN : g ∈ N
  · have hgP : g ∈ P := P.normalCore_le hgN
    have hgP_ne : (⟨g, hgP⟩ : P) ≠ 1 := fun h1 ↦ hg (congrArg Subtype.val h1)
    obtain ⟨K, hK_fi, hgK⟩ :=
      Group.residuallyFinite_iff_exists_finiteIndex.mp ‹Group.ResiduallyFinite P› ⟨g, hgP⟩ hgP_ne
    refine ⟨K.map P.subtype, ⟨?_⟩, ?_⟩
    · rw [Subgroup.index_map_subtype]
      exact mul_ne_zero hK_fi.index_ne_zero hP.index_ne_zero
    · rintro ⟨x, hxK, hxg⟩
      exact hgK ((Subtype.ext hxg : x = ⟨g, hgP⟩) ▸ hxK)
  · exact ⟨N, inferInstance, hgN⟩

/-- Two-way finite-index permanence of residual finiteness: for any finite-index subgroup `P ≤ G`,
`P` is residually finite if and only if `G` is residually finite. -/
theorem residuallyFinite_iff_of_finiteIndex {G : Type*} [Group G] (P : Subgroup G)
    [P.FiniteIndex] : Group.ResiduallyFinite P ↔ Group.ResiduallyFinite G :=
  ⟨fun _ ↦ residuallyFinite_of_finiteIndex (P := P), fun _ ↦ inferInstance⟩

/-- Every virtually polycyclic group is residually finite. -/
instance (priority := 100) IsVirtuallyPolycyclic.instResiduallyFinite {G : Type*} [Group G]
    [IsVirtuallyPolycyclic G] : Group.ResiduallyFinite G := by
  obtain ⟨P, _, _⟩ := IsVirtuallyPolycyclic.exists_finiteIndex_isPolycyclic (G := G)
  exact residuallyFinite_of_finiteIndex (P := P)

/-- Every finitely generated virtually polycyclic group is Hopfian (in fact any virtually
polycyclic group is finitely generated and residually finite, hence Hopfian). -/
theorem IsVirtuallyPolycyclic.isHopfian {G : Type*} [Group G] [Group.FG G]
    [IsVirtuallyPolycyclic G] : Group.IsHopfian G :=
  inferInstance

/-- **Hirsch's theorem (nilpotent case)**: every finitely generated nilpotent group is residually
finite. -/
theorem residuallyFinite_of_fg_of_isNilpotent {G : Type*} [Group G] [Group.FG G]
    [Group.IsNilpotent G] : Group.ResiduallyFinite G := by
  have : IsPolycyclic G := IsPolycyclic.of_fg_isNilpotent
  infer_instance

/-- **Mal'cev's theorem for nilpotent groups**: every finitely generated nilpotent group is
Hopfian. -/
theorem isHopfian_of_fg_of_isNilpotent {G : Type*} [Group G] [Group.FG G]
    [Group.IsNilpotent G] : Group.IsHopfian G :=
  ResiduallyFinite.isHopfian residuallyFinite_of_fg_of_isNilpotent

/-- Every finitely generated virtually nilpotent group is residually finite. -/
theorem residuallyFinite_of_fg_of_isVirtuallyNilpotent {G : Type*} [Group G] [Group.FG G]
    (h : Group.IsVirtuallyNilpotent G) : Group.ResiduallyFinite G := by
  have : IsVirtuallyPolycyclic G := IsVirtuallyPolycyclic.of_fg_isVirtuallyNilpotent h
  infer_instance

/-- Every finitely generated virtually nilpotent group is Hopfian. -/
theorem isHopfian_of_fg_of_isVirtuallyNilpotent {G : Type*} [Group G] [Group.FG G]
    (h : Group.IsVirtuallyNilpotent G) : Group.IsHopfian G :=
  ResiduallyFinite.isHopfian (residuallyFinite_of_fg_of_isVirtuallyNilpotent h)

end PolycyclicAndVirtual

end Group

/-! ### Domain-Authentic `[Nontrivial]` Separation Witnesses -/

section SeparationWitnesses

namespace DihedralGroup

/-- The infinite non-commutative polycyclic group `DihedralGroup 0` is residually finite, Hopfian,
and has a Noetherian subgroup lattice (`WellFoundedGT (Subgroup (DihedralGroup 0))`). -/
theorem residuallyFinite_isHopfian_wellFoundedGT_zero :
    Infinite (DihedralGroup 0) ∧
      ¬ IsMulCommutative (DihedralGroup 0) ∧
      Group.ResiduallyFinite (DihedralGroup 0) ∧
      Group.IsHopfian (DihedralGroup 0) ∧
      WellFoundedGT (Subgroup (DihedralGroup 0)) :=
  ⟨inferInstance, not_isMulCommutative_zero, inferInstance, inferInstance, inferInstance⟩

end DihedralGroup

namespace Group

/-- The subgroup lattice of `Multiplicative ℚ` does not satisfy the ascending chain condition
(`¬ WellFoundedGT (Subgroup (Multiplicative ℚ))`), since `Multiplicative ℚ` itself (`⊤`) is not
finitely generated. -/
theorem not_wellFoundedGT_subgroup_multiplicative_rat :
    ¬ WellFoundedGT (Subgroup (Multiplicative ℚ)) := by
  intro hwf
  exact not_fg_multiplicative_rat
    (Group.fg_def.mpr (Subgroup.wellFoundedGT_iff_forall_fg.mp hwf ⊤))

/-- The divisible group `Multiplicative ℚ` is infinite and nilpotent (being commutative), yet fails
both residual finiteness and the ascending chain condition on subgroups, demonstrating that finite
generation is essential in Hirsch's residual finiteness and Noetherian subgroup theorems. -/
theorem nilpotent_not_residuallyFinite_not_wellFoundedGT_multiplicative_rat :
    Infinite (Multiplicative ℚ) ∧
      Group.IsNilpotent (Multiplicative ℚ) ∧
      ¬ Group.ResiduallyFinite (Multiplicative ℚ) ∧
      ¬ WellFoundedGT (Subgroup (Multiplicative ℚ)) :=
  ⟨inferInstance, inferInstance, not_residuallyFinite_multiplicative_rat,
    not_wellFoundedGT_subgroup_multiplicative_rat⟩

end Group

end SeparationWitnesses

end
