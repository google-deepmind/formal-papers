module

public import PaperLib.GroupTheory.QuotientGroup.Butterfly
public import PaperLib.GroupTheory.SubgroupGrowth.Polycyclic
public import Mathlib.GroupTheory.Torsion
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic

/-!
# Hirsch Length of Polycyclic and Finitely Generated Nilpotent Groups

Kurt Hirsch proved in 1938 that the number of infinite cyclic factors of a polycyclic series of a
polycyclic group `G` is an intrinsic invariant `Group.hirschLength G`. Using Schreier's subnormal
refinement theorem (`Subgroup.SubnormalSeries.exists_common_refinement`), we establish refinement
and series invariance of `Subgroup.SubnormalSeries.hirschLength`, extension and product additivity,
finiteness and torsion criteria, subgroup monotonicity, finite-index invariance, and concrete
evaluations on `Multiplicative ℤ`, `Fin d → Multiplicative ℤ`, `DihedralGroup 0`, and
`TauCeti.HeisenbergGroup ℤ`.

## Main declarations

* `Subgroup.SubnormalSeries.IsPolycyclic`, `Subgroup.IsPolycyclicSeries.toSubnormalSeries`,
  `Subgroup.SubnormalSeries.IsPolycyclic.isPolycyclicSeries`,
  `Group.isPolycyclic_iff_exists_subnormalSeries`: bridge between `SubnormalSeries` and
  `IsPolycyclicSeries` / `Group.IsPolycyclic`.
* `Subgroup.SubnormalSeries.hirschLength`, `Subgroup.SubnormalSeries.Equivalent.hirschLength_eq`,
  `Group.hirschLength`: infinite-factor count of a subnormal series and Hirsch length of a group.
* `Subgroup.finite_quotient_chain_of_finite`, `Subgroup.existsUnique_infinite_quotient_chain`,
  `Subgroup.finite_quotient_chain_of_ne`: cyclic subgroup chain dichotomy.
* `Subgroup.SubnormalSeries.IsPolycyclic.hirschLength_eq_of_isRefinement`,
  `Subgroup.SubnormalSeries.hirschLength_eq_of_isPolycyclic`,
  `Subgroup.SubnormalSeries.IsPolycyclic.hirschLength_eq`,
  `Subgroup.IsPolycyclicSeries.hirschLength_eq`, `MulEquiv.hirschLength_eq`: **Schreier refinement
  invariance and uniqueness** of Hirsch length.
* `Group.hirschLength_eq_add_quotient`, `Group.hirschLength_prod`, `Group.hirschLength_pi`,
  `Group.hirschLength_eq_zero_iff_finite`, `Group.finite_iff_isMulTorsion_of_isPolycyclic`,
  `Group.hirschLength_eq_zero_iff_isMulTorsion`, `Group.hirschLength_subgroup_le`,
  `Group.hirschLength_eq_of_finiteIndex`: additivity, finiteness, torsion, and subgroup bounds.
* `Group.hirschLength_multiplicative_int`, `Group.hirschLength_pi_fin_multiplicative_int`,
  `DihedralGroup.hirschLength_zero`, `TauCeti.HeisenbergGroup.instIsPolycyclicInt`,
  `TauCeti.HeisenbergGroup.hirschLength_int`: concrete evaluations and `[Nontrivial]` witnesses.
-/

@[expose] public section

namespace Subgroup
section PolycyclicBridge
variable {G : Type*} [Group G]

/-- A subnormal series `s` of `G` is *polycyclic* if every factor group `s.Factor i` is cyclic. -/
def SubnormalSeries.IsPolycyclic (s : SubnormalSeries G) : Prop :=
  ∀ i : Fin s.length, IsCyclic (s.Factor i)

/-- Definitional unfolding of `Subgroup.SubnormalSeries.IsPolycyclic`. -/
theorem SubnormalSeries.isPolycyclic_def (s : SubnormalSeries G) :
    s.IsPolycyclic = ∀ i : Fin s.length, IsCyclic (s.Factor i) := rfl

/-- A subnormal series `s` of `G` is polycyclic if and only if every factor group `s.Factor i` is
cyclic. -/
@[simp, grind =] theorem SubnormalSeries.isPolycyclic_iff {s : SubnormalSeries G} :
    s.IsPolycyclic ↔ ∀ i : Fin s.length, IsCyclic (s.Factor i) := Iff.rfl

/-- Bundles an unbundled polycyclic series `S : Fin (r + 1) → Subgroup G` into a
`Subgroup.SubnormalSeries G` of length `r`. -/
def IsPolycyclicSeries.toSubnormalSeries {r : ℕ} {S : Fin (r + 1) → Subgroup G}
    (hS : IsPolycyclicSeries S) : SubnormalSeries G where
  toRelSeries := { length := r, toFun := S, step := fun i ↦
    isNormalStep_iff.mpr ⟨hS.castSucc_le_succ i, hS.normal_subgroupOf i⟩ }
  head_eq_bot := hS.bot_eq
  last_eq_top := hS.last_eq

/-- Definitional unfolding of `Subgroup.IsPolycyclicSeries.toSubnormalSeries`. -/
theorem IsPolycyclicSeries.toSubnormalSeries_def {r : ℕ} {S : Fin (r + 1) → Subgroup G}
    (hS : IsPolycyclicSeries S) : hS.toSubnormalSeries =
      ⟨{ length := r, toFun := S, step := fun i ↦
         isNormalStep_iff.mpr ⟨hS.castSucc_le_succ i, hS.normal_subgroupOf i⟩ },
       hS.bot_eq, hS.last_eq⟩ := rfl

/-- The length of the `SubnormalSeries` associated to an `r`-step `IsPolycyclicSeries` is `r`. -/
@[simp, grind =] theorem IsPolycyclicSeries.length_toSubnormalSeries {r : ℕ}
    {S : Fin (r + 1) → Subgroup G} (hS : IsPolycyclicSeries S) :
    hS.toSubnormalSeries.length = r := rfl

/-- The `j`-th subgroup of `hS.toSubnormalSeries` is `S j`. -/
@[simp, grind =] theorem IsPolycyclicSeries.toSubnormalSeries_apply {r : ℕ}
    {S : Fin (r + 1) → Subgroup G} (hS : IsPolycyclicSeries S) (j : Fin (r + 1)) :
    (hS.toSubnormalSeries : Fin (hS.toSubnormalSeries.length + 1) → Subgroup G) j = S j := rfl

/-- The `SubnormalSeries` associated to an `IsPolycyclicSeries` has cyclic factors. -/
theorem IsPolycyclicSeries.isPolycyclic_toSubnormalSeries {r : ℕ} {S : Fin (r + 1) → Subgroup G}
    (hS : IsPolycyclicSeries S) : hS.toSubnormalSeries.IsPolycyclic :=
  fun i ↦ hS.isCyclic_quotient i

/-- Every `SubnormalSeries` with cyclic factors defines an unbundled `IsPolycyclicSeries`. -/
theorem SubnormalSeries.IsPolycyclic.isPolycyclicSeries {s : SubnormalSeries G}
    (hs : s.IsPolycyclic) : IsPolycyclicSeries s :=
  isPolycyclicSeries_iff.mpr ⟨s.apply_zero, s.apply_last, fun i ↦ (s.step i).le,
    fun i ↦ ⟨(s.step i).normal_subgroupOf, hs i⟩⟩
end PolycyclicBridge

namespace SubnormalSeries
section SeriesHirschLength
variable {G : Type*} [Group G]

/-- The *infinite-factor count* `h(s)` of a subnormal series `s` of `G`: the number of step indices
`i : Fin s.length` whose factor group `s.Factor i` is infinite. -/
noncomputable def hirschLength (s : SubnormalSeries G) : ℕ := by
  classical exact (Finset.univ.filter fun i : Fin s.length ↦ Infinite (s.Factor i)).card

/-- Definitional unfolding of `Subgroup.SubnormalSeries.hirschLength`. -/
theorem hirschLength_def (s : SubnormalSeries G) :
    s.hirschLength = @Finset.card (Fin s.length) (@Finset.filter (Fin s.length)
      (fun i ↦ Infinite (s.Factor i)) (Classical.decPred _) Finset.univ) := rfl

variable (G) in
private noncomputable def botTopFactorZeroMulEquiv : (botTop G).Factor ⟨0, by simp⟩ ≃* G := by
  let s := botTop G; let i₀ : Fin s.length := ⟨0, by simp [s]⟩
  have hlo : s i₀.castSucc = ⊥ := s.apply_zero; have hhi : s i₀.succ = ⊤ := s.apply_last
  have : ((s i₀.castSucc).subgroupOf (s i₀.succ)).Normal := (s.step i₀).normal_subgroupOf
  have : ((⊥ : Subgroup G).subgroupOf (⊤ : Subgroup G)).Normal :=
    (Subgroup.bot_subgroupOf (⊤ : Subgroup G)).symm ▸ inferInstance
  exact ((QuotientGroup.equivQuotientSubgroupOfOfEq hlo hhi).trans
    (QuotientGroup.quotientMulEquivOfEq (Subgroup.bot_subgroupOf ⊤))).trans
    (QuotientGroup.quotientBot.trans Subgroup.topEquiv)

private lemma botTop_isPolycyclic_of_isCyclic [IsCyclic G] : (botTop G).IsPolycyclic :=
  isPolycyclic_iff.mpr fun i ↦
    (Fin.ext (by have := i.isLt; simp at this; omega) : i = ⟨0, by simp⟩) ▸
      (botTopFactorZeroMulEquiv G).isCyclic.mpr inferInstance

variable (G) in
/-- For a finite group `G`, the `1`-step series `⊥ ⊴ ⊤` has infinite-factor count `0`. -/
@[simp] theorem hirschLength_botTop_of_finite [Finite G] : (botTop G).hirschLength = 0 := by
  rw [hirschLength]; classical rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i _
  exact (Fin.ext (by have := i.isLt; simp at this; omega) : i = ⟨0, by simp⟩) ▸
    not_infinite_iff_finite.mpr (Finite.of_equiv G (botTopFactorZeroMulEquiv G).symm.toEquiv)

variable (G) in
/-- For an infinite group `G`, the `1`-step series `⊥ ⊴ ⊤` has infinite-factor count `1`. -/
@[simp] theorem hirschLength_botTop_of_infinite [Infinite G] : (botTop G).hirschLength = 1 := by
  rw [hirschLength]; classical
  have hsing : (Finset.univ.filter fun i : Fin (botTop G).length ↦
      Infinite ((botTop G).Factor i)) = {⟨0, by simp⟩} := by
    ext i; rw [show i = ⟨0, by simp⟩ from Fin.ext (by have := i.isLt; simp at this; omega)]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact iff_of_true ((botTopFactorZeroMulEquiv G).toEquiv.infinite_iff.mpr inferInstance) trivial
  rw [hsing, Finset.card_singleton]

/-- Equivalent subnormal series have the same infinite-factor count. -/
theorem Equivalent.hirschLength_eq {s₁ s₂ : SubnormalSeries G} (h : s₁.Equivalent s₂) :
    s₁.hirschLength = s₂.hirschLength := by
  rw [hirschLength, hirschLength]; classical
  obtain ⟨σ, hφ⟩ := equivalent_iff.mp h
  refine Finset.card_bij (fun i _ ↦ σ i)
    (fun i hi ↦ let ⟨e⟩ := hφ i; Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      e.toEquiv.infinite_iff.mp (Finset.mem_filter.mp hi).2⟩)
    (fun _ _ _ _ hσ ↦ σ.injective hσ) fun j hj ↦ ?_
  obtain ⟨e⟩ := hφ (σ.symm j)
  have hj_inf : Infinite (s₂.Factor (σ (σ.symm j))) := by
    rw [σ.apply_symm_apply]; exact (Finset.mem_filter.mp hj).2
  exact ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.toEquiv.infinite_iff.mpr hj_inf⟩,
    σ.apply_symm_apply j⟩
end SeriesHirschLength
end SubnormalSeries
end Subgroup

namespace Group
/-- A group `G` is polycyclic if and only if it admits a `Subgroup.SubnormalSeries` whose factor
groups are all cyclic. -/
theorem isPolycyclic_iff_exists_subnormalSeries {G : Type*} [Group G] :
    IsPolycyclic G ↔ ∃ s : Subgroup.SubnormalSeries G, s.IsPolycyclic :=
  ⟨fun h ↦ let ⟨_, _, hS⟩ := isPolycyclic_iff.mp h
    ⟨hS.toSubnormalSeries, hS.isPolycyclic_toSubnormalSeries⟩,
   fun ⟨s, hs⟩ ↦ isPolycyclic_iff.mpr ⟨s.length, s, hs.isPolycyclicSeries⟩⟩

/-- The *Hirsch length* `h(G)` of a group `G`: the infinite-factor count of a polycyclic subnormal
series of `G` when `G` is polycyclic, and `0` when `G` is not polycyclic. -/
noncomputable def hirschLength (G : Type*) [Group G] : ℕ := by
  classical exact if h : IsPolycyclic G then
    ((isPolycyclic_iff_exists_subnormalSeries.mp h).choose).hirschLength else 0

/-- Definitional unfolding of `Group.hirschLength`. -/
theorem hirschLength_def (G : Type*) [Group G] :
    hirschLength G = @dite ℕ (IsPolycyclic G) (Classical.dec _)
      (fun h ↦ ((isPolycyclic_iff_exists_subnormalSeries.mp h).choose).hirschLength)
      (fun _ ↦ 0) := rfl

/-- When `G` is not polycyclic, `Group.hirschLength G` takes the default value `0`. -/
@[simp, nolint simpNF]
theorem hirschLength_of_not_isPolycyclic {G : Type*} [Group G] (h : ¬ IsPolycyclic G) :
    hirschLength G = 0 := by
  rw [hirschLength_def]; classical exact dite_eq_right_iff.mpr fun hG ↦ (h hG).elim
end Group

namespace Subgroup
section CyclicChains
variable {Q : Type*} [Group Q] [IsCyclic Q]

private lemma finiteIndex_of_isCyclic_ne_bot {K : Subgroup Q} (hK : K ≠ ⊥) : K.FiniteIndex := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Q)
  let ν : Multiplicative ℤ →* Q := zpowersHom Q g
  have hν : Function.Surjective ν := fun x ↦
    let ⟨q, hq⟩ := hg x; ⟨Multiplicative.ofAdd q, (zpowersHom_apply Q g q).trans hq⟩
  let A : AddSubgroup ℤ := Subgroup.toAddSubgroup' (K.comap ν)
  have hAne : A ≠ ⊥ := fun hbot ↦ hK <| by
    have hcb : K.comap ν = ⊥ := Subgroup.toAddSubgroup'.injective hbot
    rw [← Subgroup.map_comap_eq_self_of_surjective hν K, hcb, Subgroup.map_bot]
  obtain ⟨⟨d, hdA⟩, hdgen⟩ := (AddSubgroup.isAddCyclic A).exists_generator
  have hd_eq : A = AddSubgroup.zmultiples d := le_antisymm
    (fun x hx ↦ let ⟨n, hn⟩ := hdgen ⟨x, hx⟩
      AddSubgroup.mem_zmultiples_iff.mpr ⟨n, congrArg Subtype.val hn⟩)
    (AddSubgroup.zmultiples_le.mpr hdA)
  refine ⟨?_⟩; rw [← Subgroup.index_comap_of_surjective K hν]; change A.index ≠ 0
  rw [hd_eq, Int.index_zmultiples]
  exact Int.natAbs_ne_zero.mpr fun h0 ↦ hAne (by rw [hd_eq, h0, AddSubgroup.zmultiples_zero_eq_bot])

/-- Along any chain of subgroups of a finite cyclic group `Q`, every consecutive factor
`↥(K j.succ) ⧸ (K j.castSucc).subgroupOf (K j.succ)` is finite. -/
theorem finite_quotient_chain_of_finite [Finite Q] {m : ℕ} (K : Fin (m + 1) → Subgroup Q)
    (j : Fin m) : Finite (↥(K j.succ) ⧸ (K j.castSucc).subgroupOf (K j.succ)) := by
  have : IsMulCommutative Q := IsCyclic.isMulCommutative
  infer_instance

/-- Along any monotone subgroup chain from `⊥` to `⊤` in an infinite cyclic group `Q`, there is a
unique step index `j₀` whose factor `↥(K j₀.succ) ⧸ (K j₀.castSucc).subgroupOf (K j₀.succ)` is
infinite. -/
theorem existsUnique_infinite_quotient_chain [Infinite Q] {m : ℕ} {K : Fin (m + 1) → Subgroup Q}
    (h0 : K 0 = ⊥) (hm : K (Fin.last m) = ⊤) (hmono : Monotone K) :
    ∃! j₀ : Fin m, Infinite (↥(K j₀.succ) ⧸ (K j₀.castSucc).subgroupOf (K j₀.succ)) := by
  classical
  let U : Finset (Fin (m + 1)) := Finset.univ.filter (fun t ↦ K t = ⊥)
  have h0U : (0 : Fin (m + 1)) ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ 0, h0⟩
  let tmax : Fin (m + 1) := U.max' ⟨0, h0U⟩
  have htmax_bot : K tmax = ⊥ := (Finset.mem_filter.mp (U.max'_mem ⟨0, h0U⟩)).2
  have htmax_ne_last : tmax ≠ Fin.last m := fun hlast ↦ by
    have : Subsingleton Q := ((MulEquiv.subgroupCongr (htmax_bot.symm.trans (hlast ▸ hm))).trans
      Subgroup.topEquiv).symm.toEquiv.subsingleton
    exact @not_finite Q ‹Infinite Q› Finite.of_subsingleton
  let j₀ : Fin m := ⟨tmax.val, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ tmax.isLt)
    (fun hv ↦ htmax_ne_last (Fin.ext hv))⟩
  have hj₀_succ_ne : K j₀.succ ≠ ⊥ := fun hs ↦
    absurd (U.le_max' j₀.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩))
      (not_le.mpr j₀.castSucc_lt_succ)
  have hinf_j₀ : Infinite (↥(K j₀.succ) ⧸ (K j₀.castSucc).subgroupOf (K j₀.succ)) := by
    have hsub_bot : (K j₀.castSucc).subgroupOf (K j₀.succ) = ⊥ := by
      change (K tmax).subgroupOf (K j₀.succ) = ⊥; rw [htmax_bot, Subgroup.bot_subgroupOf]
    have : (K j₀.succ).FiniteIndex := finiteIndex_of_isCyclic_ne_bot hj₀_succ_ne
    have : Infinite ↥(K j₀.succ) := by
      by_contra hfinK; have hfinK' : Finite ↥(K j₀.succ) := not_infinite_iff_finite.mp hfinK
      exact @not_finite Q ‹Infinite Q› (Nat.finite_of_card_ne_zero <| by
        rw [← (K j₀.succ).card_mul_index]
        exact mul_ne_zero (@Nat.card_pos _ _ hfinK').ne' Subgroup.FiniteIndex.index_ne_zero)
    exact Infinite.of_injective _
      ((QuotientGroup.quotientMulEquivOfEq hsub_bot).trans QuotientGroup.quotientBot).symm.injective
  refine ⟨j₀, hinf_j₀, fun j hj ↦ ?_⟩
  by_contra hjne; rcases lt_or_gt_of_ne hjne with hjlt | hjgt
  · have : Subsingleton ↥(K j.succ) :=
      (MulEquiv.subgroupCongr (le_bot_iff.mp (htmax_bot ▸ hmono hjlt))).toEquiv.subsingleton
    exact @not_finite _ hj inferInstance
  · have : (K j.castSucc).FiniteIndex :=
      finiteIndex_of_isCyclic_ne_bot fun hb ↦ hj₀_succ_ne (le_bot_iff.mp (hb ▸ hmono hjgt))
    have : ((K j.castSucc).subgroupOf (K j.succ)).FiniteIndex := inferInstance
    exact @not_finite _ hj inferInstance

/-- Along a monotone subgroup chain from `⊥` to `⊤` in an infinite cyclic group `Q`, every step
`j ≠ j₀` distinct from the unique infinite-quotient step `j₀` has a finite quotient. -/
theorem finite_quotient_chain_of_ne [Infinite Q] {m : ℕ} {K : Fin (m + 1) → Subgroup Q}
    (h0 : K 0 = ⊥) (hm : K (Fin.last m) = ⊤) (hmono : Monotone K) {j j₀ : Fin m}
    (hj₀ : Infinite (↥(K j₀.succ) ⧸ (K j₀.castSucc).subgroupOf (K j₀.succ))) (hne : j ≠ j₀) :
    Finite (↥(K j.succ) ⧸ (K j.castSucc).subgroupOf (K j.succ)) := by
  obtain ⟨t₀, _, huniq⟩ := existsUnique_infinite_quotient_chain h0 hm hmono
  exact not_infinite_iff_finite.mp fun hj ↦ hne ((huniq j hj).trans (huniq j₀ hj₀).symm)
end CyclicChains

namespace SubnormalSeries
section RefinementAndUniqueness
variable {G : Type*} [Group G]

private lemma isNormalStep_map_subgroupOf {S₀ H₁ H₂ K : Subgroup G} (hSK : IsNormalStep S₀ K)
    (hH : IsNormalStep H₁ H₂) :
    have := hSK.normal_subgroupOf
    IsNormalStep ((H₁.subgroupOf K).map (QuotientGroup.mk' (S₀.subgroupOf K)))
      ((H₂.subgroupOf K).map (QuotientGroup.mk' (S₀.subgroupOf K))) := by
  have := hSK.normal_subgroupOf; rw [isNormalStep_iff_forall_conj_mem]
  refine ⟨Subgroup.map_mono (Subgroup.subgroupOf_mono K hH.le), ?_⟩
  rintro _ ⟨⟨h, hhK⟩, hhH₁, rfl⟩ _ ⟨⟨k, hkK⟩, hkH₂, rfl⟩
  refine ⟨⟨k * h * k⁻¹, K.mul_mem (K.mul_mem hkK hhK) (K.inv_mem hkK)⟩,
    (isNormalStep_iff_forall_conj_mem.mp hH).2 h hhH₁ k hkH₂, ?_⟩
  simp only [← map_inv, ← map_mul]; rfl

private lemma nonempty_mulEquiv_quotient_map_of_isNormalStep {S₀ H₁ H₂ K : Subgroup G}
    (hSK : IsNormalStep S₀ K) (hH : IsNormalStep H₁ H₂) (hSH₁ : S₀ ≤ H₁) (hH₂K : H₂ ≤ K) :
    have := hSK.normal_subgroupOf; have := hH.normal_subgroupOf
    have := (isNormalStep_map_subgroupOf hSK hH).normal_subgroupOf
    Nonempty ((↥H₂ ⧸ H₁.subgroupOf H₂) ≃*
      (↥((H₂.subgroupOf K).map (QuotientGroup.mk' (S₀.subgroupOf K))) ⧸
        ((H₁.subgroupOf K).map (QuotientGroup.mk' (S₀.subgroupOf K))).subgroupOf
          ((H₂.subgroupOf K).map (QuotientGroup.mk' (S₀.subgroupOf K))))) := by
  have := hSK.normal_subgroupOf; have := hH.normal_subgroupOf
  have := (isNormalStep_map_subgroupOf hSK hH).normal_subgroupOf
  let π := QuotientGroup.mk' (S₀.subgroupOf K)
  let M₁ := (H₁.subgroupOf K).map π; let M₂ := (H₂.subgroupOf K).map π
  let φ : ↥H₂ →* ↥M₂ ⧸ M₁.subgroupOf M₂ := (QuotientGroup.mk' (M₁.subgroupOf M₂)).comp
    { toFun := fun x ↦
        ⟨π ⟨x.val, hH₂K x.property⟩, ⟨⟨x.val, hH₂K x.property⟩, x.property, rfl⟩⟩
      map_one' := Subtype.ext (map_one π)
      map_mul' := fun x y ↦
        Subtype.ext (map_mul π ⟨x.val, hH₂K x.property⟩ ⟨y.val, hH₂K y.property⟩) }
  have hφ_surj : Function.Surjective φ := fun q ↦ by
    obtain ⟨⟨_, ⟨⟨x, _⟩, hxH₂, rfl⟩⟩, rfl⟩ := QuotientGroup.mk_surjective q; exact ⟨⟨x, hxH₂⟩, rfl⟩
  have hker : φ.ker = H₁.subgroupOf H₂ := by
    ext ⟨x, hxH₂⟩; change QuotientGroup.mk' (M₁.subgroupOf M₂) ⟨π ⟨x, hH₂K hxH₂⟩, _⟩ = 1 ↔ x ∈ H₁
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    change π ⟨x, hH₂K hxH₂⟩ ∈ M₁ ↔ x ∈ H₁; simp only [M₁, Subgroup.mem_map]
    refine ⟨fun ⟨⟨y, _⟩, hyH₁, hyx⟩ ↦ ?_, fun hxH₁ ↦ ⟨⟨x, hH₂K hxH₂⟩, hxH₁, rfl⟩⟩
    have hS₀ : y⁻¹ * x ∈ S₀ := (QuotientGroup.eq (s := S₀.subgroupOf K)).mp (by simpa [π] using hyx)
    simpa [mul_assoc] using H₁.mul_mem hyH₁ (hSH₁ hS₀)
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj)⟩

private lemma card_filter_eq_sum_strictMono {r n : ℕ} (f : Fin (r + 1) → Fin (n + 1))
    (hf : StrictMono f) (P : Fin n → Prop) [DecidablePred P]
    (hlo : ∀ k : Fin n, k.val < (f 0).val → ¬ P k)
    (hhi : ∀ k : Fin n, (f (Fin.last r)).val ≤ k.val → ¬ P k) :
    (Finset.univ.filter P).card = ∑ i : Fin r, (Finset.univ.filter fun k : Fin n ↦
      (f i.castSucc).val ≤ k.val ∧ k.val < (f i.succ).val ∧ P k).card := by
  let T : Fin r → Finset (Fin n) := fun i ↦
    Finset.univ.filter fun k : Fin n ↦ (f i.castSucc).val ≤ k.val ∧ k.val < (f i.succ).val ∧ P k
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin r)) : Set (Fin r)) T :=
    fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun k hki hkj ↦ by
      have hi := (Finset.mem_filter.mp hki).2; have hj := (Finset.mem_filter.mp hkj).2
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have := hf.monotone (show i.succ ≤ j.castSucc from hlt); omega
      · have := hf.monotone (show j.succ ≤ i.castSucc from hgt); omega
  have hunion : Finset.univ.filter P = Finset.univ.biUnion T := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, T]
    refine ⟨fun hPk ↦ ?_, fun ⟨_, _, _, hPk⟩ ↦ hPk⟩
    have hk0 : (f 0).val ≤ k.val := Nat.not_lt.mp fun hlt ↦ hlo k hlt hPk
    have hkr : k.val < (f (Fin.last r)).val := Nat.not_le.mp fun hle ↦ hhi k hle hPk
    let U := Finset.univ.filter fun j : Fin (r + 1) ↦ (f j).val ≤ k.val
    have h0U : (0 : Fin (r + 1)) ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hk0⟩
    let jmax := U.max' ⟨0, h0U⟩
    have hjmax_le : (f jmax).val ≤ k.val := (Finset.mem_filter.mp (U.max'_mem ⟨0, h0U⟩)).2
    have hjmax_ne : jmax ≠ Fin.last r := fun hlast ↦ by rw [hlast] at hjmax_le; omega
    let i : Fin r := ⟨jmax.val, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ jmax.isLt)
      (fun hv ↦ hjmax_ne (Fin.ext hv))⟩
    refine ⟨i, hjmax_le, by_contra fun hnot ↦ absurd
      (U.le_max' i.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.not_lt.mp hnot⟩))
      (not_le.mpr i.castSucc_lt_succ), hPk⟩
  rw [hunion, Finset.card_biUnion hdisj]

/-- **Refinement invariance of the infinite-factor count**: if `s` is a subnormal series of `G`
with cyclic factors and `s'` refines `s`, then `s'.hirschLength = s.hirschLength`. -/
theorem IsPolycyclic.hirschLength_eq_of_isRefinement {s s' : SubnormalSeries G}
    (hs : s.IsPolycyclic) (href : s.IsRefinement s') : s'.hirschLength = s.hirschLength := by
  rw [hirschLength, hirschLength]; classical
  obtain ⟨f, hf, hfeq⟩ := isRefinement_iff.mp href
  have hlo : ∀ k : Fin s'.length, k.val < (f 0).val → ¬ Infinite (s'.Factor k) := fun k hk hinf ↦ by
    have : Subsingleton ↥(s' k.succ) := (MulEquiv.subgroupCongr
      (le_bot_iff.mp ((hfeq 0).trans s.apply_zero ▸ s'.monotone hk))).toEquiv.subsingleton
    rw [s'.factor_def] at hinf; exact @not_finite _ hinf inferInstance
  have hhi : ∀ k : Fin s'.length,
      (f (Fin.last s.length)).val ≤ k.val → ¬ Infinite (s'.Factor k) := fun k hk hinf ↦ by
    have htop : s' k.castSucc = ⊤ :=
      top_le_iff.mp ((hfeq (Fin.last s.length)).trans s.apply_last ▸ s'.monotone hk)
    have hsub_top : (s' k.castSucc).subgroupOf (s' k.succ) = ⊤ := by
      rw [htop, Subgroup.top_subgroupOf]
    have : Subsingleton (↥(s' k.succ) ⧸ (⊤ : Subgroup ↥(s' k.succ))) :=
      QuotientGroup.subsingleton_quotient_top
    have : Subsingleton (s'.Factor k) :=
      (QuotientGroup.quotientMulEquivOfEq hsub_top).toEquiv.subsingleton
    exact @not_finite _ hinf Finite.of_subsingleton
  rw [card_filter_eq_sum_strictMono f hf (fun k ↦ Infinite (s'.Factor k)) hlo hhi]
  have hslice : ∀ i : Fin s.length, (Finset.univ.filter fun k : Fin s'.length ↦
        (f i.castSucc).val ≤ k.val ∧ k.val < (f i.succ).val ∧ Infinite (s'.Factor k)).card =
      if Infinite (s.Factor i) then 1 else 0 := fun i ↦ by
    have hlt_f : (f i.castSucc).val < (f i.succ).val := hf i.castSucc_lt_succ
    let m : ℕ := (f i.succ).val - (f i.castSucc).val
    have : IsCyclic (s.Factor i) := isPolycyclic_iff.mp hs i
    have : IsMulCommutative (s.Factor i) := IsCyclic.isMulCommutative
    let π := QuotientGroup.mk' ((s i.castSucc).subgroupOf (s i.succ))
    let idx : Fin (m + 1) → Fin (s'.length + 1) := fun t ↦
      ⟨(f i.castSucc).val + t.val, by have := (f i.succ).isLt; omega⟩
    have hidx0 : idx 0 = f i.castSucc := Fin.ext (Nat.add_zero _)
    have hidxLast : idx (Fin.last m) = f i.succ := Fin.ext (Nat.add_sub_of_le hlt_f.le)
    let K : Fin (m + 1) → Subgroup (s.Factor i) := fun t ↦
      ((s' (idx t)).subgroupOf (s i.succ)).map π
    have hK0 : K 0 = ⊥ := by
      change ((s' (idx 0)).subgroupOf (s i.succ)).map π = ⊥
      rw [hidx0, hfeq i.castSucc, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    have hKlast : K (Fin.last m) = ⊤ := by
      change ((s' (idx (Fin.last m))).subgroupOf (s i.succ)).map π = ⊤
      rw [hidxLast, hfeq i.succ, Subgroup.subgroupOf_self,
        Subgroup.map_top_of_surjective π (QuotientGroup.mk'_surjective _)]
    have hKmono : Monotone K := fun a b hab ↦ Subgroup.map_mono (Subgroup.subgroupOf_mono _
      (s'.monotone (show idx a ≤ idx b from Nat.add_le_add_left hab _)))
    let stepIdx : Fin m → Fin s'.length := fun t ↦
      ⟨(f i.castSucc).val + t.val, by have := (f i.succ).isLt; omega⟩
    have hiff_inf : ∀ t : Fin m, Infinite (s'.Factor (stepIdx t)) ↔
        Infinite (↥(K t.succ) ⧸ (K t.castSucc).subgroupOf (K t.succ)) := fun t ↦ by
      have hc : (stepIdx t).castSucc = idx t.castSucc := rfl
      have hs_eq : (stepIdx t).succ = idx t.succ := Fin.ext (Nat.add_assoc _ _ 1).symm
      have hSH₁ : s i.castSucc ≤ s' (stepIdx t).castSucc := by
        rw [hc, ← hfeq i.castSucc, ← hidx0]
        exact s'.monotone (show idx 0 ≤ idx t.castSucc from Nat.le_add_right _ _)
      have hH₂K : s' (stepIdx t).succ ≤ s i.succ := by
        rw [hs_eq, ← hfeq i.succ, ← hidxLast]
        exact s'.monotone (show idx t.succ ≤ idx (Fin.last m) by
          change (f i.castSucc).val + (t.val + 1) ≤ (f i.castSucc).val + m; omega)
      have hN₁ := (isNormalStep_map_subgroupOf (s.step i) (s'.step (stepIdx t))).normal_subgroupOf
      have hN₂ : ((K t.castSucc).subgroupOf (K t.succ)).Normal :=
        ((K t.castSucc).subgroupOf (K t.succ)).normal_of_isMulCommutative
      obtain ⟨e⟩ := nonempty_mulEquiv_quotient_map_of_isNormalStep
        (s.step i) (s'.step (stepIdx t)) hSH₁ hH₂K
      exact (e.trans (@QuotientGroup.equivQuotientSubgroupOfOfEq _ _ _ _ (K t.castSucc) (K t.succ)
        hN₁ hN₂ (congrArg (fun u ↦ ((s' u).subgroupOf (s i.succ)).map π) hc)
        (congrArg (fun u ↦ ((s' u).subgroupOf (s i.succ)).map π) hs_eq))).toEquiv.infinite_iff
    have hcard_eq : (Finset.univ.filter fun k : Fin s'.length ↦
          (f i.castSucc).val ≤ k.val ∧ k.val < (f i.succ).val ∧ Infinite (s'.Factor k)).card =
        (Finset.univ.filter fun t : Fin m ↦
          Infinite (↥(K t.succ) ⧸ (K t.castSucc).subgroupOf (K t.succ))).card := by
      refine Finset.card_bij (fun k hk ↦ ⟨k.val - (f i.castSucc).val, by
          have := (Finset.mem_filter.mp hk).2; omega⟩) ?_ ?_ ?_
      · intro k hk; obtain ⟨_, hlo_k, _, hinf_k⟩ := Finset.mem_filter.mp hk
        let t : Fin m := ⟨k.val - (f i.castSucc).val, by omega⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ t,
          (hiff_inf t).mp ((Fin.ext (Nat.add_sub_of_le hlo_k) : stepIdx t = k).symm ▸ hinf_k)⟩
      · intro k₁ hk₁ k₂ hk₂ heq
        have h₁ := (Finset.mem_filter.mp hk₁).2.1; have h₂ := (Finset.mem_filter.mp hk₂).2.1
        have hv := congrArg Fin.val heq; dsimp only at hv; exact Fin.ext (by omega)
      · intro t ht
        refine ⟨stepIdx t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_right _ _,
          by change (f i.castSucc).val + t.val < _; omega,
          (hiff_inf t).mpr (Finset.mem_filter.mp ht).2⟩, Fin.ext (Nat.add_sub_cancel_left _ _)⟩
    rw [hcard_eq]; split_ifs with hQi
    · obtain ⟨t₀, ht₀, huniq⟩ := existsUnique_infinite_quotient_chain hK0 hKlast hKmono
      have hsing : (Finset.univ.filter fun t : Fin m ↦
          Infinite (↥(K t.succ) ⧸ (K t.castSucc).subgroupOf (K t.succ))) = {t₀} := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun ht ↦ huniq t ht, fun h ↦ h ▸ ht₀⟩
      rw [hsing, Finset.card_singleton]
    · have : Finite (s.Factor i) := not_infinite_iff_finite.mp hQi
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun t _ ↦ not_infinite_iff_finite.mpr (finite_quotient_chain_of_finite K t)
  simp_rw [hslice, Finset.card_filter]

/-- **Hirsch's Invariance Theorem**: any two subnormal series `s₁, s₂` of `G` with cyclic factor
groups have the same infinite-factor count. -/
theorem hirschLength_eq_of_isPolycyclic {s₁ s₂ : SubnormalSeries G}
    (hs₁ : s₁.IsPolycyclic) (hs₂ : s₂.IsPolycyclic) : s₁.hirschLength = s₂.hirschLength := by
  obtain ⟨s₁', s₂', href₁, href₂, hequiv⟩ := exists_common_refinement s₁ s₂
  exact (hs₁.hirschLength_eq_of_isRefinement href₁).symm.trans
    (hequiv.hirschLength_eq.trans (hs₂.hirschLength_eq_of_isRefinement href₂))

/-- Every polycyclic subnormal series `s` of `G` has infinite-factor count equal to
`Group.hirschLength G`. -/
theorem IsPolycyclic.hirschLength_eq {s : SubnormalSeries G} (hs : s.IsPolycyclic) :
    s.hirschLength = Group.hirschLength G := by
  have hG : Group.IsPolycyclic G := Group.isPolycyclic_iff_exists_subnormalSeries.mpr ⟨s, hs⟩
  have hdite : Group.hirschLength G =
      ((Group.isPolycyclic_iff_exists_subnormalSeries.mp hG).choose).hirschLength := by
    rw [Group.hirschLength_def]
    exact @dite_eq_left_of_eq_true _ _ (Classical.dec _) _ _ (eq_true hG)
  exact hdite ▸ hirschLength_eq_of_isPolycyclic hs
    (Group.isPolycyclic_iff_exists_subnormalSeries.mp hG).choose_spec
end RefinementAndUniqueness
end SubnormalSeries

/-- For any unbundled polycyclic series `S` of `G`, the infinite-factor count of
`hS.toSubnormalSeries` equals `Group.hirschLength G`. -/
theorem IsPolycyclicSeries.hirschLength_eq {G : Type*} [Group G] {r : ℕ}
    {S : Fin (r + 1) → Subgroup G} (hS : IsPolycyclicSeries S) :
    hS.toSubnormalSeries.hirschLength = Group.hirschLength G :=
  hS.isPolycyclic_toSubnormalSeries.hirschLength_eq
end Subgroup

namespace MulEquiv
private lemma nonempty_mulEquiv_quotient_map_injective {G G' : Type*} [Group G] [Group G']
    {f : G →* G'} (hf : Function.Injective f) {H₁ H₂ : Subgroup G}
    (hH : Subgroup.IsNormalStep H₁ H₂) :
    have := hH.normal_subgroupOf
    ∃ hstep : Subgroup.IsNormalStep (H₁.map f) (H₂.map f),
      have := hstep.normal_subgroupOf
      Nonempty ((↥H₂ ⧸ H₁.subgroupOf H₂) ≃* (↥(H₂.map f) ⧸ (H₁.map f).subgroupOf (H₂.map f))) := by
  have := hH.normal_subgroupOf
  let e₂ : ↥H₂ ≃* ↥(H₂.map f) := Subgroup.equivMapOfInjective H₂ f hf
  have hsub : (H₁.map f).subgroupOf (H₂.map f) = (H₁.subgroupOf H₂).map e₂.toMonoidHom := by
    ext ⟨_, ⟨y, hy₂, rfl⟩⟩; simp only [Subgroup.mem_subgroupOf, Subgroup.mem_map]
    exact ⟨fun ⟨z, hz₁, hzy⟩ ↦ ⟨⟨y, hy₂⟩, hf hzy ▸ hz₁, rfl⟩, fun ⟨⟨z, _⟩, hz₁, hzy⟩ ↦
      ⟨z, hz₁, congrArg f (hf (congrArg (Subtype.val : ↥(H₂.map f) → G') hzy))⟩⟩
  have hnorm : ((H₁.map f).subgroupOf (H₂.map f)).Normal :=
    hsub ▸ Subgroup.Normal.map inferInstance e₂.toMonoidHom e₂.surjective
  refine ⟨Subgroup.isNormalStep_iff.mpr ⟨Subgroup.map_mono hH.le, hnorm⟩, ?_⟩
  let φ : ↥H₂ →* ↥(H₂.map f) ⧸ (H₁.map f).subgroupOf (H₂.map f) :=
    (QuotientGroup.mk' _).comp e₂.toMonoidHom
  have hker : φ.ker = H₁.subgroupOf H₂ := by
    ext x; change QuotientGroup.mk' _ (e₂ x) = 1 ↔ x ∈ H₁.subgroupOf H₂
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, hsub]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ e₂.injective hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective φ
      ((QuotientGroup.mk'_surjective _).comp e₂.surjective))⟩

/-- Isomorphic groups have equal Hirsch lengths. -/
theorem hirschLength_eq {G G' : Type*} [Group G] [Group G'] (e : G ≃* G') :
    Group.hirschLength G = Group.hirschLength G' := by
  by_cases hG : Group.IsPolycyclic G
  · obtain ⟨s, hs⟩ := Group.isPolycyclic_iff_exists_subnormalSeries.mp hG
    let s' : Subgroup.SubnormalSeries G' :=
      { toRelSeries := { length := s.length, toFun := fun j ↦ (s j).map e.toMonoidHom, step :=
          fun i ↦ (nonempty_mulEquiv_quotient_map_injective e.injective (s.step i)).1 }
        head_eq_bot := by change (s 0).map e.toMonoidHom = ⊥; rw [s.apply_zero, Subgroup.map_bot]
        last_eq_top := by
          change (s (Fin.last s.length)).map e.toMonoidHom = ⊤
          rw [s.apply_last, Subgroup.map_top_of_surjective e.toMonoidHom e.surjective] }
    have hfac : ∀ i : Fin s.length, Nonempty (s.Factor i ≃* s'.Factor i) := fun i ↦
      (nonempty_mulEquiv_quotient_map_injective e.injective (s.step i)).2
    have hs' : s'.IsPolycyclic := Subgroup.SubnormalSeries.isPolycyclic_iff.mpr fun i ↦
      let ⟨e_i⟩ := hfac i; e_i.isCyclic.mp (Subgroup.SubnormalSeries.isPolycyclic_iff.mp hs i)
    have hcard : s.hirschLength = s'.hirschLength := by
      rw [Subgroup.SubnormalSeries.hirschLength, Subgroup.SubnormalSeries.hirschLength]; classical
      congr 1; ext i; obtain ⟨e_i⟩ := hfac i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact e_i.toEquiv.infinite_iff
    rw [← hs.hirschLength_eq, hcard, hs'.hirschLength_eq]
  · rw [Group.hirschLength_of_not_isPolycyclic hG,
      Group.hirschLength_of_not_isPolycyclic (mt (Group.isPolycyclic_congr e).mpr hG)]
end MulEquiv

namespace Group
section ExtensionAndProducts
private lemma exists_injective_quotient_comap {G H : Type*} [Group G] [Group H]
    (f : G →* H) {B₁ B₂ : Subgroup H} (hB : Subgroup.IsNormalStep B₁ B₂) :
    have := hB.normal_subgroupOf
    ∃ hstep : Subgroup.IsNormalStep (B₁.comap f) (B₂.comap f),
      have := hstep.normal_subgroupOf
      ∃ (ι : (↥(B₂.comap f) ⧸ (B₁.comap f).subgroupOf (B₂.comap f)) →* (↥B₂ ⧸ B₁.subgroupOf B₂)),
        Function.Injective ι ∧ (Function.Surjective f → Function.Surjective ι) := by
  have := hB.normal_subgroupOf
  let ψ : ↥(B₂.comap f) →* ↥B₂ :=
    { toFun := fun x ↦ ⟨f x.val, x.property⟩, map_one' := Subtype.ext (map_one f)
      map_mul' := fun x y ↦ Subtype.ext (map_mul f x.val y.val) }
  have hcomap : (B₁.subgroupOf B₂).comap ψ = (B₁.comap f).subgroupOf (B₂.comap f) := rfl
  have hnorm : ((B₁.comap f).subgroupOf (B₂.comap f)).Normal :=
    hcomap ▸ Subgroup.Normal.comap inferInstance ψ
  refine ⟨Subgroup.isNormalStep_iff.mpr ⟨Subgroup.comap_mono hB.le, hnorm⟩, ?_⟩
  let θ : ↥(B₂.comap f) →* ↥B₂ ⧸ B₁.subgroupOf B₂ := (QuotientGroup.mk' _).comp ψ
  have hker : θ.ker = (B₁.comap f).subgroupOf (B₂.comap f) := by
    ext x; change QuotientGroup.mk' _ (ψ x) = 1 ↔ _
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]; rfl
  let e_eq := QuotientGroup.quotientMulEquivOfEq hker.symm
  refine ⟨(QuotientGroup.kerLift θ).comp e_eq.toMonoidHom,
    (QuotientGroup.kerLift_injective θ).comp e_eq.injective, fun hf q ↦ ?_⟩
  obtain ⟨⟨b, hb⟩, rfl⟩ := QuotientGroup.mk_surjective q; obtain ⟨g, rfl⟩ := hf b
  exact ⟨e_eq.symm (QuotientGroup.mk' θ.ker ⟨g, hb⟩), by simp [e_eq, θ, ψ]⟩

/-- **Extension additivity of Hirsch length**: for any polycyclic group `G` and normal subgroup
`N ⊴ G`, `Group.hirschLength G = Group.hirschLength N + Group.hirschLength (G ⧸ N)`. -/
theorem hirschLength_eq_add_quotient {G : Type*} [Group G] [IsPolycyclic G]
    (N : Subgroup G) [N.Normal] :
    hirschLength G = hirschLength N + hirschLength (G ⧸ N) := by
  obtain ⟨sN, hsN⟩ := isPolycyclic_iff_exists_subnormalSeries.mp (inferInstance : IsPolycyclic N)
  obtain ⟨sQ, hsQ⟩ :=
    isPolycyclic_iff_exists_subnormalSeries.mp (inferInstance : IsPolycyclic (G ⧸ N))
  let r := sN.length; let q := sQ.length; let π := QuotientGroup.mk' N
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective N
  let term : Fin (r + q + 1) → Subgroup G := fun k ↦
    if hk : k.val < r then (sN ⟨k.val, Nat.lt_succ_of_lt hk⟩).map N.subtype
    else (sQ ⟨k.val - r, by omega⟩).comap π
  have hterm_r : term ⟨r, by omega⟩ = N := by
    simp only [term, lt_irrefl, ↓reduceDIte, Nat.sub_self]
    change (sQ 0).comap π = N; rw [sQ.apply_zero, MonoidHom.comap_bot, QuotientGroup.ker_mk']
  have hterm_left : ∀ j : Fin (r + 1), term ⟨j.val, by omega⟩ = (sN j).map N.subtype :=
    fun j ↦ by
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ j.isLt) with hj | hj
      · simp [term, hj]
      · rw [show (⟨j.val, by omega⟩ : Fin (r + q + 1)) = ⟨r, by omega⟩ from Fin.ext hj,
          hterm_r, show j = Fin.last r from Fin.ext hj, sN.apply_last, Subgroup.map_top,
          N.range_subtype]
  have hterm_right : ∀ j : Fin (q + 1), term ⟨r + j.val, by omega⟩ = (sQ j).comap π :=
    fun j ↦ by
      have hnotlt : ¬ r + j.val < r := by omega
      simp [term, hnotlt]
  have hstep : ∀ k : Fin (r + q), Subgroup.IsNormalStep (term k.castSucc) (term k.succ) :=
    fun k ↦ by
      by_cases hk : k.val < r
      · let i : Fin r := ⟨k.val, hk⟩
        rw [show term k.castSucc = _ from hterm_left i.castSucc,
          show term k.succ = _ from hterm_left i.succ]
        exact (MulEquiv.nonempty_mulEquiv_quotient_map_injective N.subtype_injective (sN.step i)).1
      · let j : Fin q := ⟨k.val - r, by omega⟩
        rw [show k.castSucc = ⟨r + j.castSucc.val, by omega⟩ from Fin.ext (by simp [j]; omega),
          show k.succ = ⟨r + j.succ.val, by omega⟩ from Fin.ext (by simp [j]; omega),
          hterm_right j.castSucc, hterm_right j.succ]
        exact (exists_injective_quotient_comap π (sQ.step j)).1
  let sG : Subgroup.SubnormalSeries G :=
    { toRelSeries := { length := r + q, toFun := term, step := hstep }
      head_eq_bot := by change term 0 = ⊥; simpa [sN.apply_zero] using hterm_left 0
      last_eq_top := by
        change term (Fin.last (r + q)) = ⊤
        rw [show Fin.last (r + q) = ⟨r + (Fin.last q).val, by omega⟩ from Fin.ext rfl,
          hterm_right (Fin.last q), sQ.apply_last, Subgroup.comap_top] }
  have hfac_left : ∀ i : Fin r, Nonempty (sN.Factor i ≃* sG.Factor (Fin.castAdd q i)) := fun i ↦ by
    obtain ⟨hstep_i, ⟨e_i⟩⟩ :=
      MulEquiv.nonempty_mulEquiv_quotient_map_injective N.subtype_injective (sN.step i)
    have := hstep_i.normal_subgroupOf; have := (sG.step (Fin.castAdd q i)).normal_subgroupOf
    exact ⟨e_i.trans (QuotientGroup.equivQuotientSubgroupOfOfEq
      (hterm_left i.castSucc).symm (hterm_left i.succ).symm)⟩
  have hfac_right : ∀ j : Fin q, Nonempty (sG.Factor (Fin.natAdd r j) ≃* sQ.Factor j) := fun j ↦ by
    obtain ⟨hstep_j, ι_j, hι_inj, hι_surj⟩ := exists_injective_quotient_comap π (sQ.step j)
    have := (sQ.step j).normal_subgroupOf; have := hstep_j.normal_subgroupOf
    have := (sG.step (Fin.natAdd r j)).normal_subgroupOf
    have hcs : sG (Fin.natAdd r j).castSucc = (sQ j.castSucc).comap π := hterm_right j.castSucc
    have hsu : sG (Fin.natAdd r j).succ = (sQ j.succ).comap π :=
      (congrArg sG (Fin.ext (Nat.add_assoc r j.val 1).symm)).trans (hterm_right j.succ)
    exact ⟨(QuotientGroup.equivQuotientSubgroupOfOfEq hcs hsu).trans
      (MulEquiv.ofBijective ι_j ⟨hι_inj, hι_surj hπ⟩)⟩
  have hsG : sG.IsPolycyclic := Subgroup.SubnormalSeries.isPolycyclic_iff.mpr fun k ↦
    Fin.addCases (fun i ↦ let ⟨e_i⟩ := hfac_left i
      e_i.isCyclic.mp (Subgroup.SubnormalSeries.isPolycyclic_iff.mp hsN i))
      (fun j ↦ let ⟨e_j⟩ := hfac_right j
      e_j.isCyclic.mpr (Subgroup.SubnormalSeries.isPolycyclic_iff.mp hsQ j)) k
  rw [← hsG.hirschLength_eq, ← hsN.hirschLength_eq, ← hsQ.hirschLength_eq,
    Subgroup.SubnormalSeries.hirschLength, Subgroup.SubnormalSeries.hirschLength,
    Subgroup.SubnormalSeries.hirschLength]; classical
  rw [show (Finset.univ.filter fun k : Fin (r + q) ↦ Infinite (sG.Factor k)).card =
      ∑ k : Fin (r + q), if Infinite (sG.Factor k) then 1 else 0 from Finset.card_filter _ _,
    Fin.sum_univ_add]; congr 1
  · rw [Finset.card_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    obtain ⟨e_i⟩ := hfac_left i; exact if_congr e_i.toEquiv.infinite_iff.symm rfl rfl
  · rw [Finset.card_filter]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    obtain ⟨e_j⟩ := hfac_right j; exact if_congr e_j.toEquiv.infinite_iff rfl rfl

/-- Binary direct product additivity of Hirsch length for polycyclic groups. -/
theorem hirschLength_prod {G H : Type*} [Group G] [Group H] [IsPolycyclic G] [IsPolycyclic H] :
    hirschLength (G × H) = hirschLength G + hirschLength H := by
  let N : Subgroup (G × H) := (MonoidHom.snd G H).ker
  let eN : G ≃* ↥N :=
    { toFun := fun g ↦ ⟨(g, 1), rfl⟩, invFun := fun x ↦ x.val.1, left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨_, h⟩, hh⟩ ↦ Subtype.ext (Prod.ext rfl (show 1 = h from hh.symm))
      map_mul' := fun _ _ ↦ Subtype.ext (Prod.ext rfl (mul_one 1).symm) }
  rw [hirschLength_eq_add_quotient N, ← eN.hirschLength_eq,
    (QuotientGroup.quotientKerEquivOfSurjective (MonoidHom.snd G H)
      Prod.snd_surjective).hirschLength_eq]

private lemma hirschLength_pi_fin :
    ∀ (n : ℕ) {G : Fin n → Type*} [∀ i, Group (G i)] [∀ i, IsPolycyclic (G i)],
      hirschLength (∀ i, G i) = ∑ i, hirschLength (G i)
  | 0, G, _, _ => by
    rw [Finset.univ_eq_empty, Finset.sum_empty,
      ← (Subgroup.SubnormalSeries.botTop_isPolycyclic_of_isCyclic
        (G := ∀ i : Fin 0, G i)).hirschLength_eq,
      Subgroup.SubnormalSeries.hirschLength_botTop_of_finite]
  | n + 1, G, _, _ => by
    let eCons : (∀ i : Fin (n + 1), G i) ≃* G 0 × (∀ j : Fin n, G j.succ) :=
      { toFun := fun f ↦ (f 0, fun j ↦ f j.succ), invFun := fun p ↦ Fin.cases p.1 p.2
        left_inv := fun f ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
        right_inv := fun p ↦ Prod.ext rfl (funext fun j ↦ Fin.cases_succ (zero := p.1) j)
        map_mul' := fun _ _ ↦ rfl }
    rw [eCons.hirschLength_eq, hirschLength_prod, hirschLength_pi_fin n, Fin.sum_univ_succ]

/-- Finite indexed product additivity of Hirsch length for polycyclic groups. -/
theorem hirschLength_pi {ι : Type*} [Fintype ι] {G : ι → Type*} [∀ i, Group (G i)]
    [∀ i, IsPolycyclic (G i)] : hirschLength (∀ i, G i) = ∑ i, hirschLength (G i) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι; let e₀ := Equiv.piCongrLeft' G e
  let φ : (∀ i, G i) →* ∀ j : Fin (Fintype.card ι), G (e.symm j) :=
    { toFun := e₀, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  rw [(MulEquiv.ofBijective φ e₀.bijective).hirschLength_eq,
    hirschLength_pi_fin (Fintype.card ι), ← Equiv.sum_comp e.symm]
end ExtensionAndProducts

section FinitenessAndSubgroups
private lemma finite_of_forall_finite_factor {G : Type*} [Group G]
    (s : Subgroup.SubnormalSeries G) (hfin : ∀ i : Fin s.length, Finite (s.Factor i)) :
    Finite G := by
  have hstep : ∀ k : Fin (s.length + 1), Finite ↥(s k) := fun k ↦ Fin.induction
    (by have : Subsingleton ↥(s 0) := (MulEquiv.subgroupCongr s.apply_zero).toEquiv.subsingleton
        infer_instance)
    (fun i ih ↦ by
      let K : Subgroup ↥(s i.succ) := (s i.castSucc).subgroupOf (s i.succ)
      have hK_fin : Finite ↥K :=
        Finite.of_equiv _ (Subgroup.subgroupOfEquivOfLe (s.step i).le).symm.toEquiv
      have hK_idx : K.FiniteIndex := @Subgroup.finiteIndex_of_finite_quotient _ _ K (hfin i)
      exact Nat.finite_of_card_ne_zero <| by
        rw [← K.card_mul_index]
        exact mul_ne_zero (@Nat.card_pos _ _ hK_fin).ne' K.index_ne_zero) k
  have := hstep (Fin.last s.length)
  exact Finite.of_equiv _ ((MulEquiv.subgroupCongr s.apply_last).trans Subgroup.topEquiv).toEquiv

variable {G : Type*} [Group G] [IsPolycyclic G]

/-- A polycyclic group `G` has Hirsch length `0` if and only if `G` is finite. -/
theorem hirschLength_eq_zero_iff_finite : hirschLength G = 0 ↔ Finite G := by
  obtain ⟨s, hs⟩ := isPolycyclic_iff_exists_subnormalSeries.mp ‹IsPolycyclic G›
  rw [← hs.hirschLength_eq, Subgroup.SubnormalSeries.hirschLength]; classical
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  refine ⟨fun h ↦ finite_of_forall_finite_factor s fun i ↦
    not_infinite_iff_finite.mp (h (Finset.mem_univ i)), fun _ _ _ ↦ ?_⟩
  rw [s.factor_def]; exact not_infinite_iff_finite.mpr inferInstance

/-- A polycyclic group `G` is finite if and only if every element of `G` has finite order. -/
theorem finite_iff_isMulTorsion_of_isPolycyclic : Finite G ↔ IsMulTorsion G := by
  refine ⟨fun _ ↦ isMulTorsion_of_finite, fun htors ↦ ?_⟩
  obtain ⟨s, hs⟩ := isPolycyclic_iff_exists_subnormalSeries.mp ‹IsPolycyclic G›
  refine finite_of_forall_finite_factor s fun i ↦ ?_
  have : IsCyclic (s.Factor i) := Subgroup.SubnormalSeries.isPolycyclic_iff.mp hs i
  obtain ⟨q, hq⟩ := IsCyclic.exists_generator (α := s.Factor i)
  obtain ⟨y, hy⟩ : ∃ y : ↥(s i.succ),
      (QuotientGroup.mk' ((s i.castSucc).subgroupOf (s i.succ)) y : s.Factor i) = q :=
    QuotientGroup.mk'_surjective _ q
  have : Finite ↥(Subgroup.zpowers q) :=
    (hy ▸ (QuotientGroup.mk' ((s i.castSucc).subgroupOf (s i.succ))).isOfFinOrder
      (htors.subgroup (s i.succ) y)).finite_zpowers
  exact Finite.of_equiv _
    ((MulEquiv.subgroupCongr (eq_top_iff.mpr fun x _ ↦ hq x)).trans Subgroup.topEquiv).toEquiv

/-- A polycyclic group `G` has Hirsch length `0` if and only if `G` is periodic (`IsMulTorsion`). -/
theorem hirschLength_eq_zero_iff_isMulTorsion : hirschLength G = 0 ↔ IsMulTorsion G :=
  hirschLength_eq_zero_iff_finite.trans finite_iff_isMulTorsion_of_isPolycyclic

/-- **Subgroup monotonicity of Hirsch length**: every subgroup `K` of a polycyclic group `G`
satisfies `Group.hirschLength K ≤ Group.hirschLength G`. -/
theorem hirschLength_subgroup_le (K : Subgroup G) : hirschLength K ≤ hirschLength G := by
  obtain ⟨s, hs⟩ := isPolycyclic_iff_exists_subnormalSeries.mp ‹IsPolycyclic G›
  let sK : Subgroup.SubnormalSeries K :=
    { toRelSeries := { length := s.length, toFun := fun j ↦ (s j).subgroupOf K, step := fun i ↦
        (exists_injective_quotient_comap K.subtype (s.step i)).1 }
      head_eq_bot := by change (s 0).subgroupOf K = ⊥; rw [s.apply_zero, Subgroup.bot_subgroupOf]
      last_eq_top := by
        change (s (Fin.last s.length)).subgroupOf K = ⊤
        rw [s.apply_last, Subgroup.top_subgroupOf] }
  have hinj : ∀ i : Fin s.length, ∃ ι : sK.Factor i →* s.Factor i, Function.Injective ι := fun i ↦
    let ⟨_, ι, hι, _⟩ := exists_injective_quotient_comap K.subtype (s.step i); ⟨ι, hι⟩
  have hsK : sK.IsPolycyclic := Subgroup.SubnormalSeries.isPolycyclic_iff.mpr fun i ↦ by
    obtain ⟨ι, hι⟩ := hinj i
    have : IsCyclic (s.Factor i) := Subgroup.SubnormalSeries.isPolycyclic_iff.mp hs i
    exact isCyclic_of_injective ι hι
  rw [← hsK.hirschLength_eq, ← hs.hirschLength_eq,
    Subgroup.SubnormalSeries.hirschLength, Subgroup.SubnormalSeries.hirschLength]; classical
  refine Finset.card_le_card fun i hi ↦ ?_
  obtain ⟨ι, hι⟩ := hinj i; have : Infinite (sK.Factor i) := (Finset.mem_filter.mp hi).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, Infinite.of_injective ι hι⟩

/-- **Finite-index invariance of Hirsch length**: if `K` has finite index in a polycyclic group
`G`, then `Group.hirschLength K = Group.hirschLength G`. -/
theorem hirschLength_eq_of_finiteIndex (K : Subgroup G) [K.FiniteIndex] :
    hirschLength K = hirschLength G := by
  let N : Subgroup G := K.normalCore
  rw [hirschLength_eq_add_quotient N,
    (hirschLength_eq_zero_iff_finite (G := G ⧸ N)).mpr inferInstance,
    add_zero, hirschLength_eq_add_quotient (N.subgroupOf K),
    (hirschLength_eq_zero_iff_finite (G := ↥K ⧸ N.subgroupOf K)).mpr inferInstance, add_zero,
    (Subgroup.subgroupOfEquivOfLe K.normalCore_le).hirschLength_eq]
end FinitenessAndSubgroups

section ConcreteEvaluations
/-- `Multiplicative ℤ` has Hirsch length `1`. -/
@[simp] theorem hirschLength_multiplicative_int : hirschLength (Multiplicative ℤ) = 1 := by
  rw [← (Subgroup.SubnormalSeries.botTop_isPolycyclic_of_isCyclic
    (G := Multiplicative ℤ)).hirschLength_eq,
    Subgroup.SubnormalSeries.hirschLength_botTop_of_infinite]

/-- The free abelian group `Fin d → Multiplicative ℤ` of rank `d` has Hirsch length `d`. -/
@[simp] theorem hirschLength_pi_fin_multiplicative_int (d : ℕ) :
    hirschLength (Fin d → Multiplicative ℤ) = d := by rw [hirschLength_pi]; simp

/-- Positive and negative `[Nontrivial]` witnesses for `Subgroup.SubnormalSeries.IsPolycyclic`:
`⊥ ⊴ ⊤` is polycyclic on `Multiplicative ℤ` but not polycyclic on
`Multiplicative ℤ × Multiplicative ℤ`. -/
theorem exists_and_not_isPolycyclic_botTop :
    (Subgroup.SubnormalSeries.botTop (Multiplicative ℤ)).IsPolycyclic ∧
      ¬ (Subgroup.SubnormalSeries.botTop (Multiplicative ℤ × Multiplicative ℤ)).IsPolycyclic := by
  refine ⟨Subgroup.SubnormalSeries.botTop_isPolycyclic_of_isCyclic, fun h2 ↦ ?_⟩
  obtain ⟨g, hg⟩ := ((Subgroup.SubnormalSeries.botTopFactorZeroMulEquiv
    (Multiplicative ℤ × Multiplicative ℤ)).isCyclic.mp
    (Subgroup.SubnormalSeries.isPolycyclic_iff.mp h2 ⟨0, by simp⟩)).exists_generator
  obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.mp (hg (Multiplicative.ofAdd 1, 1))
  obtain ⟨b, hb⟩ := Subgroup.mem_zpowers_iff.mp (hg (1, Multiplicative.ofAdd 1))
  have ha1 : a * Multiplicative.toAdd g.1 = 1 := by
    simpa [zsmul_eq_mul] using congrArg (Multiplicative.toAdd ∘ Prod.fst) ha
  have ha2 : a * Multiplicative.toAdd g.2 = 0 := by
    simpa [zsmul_eq_mul] using congrArg (Multiplicative.toAdd ∘ Prod.snd) ha
  have hb2 : b * Multiplicative.toAdd g.2 = 1 := by
    simpa [zsmul_eq_mul] using congrArg (Multiplicative.toAdd ∘ Prod.snd) hb
  simp [(mul_eq_zero.mp ha2).resolve_left (fun h ↦ by simp [h] at ha1)] at hb2
end ConcreteEvaluations
end Group

namespace DihedralGroup
/-- The infinite dihedral group `DihedralGroup 0` has Hirsch length `1`. -/
@[simp] theorem hirschLength_zero : Group.hirschLength (DihedralGroup 0) = 1 := by
  let R : Subgroup (DihedralGroup 0) := TauCeti.dihedralRotations 0
  let eZ : Multiplicative (ZMod 0) ≃* Multiplicative ℤ := MulEquiv.refl (Multiplicative ℤ)
  rw [← Group.hirschLength_eq_of_finiteIndex R,
    ((TauCeti.dihedralRotationsMulEquiv 0).trans eZ).hirschLength_eq,
    Group.hirschLength_multiplicative_int]
end DihedralGroup

namespace TauCeti.HeisenbergGroup
private def zAxisMulEquiv (R : Type*) [Ring R] : ↥(zAxis (R := R)) ≃* Multiplicative R where
  toFun a := Multiplicative.ofAdd a.val.z
  invFun m := ⟨⟨0, 0, Multiplicative.toAdd m⟩, mem_zAxis_iff.mpr ⟨rfl, rfl⟩⟩
  left_inv a := by
    obtain ⟨hx, hy⟩ := mem_zAxis_iff.mp a.property; ext; exacts [hx.symm, hy.symm, rfl]
  right_inv _ := rfl
  map_mul' a b := by
    obtain ⟨hax, _⟩ := mem_zAxis_iff.mp a.property
    change Multiplicative.ofAdd (a.val.z + b.val.z + a.val.x * b.val.y) =
      Multiplicative.ofAdd (a.val.z + b.val.z)
    rw [hax, zero_mul, add_zero]

private noncomputable def quotientZAxisMulEquiv (R : Type*) [Ring R] :
    have : (zAxis (R := R)).Normal := Subgroup.normal_of_le_center zAxis_le_center
    (HeisenbergGroup R ⧸ zAxis) ≃* Multiplicative R × Multiplicative R :=
  have : (zAxis (R := R)).Normal := Subgroup.normal_of_le_center zAxis_le_center
  let eProd : Multiplicative (R × R) ≃* Multiplicative R × Multiplicative R :=
    { toFun := fun u ↦ (Multiplicative.ofAdd (Multiplicative.toAdd u).1,
        Multiplicative.ofAdd (Multiplicative.toAdd u).2)
      invFun := fun p ↦ Multiplicative.ofAdd (Multiplicative.toAdd p.1, Multiplicative.toAdd p.2)
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }
  ((QuotientGroup.quotientMulEquivOfEq ker_projXY.symm).trans
    (QuotientGroup.quotientKerEquivOfRightInverse (projXY (R := R))
      (fun v ↦ ⟨(Multiplicative.toAdd v).1, (Multiplicative.toAdd v).2, 0⟩)
      fun v ↦ by rw [projXY_apply, Prod.mk.eta, ofAdd_toAdd])).trans eProd

/-- The integer Heisenberg group `TauCeti.HeisenbergGroup ℤ` is polycyclic. -/
instance instIsPolycyclicInt : Group.IsPolycyclic (HeisenbergGroup ℤ) := by
  let N := zAxis (R := ℤ)
  have : N.Normal := Subgroup.normal_of_le_center zAxis_le_center
  have : Group.IsPolycyclic ↥N := (Group.isPolycyclic_congr (zAxisMulEquiv ℤ)).mpr inferInstance
  have : Group.IsPolycyclic (HeisenbergGroup ℤ ⧸ N) :=
    (Group.isPolycyclic_congr (quotientZAxisMulEquiv ℤ)).mpr inferInstance
  exact Group.IsPolycyclic.of_normal_of_quotient N

/-- The integer Heisenberg group `TauCeti.HeisenbergGroup ℤ` has Hirsch length `3`. -/
@[simp] theorem hirschLength_int : Group.hirschLength (HeisenbergGroup ℤ) = 3 := by
  let N := zAxis (R := ℤ)
  have : N.Normal := Subgroup.normal_of_le_center zAxis_le_center
  rw [Group.hirschLength_eq_add_quotient N, (zAxisMulEquiv ℤ).hirschLength_eq,
    (quotientZAxisMulEquiv ℤ).hirschLength_eq, Group.hirschLength_prod,
    Group.hirschLength_multiplicative_int]
end TauCeti.HeisenbergGroup
end
