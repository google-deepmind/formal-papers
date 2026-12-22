module

public import PaperLib.GroupTheory.AsymptoticRigidity.Defs
public import PaperLib.GroupTheory.MarkedGroup.Orderable
public import TauCeti.GroupTheory.LocallyFinite

/-!
# Restricted and Unbounded Burnside Foundations and Tarski Monsters

This module develops the (under standard Lean axioms) algebraic foundations for the Restricted
Burnside Problem, the
Unbounded Burnside Problem, and prime-exponent Tarski monsters, reusing `Group.finiteResidual` and
`Group.ResFinQuotient` from `PaperLib.GroupTheory.MarkedGroup.Orderable`,
`Group.HasExponentDividing` and `FreeBurnsideGroup` from
`PaperLib.GroupTheory.AsymptoticRigidity.Defs`, and `TauCeti.Group.IsLocallyFinite` from
`TauCeti.GroupTheory.LocallyFinite`.

## Main declarations

* `Group.finiteResidual_le_of_normal_of_finiteIndex`, `Group.finiteResidual_le_ker_of_finite`,
  `Group.liftFiniteResidual_surjective`, `Group.finiteResidualHomEquiv`,
  `Group.infinite_finiteResidual_of_infinite_of_finiteIndex`,
  `Group.not_residuallyFinite_of_infinite_of_finiteIndex_finiteResidual`,
  `Group.eq_top_of_finiteIndex_subgroup_finiteResidual`,
  `Group.finiteResidual_finiteResidual_eq_top`,
  `Group.exists_finiteIndexNormalSubgroup_disjoint_finset`,
  `Group.finite_resFinQuotient_of_forall_quotient_natCard_le`: finite-residual universal property,
  absence of proper finite-index subgroups in a finite-index residual kernel, and finiteness of
  `Group.ResFinQuotient` from bounded finite quotients.
* `Group.IsGeneratedByAtMost`, `Group.isGeneratedByAtMost_iff_exists_finset_card_le`,
  `Group.isGeneratedByAtMost_iff_fg_and_rank_le`,
  `Group.isGeneratedByAtMost_one_multiplicative_int`,
  `Group.not_isGeneratedByAtMost_zero_multiplicative_int`,
  `Group.isGeneratedByAtMost_freeBurnsideGroup`: bounded-rank generation bridged to `Group.FG` and
  `Group.rank`.
* `Group.burnsideResidualKernel`, `Group.RestrictedBurnsideQuotient`,
  `Group.restrictedBurnsideMk`, `Group.restrictedBurnsideOf`, `Group.restrictedBurnsideLift`,
  `Group.restrictedBurnsideHomEquiv`, `Group.exists_surjective_freeBurnsideGroup`,
  `Group.exists_surjective_restrictedBurnsideQuotient`,
  `Group.natCard_le_index_burnsideResidualKernel`,
  `Group.hasExponentDividing_burnsideResidualKernel`,
  `Group.hasExponentDividing_restrictedBurnsideQuotient`, `Group.ZelmanovRestrictedBurnside`,
  `Group.finite_restrictedBurnsideQuotient_iff_exists_bound`,
  `Group.zelmanovRestrictedBurnside_iff_finite_restrictedBurnsideQuotient`,
  `Group.zelmanovRestrictedBurnside_iff_zero`,
  `Group.zelmanovRestrictedBurnside_iff_finiteIndex_burnsideResidualKernel`,
  `Group.zelmanovRestrictedBurnside_tfae`: the universal restricted Burnside quotient
  $B_0(m, n) = B(m, n) / R(m, n)$ and the unconditional three-way equivalence of Zelmanov's
  restricted Burnside property.
* `FreeBurnsideGroup.instSubsingletonZero`, `FreeBurnsideGroup.instSubsingletonOne`,
  `FreeBurnsideGroup.freeBurnsideGroupOneEquiv`,
  `FreeBurnsideGroup.natCard_freeBurnsideGroup_rank_one`,
  `FreeBurnsideGroup.finite_freeBurnsideGroup_rank_one`, `FreeBurnsideGroup.commGroupTwo`,
  `FreeBurnsideGroup.zmodTwoPiToFreeBurnsideGroup`,
  `FreeBurnsideGroup.freeBurnsideGroupTwoEquiv`, `FreeBurnsideGroup.instFiniteTwo`,
  `FreeBurnsideGroup.natCard_freeBurnsideGroup_two`,
  `Group.finite_of_isGeneratedByAtMost_of_hasExponentDividing_two`,
  `Group.natCard_le_two_pow_of_isGeneratedByAtMost_of_hasExponentDividing_two`,
  `Group.finite_of_commGroup_of_isGeneratedByAtMost_of_hasExponentDividing`,
  `Group.infinite_restrictedBurnsideQuotient_one_zero`: elementary Burnside base cases
  ($m = 0$, $n = 1$, $m = 1$, $n = 2$, and abelian bounded-exponent groups) and sharpness of
  $1 \le n$ in Zelmanov's property.
* `Group.IsBurnsideInfiniteExponent`, `Group.NovikovAdianOddBurnside`,
  `Group.IvanovEvenBurnside`, `Group.NovikovAdianIvanovBurnside`,
  `Group.novikovAdianIvanovBurnside_iff_odd_and_even`: Novikov–Adian–Ivanov unbounded Burnside
  predicates.
* `Group.IsTarskiMonsterOfPrime`, `Group.IsTarskiMonsterOfPrime.not_isCyclic`,
  `Group.IsTarskiMonsterOfPrime.orderOf_eq_prime`,
  `Group.IsTarskiMonsterOfPrime.hasExponentDividing`,
  `Group.IsTarskiMonsterOfPrime.closure_pair_eq_top`,
  `Group.IsTarskiMonsterOfPrime.isGeneratedByAtMost_two`, `Group.IsTarskiMonsterOfPrime.fg`,
  `Group.not_isTarskiMonsterOfPrime_two`, `Group.IsTarskiMonsterOfPrime.two_lt_prime`,
  `Group.IsTarskiMonsterOfPrime.odd_prime`, `Group.IsTarskiMonsterOfPrime.isSimpleGroup`,
  `Group.IsTarskiMonsterOfPrime.not_isMulCommutative`,
  `Group.IsTarskiMonsterOfPrime.not_isLocallyFiniteGroup`,
  `Group.isTarskiMonsterOfPrime_iff_full`,
  `Group.IsTarskiMonsterOfPrime.commutator_eq_top`, `Group.IsTarskiMonsterOfPrime.not_isSolvable`,
  `Group.OlshanskiiTarskiMonsterExistence`: Tarski monster structure theory in Lean with standard
  axioms.
-/

@[expose] public section

section FiniteResidualAPI

namespace Group

/-- Cardinality inequality `Nat.card β ≤ Nat.card α` along a surjection out of a finite type. -/
private lemma natCard_le_of_surjective {α β : Type*} [Finite α] (f : α → β)
    (hf : Function.Surjective f) : Nat.card β ≤ Nat.card α := by
  have : Finite β := Finite.of_surjective f hf
  cases nonempty_fintype α; cases nonempty_fintype β
  simpa [Nat.card_eq_fintype_card] using Fintype.card_le_of_surjective f hf

/-- Every normal finite-index subgroup of $G$ contains `Group.finiteResidual G`. -/
theorem finiteResidual_le_of_normal_of_finiteIndex {G : Type*} [Group G] (N : Subgroup G)
    [N.Normal] [N.FiniteIndex] : finiteResidual G ≤ N := by
  rw [finiteResidual_def]
  exact iInf_le (fun H : FiniteIndexNormalSubgroup G ↦ H.toSubgroup) (.ofSubgroup N)

/-- Every group homomorphism from $G$ into a finite group $Q$ vanishes on
`Group.finiteResidual G`. -/
theorem finiteResidual_le_ker_of_finite {G Q : Type*} [Group G] [Group Q] [Finite Q]
    (φ : G →* Q) : finiteResidual G ≤ φ.ker := by
  have : φ.ker.FiniteIndex := Subgroup.finiteIndex_ker φ
  exact finiteResidual_le_of_normal_of_finiteIndex φ.ker

/-- If $\varphi \colon G \to* Q$ is surjective onto a finite group $Q$, then its descent
`Group.liftFiniteResidual φ` out of `Group.ResFinQuotient G` is also surjective. -/
theorem liftFiniteResidual_surjective {G Q : Type*} [Group G] [Group Q] [Finite Q] {φ : G →* Q}
    (hφ : Function.Surjective φ) : Function.Surjective (liftFiniteResidual φ) := fun q ↦
  let ⟨g, hg⟩ := hφ q
  ⟨QuotientGroup.mk g, (liftFiniteResidual_mk φ g).trans hg⟩

/-- Universal bijection `(ResFinQuotient G →* Q) ≃ (G →* Q)` for any finite group $Q$. -/
def finiteResidualHomEquiv (G Q : Type*) [Group G] [Group Q] [Finite Q] :
    (ResFinQuotient G →* Q) ≃ (G →* Q) where
  toFun ψ := ψ.comp (QuotientGroup.mk' (finiteResidual G))
  invFun φ := liftFiniteResidual φ
  left_inv ψ := by
    ext g
    exact liftFiniteResidual_mk (ψ.comp (QuotientGroup.mk' (finiteResidual G))) g
  right_inv φ := liftFiniteResidual_comp_mk' φ

/-- Unfolding identity for `Group.finiteResidualHomEquiv`. -/
theorem finiteResidualHomEquiv_def (G Q : Type*) [Group G] [Group Q] [Finite Q] :
    finiteResidualHomEquiv G Q =
      ({ toFun := fun ψ ↦ ψ.comp (QuotientGroup.mk' (finiteResidual G))
         invFun := fun φ ↦ liftFiniteResidual φ
         left_inv := fun ψ ↦ by
           ext g
           exact liftFiniteResidual_mk (ψ.comp (QuotientGroup.mk' (finiteResidual G))) g
         right_inv := fun φ ↦ liftFiniteResidual_comp_mk' φ } :
        (ResFinQuotient G →* Q) ≃ (G →* Q)) := rfl

/-- `Group.finiteResidualHomEquiv` acts by precomposition with the quotient map
`QuotientGroup.mk' (finiteResidual G)`. -/
@[simp, grind =] theorem finiteResidualHomEquiv_apply {G Q : Type*} [Group G] [Group Q] [Finite Q]
    (ψ : ResFinQuotient G →* Q) :
    finiteResidualHomEquiv G Q ψ = ψ.comp (QuotientGroup.mk' (finiteResidual G)) := rfl

/-- The inverse of `Group.finiteResidualHomEquiv` is `Group.liftFiniteResidual`. -/
@[simp, grind =] theorem finiteResidualHomEquiv_symm_apply {G Q : Type*} [Group G] [Group Q]
    [Finite Q] (φ : G →* Q) : (finiteResidualHomEquiv G Q).symm φ = liftFiniteResidual φ := rfl

/-- If $G$ is infinite and `Group.finiteResidual G` has finite index in $G$, then
`Group.finiteResidual G` is itself infinite. -/
theorem infinite_finiteResidual_of_infinite_of_finiteIndex (G : Type*) [Group G] [Infinite G]
    [(finiteResidual G).FiniteIndex] : Infinite (finiteResidual G) := by
  by_contra hfin
  have : Finite (finiteResidual G) := not_infinite_iff_finite.mp hfin
  have : Finite G := Finite.of_subgroup_quotient (finiteResidual G)
  exact _root_.not_finite G

/-- No infinite group whose finite residual has finite index can be residually finite. -/
theorem not_residuallyFinite_of_infinite_of_finiteIndex_finiteResidual (G : Type*) [Group G]
    [Infinite G] [(finiteResidual G).FiniteIndex] : ¬ ResiduallyFinite G := by
  rw [← finiteResidual_eq_bot_iff]
  intro hbot
  have : Infinite (finiteResidual G) := infinite_finiteResidual_of_infinite_of_finiteIndex G
  have : Subsingleton (finiteResidual G) := hbot ▸ inferInstance
  exact false_of_nontrivial_of_subsingleton (finiteResidual G)

/-- If `Group.finiteResidual G` has finite index in $G$, then it possesses no proper subgroups of
finite index: every finite-index subgroup $K \le R_{\mathrm{fin}}(G)$ equals $\top$. -/
theorem eq_top_of_finiteIndex_subgroup_finiteResidual {G : Type*} [Group G]
    [(finiteResidual G).FiniteIndex] (K : Subgroup (finiteResidual G)) [K.FiniteIndex] :
    K = ⊤ := by
  let K' : Subgroup G := K.map (finiteResidual G).subtype
  have : K'.FiniteIndex := ⟨by
    rw [Subgroup.index_map_subtype]
    exact mul_ne_zero Subgroup.index_ne_zero_of_finite Subgroup.index_ne_zero_of_finite⟩
  let N : Subgroup G := K'.normalCore
  have : N.FiniteIndex := Subgroup.finiteIndex_normalCore K'
  have hRN : finiteResidual G ≤ N := finiteResidual_le_of_normal_of_finiteIndex N
  have hNK' : N ≤ K' := Subgroup.normalCore_le K'
  rw [eq_top_iff]
  intro x _
  obtain ⟨y, hyK, hyx⟩ := hNK' (hRN x.property)
  exact (Subtype.ext hyx) ▸ hyK

/-- If `Group.finiteResidual G` has finite index in $G$, then the iterated finite residual
$R_{\mathrm{fin}}(R_{\mathrm{fin}}(G))$ equals $\top$. -/
theorem finiteResidual_finiteResidual_eq_top (G : Type*) [Group G]
    [(finiteResidual G).FiniteIndex] : finiteResidual (finiteResidual G) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  rw [finiteResidual_def (finiteResidual G), Subgroup.mem_iInf]
  intro N
  have : N.toSubgroup.FiniteIndex := N.isFiniteIndex'
  simp [eq_top_of_finiteIndex_subgroup_finiteResidual N.toSubgroup]

/-- For any finite subset $U \subseteq G$ disjoint from `Group.finiteResidual G`, there exists a
single bundled normal finite-index subgroup $N$ of $G$ disjoint from $U$. -/
theorem exists_finiteIndexNormalSubgroup_disjoint_finset {G : Type*} [Group G] (U : Finset G)
    (hU : ∀ u ∈ U, u ∉ finiteResidual G) :
    ∃ N : FiniteIndexNormalSubgroup G, ∀ u ∈ U, u ∉ N.toSubgroup := by
  classical
  induction U using Finset.induction with
  | empty => exact ⟨FiniteIndexNormalSubgroup.ofSubgroup (⊤ : Subgroup G), by simp⟩
  | insert a U _ ih =>
    obtain ⟨N₁, hN₁⟩ := ih fun u hu ↦ hU u (Finset.mem_insert_of_mem hu)
    have ha_not : a ∉ finiteResidual G := hU a (Finset.mem_insert_self a U)
    rw [finiteResidual_def, Subgroup.mem_iInf] at ha_not
    push Not at ha_not
    obtain ⟨N₂, ha₂⟩ := ha_not
    refine ⟨N₁ ⊓ N₂, fun u hu hmem ↦ ?_⟩
    rcases Finset.mem_insert.mp hu with rfl | huU
    · exact ha₂ hmem.2
    · exact hN₁ u huU hmem.1

/-- If every finite quotient $G / N$ modulo a normal finite-index subgroup satisfies
`Nat.card (G ⧸ N) ≤ B`, then `Group.ResFinQuotient G` is finite. -/
theorem finite_resFinQuotient_of_forall_quotient_natCard_le {G : Type*} [Group G] {B : ℕ}
    (hB : ∀ N : FiniteIndexNormalSubgroup G, Nat.card (G ⧸ N.toSubgroup) ≤ B) :
    Finite (ResFinQuotient G) := by
  classical
  have hfinset : ∀ S : Finset (ResFinQuotient G), S.card ≤ B := fun S ↦ by
    let mk := QuotientGroup.mk' (finiteResidual G)
    have hmk : Function.Surjective mk := QuotientGroup.mk'_surjective (finiteResidual G)
    let sec := Function.surjInv hmk
    have hsec : ∀ x, mk (sec x) = x := Function.surjInv_eq hmk
    let pairs := (S ×ˢ S).filter fun p ↦ p.1 ≠ p.2
    let U : Finset G := pairs.image fun p ↦ (sec p.1)⁻¹ * sec p.2
    have hU : ∀ u ∈ U, u ∉ finiteResidual G := by
      rintro u hu hmem
      rcases Finset.mem_image.mp hu with ⟨⟨x, y⟩, hxy, rfl⟩
      have h1 : mk ((sec x)⁻¹ * sec y) = 1 := (QuotientGroup.eq_one_iff _).mpr hmem
      rw [map_mul, map_inv, hsec x, hsec y, inv_mul_eq_one] at h1
      exact (Finset.mem_filter.mp hxy).2 h1
    obtain ⟨N, hN⟩ := exists_finiteIndexNormalSubgroup_disjoint_finset U hU
    let π : ResFinQuotient G →* G ⧸ N.toSubgroup :=
      liftFiniteResidual (QuotientGroup.mk' N.toSubgroup)
    have hπ_sec (z) : QuotientGroup.mk' N.toSubgroup (sec z) = π z := by
      conv_rhs => rw [← hsec z]
      exact (liftFiniteResidual_mk (QuotientGroup.mk' N.toSubgroup) (sec z)).symm
    have hinj : Set.InjOn π S := fun x hx y hy hπ ↦ by
      by_contra hne
      have hmem_pairs : (x, y) ∈ pairs :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hne⟩
      have hmem_U : (sec x)⁻¹ * sec y ∈ U := Finset.mem_image_of_mem _ hmem_pairs
      have hq : QuotientGroup.mk' N.toSubgroup ((sec x)⁻¹ * sec y) = 1 := by
        rw [map_mul, map_inv, hπ_sec, hπ_sec, hπ, inv_mul_cancel]
      exact hN _ hmem_U ((QuotientGroup.eq_one_iff _).mp hq)
    cases nonempty_fintype (G ⧸ N.toSubgroup)
    calc
      S.card = (S.image π).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Fintype.card (G ⧸ N.toSubgroup) := Finset.card_le_univ _
      _ = Nat.card (G ⧸ N.toSubgroup) := Nat.card_eq_fintype_card.symm
      _ ≤ B := hB N
  have : Fintype (ResFinQuotient G) := fintypeOfFinsetCardLe B hfinset
  exact Finite.of_fintype _

end Group

end FiniteResidualAPI

section RestrictedBurnsideProblem

namespace Group

/-! ### Bounded-Rank Generation and Bridge to `Group.rank` -/

/-- A group $Q$ is generated by at most $m$ elements if there exists an $m$-tuple
$g \colon \mathrm{Fin}\ m \to Q$ whose range generates $Q$. -/
def IsGeneratedByAtMost (Q : Type*) [Group Q] (m : ℕ) : Prop :=
  ∃ g : Fin m → Q, Subgroup.closure (Set.range g) = ⊤

/-- Unfolding identity for `Group.IsGeneratedByAtMost`. -/
theorem isGeneratedByAtMost_def (Q : Type*) [Group Q] (m : ℕ) :
    IsGeneratedByAtMost Q m = (∃ g : Fin m → Q, Subgroup.closure (Set.range g) = ⊤) := rfl

/-- Characterization of `Group.IsGeneratedByAtMost`. -/
@[simp, grind =] theorem isGeneratedByAtMost_iff (Q : Type*) [Group Q] (m : ℕ) :
    IsGeneratedByAtMost Q m ↔ ∃ g : Fin m → Q, Subgroup.closure (Set.range g) = ⊤ := Iff.rfl

/-- `Group.IsGeneratedByAtMost Q m` holds if and only if $Q$ is generated by a `Finset` of
cardinality at most $m$. -/
theorem isGeneratedByAtMost_iff_exists_finset_card_le (Q : Type*) [Group Q] (m : ℕ) :
    IsGeneratedByAtMost Q m ↔
      ∃ s : Finset Q, s.card ≤ m ∧ Subgroup.closure (s : Set Q) = ⊤ := by
  classical
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨Finset.univ.image g, Finset.card_image_le.trans (by simp), ?_⟩
    simpa [Finset.coe_image] using hg
  · rintro ⟨s, hcard, hs⟩
    rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · refine ⟨fun _ ↦ 1, top_unique ?_⟩
      rw [← hs, Finset.coe_empty]
      exact Subgroup.closure_mono (Set.empty_subset _)
    · let e : Fin s.card ≃ s := s.equivFin.symm
      let g : Fin m → Q := fun i ↦ if h : (i : ℕ) < s.card then (e ⟨i, h⟩ : Q) else x₀
      refine ⟨g, top_unique ?_⟩
      rw [← hs]
      refine Subgroup.closure_mono fun x hx ↦ ?_
      let j : Fin s.card := s.equivFin ⟨x, hx⟩
      refine ⟨⟨j.val, j.isLt.trans_le hcard⟩, ?_⟩
      simp only [g, j.isLt, dite_true]
      exact congrArg Subtype.val (s.equivFin.symm_apply_apply ⟨x, hx⟩)

/-- Every group generated by at most $m$ elements is finitely generated (`Group.FG`). -/
theorem IsGeneratedByAtMost.fg {Q : Type*} [Group Q] {m : ℕ} (h : IsGeneratedByAtMost Q m) :
    Group.FG Q := by
  classical
  rcases h with ⟨g, hg⟩
  exact Group.fg_iff'.mpr
    ⟨(Finset.univ.image g).card, Finset.univ.image g, rfl, by simpa [Finset.coe_image] using hg⟩

/-- Generation by at most $m$ elements descends along surjective group homomorphisms. -/
theorem IsGeneratedByAtMost.of_surjective {G Q : Type*} [Group G] [Group Q] {m : ℕ}
    (hG : IsGeneratedByAtMost G m) (φ : G →* Q) (hφ : Function.Surjective φ) :
    IsGeneratedByAtMost Q m := by
  rcases hG with ⟨g, hg⟩
  refine ⟨φ ∘ g, top_unique fun q _ ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hφ q
  have hx : x ∈ Subgroup.closure (Set.range g) := hg ▸ Subgroup.mem_top x
  rw [Set.range_comp, ← MonoidHom.map_closure]
  exact ⟨x, hx, rfl⟩

/-- Bridge between `Group.IsGeneratedByAtMost` and Mathlib's `Group.FG` and `Group.rank`:
a group $Q$ is generated by at most $m$ elements iff it is finitely generated of rank at most
$m$. -/
theorem isGeneratedByAtMost_iff_fg_and_rank_le (Q : Type*) [Group Q] (m : ℕ) :
    IsGeneratedByAtMost Q m ↔ ∃ _ : Group.FG Q, Group.rank Q ≤ m := by
  refine ⟨fun h ↦ ?_, fun ⟨hfg, hr⟩ ↦ ?_⟩
  · have : Group.FG Q := h.fg
    obtain ⟨s, hscard, hscl⟩ := (isGeneratedByAtMost_iff_exists_finset_card_le Q m).mp h
    exact ⟨this, (Group.rank_le hscl).trans hscard⟩
  · obtain ⟨s, hscard, hscl⟩ := Group.rank_spec Q
    exact (isGeneratedByAtMost_iff_exists_finset_card_le Q m).mpr ⟨s, hscard.le.trans hr, hscl⟩

/-- Positive `[Nontrivial]` witness: `Multiplicative ℤ` is generated by $1$ element. -/
theorem isGeneratedByAtMost_one_multiplicative_int :
    IsGeneratedByAtMost (Multiplicative ℤ) 1 := by
  refine ⟨fun _ ↦ Multiplicative.ofAdd 1, top_unique fun x _ ↦ ?_⟩
  have hmem : Multiplicative.ofAdd 1 ∈ Subgroup.closure (Set.range fun _ : Fin 1 ↦
      Multiplicative.ofAdd (1 : ℤ)) := Subgroup.subset_closure ⟨0, rfl⟩
  have hpow : (Multiplicative.ofAdd (1 : ℤ)) ^ Multiplicative.toAdd x = x :=
    Multiplicative.toAdd.injective (by simp)
  rw [← hpow]
  exact zpow_mem hmem (Multiplicative.toAdd x)

/-- Negative `[Nontrivial]` witness: no nontrivial group is generated by $0$ elements. -/
theorem not_isGeneratedByAtMost_zero_of_nontrivial (Q : Type*) [Group Q] [Nontrivial Q] :
    ¬ IsGeneratedByAtMost Q 0 := by
  rintro ⟨g, hg⟩
  rw [Set.range_eq_empty g, Subgroup.closure_empty] at hg
  have : Subsingleton Q := ⟨fun a b ↦ by
    have ha : a = 1 := Subgroup.mem_bot.mp (hg.symm ▸ Subgroup.mem_top a)
    have hb : b = 1 := Subgroup.mem_bot.mp (hg.symm ▸ Subgroup.mem_top b)
    exact ha.trans hb.symm⟩
  exact false_of_nontrivial_of_subsingleton Q

/-- Concrete negative `[Nontrivial]` witness: `Multiplicative ℤ` is not generated by $0$
elements. -/
theorem not_isGeneratedByAtMost_zero_multiplicative_int :
    ¬ IsGeneratedByAtMost (Multiplicative ℤ) 0 :=
  not_isGeneratedByAtMost_zero_of_nontrivial (Multiplicative ℤ)

/-- The free Burnside group $B(m, n)$ is generated by at most $m$ elements
(`FreeBurnsideGroup.of`). -/
theorem isGeneratedByAtMost_freeBurnsideGroup (m n : ℕ) :
    IsGeneratedByAtMost (FreeBurnsideGroup m n) m := by
  refine ⟨FreeBurnsideGroup.of, top_unique fun x _ ↦ ?_⟩
  obtain ⟨w, rfl⟩ := FreeBurnsideGroup.mk_surjective m n x
  refine FreeGroup.induction_on w (one_mem _)
    (fun i ↦ Subgroup.subset_closure ⟨i, rfl⟩)
    (fun i _ ↦ ?_) (fun _ _ hx hy ↦ mul_mem hx hy)
  rw [map_inv]
  exact inv_mem (Subgroup.subset_closure ⟨i, rfl⟩)

/-! ### Restricted Burnside Quotient and Zelmanov's Restricted Burnside Property -/

/-- The Burnside residual kernel $R(m, n) = R_{\mathrm{fin}}(B(m, n))$ of the free Burnside group
`FreeBurnsideGroup m n`. -/
abbrev burnsideResidualKernel (m n : ℕ) : Subgroup (FreeBurnsideGroup m n) :=
  finiteResidual (FreeBurnsideGroup m n)

/-- The universal restricted Burnside quotient $B_0(m, n) = B(m, n) / R(m, n)$ modulo
`Group.burnsideResidualKernel m n`. -/
abbrev RestrictedBurnsideQuotient (m n : ℕ) : Type :=
  ResFinQuotient (FreeBurnsideGroup m n)

/-- The canonical surjective quotient homomorphism $B(m, n) \twoheadrightarrow B_0(m, n)$. -/
def restrictedBurnsideMk (m n : ℕ) : FreeBurnsideGroup m n →* RestrictedBurnsideQuotient m n :=
  QuotientGroup.mk' (burnsideResidualKernel m n)

/-- Unfolding identity for `Group.restrictedBurnsideMk`. -/
theorem restrictedBurnsideMk_def (m n : ℕ) :
    restrictedBurnsideMk m n = QuotientGroup.mk' (burnsideResidualKernel m n) := rfl

/-- The kernel of `Group.restrictedBurnsideMk m n` is `Group.burnsideResidualKernel m n`. -/
@[simp] theorem ker_restrictedBurnsideMk (m n : ℕ) :
    (restrictedBurnsideMk m n).ker = burnsideResidualKernel m n := QuotientGroup.ker_mk' _

/-- Surjectivity of `Group.restrictedBurnsideMk`. -/
theorem restrictedBurnsideMk_surjective (m n : ℕ) :
    Function.Surjective (restrictedBurnsideMk m n) :=
  QuotientGroup.mk'_surjective (burnsideResidualKernel m n)

/-- The $i$-th canonical generator of `Group.RestrictedBurnsideQuotient m n`. -/
def restrictedBurnsideOf {m n : ℕ} (i : Fin m) : RestrictedBurnsideQuotient m n :=
  restrictedBurnsideMk m n (FreeBurnsideGroup.of i)

/-- Unfolding identity for `Group.restrictedBurnsideOf`. -/
theorem restrictedBurnsideOf_def {m n : ℕ} (i : Fin m) :
    restrictedBurnsideOf i = restrictedBurnsideMk m n (FreeBurnsideGroup.of i) := rfl

/-- `Group.RestrictedBurnsideQuotient m n` is generated by its $m$ canonical generators. -/
theorem isGeneratedByAtMost_restrictedBurnsideQuotient (m n : ℕ) :
    IsGeneratedByAtMost (RestrictedBurnsideQuotient m n) m :=
  (isGeneratedByAtMost_freeBurnsideGroup m n).of_surjective (restrictedBurnsideMk m n)
    (restrictedBurnsideMk_surjective m n)

/-- For $n \ge 1$, the Burnside residual kernel $R(m, n)$ has exponent dividing $n$. -/
theorem hasExponentDividing_burnsideResidualKernel (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    HasExponentDividing (burnsideResidualKernel m n) n :=
  (FreeBurnsideGroup.hasExponentDividing m hn).subgroup (burnsideResidualKernel m n)

/-- For $n \ge 1$, `Group.RestrictedBurnsideQuotient m n` has exponent dividing $n$. -/
theorem hasExponentDividing_restrictedBurnsideQuotient (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    HasExponentDividing (RestrictedBurnsideQuotient m n) n :=
  (FreeBurnsideGroup.hasExponentDividing m hn).quotient (burnsideResidualKernel m n)

/-- Universal homomorphism out of `Group.RestrictedBurnsideQuotient m n` into any finite group $Q$
satisfying $\forall y \in Q,\ y^n = 1$. -/
def restrictedBurnsideLift {m n : ℕ} {Q : Type*} [Group Q] [Finite Q] (f : Fin m → Q)
    (hf : ∀ y : Q, y ^ n = 1) : RestrictedBurnsideQuotient m n →* Q :=
  liftFiniteResidual (FreeBurnsideGroup.lift f hf)

/-- Unfolding identity for `Group.restrictedBurnsideLift`. -/
theorem restrictedBurnsideLift_def {m n : ℕ} {Q : Type*} [Group Q] [Finite Q] (f : Fin m → Q)
    (hf : ∀ y : Q, y ^ n = 1) :
    restrictedBurnsideLift f hf = liftFiniteResidual (FreeBurnsideGroup.lift f hf) := rfl

/-- Evaluation of `Group.restrictedBurnsideLift` on images of `Group.restrictedBurnsideMk`. -/
@[simp, grind =] theorem restrictedBurnsideLift_mk {m n : ℕ} {Q : Type*} [Group Q] [Finite Q]
    (f : Fin m → Q) (hf : ∀ y : Q, y ^ n = 1) (x : FreeBurnsideGroup m n) :
    restrictedBurnsideLift f hf (restrictedBurnsideMk m n x) = FreeBurnsideGroup.lift f hf x :=
  liftFiniteResidual_mk (FreeBurnsideGroup.lift f hf) x

/-- Precomposing `Group.restrictedBurnsideLift` with `Group.restrictedBurnsideMk` recovers
`FreeBurnsideGroup.lift`. -/
@[simp, grind =] theorem restrictedBurnsideLift_comp_mk {m n : ℕ} {Q : Type*} [Group Q] [Finite Q]
    (f : Fin m → Q) (hf : ∀ y : Q, y ^ n = 1) :
    (restrictedBurnsideLift f hf).comp (restrictedBurnsideMk m n) = FreeBurnsideGroup.lift f hf :=
  liftFiniteResidual_comp_mk' (FreeBurnsideGroup.lift f hf)

/-- Evaluation of `Group.restrictedBurnsideLift` on canonical generators
`Group.restrictedBurnsideOf`. -/
@[simp, grind =] theorem restrictedBurnsideLift_of {m n : ℕ} {Q : Type*} [Group Q] [Finite Q]
    (f : Fin m → Q) (hf : ∀ y : Q, y ^ n = 1) (i : Fin m) :
    restrictedBurnsideLift f hf (restrictedBurnsideOf i) = f i :=
  (restrictedBurnsideLift_mk f hf (FreeBurnsideGroup.of i)).trans (FreeBurnsideGroup.lift_of f hf i)

/-- Universal property bijection `(RestrictedBurnsideQuotient m n →* Q) ≃ (Fin m → Q)` for any
finite group $Q$ satisfying $\forall y \in Q,\ y^n = 1$. -/
def restrictedBurnsideHomEquiv {m n : ℕ} {Q : Type*} [Group Q] [Finite Q]
    (hf : ∀ y : Q, y ^ n = 1) : (RestrictedBurnsideQuotient m n →* Q) ≃ (Fin m → Q) :=
  (finiteResidualHomEquiv (FreeBurnsideGroup m n) Q).trans (FreeBurnsideGroup.homEquiv hf)

/-- Unfolding identity for `Group.restrictedBurnsideHomEquiv`. -/
theorem restrictedBurnsideHomEquiv_def {m n : ℕ} {Q : Type*} [Group Q] [Finite Q]
    (hf : ∀ y : Q, y ^ n = 1) :
    restrictedBurnsideHomEquiv (m := m) hf =
      (finiteResidualHomEquiv (FreeBurnsideGroup m n) Q).trans (FreeBurnsideGroup.homEquiv hf) :=
  rfl

/-- `Group.restrictedBurnsideHomEquiv` evaluates a homomorphism on `Group.restrictedBurnsideOf`. -/
@[simp, grind =] theorem restrictedBurnsideHomEquiv_apply {m n : ℕ} {Q : Type*} [Group Q]
    [Finite Q] (hf : ∀ y : Q, y ^ n = 1) (ψ : RestrictedBurnsideQuotient m n →* Q)
    (i : Fin m) : restrictedBurnsideHomEquiv hf ψ i = ψ (restrictedBurnsideOf i) := rfl

/-- The inverse of `Group.restrictedBurnsideHomEquiv` is `Group.restrictedBurnsideLift`. -/
@[simp, grind =] theorem restrictedBurnsideHomEquiv_symm_apply {m n : ℕ} {Q : Type*} [Group Q]
    [Finite Q] (hf : ∀ y : Q, y ^ n = 1) (f : Fin m → Q) :
    (restrictedBurnsideHomEquiv hf).symm f = restrictedBurnsideLift f hf := rfl

/-- Every $m$-generated group $Q$ of exponent dividing $n$ arises as a surjective homomorphic image
of `FreeBurnsideGroup m n`. -/
theorem exists_surjective_freeBurnsideGroup {Q : Type*} [Group Q] {m n : ℕ}
    (hgen : IsGeneratedByAtMost Q m) (hexp : HasExponentDividing Q n) :
    ∃ φ : FreeBurnsideGroup m n →* Q, Function.Surjective φ := by
  rcases hgen with ⟨g, hg⟩
  let φ : FreeBurnsideGroup m n →* Q := FreeBurnsideGroup.lift g hexp.2
  refine ⟨φ, fun q ↦ ?_⟩
  have hle : (⊤ : Subgroup Q) ≤ φ.range := by
    rw [← hg, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨FreeBurnsideGroup.of i, FreeBurnsideGroup.lift_of g hexp.2 i⟩
  exact hle (Subgroup.mem_top q)

/-- Every finite $m$-generated group $Q$ of exponent dividing $n$ arises unconditionally as a
surjective quotient of `Group.RestrictedBurnsideQuotient m n`. -/
theorem exists_surjective_restrictedBurnsideQuotient {Q : Type*} [Group Q] [Finite Q] {m n : ℕ}
    (hgen : IsGeneratedByAtMost Q m) (hexp : HasExponentDividing Q n) :
    ∃ π : RestrictedBurnsideQuotient m n →* Q, Function.Surjective π := by
  obtain ⟨φ, hφ⟩ := exists_surjective_freeBurnsideGroup hgen hexp
  exact ⟨liftFiniteResidual φ, liftFiniteResidual_surjective hφ⟩

/-- Whenever `Group.RestrictedBurnsideQuotient m n` is finite, every finite $m$-generated group $Q$
of exponent dividing $n$ has cardinality at most `[B(m, n) : R(m, n)]`. -/
theorem natCard_le_index_burnsideResidualKernel {Q : Type*} [Group Q] [Finite Q] {m n : ℕ}
    [Finite (RestrictedBurnsideQuotient m n)] (hgen : IsGeneratedByAtMost Q m)
    (hexp : HasExponentDividing Q n) :
    Nat.card Q ≤ (burnsideResidualKernel m n).index := by
  obtain ⟨π, hπ⟩ := exists_surjective_restrictedBurnsideQuotient hgen hexp
  exact (natCard_le_of_surjective π hπ : Nat.card Q ≤ Nat.card (RestrictedBurnsideQuotient m n))

/-- **Hall–Higman–Zelmanov Restricted Burnside Property**: for all $m, n \ge 1$, there exists a
finite bound $B$ such that every finite $m$-generated group $Q$ in `Type u` of exponent dividing
$n$ satisfies $|Q| \le B$. -/
def ZelmanovRestrictedBurnside.{u} : Prop :=
  ∀ ⦃m n : ℕ⦄, 1 ≤ m → 1 ≤ n →
    ∃ B : ℕ, ∀ (Q : Type u) [Group Q] [Finite Q],
      IsGeneratedByAtMost Q m → HasExponentDividing Q n → Nat.card Q ≤ B

/-- Unfolding identity for `Group.ZelmanovRestrictedBurnside`. -/
theorem zelmanovRestrictedBurnside_def.{u} :
    ZelmanovRestrictedBurnside.{u} =
      (∀ ⦃m n : ℕ⦄, 1 ≤ m → 1 ≤ n →
        ∃ B : ℕ, ∀ (Q : Type u) [Group Q] [Finite Q],
          IsGeneratedByAtMost Q m → HasExponentDividing Q n → Nat.card Q ≤ B) := rfl

/-- Characterization of `Group.ZelmanovRestrictedBurnside` in universe `u`. -/
@[simp, grind =] theorem zelmanovRestrictedBurnside_iff.{u} :
    ZelmanovRestrictedBurnside.{u} ↔
      ∀ ⦃m n : ℕ⦄, 1 ≤ m → 1 ≤ n →
        ∃ B : ℕ, ∀ (Q : Type u) [Group Q] [Finite Q],
          IsGeneratedByAtMost Q m → HasExponentDividing Q n → Nat.card Q ≤ B := Iff.rfl

/-- At fixed $m$ and $n \ge 1$, finiteness of `Group.RestrictedBurnsideQuotient m n` is equivalent
to the existence of a uniform order bound $B$ over all finite $m$-generated groups $Q$ in `Type u`
of exponent dividing $n$. -/
theorem finite_restrictedBurnsideQuotient_iff_exists_bound.{u} (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    Finite (RestrictedBurnsideQuotient m n) ↔
      ∃ B : ℕ, ∀ (Q : Type u) [Group Q] [Finite Q],
        IsGeneratedByAtMost Q m → HasExponentDividing Q n → Nat.card Q ≤ B := by
  constructor
  · intro hfin
    refine ⟨(burnsideResidualKernel m n).index, fun Q _ _ hgen hexp ↦ ?_⟩
    exact natCard_le_index_burnsideResidualKernel hgen hexp
  · rintro ⟨B, hB⟩
    refine finite_resFinQuotient_of_forall_quotient_natCard_le (B := B) fun N ↦ ?_
    let Q₀ := FreeBurnsideGroup m n ⧸ N.toSubgroup
    have : Finite Q₀ := Subgroup.finite_quotient_of_finiteIndex
    let e : Q₀ ≃* ULift.{u} Q₀ := MulEquiv.ulift.symm
    have hgen₀ : IsGeneratedByAtMost (ULift.{u} Q₀) m :=
      ((isGeneratedByAtMost_freeBurnsideGroup m n).of_surjective (QuotientGroup.mk' N.toSubgroup)
        (QuotientGroup.mk'_surjective _)).of_surjective e.toMonoidHom e.surjective
    have hexp₀ : HasExponentDividing (ULift.{u} Q₀) n :=
      ((FreeBurnsideGroup.hasExponentDividing m hn).quotient N.toSubgroup).of_surjective
        e.toMonoidHom e.surjective
    have hcard : Nat.card (ULift.{u} Q₀) = Nat.card Q₀ := Nat.card_congr Equiv.ulift
    rw [← hcard]
    exact hB (ULift.{u} Q₀) hgen₀ hexp₀

/-- Unconditional equivalence between `Group.ZelmanovRestrictedBurnside` and finiteness of
`Group.RestrictedBurnsideQuotient m n` for all $m, n \ge 1$. -/
theorem zelmanovRestrictedBurnside_iff_finite_restrictedBurnsideQuotient.{u} :
    ZelmanovRestrictedBurnside.{u} ↔
      ∀ ⦃m n : ℕ⦄, 1 ≤ m → 1 ≤ n → Finite (RestrictedBurnsideQuotient m n) := by
  simp only [zelmanovRestrictedBurnside_iff]
  exact forall_congr' fun m ↦ forall_congr' fun n ↦ imp_congr_right fun _ ↦
    imp_congr_right fun hn ↦ (finite_restrictedBurnsideQuotient_iff_exists_bound.{u} m hn).symm

/-- Universe invariance of `Group.ZelmanovRestrictedBurnside`: the statement in `Type u` is
equivalent to the statement in `Type 0`. -/
theorem zelmanovRestrictedBurnside_iff_zero.{u} :
    ZelmanovRestrictedBurnside.{u} ↔ ZelmanovRestrictedBurnside.{0} :=
  zelmanovRestrictedBurnside_iff_finite_restrictedBurnsideQuotient.{u}.trans
    zelmanovRestrictedBurnside_iff_finite_restrictedBurnsideQuotient.{0}.symm

/-- Unconditional equivalence between `Group.ZelmanovRestrictedBurnside` and finite index of
`Group.burnsideResidualKernel m n` in `FreeBurnsideGroup m n` for all $m, n \ge 1$. -/
theorem zelmanovRestrictedBurnside_iff_finiteIndex_burnsideResidualKernel.{u} :
    ZelmanovRestrictedBurnside.{u} ↔
      ∀ ⦃m n : ℕ⦄, 1 ≤ m → 1 ≤ n → (burnsideResidualKernel m n).FiniteIndex := by
  rw [zelmanovRestrictedBurnside_iff_finite_restrictedBurnsideQuotient]
  refine forall_congr' fun m ↦ forall_congr' fun n ↦ imp_congr_right fun _ ↦
    imp_congr_right fun _ ↦ ⟨fun h ↦ @Subgroup.finiteIndex_of_finite_quotient _ _ _ h,
      fun h ↦ @Subgroup.finite_quotient_of_finiteIndex _ _ _ h⟩

/-- Three-way `List.TFAE` equivalence of the Restricted Burnside Problem formulations:
1. `Group.ZelmanovRestrictedBurnside` in `Type u`;
2. finiteness of `Group.RestrictedBurnsideQuotient m n` for all $m, n \ge 1$;
3. finite index of `Group.burnsideResidualKernel m n` in `FreeBurnsideGroup m n` for all
   $m, n \ge 1$. -/
theorem zelmanovRestrictedBurnside_tfae.{u} :
    [ZelmanovRestrictedBurnside.{u},
      ∀ ⦃m n : ℕ⦄, 1 ≤ m → 1 ≤ n → Finite (RestrictedBurnsideQuotient m n),
      ∀ ⦃m n : ℕ⦄, 1 ≤ m → 1 ≤ n →
        (burnsideResidualKernel m n).FiniteIndex].TFAE := by
  tfae_have 1 ↔ 2 := zelmanovRestrictedBurnside_iff_finite_restrictedBurnsideQuotient
  tfae_have 1 ↔ 3 := zelmanovRestrictedBurnside_iff_finiteIndex_burnsideResidualKernel
  tfae_finish

end Group

end RestrictedBurnsideProblem

section ElementaryBurnsideExponents

/-- If $g^n = 1$ in a group $G$, then $g^{k \bmod n} = g^k$ for every $k \in \mathbb{N}$. -/
private lemma pow_mod_eq_pow_of_pow_eq_one {G : Type*} [Group G] {g : G} {n : ℕ} (hg : g ^ n = 1)
    (k : ℕ) : g ^ (k % n) = g ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k n]
  rw [pow_add, pow_mul, hg, one_pow, one_mul]

/-- In any group satisfying $\forall x,\ x^2 = 1$, every element equals its own inverse. -/
private lemma inv_eq_self_of_sq_eq_one {Q : Type*} [Group Q] (h : ∀ x : Q, x ^ 2 = 1) (x : Q) :
    x⁻¹ = x :=
  inv_eq_of_mul_eq_one_right (by simpa [sq] using h x)

/-- Every group satisfying the identity $x^2 = 1$ is commutative (`a * b = b * a`). -/
private lemma mul_comm_of_sq_eq_one {Q : Type*} [Group Q] (h : ∀ x : Q, x ^ 2 = 1) (a b : Q) :
    a * b = b * a := by
  calc
    a * b = (a * b)⁻¹ := (inv_eq_self_of_sq_eq_one h (a * b)).symm
    _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
    _ = b * a := by rw [inv_eq_self_of_sq_eq_one h b, inv_eq_self_of_sq_eq_one h a]

namespace Group

/-- Every group of exponent dividing $1$ is a subsingleton. -/
theorem subsingleton_of_hasExponentDividing_one (Q : Type*) [Group Q]
    (h : HasExponentDividing Q 1) : Subsingleton Q :=
  ⟨fun a b ↦ by rw [← pow_one a, ← pow_one b, h.2 a, h.2 b]⟩

/-- Every group of exponent dividing $1$ is finite of cardinality $1$. -/
theorem natCard_eq_one_of_hasExponentDividing_one (Q : Type*) [Group Q]
    (h : HasExponentDividing Q 1) : Nat.card Q = 1 := by
  have : Subsingleton Q := subsingleton_of_hasExponentDividing_one Q h
  exact Nat.card_unique

/-- Every group of exponent dividing $2$ is commutative (`IsMulCommutative`). -/
theorem isMulCommutative_of_hasExponentDividing_two (Q : Type*) [Group Q]
    (h : HasExponentDividing Q 2) : IsMulCommutative Q :=
  ⟨⟨mul_comm_of_sq_eq_one h.2⟩⟩

end Group

namespace FreeBurnsideGroup

/-- `FreeBurnsideGroup m 1` is trivial (`Subsingleton`). -/
instance instSubsingletonOne (m : ℕ) : Subsingleton (FreeBurnsideGroup m 1) :=
  Group.subsingleton_of_hasExponentDividing_one _ (hasExponentDividing m le_rfl)

/-- `FreeBurnsideGroup 0 n` is trivial (`Subsingleton`) for every $n$. -/
instance instSubsingletonZero (n : ℕ) : Subsingleton (FreeBurnsideGroup 0 n) := by
  refine ⟨fun a b ↦ ?_⟩
  have h1 : ∀ x : FreeBurnsideGroup 0 n, x = 1 := fun x ↦ by
    obtain ⟨w, rfl⟩ := mk_surjective 0 n x
    exact FreeGroup.induction_on w (map_one _) (fun i ↦ Fin.elim0 i)
      (fun i _ ↦ Fin.elim0 i) fun _ _ hu hv ↦ by rw [map_mul, hu, hv, one_mul]
  exact (h1 a).trans (h1 b).symm

/-- Canonical isomorphism $B(1, n) \simeq^* \mathrm{Multiplicative}(\mathrm{ZMod}\ n)$ for rank
$m = 1$ and $n \ge 1$ (`[NeZero n]`). -/
def freeBurnsideGroupOneEquiv (n : ℕ) [NeZero n] :
    FreeBurnsideGroup 1 n ≃* Multiplicative (ZMod n) := by
  have hpow : ∀ y : Multiplicative (ZMod n), y ^ n = 1 :=
    fun y ↦ Multiplicative.toAdd.injective (by simp)
  let φ : FreeBurnsideGroup 1 n →* Multiplicative (ZMod n) :=
    lift (fun _ ↦ Multiplicative.ofAdd 1) hpow
  let ψ : Multiplicative (ZMod n) →* FreeBurnsideGroup 1 n :=
    { toFun := fun y ↦ (of 0) ^ (Multiplicative.toAdd y).val
      map_one' := by simp
      map_mul' := fun x y ↦ by
        simp only [toAdd_mul, ZMod.val_add]
        rw [pow_mod_eq_pow_of_pow_eq_one (pow_eq_one 1 n (of 0)), pow_add] }
  have hleft : ψ.comp φ = MonoidHom.id _ := by
    apply (homEquiv (pow_eq_one 1 n)).injective
    ext i
    fin_cases i
    simp only [homEquiv_apply, MonoidHom.comp_apply, MonoidHom.id_apply, φ, ψ, lift_of]
    rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)) with h1 | hlt
    · subst h1; exact Subsingleton.elim _ _
    · have : Fact (1 < n) := ⟨hlt⟩
      simp [ZMod.val_one]
  refine { toFun := φ, invFun := ψ, left_inv := fun x ↦ DFunLike.congr_fun hleft x,
           right_inv := fun y ↦ ?_, map_mul' := φ.map_mul' }
  apply Multiplicative.toAdd.injective
  simp [φ, ψ]

/-- `FreeBurnsideGroup.freeBurnsideGroupOneEquiv` maps the generator `of 0` to `ofAdd 1`. -/
@[simp, grind =] theorem freeBurnsideGroupOneEquiv_of (n : ℕ) [NeZero n] :
    freeBurnsideGroupOneEquiv n (of 0) = Multiplicative.ofAdd 1 := by
  simp [freeBurnsideGroupOneEquiv]

/-- Evaluation of the inverse of `FreeBurnsideGroup.freeBurnsideGroupOneEquiv`. -/
@[simp, grind =] theorem freeBurnsideGroupOneEquiv_symm_apply (n : ℕ) [NeZero n]
    (y : Multiplicative (ZMod n)) :
    (freeBurnsideGroupOneEquiv n).symm y = (of 0) ^ (Multiplicative.toAdd y).val := rfl

/-- For every $n \ge 1$ (`[NeZero n]`), the rank-$1$ free Burnside group $B(1, n)$ has cardinality
$n$. -/
theorem natCard_freeBurnsideGroup_rank_one (n : ℕ) [NeZero n] :
    Nat.card (FreeBurnsideGroup 1 n) = n := by
  rw [Nat.card_congr (freeBurnsideGroupOneEquiv n).toEquiv]
  simp

/-- For every $n \ge 1$ (`[NeZero n]`), the rank-$1$ free Burnside group $B(1, n)$ is finite. -/
theorem finite_freeBurnsideGroup_rank_one (n : ℕ) [NeZero n] :
    Finite (FreeBurnsideGroup 1 n) :=
  Finite.of_equiv _ (freeBurnsideGroupOneEquiv n).symm.toEquiv

/-- Local `CommGroup` structure on `FreeBurnsideGroup m 2` induced by $x^2 = 1$. -/
@[instance_reducible]
def commGroupTwo (m : ℕ) : CommGroup (FreeBurnsideGroup m 2) :=
  { instGroup m 2 with
    mul_comm := (Group.isMulCommutative_of_hasExponentDividing_two _
      (hasExponentDividing m (by decide))).is_comm.comm }

attribute [local instance] commGroupTwo

/-- Canonical homomorphism $(\mathrm{Fin}\ m \to \mathrm{Multiplicative}(\mathrm{ZMod}\ 2)) \to*
B(m, 2)$ sending a tuple $f$ to $\prod_{i < m} x_i^{f(i)}$. -/
def zmodTwoPiToFreeBurnsideGroup (m : ℕ) :
    (Fin m → Multiplicative (ZMod 2)) →* FreeBurnsideGroup m 2 where
  toFun f := ∏ i : Fin m, (of i) ^ (Multiplicative.toAdd (f i)).val
  map_one' := by simp
  map_mul' f g := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [Pi.mul_apply, toAdd_mul, ZMod.val_add]
    rw [pow_mod_eq_pow_of_pow_eq_one (pow_eq_one m 2 (of i)), pow_add]

/-- Evaluation formula for `FreeBurnsideGroup.zmodTwoPiToFreeBurnsideGroup`. -/
@[simp, grind =] theorem zmodTwoPiToFreeBurnsideGroup_apply {m : ℕ}
    (f : Fin m → Multiplicative (ZMod 2)) :
    zmodTwoPiToFreeBurnsideGroup m f = ∏ i : Fin m, (of i) ^ (Multiplicative.toAdd (f i)).val :=
  rfl

/-- Canonical isomorphism $B(m, 2) \simeq^* (\mathrm{Fin}\ m \to
\mathrm{Multiplicative}(\mathrm{ZMod}\ 2))$ showing that the exponent-$2$ free Burnside group is
the elementary abelian $2$-group of rank $m$. -/
def freeBurnsideGroupTwoEquiv (m : ℕ) :
    FreeBurnsideGroup m 2 ≃* (Fin m → Multiplicative (ZMod 2)) :=
  let hpow : ∀ y : Fin m → Multiplicative (ZMod 2), y ^ 2 = 1 :=
    fun y ↦ funext fun j ↦ Group.hasExponentDividing_two_zmod_two.2 (y j)
  let φ : FreeBurnsideGroup m 2 →* (Fin m → Multiplicative (ZMod 2)) :=
    lift (fun i j ↦ if i = j then Multiplicative.ofAdd 1 else 1) hpow
  { toFun := φ
    invFun := zmodTwoPiToFreeBurnsideGroup m
    left_inv := fun x ↦ by
      have hleft : (zmodTwoPiToFreeBurnsideGroup m).comp φ = MonoidHom.id _ := by
        apply (homEquiv (pow_eq_one m 2)).injective
        ext i
        simp only [homEquiv_apply, MonoidHom.comp_apply, MonoidHom.id_apply, φ, lift_of,
          zmodTwoPiToFreeBurnsideGroup_apply]
        rw [Finset.prod_eq_single i]
        · simp [ZMod.val_one]
        · intro j _ hji; simp [hji.symm]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      exact DFunLike.congr_fun hleft x
    right_inv := fun f ↦ by
      ext j
      apply Multiplicative.toAdd.injective
      simp only [φ, zmodTwoPiToFreeBurnsideGroup_apply, map_prod, Finset.prod_apply, map_pow,
        lift_of]
      rw [Finset.prod_eq_single j]
      · simp
      · intro i _ hij; simp [hij]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    map_mul' := φ.map_mul' }

/-- `FreeBurnsideGroup.freeBurnsideGroupTwoEquiv` sends `of i` to the `i`-th standard basis
element. -/
@[simp, grind =] theorem freeBurnsideGroupTwoEquiv_of {m : ℕ} (i j : Fin m) :
    freeBurnsideGroupTwoEquiv m (of i) j =
      if i = j then Multiplicative.ofAdd 1 else 1 := by
  simp [freeBurnsideGroupTwoEquiv]

/-- Evaluation of the inverse of `FreeBurnsideGroup.freeBurnsideGroupTwoEquiv`. -/
@[simp, grind =] theorem freeBurnsideGroupTwoEquiv_symm_apply {m : ℕ}
    (f : Fin m → Multiplicative (ZMod 2)) :
    (freeBurnsideGroupTwoEquiv m).symm f =
      ∏ i : Fin m, (of i) ^ (Multiplicative.toAdd (f i)).val := rfl

/-- For every rank $m$, `FreeBurnsideGroup m 2` is finite. -/
instance instFiniteTwo (m : ℕ) : Finite (FreeBurnsideGroup m 2) :=
  Finite.of_equiv _ (freeBurnsideGroupTwoEquiv m).symm.toEquiv

/-- Exact cardinality $|B(m, 2)| = 2^m$ of the exponent-$2$ free Burnside group. -/
theorem natCard_freeBurnsideGroup_two (m : ℕ) : Nat.card (FreeBurnsideGroup m 2) = 2 ^ m := by
  rw [Nat.card_congr (freeBurnsideGroupTwoEquiv m).toEquiv, Nat.card_pi]
  simp

end FreeBurnsideGroup

namespace Group

/-- Every group $Q$ generated by at most $m$ elements of exponent dividing $2$ is automatically
finite. -/
theorem finite_of_isGeneratedByAtMost_of_hasExponentDividing_two {Q : Type*} [Group Q] {m : ℕ}
    (hgen : IsGeneratedByAtMost Q m) (hexp : HasExponentDividing Q 2) : Finite Q := by
  obtain ⟨φ, hφ⟩ := exists_surjective_freeBurnsideGroup hgen hexp
  exact Finite.of_surjective φ hφ

/-- Unconditional Unbounded & Restricted Burnside Solution at Exponent $2$: every group $Q$
generated by at most $m$ elements of exponent dividing $2$ has cardinality at most $2^m$. -/
theorem natCard_le_two_pow_of_isGeneratedByAtMost_of_hasExponentDividing_two {Q : Type*}
    [Group Q] {m : ℕ} (hgen : IsGeneratedByAtMost Q m) (hexp : HasExponentDividing Q 2) :
    Nat.card Q ≤ 2 ^ m := by
  obtain ⟨φ, hφ⟩ := exists_surjective_freeBurnsideGroup hgen hexp
  exact (natCard_le_of_surjective φ hφ).trans_eq
    (FreeBurnsideGroup.natCard_freeBurnsideGroup_two m)

/-- Every commutative group generated by at most $q$ elements of exponent dividing $n$ is finite. -/
theorem finite_of_commGroup_of_isGeneratedByAtMost_of_hasExponentDividing {A : Type*} [CommGroup A]
    {q n : ℕ} (hgen : IsGeneratedByAtMost A q) (hexp : HasExponentDividing A n) : Finite A := by
  have : Group.FG A := hgen.fg
  exact CommGroup.finite_of_fg_isMulTorsion A hexp.isMulTorsion

/-- Sharpness of `1 ≤ n` in Zelmanov's restricted Burnside property: at $n = 0$, the universal
restricted Burnside quotient `Group.RestrictedBurnsideQuotient 1 0` is infinite (it surjects onto
`Multiplicative (ZMod k)` for every $k \ge 1$). -/
theorem infinite_restrictedBurnsideQuotient_one_zero :
    Infinite (RestrictedBurnsideQuotient 1 0) := by
  by_contra hfin
  have : Finite (RestrictedBurnsideQuotient 1 0) := not_infinite_iff_finite.mp hfin
  let k : ℕ := Nat.card (RestrictedBurnsideQuotient 1 0) + 1
  have : NeZero k := ⟨Nat.succ_ne_zero _⟩
  let π : RestrictedBurnsideQuotient 1 0 →* Multiplicative (ZMod k) :=
    restrictedBurnsideLift (fun _ ↦ Multiplicative.ofAdd (1 : ZMod k)) (fun _ ↦ pow_zero _)
  have hsurj : Function.Surjective π := fun y ↦ by
    refine ⟨(restrictedBurnsideOf (m := 1) (n := 0) 0) ^ (Multiplicative.toAdd y).val, ?_⟩
    rw [map_pow, restrictedBurnsideLift_of]
    apply Multiplicative.toAdd.injective
    simp
  have hle : Nat.card (Multiplicative (ZMod k)) ≤ Nat.card (RestrictedBurnsideQuotient 1 0) :=
    natCard_le_of_surjective π hsurj
  have hk : Nat.card (Multiplicative (ZMod k)) = k := by simp
  omega

end Group

end ElementaryBurnsideExponents

section UnboundedBurnsideAndTarskiMonsters

open scoped Pointwise

namespace Group

/-! ### Novikov–Adian–Ivanov Unbounded Burnside Predicates -/

/-- Exponent predicate covering the Novikov–Adian odd exponents ($n \ge 665$ odd) and Ivanov's
even exponents ($n \ge 2^{48}$ divisible by $2^9$) for which non-cyclic free Burnside groups are
infinite. -/
def IsBurnsideInfiniteExponent (n : ℕ) : Prop :=
  (Odd n ∧ 665 ≤ n) ∨ (2 ^ 48 ≤ n ∧ 2 ^ 9 ∣ n)

/-- Unfolding identity for `Group.IsBurnsideInfiniteExponent`. -/
theorem isBurnsideInfiniteExponent_def (n : ℕ) :
    IsBurnsideInfiniteExponent n = ((Odd n ∧ 665 ≤ n) ∨ (2 ^ 48 ≤ n ∧ 2 ^ 9 ∣ n)) := rfl

/-- Characterization of `Group.IsBurnsideInfiniteExponent`. -/
@[simp, grind =] theorem isBurnsideInfiniteExponent_iff (n : ℕ) :
    IsBurnsideInfiniteExponent n ↔
      (Odd n ∧ 665 ≤ n) ∨ (2 ^ 48 ≤ n ∧ 2 ^ 9 ∣ n) := Iff.rfl

/-- Explicit parity formulation of `Group.IsBurnsideInfiniteExponent`, noting that divisibility by
$2^9$ automatically implies evenness. -/
theorem isBurnsideInfiniteExponent_iff_odd_or_even (n : ℕ) :
    IsBurnsideInfiniteExponent n ↔
      (Odd n ∧ 665 ≤ n) ∨ (Even n ∧ 2 ^ 48 ≤ n ∧ 2 ^ 9 ∣ n) := by
  rw [isBurnsideInfiniteExponent_iff]
  refine or_congr_right
    ⟨fun ⟨hle, hdvd⟩ ↦ ⟨?_, hle, hdvd⟩, fun ⟨_, hle, hdvd⟩ ↦ ⟨hle, hdvd⟩⟩
  exact even_iff_two_dvd.mpr ((dvd_pow_self 2 (by decide : 9 ≠ 0)).trans hdvd)

/-- Every exponent satisfying `Group.IsBurnsideInfiniteExponent` is positive ($1 \le n$). -/
theorem IsBurnsideInfiniteExponent.one_le {n : ℕ} (hn : IsBurnsideInfiniteExponent n) :
    1 ≤ n := by
  rcases hn with ⟨_, hle⟩ | ⟨hle, _⟩ <;> omega

/-- Positive `[Nontrivial]` witness (odd branch): $665$ satisfies
`Group.IsBurnsideInfiniteExponent`. -/
theorem isBurnsideInfiniteExponent_665 : IsBurnsideInfiniteExponent 665 :=
  Or.inl ⟨⟨332, by omega⟩, le_rfl⟩

/-- Positive `[Nontrivial]` witness (even branch): $2^{48}$ satisfies
`Group.IsBurnsideInfiniteExponent`. -/
theorem isBurnsideInfiniteExponent_two_pow_48 : IsBurnsideInfiniteExponent (2 ^ 48) :=
  Or.inr ⟨le_rfl, Nat.pow_dvd_pow 2 (by decide)⟩

/-- Negative `[Nontrivial]` witness: $2$ does not satisfy `Group.IsBurnsideInfiniteExponent`. -/
theorem not_isBurnsideInfiniteExponent_two : ¬ IsBurnsideInfiniteExponent 2 := by
  rw [isBurnsideInfiniteExponent_iff]
  rintro (⟨_, hle⟩ | ⟨hle, _⟩) <;> omega

/-- **Novikov–Adian Unbounded Burnside Property (Odd Exponents)**: for every rank $m \ge 2$ and
every odd integer $n \ge 665$, the free Burnside group $B(m, n)$ is infinite. -/
def NovikovAdianOddBurnside : Prop :=
  ∀ ⦃m n : ℕ⦄, 2 ≤ m → Odd n → 665 ≤ n → Infinite (FreeBurnsideGroup m n)

/-- Unfolding identity for `Group.NovikovAdianOddBurnside`. -/
theorem novikovAdianOddBurnside_def :
    NovikovAdianOddBurnside =
      (∀ ⦃m n : ℕ⦄, 2 ≤ m → Odd n → 665 ≤ n →
        Infinite (FreeBurnsideGroup m n)) := rfl

/-- Characterization of `Group.NovikovAdianOddBurnside`. -/
@[simp, grind =] theorem novikovAdianOddBurnside_iff :
    NovikovAdianOddBurnside ↔
      ∀ ⦃m n : ℕ⦄, 2 ≤ m → Odd n → 665 ≤ n →
        Infinite (FreeBurnsideGroup m n) := Iff.rfl

/-- **Ivanov Unbounded Burnside Property (Even Exponents)**: for every rank $m \ge 2$ and every
integer $n \ge 2^{48}$ divisible by $2^9$, the free Burnside group $B(m, n)$ is infinite. -/
def IvanovEvenBurnside : Prop :=
  ∀ ⦃m n : ℕ⦄, 2 ≤ m → 2 ^ 48 ≤ n → 2 ^ 9 ∣ n → Infinite (FreeBurnsideGroup m n)

/-- Unfolding identity for `Group.IvanovEvenBurnside`. -/
theorem ivanovEvenBurnside_def :
    IvanovEvenBurnside =
      (∀ ⦃m n : ℕ⦄, 2 ≤ m → 2 ^ 48 ≤ n → 2 ^ 9 ∣ n →
        Infinite (FreeBurnsideGroup m n)) := rfl

/-- Characterization of `Group.IvanovEvenBurnside`. -/
@[simp, grind =] theorem ivanovEvenBurnside_iff :
    IvanovEvenBurnside ↔
      ∀ ⦃m n : ℕ⦄, 2 ≤ m → 2 ^ 48 ≤ n → 2 ^ 9 ∣ n →
        Infinite (FreeBurnsideGroup m n) := Iff.rfl

/-- **Novikov–Adian–Ivanov Unbounded Burnside Property**: for every rank $m \ge 2$ and every
exponent $n$ satisfying `Group.IsBurnsideInfiniteExponent n`, the free Burnside group $B(m, n)$ is
infinite. -/
def NovikovAdianIvanovBurnside : Prop :=
  ∀ ⦃m n : ℕ⦄, 2 ≤ m → IsBurnsideInfiniteExponent n → Infinite (FreeBurnsideGroup m n)

/-- Unfolding identity for `Group.NovikovAdianIvanovBurnside`. -/
theorem novikovAdianIvanovBurnside_def :
    NovikovAdianIvanovBurnside =
      (∀ ⦃m n : ℕ⦄, 2 ≤ m → IsBurnsideInfiniteExponent n →
        Infinite (FreeBurnsideGroup m n)) := rfl

/-- Characterization of `Group.NovikovAdianIvanovBurnside`. -/
@[simp, grind =] theorem novikovAdianIvanovBurnside_iff :
    NovikovAdianIvanovBurnside ↔
      ∀ ⦃m n : ℕ⦄, 2 ≤ m → IsBurnsideInfiniteExponent n →
        Infinite (FreeBurnsideGroup m n) := Iff.rfl

/-- Equivalence splitting `Group.NovikovAdianIvanovBurnside` into the odd-exponent
(`Group.NovikovAdianOddBurnside`) and even-exponent (`Group.IvanovEvenBurnside`) properties. -/
theorem novikovAdianIvanovBurnside_iff_odd_and_even :
    NovikovAdianIvanovBurnside ↔ NovikovAdianOddBurnside ∧ IvanovEvenBurnside := by
  simp only [novikovAdianIvanovBurnside_iff, novikovAdianOddBurnside_iff, ivanovEvenBurnside_iff,
    isBurnsideInfiniteExponent_iff]
  refine ⟨fun h ↦ ⟨fun m n hm hodd hle ↦ h hm (Or.inl ⟨hodd, hle⟩),
      fun m n hm hle hdvd ↦ h hm (Or.inr ⟨hle, hdvd⟩)⟩, ?_⟩
  rintro ⟨hodd, heven⟩ m n hm (⟨ho, hle⟩ | ⟨hle, hdvd⟩)
  · exact hodd hm ho hle
  · exact heven hm hle hdvd

/-! ### Prime-Exponent Tarski Monsters (standard Lean axioms Structure Theory) -/

/-- No finite subgroup of an infinite group equals `⊤`. -/
private lemma ne_top_of_infinite_of_finite {G : Type*} [Group G] [Infinite G] (H : Subgroup G)
    [Finite H] : H ≠ ⊤ := fun ht ↦ by
  have : Finite (⊤ : Subgroup G) := ht ▸ ‹Finite H›
  have : Finite G := Finite.of_equiv _ Subgroup.topEquiv.toEquiv
  exact _root_.not_finite G

/-- Every finite subgroup of an infinite group omits at least one element of the ambient group. -/
private lemma exists_notMem_of_infinite_of_finite {G : Type*} [Group G] [Infinite G]
    (H : Subgroup G) [Finite H] : ∃ y : G, y ∉ H := by
  by_contra! hall
  have : Finite G :=
    Finite.of_injective (fun y ↦ (⟨y, hall y⟩ : H)) fun _ _ h ↦ congrArg Subtype.val h
  exact _root_.not_finite G

/-- No nontrivial perfect group (`commutator G = ⊤`) is solvable. -/
theorem not_isSolvable_of_commutator_eq_top {G : Type*} [Group G] [Nontrivial G]
    (hperf : _root_.commutator G = ⊤) : ¬ Group.IsSolvable G := by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  refine not_isSolvable_of_mem_derivedSeries hg fun k ↦ ?_
  have htop : Subgroup.derivedSeries G k = ⊤ := by
    induction k with
    | zero => exact Subgroup.derivedSeries_zero G
    | succ k ih => rw [Subgroup.derivedSeries_succ, ih, ← commutator_def, hperf]
  exact htop ▸ Subgroup.mem_top g

/-- A group $G$ is a *Tarski monster of prime $p$* if $p$ is prime, $G$ is infinite, and every
proper nontrivial subgroup $\{1\} \ne H < G$ is cyclic of prime order $p$. -/
def IsTarskiMonsterOfPrime (G : Type*) [Group G] (p : ℕ) : Prop :=
  p.Prime ∧ Infinite G ∧
    ∀ H : Subgroup G, H ≠ ⊥ → H ≠ ⊤ → IsCyclic H ∧ Nat.card H = p

/-- Unfolding identity for `Group.IsTarskiMonsterOfPrime`. -/
theorem isTarskiMonsterOfPrime_def (G : Type*) [Group G] (p : ℕ) :
    IsTarskiMonsterOfPrime G p =
      (p.Prime ∧ Infinite G ∧
        ∀ H : Subgroup G, H ≠ ⊥ → H ≠ ⊤ → IsCyclic H ∧ Nat.card H = p) := rfl

/-- Characterization of `Group.IsTarskiMonsterOfPrime`. -/
@[simp, grind =] theorem isTarskiMonsterOfPrime_iff (G : Type*) [Group G] (p : ℕ) :
    IsTarskiMonsterOfPrime G p ↔
      p.Prime ∧ Infinite G ∧
        ∀ H : Subgroup G, H ≠ ⊥ → H ≠ ⊤ → IsCyclic H ∧ Nat.card H = p := Iff.rfl

/-- The exponent parameter $p$ of a Tarski monster `IsTarskiMonsterOfPrime G p` is prime. -/
theorem IsTarskiMonsterOfPrime.prime {G : Type*} [Group G] {p : ℕ}
    (h : IsTarskiMonsterOfPrime G p) : p.Prime := h.1

/-- Every Tarski monster `IsTarskiMonsterOfPrime G p` is infinite. -/
theorem IsTarskiMonsterOfPrime.infinite {G : Type*} [Group G] {p : ℕ}
    (h : IsTarskiMonsterOfPrime G p) : Infinite G := h.2.1

/-- Every proper nontrivial subgroup of a Tarski monster of prime $p$ is cyclic. -/
theorem IsTarskiMonsterOfPrime.isCyclic_of_ne_bot_of_ne_top {G : Type*} [Group G] {p : ℕ}
    (h : IsTarskiMonsterOfPrime G p) {H : Subgroup G} (hbot : H ≠ ⊥) (htop : H ≠ ⊤) :
    IsCyclic H := (h.2.2 H hbot htop).1

/-- Every proper nontrivial subgroup of a Tarski monster of prime $p$ has cardinality $p$. -/
theorem IsTarskiMonsterOfPrime.natCard_eq_of_ne_bot_of_ne_top {G : Type*} [Group G] {p : ℕ}
    (h : IsTarskiMonsterOfPrime G p) {H : Subgroup G} (hbot : H ≠ ⊥) (htop : H ≠ ⊤) :
    Nat.card H = p := (h.2.2 H hbot htop).2

/-- No Tarski monster of prime $p$ is cyclic (an infinite cyclic group contains proper nontrivial
infinite subgroups). -/
theorem IsTarskiMonsterOfPrime.not_isCyclic {G : Type*} [Group G] {p : ℕ}
    (h : IsTarskiMonsterOfPrime G p) : ¬ IsCyclic G := by
  intro hcyc; have : Infinite G := h.infinite
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcyc
  have hord0 : orderOf g = 0 := by
    by_contra hne
    have : Finite (Subgroup.zpowers g) := Nat.finite_of_card_ne_zero (by rwa [Nat.card_zpowers])
    exact ne_top_of_infinite_of_finite (Subgroup.zpowers g) hg
  let H : Subgroup G := Subgroup.zpowers (g ^ 2)
  have hbot : H ≠ ⊥ := fun hb ↦ orderOf_eq_zero_iff'.mp hord0 2 (by decide)
    (Subgroup.mem_bot.mp (hb ▸ Subgroup.mem_zpowers (g ^ 2)))
  have htop : H ≠ ⊤ := fun ht ↦ by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (ht ▸ Subgroup.mem_top g)
    have h2k : g ^ (2 * k : ℤ) = g := by rw [zpow_mul, zpow_ofNat]; exact hk
    have hpow : g ^ (2 * k - 1 : ℤ) = 1 := by rw [zpow_sub, h2k, zpow_one, mul_inv_cancel]
    have hmod : (2 * k - 1 : ℤ) ≡ 0 [ZMOD ↑(orderOf g)] := zpow_eq_one_iff_modEq.mp hpow
    rw [hord0, Nat.cast_zero, Int.modEq_zero_iff] at hmod; omega
  have hp : orderOf (g ^ 2) = p :=
    (Nat.card_zpowers _).symm.trans (h.natCard_eq_of_ne_bot_of_ne_top hbot htop)
  have hpow2p : g ^ (2 * p) = 1 := by rw [pow_mul, ← hp, pow_orderOf_eq_one]
  exact orderOf_eq_zero_iff'.mp hord0 (2 * p) (Nat.mul_pos (by decide) h.prime.pos) hpow2p

/-- Every nontrivial element $g \ne 1$ in a Tarski monster of prime $p$ has exact order $p$. -/
theorem IsTarskiMonsterOfPrime.orderOf_eq_prime {G : Type*} [Group G] {p : ℕ}
    (h : IsTarskiMonsterOfPrime G p) {g : G} (hg : g ≠ 1) : orderOf g = p := by
  have hbot : Subgroup.zpowers g ≠ ⊥ := fun hb ↦
    hg (Subgroup.mem_bot.mp (hb ▸ Subgroup.mem_zpowers g))
  have htop : Subgroup.zpowers g ≠ ⊤ := fun ht ↦
    h.not_isCyclic (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g, ht⟩)
  exact (Nat.card_zpowers g).symm.trans (h.natCard_eq_of_ne_bot_of_ne_top hbot htop)

/-- Every Tarski monster of prime $p$ has exponent dividing $p$ ($\forall g \in G,\ g^p = 1$). -/
theorem IsTarskiMonsterOfPrime.hasExponentDividing {G : Type*} [Group G] {p : ℕ}
    (h : IsTarskiMonsterOfPrime G p) : HasExponentDividing G p := by
  refine ⟨h.prime.one_le, fun g ↦ ?_⟩
  by_cases hg : g = 1
  · simp [hg]
  · rw [← h.orderOf_eq_prime hg, pow_orderOf_eq_one]

/-- Any two elements $x \ne 1$ and $y \notin \langle x \rangle$ in a Tarski monster generate $G$. -/
theorem IsTarskiMonsterOfPrime.closure_pair_eq_top {G : Type*} [Group G] {p : ℕ}
    (h : IsTarskiMonsterOfPrime G p) {x y : G} (hx : x ≠ 1) (hy : y ∉ Subgroup.zpowers x) :
    Subgroup.closure ({x, y} : Set G) = ⊤ := by
  by_contra htop
  let H₁ : Subgroup G := Subgroup.zpowers x
  let H₂ : Subgroup G := Subgroup.closure ({x, y} : Set G)
  have hx_mem : x ∈ H₂ := Subgroup.subset_closure (Set.mem_insert x {y})
  have hbot₁ : H₁ ≠ ⊥ := fun hb ↦ hx (Subgroup.mem_bot.mp (hb ▸ Subgroup.mem_zpowers x))
  have htop₁ : H₁ ≠ ⊤ := fun ht ↦
    h.not_isCyclic (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x, ht⟩)
  have hbot₂ : H₂ ≠ ⊥ := fun hb ↦ hx (Subgroup.mem_bot.mp (hb ▸ hx_mem))
  have hcard₁ : Nat.card H₁ = p := h.natCard_eq_of_ne_bot_of_ne_top hbot₁ htop₁
  have hcard₂ : Nat.card H₂ = p := h.natCard_eq_of_ne_bot_of_ne_top hbot₂ htop
  have : Finite H₂ := Nat.finite_of_card_ne_zero (hcard₂ ▸ h.prime.ne_zero)
  have heq : H₁ = H₂ := Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hx_mem) (by omega)
  have hy_mem : y ∈ H₂ := Subgroup.subset_closure (Set.mem_insert_of_mem x rfl)
  rw [← heq] at hy_mem; exact hy hy_mem

/-- Every Tarski monster of prime $p$ is generated by $2$ elements (`IsGeneratedByAtMost G 2`). -/
theorem IsTarskiMonsterOfPrime.isGeneratedByAtMost_two {G : Type*} [Group G] {p : ℕ}
    (h : IsTarskiMonsterOfPrime G p) : IsGeneratedByAtMost G 2 := by
  have : Infinite G := h.infinite
  obtain ⟨x, hx⟩ := exists_ne (1 : G)
  let H₁ : Subgroup G := Subgroup.zpowers x
  have hcard₁ : Nat.card H₁ = p := (Nat.card_zpowers x).trans (h.orderOf_eq_prime hx)
  have : Finite H₁ := Nat.finite_of_card_ne_zero (hcard₁ ▸ h.prime.ne_zero)
  obtain ⟨y, hy⟩ := exists_notMem_of_infinite_of_finite H₁
  refine ⟨![x, y], ?_⟩
  have hrange : Set.range (![x, y] : Fin 2 → G) = ({x, y} : Set G) := by
    ext z; simp [or_comm, eq_comm]
  rw [hrange]; exact h.closure_pair_eq_top hx hy

/-- Every Tarski monster is finitely generated (`Group.FG`). -/
theorem IsTarskiMonsterOfPrime.fg {G : Type*} [Group G] {p : ℕ} (h : IsTarskiMonsterOfPrime G p) :
    Group.FG G := h.isGeneratedByAtMost_two.fg

/-- No Tarski monster exists for the even prime $p = 2$ (every $2$-generated group of exponent
dividing $2$ has cardinality at most $4$). -/
theorem not_isTarskiMonsterOfPrime_two (G : Type*) [Group G] : ¬ IsTarskiMonsterOfPrime G 2 := by
  intro h; have := h.infinite
  have := finite_of_isGeneratedByAtMost_of_hasExponentDividing_two
    h.isGeneratedByAtMost_two h.hasExponentDividing
  exact _root_.not_finite G

/-- For every Tarski monster of prime $p$, the prime $p$ satisfies $2 < p$. -/
theorem IsTarskiMonsterOfPrime.two_lt_prime {G : Type*} [Group G] {p : ℕ}
    (h : IsTarskiMonsterOfPrime G p) : 2 < p :=
  (lt_or_eq_of_le h.prime.two_le).resolve_right fun hp ↦
    not_isTarskiMonsterOfPrime_two G (hp ▸ h)

/-- For every Tarski monster of prime $p$, the prime $p$ is odd. -/
theorem IsTarskiMonsterOfPrime.odd_prime {G : Type*} [Group G] {p : ℕ}
    (h : IsTarskiMonsterOfPrime G p) : Odd p := h.prime.odd_of_ne_two h.two_lt_prime.ne'

/-- Every Tarski monster of prime $p$ is a simple group (`IsSimpleGroup G`). -/
theorem IsTarskiMonsterOfPrime.isSimpleGroup {G : Type*} [Group G] {p : ℕ}
    (h : IsTarskiMonsterOfPrime G p) : IsSimpleGroup G := by
  have : Infinite G := h.infinite
  refine { exists_pair_ne := Nontrivial.exists_pair_ne, eq_bot_or_eq_top_of_normal := ?_ }
  intro N hN; by_contra! hproper; rcases hproper with ⟨hN_bot, hN_top⟩
  have hcardN : Nat.card N = p := h.natCard_eq_of_ne_bot_of_ne_top hN_bot hN_top
  have : Finite N := Nat.finite_of_card_ne_zero (hcardN ▸ h.prime.ne_zero)
  obtain ⟨y, hyN⟩ := exists_notMem_of_infinite_of_finite N
  let Y : Subgroup G := Subgroup.zpowers y
  have hcardY : Nat.card Y = p :=
    (Nat.card_zpowers y).trans (h.orderOf_eq_prime fun hy ↦ hyN (hy ▸ one_mem N))
  have : Finite Y := Nat.finite_of_card_ne_zero (hcardY ▸ h.prime.ne_zero)
  let K : Subgroup G := Y ⊔ N
  have hKset : (K : Set G) = (Y : Set G) * (N : Set G) := Subgroup.mul_normal Y N
  have : Finite K := (hKset ▸ (Set.toFinite (Y : Set G)).mul (Set.toFinite _)).to_subtype
  have hK_bot : K ≠ ⊥ := fun hb ↦ hN_bot (le_bot_iff.mp (hb ▸ le_sup_right))
  have hcardK : Nat.card K = p :=
    h.natCard_eq_of_ne_bot_of_ne_top hK_bot (ne_top_of_infinite_of_finite K)
  have heq : N = K := Subgroup.eq_of_le_of_card_ge le_sup_right (by omega)
  exact hyN (heq.symm ▸ (le_sup_left : Y ≤ K) (Subgroup.mem_zpowers y))

/-- Every Tarski monster of prime $p$ is nonabelian (`¬ IsMulCommutative G`). -/
theorem IsTarskiMonsterOfPrime.not_isMulCommutative {G : Type*} [Group G] {p : ℕ}
    (h : IsTarskiMonsterOfPrime G p) : ¬ IsMulCommutative G := by
  intro hcomm; have := h.infinite; have := h.isSimpleGroup
  let instComm : CommGroup G :=
    { (inferInstance : Group G) with mul_comm := fun a b ↦ hcomm.is_comm.comm a b }
  exact (@CommGroup.is_simple_iff_prime_card G instComm |>.mp inferInstance).ne_zero
    Nat.card_eq_zero_of_infinite

/-- No Tarski monster is locally finite (`¬ TauCeti.Group.IsLocallyFinite G`). -/
theorem IsTarskiMonsterOfPrime.not_isLocallyFiniteGroup {G : Type*} [Group G] {p : ℕ}
    (h : IsTarskiMonsterOfPrime G p) : ¬ TauCeti.Group.IsLocallyFinite G := by
  intro hloc
  have : Infinite G := h.infinite
  obtain ⟨_, s, -, hs⟩ := Group.fg_iff'.mp h.fg
  have : Finite (Subgroup.closure (s : Set G)) := hloc.finite_closure (s : Set G) s.finite_toSet
  exact ne_top_of_infinite_of_finite _ hs

/-- Full bundled characterization of `Group.IsTarskiMonsterOfPrime`: the minimal subgroup-lattice
definition is unconditionally equivalent to the conjunction of $2$-generation, exponent dividing
$p$, simplicity, nonabelianness, and all proper nontrivial subgroups being cyclic of order $p$. -/
theorem isTarskiMonsterOfPrime_iff_full (G : Type*) [Group G] (p : ℕ) :
    IsTarskiMonsterOfPrime G p ↔
      p.Prime ∧ Infinite G ∧ IsGeneratedByAtMost G 2 ∧ HasExponentDividing G p ∧
        IsSimpleGroup G ∧ ¬ IsMulCommutative G ∧
        ∀ H : Subgroup G, H ≠ ⊥ → H ≠ ⊤ → IsCyclic H ∧ Nat.card H = p :=
  ⟨fun h ↦ ⟨h.prime, h.infinite, h.isGeneratedByAtMost_two, h.hasExponentDividing,
      h.isSimpleGroup, h.not_isMulCommutative, fun _ hb ht ↦
        ⟨h.isCyclic_of_ne_bot_of_ne_top hb ht, h.natCard_eq_of_ne_bot_of_ne_top hb ht⟩⟩,
    fun ⟨hp, hinf, _, _, _, _, hsub⟩ ↦ ⟨hp, hinf, hsub⟩⟩

/-- Negative `[Nontrivial]` witness: `Multiplicative ℤ` is not a Tarski monster. -/
theorem not_isTarskiMonsterOfPrime_multiplicative_int (p : ℕ) :
    ¬ IsTarskiMonsterOfPrime (Multiplicative ℤ) p :=
  fun h ↦ not_hasExponentDividing_multiplicative_int p h.hasExponentDividing

/-- Every Tarski monster of prime $p$ is perfect (`commutator G = ⊤`). -/
theorem IsTarskiMonsterOfPrime.commutator_eq_top {G : Type*} [Group G] {p : ℕ}
    (h : IsTarskiMonsterOfPrime G p) : _root_.commutator G = ⊤ := by
  have : IsSimpleGroup G := h.isSimpleGroup
  refine (IsSimpleGroup.eq_bot_or_eq_top_of_normal (_root_.commutator G)).resolve_left
    fun hbot ↦ h.not_isMulCommutative ⟨⟨fun a b ↦ ?_⟩⟩
  rw [commutator_def, Subgroup.commutator_eq_bot_iff_le_centralizer] at hbot
  exact Subgroup.mem_centralizer_iff.mp (hbot (Subgroup.mem_top b)) a (Set.mem_univ a)

/-- No Tarski monster of prime $p$ is solvable (`¬ Group.IsSolvable G`). -/
theorem IsTarskiMonsterOfPrime.not_isSolvable {G : Type*} [Group G] {p : ℕ}
    (h : IsTarskiMonsterOfPrime G p) : ¬ Group.IsSolvable G := by
  have : Infinite G := h.infinite
  exact not_isSolvable_of_commutator_eq_top h.commutator_eq_top

/-- **Ol'shanskii's Tarski Monster Existence Property**: for every prime $p > 10^{75}$, there
exists a group $G_p$ (in `Type 0`) that is a Tarski monster of prime $p$. -/
def OlshanskiiTarskiMonsterExistence : Prop :=
  ∀ p : ℕ, p.Prime → 10 ^ 75 < p → ∃ (G : Type) (_ : Group G), IsTarskiMonsterOfPrime G p

/-- Unfolding identity for `Group.OlshanskiiTarskiMonsterExistence`. -/
theorem olshanskiiTarskiMonsterExistence_def :
    OlshanskiiTarskiMonsterExistence =
      (∀ p : ℕ, p.Prime → 10 ^ 75 < p →
        ∃ (G : Type) (_ : Group G), IsTarskiMonsterOfPrime G p) := rfl

/-- Characterization of `Group.OlshanskiiTarskiMonsterExistence`. -/
@[simp, grind =] theorem olshanskiiTarskiMonsterExistence_iff :
    OlshanskiiTarskiMonsterExistence ↔
      ∀ p : ℕ, p.Prime → 10 ^ 75 < p →
        ∃ (G : Type) (_ : Group G), IsTarskiMonsterOfPrime G p := Iff.rfl

end Group

end UnboundedBurnsideAndTarskiMonsters
