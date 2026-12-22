module

public import Mathlib.GroupTheory.Frattini
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import TauCeti.GroupTheory.PLowerCentralSeries

import Mathlib.GroupTheory.IndexNormal
import TauCeti.GroupTheory.ExponentPrime.Automorphisms
import TauCeti.GroupTheory.ExponentPrime.Basic
import TauCeti.GroupTheory.Frattini

/-!
# Frattini Group Extensions, Burnside's Basis Theorem, and Prime-Ideal Total Ramification

This module bridges `TauCeti.GroupTheory.Frattini`, `TauCeti.GroupTheory.PLowerCentralSeries`,
`TauCeti.GroupTheory.ExponentPrime`, and `Mathlib.GroupTheory.Frattini` / `Mathlib.GroupTheory.Rank`
to develop finite-generation invariants, elementary abelian `p`-groups, Frattini group extensions,
Burnside's basis theorem for finite `p`-groups, and Frattini total ramification criteria for prime
ideals.

## Main declarations

* `Group.IsDGenerated`, `Group.isDGenerated_iff_rank_le`, `Subgroup.pCommutatorPower`,
  `Subgroup.pCommutatorPower_eq_pLowerCentralSeries`, `Group.IsElementaryAbelianPGroup`:
  generation predicates bridged to `Group.rank`, `p`-commutator-power subgroups bridged to
  `Subgroup.pLowerCentralSeries`, and elementary abelian `p`-groups.
* `MonoidHom.IsFrattiniExtension`, `MonoidHom.isFrattiniExtension_iff_surjective_and_forall_eq_top`,
  `MonoidHom.IsFrattiniExtension.comap_frattini`, `MonoidHom.IsFrattiniExtension.map_frattini`,
  `MonoidHom.IsFrattiniExtension.comp`, `MonoidHom.IsFrattiniExtension.of_comp_left`,
  `MonoidHom.IsFrattiniExtension.of_comp_right`, `MonoidHom.IsFrattiniExtension.isNilpotent_ker`,
  `MonoidHom.IsFrattiniExtension.isDGenerated_iff`, `MonoidHom.IsFrattiniExtension.fg_iff`,
  `MonoidHom.IsFrattiniExtension.rank_eq`: Frattini extensions and generator-rank invariance.
* `IsPGroup.pCommutatorPower_eq_frattini`, `IsPGroup.frattini_eq_bot_iff_isElementaryAbelianPGroup`,
  `IsPGroup.isElementaryAbelianPGroup_quotient_frattini`,
  `IsPGroup.card_quotient_frattini_eq_pow_rank`,
  `IsPGroup.nonempty_quotientFrattini_mulEquiv_pi_zmod`: Burnside's basis theorem.
* `MulAction.stabilizer_eq_top_of_forall_exists_mem_frattini`,
  `MulAction.stabilizer_eq_top_of_map_eq_top`, `Ideal.stabilizer_eq_top_of_isFrattiniExtension`,
  `Ideal.primesOver_eq_singleton_of_isFrattiniExtension`,
  `Ideal.primesOver_base_eq_singleton_of_isFrattiniExtension`,
  `Ideal.inertia_eq_top_of_isFrattiniExtension`, `Ideal.inertiaDeg_eq_one_of_isFrattiniExtension`,
  `Ideal.ramificationIdx_eq_card_of_isFrattiniExtension`: Frattini total ramification.

## References

* Xuanlong Ma, Samir Zahirović, Yubo Lv, Yanhong She, *Forbidden subgraphs in enhanced power
  graphs of finite groups*, arXiv:2104.04754 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Function Subgroup MulAction
open scoped Pointwise commutatorElement

/-! ### 1. Generation Counts, `p`-Commutator-Power Subgroups, and Elementary Abelian Groups -/

namespace Group

/-- A group `G` is **`d`-generated** if it admits a generating `Finset G` of size at most `d`. -/
def IsDGenerated (G : Type*) [Group G] (d : ℕ) : Prop :=
  ∃ S : Finset G, S.card ≤ d ∧ Subgroup.closure (S : Set G) = ⊤

/-- Definitional characterization of `Group.IsDGenerated G d`. -/
@[simp, grind =] theorem isDGenerated_iff {G : Type*} [Group G] {d : ℕ} :
    IsDGenerated G d ↔ ∃ S : Finset G, S.card ≤ d ∧ Subgroup.closure (S : Set G) = ⊤ := Iff.rfl

/-- Characterization of `Group.IsDGenerated G d` via a generating family `Fin d → G`. -/
theorem isDGenerated_iff_exists_fin_range {G : Type*} [Group G] {d : ℕ} :
    IsDGenerated G d ↔ ∃ s : Fin d → G, Subgroup.closure (Set.range s) = ⊤ := by
  classical
  refine ⟨fun ⟨S, hcard, hcl⟩ ↦ ?_, fun ⟨s, hs⟩ ↦
    ⟨Finset.univ.image s, Finset.card_image_le.trans (by simp),
      by simpa [Finset.coe_image] using hs⟩⟩
  rcases d with _ | d
  · exact ⟨Fin.elim0, by simpa [Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)] using hcl⟩
  · rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, _⟩
    · exact ⟨fun _ ↦ 1, by rw [Set.range_const, Subgroup.closure_singleton_one]; simpa using hcl⟩
    · let e := S.equivFin
      refine ⟨fun i ↦ if h : i.val < S.card then (e.symm ⟨i.val, h⟩).val else x₀,
        top_unique (hcl ▸ Subgroup.closure_mono fun g hg ↦ ?_)⟩
      let idx := e ⟨g, hg⟩
      exact ⟨⟨idx.val, idx.isLt.trans_le hcard⟩,
        by simp only [idx.isLt, ↓reduceDIte]; exact congr_arg Subtype.val (e.symm_apply_apply ⟨g,
          hg⟩)⟩

/-- Monotonicity of `Group.IsDGenerated` in the generator bound. -/
theorem IsDGenerated.mono {G : Type*} [Group G] {d₁ d₂ : ℕ} (h : IsDGenerated G d₁)
    (hle : d₁ ≤ d₂) : IsDGenerated G d₂ := let ⟨S, hS, hcl⟩ := h; ⟨S, hS.trans hle, hcl⟩

/-- Surjective group homomorphisms preserve `Group.IsDGenerated`. -/
theorem IsDGenerated.of_surjective {G H : Type*} [Group G] [Group H] {d : ℕ}
    (h : IsDGenerated G d) (f : G →* H) (hf : Surjective f) : IsDGenerated H d := by
  classical
  obtain ⟨S, hcard, hcl⟩ := h
  refine ⟨S.image f, Finset.card_image_le.trans hcard, ?_⟩
  rw [Finset.coe_image, ← MonoidHom.map_closure, hcl, Subgroup.map_top_of_surjective f hf]

/-- A group is finitely generated (`Group.FG`) if and only if it is `d`-generated for some `d`. -/
theorem exists_isDGenerated_iff_fg {G : Type*} [Group G] :
    (∃ d : ℕ, IsDGenerated G d) ↔ Group.FG G := by
  rw [Group.fg_def, Subgroup.fg_iff]
  exact ⟨fun ⟨_, S, _, hcl⟩ ↦ ⟨(S : Set G), hcl, S.finite_toSet⟩,
    fun ⟨_, hcl, hfin⟩ ↦ ⟨hfin.toFinset.card, hfin.toFinset, le_rfl, by simpa using hcl⟩⟩

/-- Positive and negative `[Nontrivial]` witnesses for `Group.IsDGenerated`: `Multiplicative ℤ` is
`1`-generated, whereas `Multiplicative (ℤ × ℤ)` is not `1`-generated. -/
theorem exists_isDGenerated_and_not_isDGenerated :
    IsDGenerated (Multiplicative ℤ) 1 ∧ ¬ IsDGenerated (Multiplicative (ℤ × ℤ)) 1 := by
  refine ⟨isDGenerated_iff_exists_fin_range.mpr ⟨fun _ ↦ Multiplicative.ofAdd (1 : ℤ),
    eq_top_iff.mpr fun x _ ↦ ?_⟩, ?_⟩
  · rw [Set.range_const, Subgroup.mem_closure_singleton]
    exact ⟨x.toAdd, Multiplicative.toAdd.injective (by simp)⟩
  · rw [isDGenerated_iff_exists_fin_range]; rintro ⟨s, hs⟩
    have hrange : Set.range s = {s 0} := by ext y; simp [eq_comm]
    obtain ⟨m, hm⟩ := Subgroup.mem_closure_singleton.mp
      (hrange ▸ hs ▸ Subgroup.mem_top (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ))))
    obtain ⟨n, hn⟩ := Subgroup.mem_closure_singleton.mp
      (hrange ▸ hs ▸ Subgroup.mem_top (Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ))))
    have hm' : m • (s 0).toAdd = (1, 0) := by simpa using congr_arg Multiplicative.toAdd hm
    have hn' : n • (s 0).toAdd = (0, 1) := by simpa using congr_arg Multiplicative.toAdd hn
    have hm1 : m * (s 0).toAdd.1 = 1 := congr_arg Prod.fst hm'
    have hg2 : (s 0).toAdd.2 = 0 := (mul_eq_zero.mp (congr_arg Prod.snd hm')).resolve_left
      fun h0 ↦ by simp [h0] at hm1
    have hn2 : n * (s 0).toAdd.2 = 1 := congr_arg Prod.snd hn'
    simp [hg2] at hn2

/-- Every finitely generated group `G` is generated by `Group.rank G` elements. -/
theorem isDGenerated_rank (G : Type*) [Group G] [Group.FG G] : IsDGenerated G (Group.rank G) :=
  let ⟨S, hS, hcl⟩ := Group.rank_spec G; ⟨S, hS.le, hcl⟩

/-- Under `[Group.FG G]`, `G` is `d`-generated if and only if `Group.rank G ≤ d`. -/
theorem isDGenerated_iff_rank_le {G : Type*} [Group G] [Group.FG G] {d : ℕ} :
    IsDGenerated G d ↔ Group.rank G ≤ d :=
  ⟨fun ⟨_, hcard, hcl⟩ ↦ (Group.rank_le hcl).trans hcard, fun h ↦ (isDGenerated_rank G).mono h⟩

end Group

namespace Subgroup

/-- The **`p`-commutator-power subgroup** `P_p = [P, P] P^{[p]}` of a group `G`. -/
def pCommutatorPower (p : ℕ) (G : Type*) [Group G] : Subgroup G :=
  _root_.commutator G ⊔ Subgroup.closure (Set.range fun g : G ↦ g ^ p)

/-- Definitional unfolding of `Subgroup.pCommutatorPower p G`. -/
theorem pCommutatorPower_def (p : ℕ) (G : Type*) [Group G] :
    pCommutatorPower p G = _root_.commutator G ⊔ Subgroup.closure (Set.range fun g : G ↦ g ^ p) :=
  rfl

/-- `Subgroup.pCommutatorPower p G` equals `(⊤ : Subgroup G).pLowerCentralSeries p 1`. -/
theorem pCommutatorPower_eq_pLowerCentralSeries (p : ℕ) (G : Type*) [Group G] :
    pCommutatorPower p G = (⊤ : Subgroup G).pLowerCentralSeries p 1 := by
  rw [pCommutatorPower, top_pLowerCentralSeries_one, sup_comm]

/-- The commutator subgroup lies inside `Subgroup.pCommutatorPower p G`. -/
@[simp] theorem commutator_le_pCommutatorPower (p : ℕ) (G : Type*) [Group G] :
    _root_.commutator G ≤ pCommutatorPower p G := le_sup_left

/-- Every `p`-th power `g ^ p` lies in `Subgroup.pCommutatorPower p G`. -/
@[simp] theorem pow_mem_pCommutatorPower (p : ℕ) {G : Type*} [Group G] (g : G) :
    g ^ p ∈ pCommutatorPower p G := mem_sup_right (subset_closure ⟨g, rfl⟩)

/-- A subgroup `H` contains `Subgroup.pCommutatorPower p G` iff it contains the commutator subgroup
and all `p`-th powers. -/
@[simp, grind =] theorem pCommutatorPower_le_iff {p : ℕ} {G : Type*} [Group G] {H : Subgroup G} :
    pCommutatorPower p G ≤ H ↔ _root_.commutator G ≤ H ∧ ∀ g : G, g ^ p ∈ H := by
  rw [pCommutatorPower, sup_le_iff, closure_le, Set.range_subset_iff]; rfl

/-- `Subgroup.pCommutatorPower p G` is a characteristic subgroup of `G`. -/
instance instCharacteristicPCommutatorPower (p : ℕ) (G : Type*) [Group G] :
    (pCommutatorPower p G).Characteristic :=
  pCommutatorPower_eq_pLowerCentralSeries p G ▸ inferInstance

/-- `Subgroup.pCommutatorPower p G` is a normal subgroup of `G`. -/
instance instNormalPCommutatorPower (p : ℕ) (G : Type*) [Group G] :
    (pCommutatorPower p G).Normal :=
  pCommutatorPower_eq_pLowerCentralSeries p G ▸ inferInstance

end Subgroup

namespace Group

/-- A group `G` is an **elementary abelian `p`-group** if it is commutative and `∀ g, g ^ p = 1`. -/
def IsElementaryAbelianPGroup (p : ℕ) (G : Type*) [Group G] : Prop :=
  IsMulCommutative G ∧ ∀ g : G, g ^ p = 1

/-- Definitional characterization of `Group.IsElementaryAbelianPGroup p G`. -/
@[simp, grind =] theorem isElementaryAbelianPGroup_iff {p : ℕ} {G : Type*} [Group G] :
    IsElementaryAbelianPGroup p G ↔ IsMulCommutative G ∧ ∀ g : G, g ^ p = 1 := Iff.rfl

/-- Every elementary abelian `p`-group is a `p`-group. -/
theorem IsElementaryAbelianPGroup.isPGroup {p : ℕ} {G : Type*} [Group G]
    (h : IsElementaryAbelianPGroup p G) : IsPGroup p G := fun g ↦ ⟨1, by simpa using h.2 g⟩

/-- `Subgroup.pCommutatorPower p G = ⊥` holds iff `G` is an elementary abelian `p`-group. -/
@[simp] theorem pCommutatorPower_eq_bot_iff {p : ℕ} {G : Type*} [Group G] :
    Subgroup.pCommutatorPower p G = ⊥ ↔ IsElementaryAbelianPGroup p G := by
  rw [eq_bot_iff, Subgroup.pCommutatorPower_le_iff, le_bot_iff,
    _root_.commutator_def, Subgroup.commutator_eq_bot_iff_le_centralizer]
  refine ⟨fun ⟨hc, hp⟩ ↦ ⟨⟨⟨fun a b ↦ ?_⟩⟩, fun g ↦ Subgroup.mem_bot.mp (hp g)⟩,
    fun ⟨_, hp⟩ ↦ ⟨fun x _ ↦ Subgroup.mem_centralizer_iff.mpr fun g _ ↦ mul_comm' g x,
      fun g ↦ Subgroup.mem_bot.mpr (hp g)⟩⟩
  exact Subgroup.mem_centralizer_iff.mp (hc (Subgroup.mem_top b)) a (Subgroup.mem_top a)

/-- Multiplicative equivalences transfer `Group.IsElementaryAbelianPGroup`. -/
theorem IsElementaryAbelianPGroup.of_mulEquiv {p : ℕ} {G H : Type*} [Group G] [Group H]
    (h : IsElementaryAbelianPGroup p G) (e : G ≃* H) : IsElementaryAbelianPGroup p H :=
  have := h.1
  ⟨⟨⟨fun _ _ ↦ e.symm.injective (by simp [mul_comm'])⟩⟩,
    fun _ ↦ e.symm.injective (by rw [map_pow, h.2, map_one])⟩

/-- Invariance of `Group.IsElementaryAbelianPGroup` under multiplicative equivalence. -/
theorem isElementaryAbelianPGroup_congr {p : ℕ} {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    IsElementaryAbelianPGroup p G ↔ IsElementaryAbelianPGroup p H :=
  ⟨fun h ↦ h.of_mulEquiv e, fun h ↦ h.of_mulEquiv e.symm⟩

/-- For any `p : ℕ` and group `G`, `G ⧸ Subgroup.pCommutatorPower p G` is elementary abelian. -/
theorem isElementaryAbelianPGroup_quotient_pCommutatorPower (p : ℕ) (G : Type*) [Group G] :
    IsElementaryAbelianPGroup p (G ⧸ Subgroup.pCommutatorPower p G) := by
  refine (isElementaryAbelianPGroup_congr
    (QuotientGroup.quotientMulEquivOfEq (Subgroup.pCommutatorPower_eq_pLowerCentralSeries p G))).mpr
    ⟨⟨⟨fun x y ↦ ?_⟩⟩, fun x ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    exact Subgroup.commute_mk_of_mem_pLowerCentralSeries p (S := ⊤) (n := 0) (by simp) (by simp)
  · obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    exact Subgroup.mk_pow_eq_one_of_mem_pLowerCentralSeries p (S := ⊤) (n := 0) (by simp)

/-- Every elementary abelian `p`-group (`p` prime) has trivial Frattini subgroup. -/
theorem IsElementaryAbelianPGroup.frattini_eq_bot {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (hG : IsElementaryAbelianPGroup p G) : frattini G = ⊥ := by
  have := hG.1
  rw [eq_bot_iff]; intro σ hσ; by_contra hne
  obtain ⟨H, hidx, hHσ⟩ := TauCeti.exists_index_eq_notMem_of_exponent_dvd (Fact.out : p.Prime)
    (Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr hG.2) hne
  exact hHσ (frattini_le_coatom (Subgroup.isCoatom_of_index_prime (hidx ▸ Fact.out)) hσ)

/-- Positive and negative `[Nontrivial]` witnesses for `Group.IsElementaryAbelianPGroup`. -/
theorem exists_isElementaryAbelianPGroup_and_not (p : ℕ) [Fact p.Prime] :
    IsElementaryAbelianPGroup p (Multiplicative (ZMod p)) ∧
      ¬ IsElementaryAbelianPGroup p (Multiplicative (ZMod (p ^ 2))) := by
  refine ⟨⟨⟨⟨mul_comm⟩⟩, fun g ↦ Multiplicative.toAdd.injective (by simp)⟩, fun ⟨_, hp⟩ ↦ ?_⟩
  have h1 := congr_arg Multiplicative.toAdd (hp (Multiplicative.ofAdd (1 : ZMod (p ^ 2))))
  simp only [toAdd_pow, toAdd_ofAdd, nsmul_one, toAdd_one] at h1
  have hdvd : p ^ 2 ∣ p := (ZMod.natCast_eq_zero_iff p (p ^ 2)).mp h1
  exact (sq p ▸ lt_mul_of_one_lt_right (Fact.out : p.Prime).pos (Fact.out : p.Prime).one_lt).not_ge
    (Nat.le_of_dvd (Fact.out : p.Prime).pos hdvd)

end Group

/-! ### 2. Frattini Group Extensions and Generator-Count Invariance -/

namespace MonoidHom

variable {G H : Type*} [Group G] [Group H]

/-- A group homomorphism `π : G →* H` is a **Frattini extension** if `Surjective π` and
`π.ker ≤ frattini G`. -/
def IsFrattiniExtension (π : G →* H) : Prop := Surjective π ∧ π.ker ≤ frattini G

/-- Definitional characterization of `MonoidHom.IsFrattiniExtension`. -/
@[simp, grind =] theorem isFrattiniExtension_iff {π : G →* H} :
    π.IsFrattiniExtension ↔ Surjective π ∧ π.ker ≤ frattini G := Iff.rfl

/-- Every Frattini extension is surjective. -/
theorem IsFrattiniExtension.surjective {π : G →* H} (hπ : π.IsFrattiniExtension) : Surjective π :=
  hπ.1

/-- The kernel of a Frattini extension lies inside the Frattini subgroup of its domain. -/
theorem IsFrattiniExtension.ker_le_frattini {π : G →* H} (hπ : π.IsFrattiniExtension) :
    π.ker ≤ frattini G := hπ.2

variable (G) in
/-- The identity homomorphism on any group `G` is a Frattini extension. -/
theorem isFrattiniExtension_id : (MonoidHom.id G).IsFrattiniExtension := ⟨surjective_id, by simp⟩

/-- Any bijective group homomorphism is a Frattini extension. -/
theorem IsFrattiniExtension.of_bijective {π : G →* H} (hπ : Bijective π) : π.IsFrattiniExtension :=
  ⟨hπ.2, (π.ker_eq_bot_iff.mpr hπ.1).trans_le bot_le⟩

/-- Over `[IsCoatomic (Subgroup G)]`, `π.IsFrattiniExtension` and `L.map π = ⊤` imply `L = ⊤`. -/
theorem IsFrattiniExtension.eq_top_of_map_eq_top [IsCoatomic (Subgroup G)] {π : G →* H}
    (hπ : π.IsFrattiniExtension) {L : Subgroup G} (hL : L.map π = ⊤) : L = ⊤ := by
  have hsup : L ⊔ π.ker = ⊤ := by rw [← Subgroup.comap_map_eq, hL, Subgroup.comap_top]
  exact frattini_nongenerating (top_unique (hsup ▸ sup_le_sup_left hπ.ker_le_frattini L))

/-- Bridging `TauCeti.closure_range_eq_top_of_le_frattini`: over `[IsCoatomic (Subgroup G)]`, a lift
`y : ι → G` of a generating family of `H` along a Frattini extension `π : G →* H` generates `G`. -/
theorem IsFrattiniExtension.closure_range_eq_top [IsCoatomic (Subgroup G)] {π : G →* H}
    (hπ : π.IsFrattiniExtension) {ι : Type*} {y : ι → G}
    (hy : Subgroup.closure (Set.range (π ∘ y)) = ⊤) : Subgroup.closure (Set.range y) = ⊤ := by
  have hsum : ∀ f₁ : ι → G, ∀ f₂ : π.ker → G,
      Set.range (Sum.elim f₁ f₂) = Set.range f₁ ∪ Set.range f₂ := fun _ _ ↦ by ext; simp
  have hs : Subgroup.closure (Set.range (Sum.elim y (Subtype.val : π.ker → G))) = ⊤ := by
    apply hπ.eq_top_of_map_eq_top
    rw [MonoidHom.map_closure, hsum, Set.image_union, Subgroup.closure_union,
      ← Set.range_comp, hy, top_sup_eq]
  have hmod : ∀ x : ι ⊕ π.ker,
      QuotientGroup.mk (s := π.ker) (Sum.elim y (fun _ ↦ (1 : G)) x) =
        QuotientGroup.mk (s := π.ker) (Sum.elim y (Subtype.val : π.ker → G) x) := by
    rintro (i | k)
    · rfl
    · exact QuotientGroup.eq.mpr (by simp [k.property])
  have htau := TauCeti.closure_range_eq_top_of_le_frattini hs hπ.ker_le_frattini hmod
  rw [hsum] at htau
  refine top_unique (htau ▸ (Subgroup.closure_le _).mpr
    (Set.union_subset Subgroup.subset_closure ?_))
  rintro _ ⟨_, rfl⟩; exact Subgroup.one_mem _

/-- If `π : G →* H` is surjective and `∀ L, L.map π = ⊤ → L = ⊤`, then `π` is Frattini. -/
theorem isFrattiniExtension_of_eq_top_of_map_eq_top {π : G →* H} (hsurj : Surjective π)
    (hlift : ∀ L : Subgroup G, L.map π = ⊤ → L = ⊤) : π.IsFrattiniExtension := by
  refine ⟨hsurj, ?_⟩
  simp_rw [frattini, Order.radical, le_iInf_iff]; intro M hM
  have hMc : IsCoatom M := hM
  by_contra hnot
  have hsup_top : M ⊔ π.ker = ⊤ :=
    hMc.2 _ (lt_of_le_of_ne le_sup_left fun heq ↦ hnot (le_sup_right.trans heq.symm.le))
  refine hMc.1 (hlift M (eq_top_iff.mpr fun h _ ↦ ?_))
  obtain ⟨g, rfl⟩ := hsurj h
  have hg : g ∈ M ⊔ π.ker := hsup_top.symm ▸ Subgroup.mem_top g
  rwa [← Subgroup.comap_map_eq] at hg

/-- Over `[IsCoatomic (Subgroup G)]`, surjective `π` is Frattini iff `∀ L, L.map π = ⊤ → L = ⊤`. -/
theorem isFrattiniExtension_iff_forall_eq_top_of_map_eq_top [IsCoatomic (Subgroup G)]
    {π : G →* H} (hsurj : Surjective π) :
    π.IsFrattiniExtension ↔ ∀ L : Subgroup G, L.map π = ⊤ → L = ⊤ :=
  ⟨fun hπ _ hL ↦ hπ.eq_top_of_map_eq_top hL, isFrattiniExtension_of_eq_top_of_map_eq_top hsurj⟩

/-- Full subgroup-lifting characterization of `MonoidHom.IsFrattiniExtension` over
`[IsCoatomic (Subgroup G)]`. -/
theorem isFrattiniExtension_iff_surjective_and_forall_eq_top [IsCoatomic (Subgroup G)]
    {π : G →* H} :
    π.IsFrattiniExtension ↔ Surjective π ∧ ∀ L : Subgroup G, L.map π = ⊤ → L = ⊤ :=
  ⟨fun hπ ↦ ⟨hπ.surjective, fun _ hL ↦ hπ.eq_top_of_map_eq_top hL⟩,
    fun ⟨hsurj, hlift⟩ ↦ isFrattiniExtension_of_eq_top_of_map_eq_top hsurj hlift⟩

private lemma isCoatom_map_of_surjective_of_ker_le {π : G →* H} (hsurj : Surjective π)
    {M : Subgroup G} (hker : π.ker ≤ M) (hM : IsCoatom M) : IsCoatom (M.map π) := by
  have hcomap : (M.map π).comap π = M := by rw [Subgroup.comap_map_eq, sup_eq_left.mpr hker]
  refine ⟨fun htop ↦ hM.1 (by rw [← hcomap, htop, Subgroup.comap_top]), fun Q hQ ↦ ?_⟩
  have hlt : M < Q.comap π := lt_of_le_of_ne (hcomap ▸ Subgroup.comap_mono hQ.le) fun heq ↦ hQ.ne <|
    by rw [← Subgroup.map_comap_eq_self_of_surjective hsurj Q, ← heq]
  rw [← Subgroup.map_comap_eq_self_of_surjective hsurj Q, hM.2 _ hlt,
    Subgroup.map_top_of_surjective π hsurj]

/-- For any Frattini extension `π : G →* H`, `(frattini H).comap π = frattini G`. -/
theorem IsFrattiniExtension.comap_frattini {π : G →* H} (hπ : π.IsFrattiniExtension) :
    (frattini H).comap π = frattini G := by
  refine le_antisymm ?_ (frattini_le_comap_frattini_of_surjective hπ.surjective)
  simp_rw [frattini, Order.radical, le_iInf_iff]; intro M hM
  have hMker : π.ker ≤ M := hπ.ker_le_frattini.trans (frattini_le_coatom hM)
  calc
    (Order.radical (Subgroup H)).comap π ≤ (M.map π).comap π :=
      Subgroup.comap_mono (frattini_le_coatom
        (isCoatom_map_of_surjective_of_ker_le hπ.surjective hMker hM))
    _ = M := by rw [Subgroup.comap_map_eq, sup_eq_left.mpr hMker]

/-- For any Frattini extension `π : G →* H`, `(frattini G).map π = frattini H`. -/
theorem IsFrattiniExtension.map_frattini {π : G →* H} (hπ : π.IsFrattiniExtension) :
    (frattini G).map π = frattini H := by
  rw [← hπ.comap_frattini, Subgroup.map_comap_eq_self_of_surjective hπ.surjective]

/-- Composition of two Frattini extensions is a Frattini extension. -/
theorem IsFrattiniExtension.comp {K : Type*} [Group K] {π : G →* H} {ρ : H →* K}
    (hρ : ρ.IsFrattiniExtension) (hπ : π.IsFrattiniExtension) :
    (ρ.comp π).IsFrattiniExtension :=
  ⟨hρ.surjective.comp hπ.surjective, by
    rw [← MonoidHom.comap_ker]
    exact (Subgroup.comap_mono hρ.ker_le_frattini).trans hπ.comap_frattini.le⟩

/-- Left 2-out-of-3 rule: if `ρ.comp π` is Frattini and `Surjective π`, then `π` is Frattini. -/
theorem IsFrattiniExtension.of_comp_left {K : Type*} [Group K] {π : G →* H} {ρ : H →* K}
    (hcomp : (ρ.comp π).IsFrattiniExtension) (hπ : Surjective π) : π.IsFrattiniExtension :=
  ⟨hπ, le_trans (fun _ hg ↦ by
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hg, map_one])
    hcomp.ker_le_frattini⟩

/-- Right 2-out-of-3 rule: if `ρ.comp π` is Frattini and `Surjective π`, then `ρ` is Frattini. -/
theorem IsFrattiniExtension.of_comp_right {K : Type*} [Group K] {π : G →* H} {ρ : H →* K}
    (hcomp : (ρ.comp π).IsFrattiniExtension) (hπ : Surjective π) : ρ.IsFrattiniExtension := by
  have hπ_frat : π.IsFrattiniExtension := hcomp.of_comp_left hπ
  refine ⟨Surjective.of_comp (g := π) hcomp.surjective, fun y hy ↦ ?_⟩
  obtain ⟨g, rfl⟩ := hπ y
  exact (hπ_frat.comap_frattini.symm ▸ hcomp.ker_le_frattini hy : g ∈ (frattini H).comap π)

/-- The kernel of any Frattini extension out of a finite group `G` is nilpotent. -/
theorem IsFrattiniExtension.isNilpotent_ker [Finite G] {π : G →* H}
    (hπ : π.IsFrattiniExtension) : Group.IsNilpotent π.ker := by
  have : Group.IsNilpotent (frattini G) := frattini_nilpotent
  refine Subgroup.isNilpotent_of_ker_le_center (Subgroup.inclusion hπ.ker_le_frattini) ?_
  rw [(MonoidHom.ker_eq_bot_iff _).mpr (Subgroup.inclusion_injective hπ.ker_le_frattini)]
  exact bot_le

/-- Over `[IsCoatomic (Subgroup G)]`, a Frattini extension preserves `Group.IsDGenerated`. -/
theorem IsFrattiniExtension.isDGenerated_iff [IsCoatomic (Subgroup G)] {π : G →* H}
    (hπ : π.IsFrattiniExtension) (d : ℕ) : Group.IsDGenerated G d ↔ Group.IsDGenerated H d := by
  refine ⟨fun h ↦ h.of_surjective π hπ.surjective, fun ⟨S, hcard, hcl⟩ ↦ ?_⟩
  classical
  choose lift hlift using hπ.surjective
  refine ⟨S.image lift, Finset.card_image_le.trans hcard, hπ.eq_top_of_map_eq_top ?_⟩
  rw [MonoidHom.map_closure, Finset.coe_image, ← Set.image_comp,
    show π ∘ lift = _root_.id from funext hlift, Set.image_id, hcl]

/-- Over `[IsCoatomic (Subgroup G)]`, a Frattini extension satisfies `Group.FG G ↔ Group.FG H`. -/
theorem IsFrattiniExtension.fg_iff [IsCoatomic (Subgroup G)] {π : G →* H}
    (hπ : π.IsFrattiniExtension) : Group.FG G ↔ Group.FG H := by
  rw [← Group.exists_isDGenerated_iff_fg, ← Group.exists_isDGenerated_iff_fg]
  exact exists_congr hπ.isDGenerated_iff

/-- Over `[IsCoatomic (Subgroup G)] [Group.FG G] [Group.FG H]`, a Frattini extension preserves
`Group.rank`. -/
theorem IsFrattiniExtension.rank_eq [IsCoatomic (Subgroup G)] [Group.FG G] [Group.FG H]
    {π : G →* H} (hπ : π.IsFrattiniExtension) : Group.rank G = Group.rank H :=
  le_antisymm
    (Group.isDGenerated_iff_rank_le.mp ((hπ.isDGenerated_iff _).mpr (Group.isDGenerated_rank H)))
    (Group.rank_le_of_surjective π hπ.surjective)

private def zmodFourToTwoHom : Multiplicative (ZMod 4) →* Multiplicative (ZMod 2) :=
  AddMonoidHom.toMultiplicative (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom

/-- The reduction homomorphism `Multiplicative (ZMod 4) →* Multiplicative (ZMod 2)` is a Frattini
extension with nontrivial kernel of cardinality `2`. -/
theorem isFrattiniExtension_zmod_four_to_two :
    ∃ f : Multiplicative (ZMod 4) →* Multiplicative (ZMod 2),
      f.IsFrattiniExtension ∧ Nontrivial f.ker ∧ Nat.card f.ker = 2 := by
  have hsurj : Surjective zmodFourToTwoHom := fun y ↦
    ⟨Multiplicative.ofAdd (y.toAdd.val : ZMod 4),
      Multiplicative.toAdd.injective (by simp [zmodFourToTwoHom])⟩
  refine ⟨zmodFourToTwoHom, isFrattiniExtension_of_eq_top_of_map_eq_top hsurj fun L hL ↦ ?_,
    ⟨⟨1, Subgroup.one_mem _⟩, ⟨Multiplicative.ofAdd (2 : ZMod 4),
      MonoidHom.mem_ker.mpr (Multiplicative.toAdd.injective (by decide))⟩,
      fun h ↦ absurd (congr_arg (Multiplicative.toAdd ∘ Subtype.val) h : (0 : ZMod 4) = 2)
        (by decide)⟩, ?_⟩
  · rcases Subgroup.mem_map.mp (hL.symm ▸ Subgroup.mem_top (Multiplicative.ofAdd (1 : ZMod 2)))
      with ⟨x, hxL, hfx⟩
    have hx_odd : ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) x.toAdd = 1 := by
      simpa [zmodFourToTwoHom] using congr_arg Multiplicative.toAdd hfx
    rcases (by decide : ∀ a : ZMod 4, ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) a = 1 →
      a = 1 ∨ a = 3) x.toAdd hx_odd with hx1 | hx3
    · refine eq_top_iff.mpr fun y _ ↦ ?_
      exact (Multiplicative.toAdd.injective
        (by rw [toAdd_pow, hx1, nsmul_one, ZMod.natCast_zmod_val]) : y = x ^ y.toAdd.val) ▸
        L.pow_mem hxL _
    · refine eq_top_iff.mpr fun y _ ↦ ?_
      exact (Multiplicative.toAdd.injective (by
        rw [toAdd_pow, hx3]
        exact (by decide : ∀ b : ZMod 4, b = (3 * b).val • (3 : ZMod 4)) y.toAdd) :
        y = x ^ (3 * y.toAdd).val) ▸ L.pow_mem hxL _
  · have hidx : zmodFourToTwoHom.ker.index = 2 := by
      rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsurj,
        Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_congr Multiplicative.toAdd,
        Nat.card_zmod]
    have hmul : Nat.card zmodFourToTwoHom.ker * zmodFourToTwoHom.ker.index = 4 := by
      rw [Subgroup.card_mul_index, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    rw [hidx] at hmul; omega

/-- Positive `[Nontrivial]` finite witness for `MonoidHom.IsFrattiniExtension`. -/
theorem exists_isFrattiniExtension :
    ∃ (G H : Type) (_ : Group G) (_ : Group H) (_ : Finite G) (_ : Nontrivial G)
      (_ : Nontrivial H) (π : G →* H), π.IsFrattiniExtension ∧ Nontrivial π.ker := by
  have : Fact (1 < 4) := ⟨by decide⟩
  obtain ⟨π, hπ, hnt_ker, -⟩ := isFrattiniExtension_zmod_four_to_two
  exact ⟨Multiplicative (ZMod 4), Multiplicative (ZMod 2), inferInstance, inferInstance,
    inferInstance, Multiplicative.ofAdd.symm.nontrivial, Multiplicative.ofAdd.symm.nontrivial,
    π, hπ, hnt_ker⟩

/-- Negative `[Nontrivial]` finite witness: the projection `ZMod 2 × ZMod 2 → ZMod 2` (in
`Multiplicative`) is surjective between nontrivial finite groups, yet is not Frattini. -/
theorem exists_not_isFrattiniExtension :
    ∃ (G H : Type) (_ : Group G) (_ : Group H) (_ : Finite G) (_ : Nontrivial G)
      (_ : Nontrivial H) (π : G →* H), Surjective π ∧ ¬ π.IsFrattiniExtension := by
  let π : Multiplicative (ZMod 2 × ZMod 2) →* Multiplicative (ZMod 2) :=
    AddMonoidHom.toMultiplicative (AddMonoidHom.fst (ZMod 2) (ZMod 2))
  have hsurj : Surjective π := fun y ↦
    ⟨Multiplicative.ofAdd (y.toAdd, 0), Multiplicative.toAdd.injective rfl⟩
  have hntG : Nontrivial (Multiplicative (ZMod 2 × ZMod 2)) :=
    ⟨Multiplicative.ofAdd (0, 0), Multiplicative.ofAdd (1, 0),
      fun h ↦ by have := congr_arg Multiplicative.toAdd h; simp at this⟩
  refine ⟨Multiplicative (ZMod 2 × ZMod 2), Multiplicative (ZMod 2), inferInstance, inferInstance,
    inferInstance, hntG, Multiplicative.ofAdd.symm.nontrivial, π, hsurj, fun hπ ↦ ?_⟩
  let inlHom : Multiplicative (ZMod 2) →* Multiplicative (ZMod 2 × ZMod 2) :=
    AddMonoidHom.toMultiplicative (AddMonoidHom.inl (ZMod 2) (ZMod 2))
  have htop : inlHom.range = ⊤ := hπ.eq_top_of_map_eq_top (eq_top_iff.mpr fun x _ ↦
    Subgroup.mem_map.mpr ⟨inlHom x, ⟨x, rfl⟩, Multiplicative.toAdd.injective rfl⟩)
  rcases (htop.symm ▸ Subgroup.mem_top (Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 2))))
    with ⟨x, hx⟩
  have h01 : (0 : ZMod 2) = 1 := congr_arg (Prod.snd ∘ Multiplicative.toAdd) hx
  exact absurd h01 (by decide)

end MonoidHom

/-! ### 3. Burnside's Basis Theorem for Finite `p`-Groups -/

/-- For any group `G`, the canonical quotient map `G →* G ⧸ frattini G` is a Frattini extension. -/
theorem Subgroup.isFrattiniExtension_mk_frattini (G : Type*) [Group G] :
    (QuotientGroup.mk' (frattini G)).IsFrattiniExtension :=
  ⟨QuotientGroup.mk'_surjective _, (QuotientGroup.ker_mk' _).le⟩

/-- Over `[IsCoatomic (Subgroup G)]`, `S` generates `G` iff its image generates `G ⧸ frattini G`. -/
theorem Subgroup.closure_eq_top_iff_closure_mk_frattini_eq_top {G : Type*} [Group G]
    [IsCoatomic (Subgroup G)] (S : Set G) :
    Subgroup.closure S = ⊤ ↔ Subgroup.closure ((QuotientGroup.mk' (frattini G)) '' S) = ⊤ := by
  rw [← MonoidHom.map_closure]
  exact ⟨fun h ↦ by rw [h, Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)],
    fun h ↦ (Subgroup.isFrattiniExtension_mk_frattini G).eq_top_of_map_eq_top h⟩

/-- Over `[IsCoatomic (Subgroup G)] [Group.FG G]`, `Group.rank G = Group.rank (G ⧸ frattini G)`. -/
theorem Group.rank_eq_rank_quotient_frattini (G : Type*) [Group G] [IsCoatomic (Subgroup G)]
    [Group.FG G] : Group.rank G = Group.rank (G ⧸ frattini G) :=
  (Subgroup.isFrattiniExtension_mk_frattini G).rank_eq

/-- For any finite `(ZMod p)`-module `V`, `Group.rank (Multiplicative V)` equals
`Module.finrank (ZMod p) V`. -/
theorem Group.rank_multiplicative_of_module_zmod (p : ℕ) [Fact p.Prime] (V : Type*)
    [AddCommGroup V] [Module (ZMod p) V] [Finite V] :
    Group.rank (Multiplicative V) = Module.finrank (ZMod p) V := by
  classical
  cases nonempty_fintype V
  let b := Module.finBasis (ZMod p) V
  refine le_antisymm ?_ ?_
  · rw [← Group.isDGenerated_iff_rank_le, Group.isDGenerated_iff_exists_fin_range]
    refine ⟨fun i ↦ Multiplicative.ofAdd (b i), eq_top_iff.mpr fun x _ ↦ ?_⟩
    have hmem : ∀ s : Finset (Fin (Module.finrank (ZMod p) V)),
        Multiplicative.ofAdd (∑ i ∈ s, b.repr (Multiplicative.toAdd x) i • b i) ∈
          Subgroup.closure (Set.range fun i ↦ Multiplicative.ofAdd (b i)) := fun s ↦ by
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, ofAdd_add]; refine mul_mem ?_ ih
        have hsmul : Multiplicative.ofAdd (b.repr (Multiplicative.toAdd x) a • b a) =
            (Multiplicative.ofAdd (b a)) ^ (b.repr (Multiplicative.toAdd x) a).val :=
          Multiplicative.toAdd.injective (by
            rw [toAdd_pow, toAdd_ofAdd, toAdd_ofAdd, ← Nat.cast_smul_eq_nsmul (ZMod p),
              ZMod.natCast_zmod_val])
        exact hsmul ▸ pow_mem (Subgroup.subset_closure (Set.mem_range_self a)) _
    have htop := hmem Finset.univ
    rwa [b.sum_repr (Multiplicative.toAdd x), ofAdd_toAdd] at htop
  · obtain ⟨s, hs⟩ := Group.isDGenerated_iff_exists_fin_range.mp
      (Group.isDGenerated_rank (Multiplicative V))
    let f : (Fin (Group.rank (Multiplicative V)) → ZMod p) →ₗ[ZMod p] V :=
      Fintype.linearCombination (ZMod p) (fun i ↦ Multiplicative.toAdd (s i))
    have hsurj : Surjective f := fun v ↦ by
      have hv : Multiplicative.ofAdd v ∈ Subgroup.closure (Set.range s) := hs ▸ Subgroup.mem_top _
      have hind : ∀ x ∈ Subgroup.closure (Set.range s), ∃ c, f c = Multiplicative.toAdd x :=
        fun x hx ↦ Subgroup.closure_induction
          (fun _ ⟨i, hi⟩ ↦ ⟨Pi.single i 1, by subst hi; simp [f, Fintype.linearCombination_apply]⟩)
          ⟨0, by simp [toAdd_one]⟩
          (fun _ _ _ _ ⟨cx, hcx⟩ ⟨cy, hcy⟩ ↦ ⟨cx + cy, by rw [map_add, toAdd_mul, hcx, hcy]⟩)
          (fun _ _ ⟨cx, hcx⟩ ↦ ⟨-cx, by rw [map_neg, toAdd_inv, hcx]⟩) hx
      simpa using hind (Multiplicative.ofAdd v) hv
    exact (LinearMap.finrank_le_finrank_of_surjective hsurj).trans_eq
      (Module.finrank_fin_fun (ZMod p))

section BurnsideBasis

variable {p : ℕ} [Fact p.Prime]

/-- **Burnside's basis identity**: for every finite `p`-group `P`,
`Subgroup.pCommutatorPower p P = frattini P`. -/
theorem IsPGroup.pCommutatorPower_eq_frattini {P : Type*} [Group P] [Finite P]
    (hP : IsPGroup p P) : Subgroup.pCommutatorPower p P = frattini P := by
  apply le_antisymm
  · simp_rw [frattini, Order.radical, le_iInf_iff, Subgroup.pCommutatorPower_le_iff]
    intro M hM
    have hMc : IsCoatom M := hM
    have : Group.IsNilpotent P := hP.isNilpotent
    have hnorm : M.Normal := Subgroup.NormalizerCondition.normal_of_coatom M
      Group.normalizerCondition_of_isNilpotent hMc
    have hcard_Q : Nat.card (P ⧸ M) = p :=
      (Subgroup.index_eq_card M).symm.trans (hP.isCoatom_iff_index_eq_prime.mp hMc)
    have : IsCyclic (P ⧸ M) := isCyclic_of_prime_card hcard_Q
    let : CommGroup (P ⧸ M) := IsCyclic.commGroup
    refine ⟨?_, fun g ↦ ?_⟩
    · rw [_root_.commutator_def, Subgroup.commutator_le]; rintro a - b -
      rw [← QuotientGroup.eq_one_iff]; change QuotientGroup.mk' M ⁅a, b⁆ = 1
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]; exact mul_comm _ _
    · rw [← QuotientGroup.eq_one_iff]; change QuotientGroup.mk' M (g ^ p) = 1
      rw [map_pow, ← hcard_Q]; exact pow_card_eq_one'
  · have hEA := Group.isElementaryAbelianPGroup_quotient_pCommutatorPower p P
    calc
      frattini P ≤ (frattini (P ⧸ Subgroup.pCommutatorPower p P)).comap
          (QuotientGroup.mk' (Subgroup.pCommutatorPower p P)) :=
        frattini_le_comap_frattini_of_surjective (QuotientGroup.mk'_surjective _)
      _ = (⊥ : Subgroup (P ⧸ Subgroup.pCommutatorPower p P)).comap
          (QuotientGroup.mk' (Subgroup.pCommutatorPower p P)) := by rw [hEA.frattini_eq_bot]
      _ = Subgroup.pCommutatorPower p P := QuotientGroup.ker_mk' _

/-- A finite `p`-group `P` has `frattini P = ⊥` iff `P` is an elementary abelian `p`-group. -/
theorem IsPGroup.frattini_eq_bot_iff_isElementaryAbelianPGroup {P : Type*} [Group P] [Finite P]
    (hP : IsPGroup p P) : frattini P = ⊥ ↔ Group.IsElementaryAbelianPGroup p P := by
  rw [← hP.pCommutatorPower_eq_frattini, Group.pCommutatorPower_eq_bot_iff]

/-- Canonical isomorphism `(P ⧸ frattini P) ≃* (P ⧸ Subgroup.pCommutatorPower p P)`. -/
noncomputable def IsPGroup.quotientFrattiniMulEquiv {P : Type*} [Group P] [Finite P]
    (hP : IsPGroup p P) : (P ⧸ frattini P) ≃* (P ⧸ Subgroup.pCommutatorPower p P) :=
  QuotientGroup.quotientMulEquivOfEq hP.pCommutatorPower_eq_frattini.symm

/-- `IsPGroup.quotientFrattiniMulEquiv` maps `QuotientGroup.mk x` to `QuotientGroup.mk x`. -/
@[simp, grind =] theorem IsPGroup.quotientFrattiniMulEquiv_mk {P : Type*} [Group P] [Finite P]
    (hP : IsPGroup p P) (x : P) :
    hP.quotientFrattiniMulEquiv (QuotientGroup.mk x) = QuotientGroup.mk x := rfl

/-- The inverse of `IsPGroup.quotientFrattiniMulEquiv` maps `QuotientGroup.mk x` to
`QuotientGroup.mk x`. -/
@[simp, grind =] theorem IsPGroup.quotientFrattiniMulEquiv_symm_mk {P : Type*} [Group P] [Finite P]
    (hP : IsPGroup p P) (x : P) :
    hP.quotientFrattiniMulEquiv.symm (QuotientGroup.mk x) = QuotientGroup.mk x := rfl

/-- For every finite `p`-group `P`, `P ⧸ frattini P` is an elementary abelian `p`-group. -/
theorem IsPGroup.isElementaryAbelianPGroup_quotient_frattini {P : Type*} [Group P] [Finite P]
    (hP : IsPGroup p P) : Group.IsElementaryAbelianPGroup p (P ⧸ frattini P) :=
  (Group.isElementaryAbelianPGroup_congr hP.quotientFrattiniMulEquiv).mpr
    (Group.isElementaryAbelianPGroup_quotient_pCommutatorPower p P)

namespace Subgroup.PCommutatorPower

/-- Scoped `CommGroup` structure on `G ⧸ Subgroup.pCommutatorPower q G` (scoped to avoid a global
typeclass diamond with `QuotientGroup.Quotient.commGroup`). -/
scoped instance instCommGroupQuotient (q : ℕ) (G : Type*) [Group G] :
    CommGroup (G ⧸ Subgroup.pCommutatorPower q G) :=
  have := (Group.isElementaryAbelianPGroup_quotient_pCommutatorPower q G).1
  { (inferInstance : Group (G ⧸ Subgroup.pCommutatorPower q G)) with mul_comm := mul_comm' }

/-- Scoped `(ZMod p)`-module structure on `Additive (G ⧸ Subgroup.pCommutatorPower p G)`. -/
scoped instance instModuleZModAdditiveQuotient (G : Type*) [Group G] :
    Module (ZMod p) (Additive (G ⧸ Subgroup.pCommutatorPower p G)) :=
  AddCommGroup.zmodModule fun x ↦ Additive.toMul.injective <| by
    rw [toMul_nsmul, toMul_zero]
    exact (Group.isElementaryAbelianPGroup_quotient_pCommutatorPower p G).2 (Additive.toMul x)

end Subgroup.PCommutatorPower

open scoped Subgroup.PCommutatorPower

/-- For every finite `p`-group `P`, `Group.rank P` equals the `(ZMod p)`-dimension of
`Additive (P ⧸ Subgroup.pCommutatorPower p P)`. -/
theorem IsPGroup.rank_eq_finrank_quotient_frattini {P : Type*} [Group P] [Finite P]
    (hP : IsPGroup p P) : Group.rank P =
      Module.finrank (ZMod p) (Additive (P ⧸ Subgroup.pCommutatorPower p P)) := by
  rw [Group.rank_eq_rank_quotient_frattini P,
    Group.rank_congr
      (hP.quotientFrattiniMulEquiv.trans (MulEquiv.multiplicativeAdditive (H := _)).symm)]
  exact Group.rank_multiplicative_of_module_zmod p _

/-- **Burnside's basis theorem (cardinality form)**: for every finite `p`-group `P`,
`Nat.card (P ⧸ frattini P) = p ^ Group.rank P`. -/
theorem IsPGroup.card_quotient_frattini_eq_pow_rank {P : Type*} [Group P] [Finite P]
    (hP : IsPGroup p P) : Nat.card (P ⧸ frattini P) = p ^ Group.rank P := by
  classical
  cases nonempty_fintype (P ⧸ Subgroup.pCommutatorPower p P)
  let : Fintype (Additive (P ⧸ Subgroup.pCommutatorPower p P)) :=
    ‹Fintype (P ⧸ Subgroup.pCommutatorPower p P)›
  rw [Nat.card_congr hP.quotientFrattiniMulEquiv.toEquiv,
    hP.rank_eq_finrank_quotient_frattini, Nat.card_congr Additive.ofMul,
    Nat.card_eq_fintype_card]
  simpa using Module.card_eq_pow_finrank (K := ZMod p)
    (V := Additive (P ⧸ Subgroup.pCommutatorPower p P))

/-- **Burnside's basis theorem (isomorphism form)**: for every finite `p`-group `P`,
`Nonempty ((P ⧸ frattini P) ≃* (Fin (Group.rank P) → Multiplicative (ZMod p)))`. -/
theorem IsPGroup.nonempty_quotientFrattini_mulEquiv_pi_zmod {P : Type*} [Group P] [Finite P]
    (hP : IsPGroup p P) :
    Nonempty ((P ⧸ frattini P) ≃* (Fin (Group.rank P) → Multiplicative (ZMod p))) :=
  have := hP.isElementaryAbelianPGroup_quotient_frattini.1
  let ⟨e⟩ := TauCeti.nonempty_mulEquiv_of_exponent_dvd_of_natCard_eq_pow (Fact.out : p.Prime)
    (Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr hP.isElementaryAbelianPGroup_quotient_frattini.2)
    hP.card_quotient_frattini_eq_pow_rank
  ⟨e.trans (MulEquiv.funMultiplicative (Fin (Group.rank P)) (ZMod p))⟩

/-- Every finite elementary abelian `p`-group `A` has cardinality `p ^ Group.rank A`. -/
theorem Group.IsElementaryAbelianPGroup.card_eq_pow_rank {A : Type*} [Group A] [Finite A]
    (hA : Group.IsElementaryAbelianPGroup p A) : Nat.card A = p ^ Group.rank A := by
  let e : (A ⧸ frattini A) ≃* A := (QuotientGroup.quotientMulEquivOfEq hA.frattini_eq_bot).trans
    (QuotientGroup.quotientBot (G := A))
  rw [← Nat.card_congr e.toEquiv]; exact hA.isPGroup.card_quotient_frattini_eq_pow_rank

/-- Every finite elementary abelian `p`-group `A` is isomorphic to
`Fin (Group.rank A) → Multiplicative (ZMod p)`. -/
theorem Group.IsElementaryAbelianPGroup.nonempty_mulEquiv_pi_zmod {A : Type*} [Group A] [Finite A]
    (hA : Group.IsElementaryAbelianPGroup p A) :
    Nonempty (A ≃* (Fin (Group.rank A) → Multiplicative (ZMod p))) :=
  have := hA.1
  let ⟨e⟩ := TauCeti.nonempty_mulEquiv_of_exponent_dvd_of_natCard_eq_pow (Fact.out : p.Prime)
    (Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr hA.2) hA.card_eq_pow_rank
  ⟨e.trans (MulEquiv.funMultiplicative (Fin (Group.rank A)) (ZMod p))⟩

end BurnsideBasis

/-! ### 4. Frattini Fiber Stabilization and Prime-Ideal Total Ramification -/

section FrattiniOrbitStabilizer

/-- **Abstract Frattini orbit-stabilizer lemma**: over `[IsCoatomic (Subgroup G)]` and
`Φ ≤ frattini G`, if every `g • x` lies in the `Φ`-orbit of `x`, then `stabilizer G x = ⊤`. -/
theorem MulAction.stabilizer_eq_top_of_forall_exists_mem_frattini {G X : Type*} [Group G]
    [IsCoatomic (Subgroup G)] [MulAction G X] {Φ : Subgroup G} (hΦ : Φ ≤ frattini G) {x : X}
    (h : ∀ g : G, ∃ k ∈ Φ, g • x = k • x) : stabilizer G x = ⊤ := by
  refine frattini_nongenerating (top_unique fun g _ ↦ ?_)
  obtain ⟨k, hk, hgx⟩ := h g
  have hk_inv_g : k⁻¹ * g ∈ stabilizer G x :=
    mem_stabilizer_iff.mpr (by rw [mul_smul, inv_smul_eq_iff, hgx])
  exact (show g = k * (k⁻¹ * g) by group) ▸
    mul_mem (Subgroup.mem_sup_right (hΦ hk)) (Subgroup.mem_sup_left hk_inv_g)

/-- Pointwise fixedness corollary of `MulAction.stabilizer_eq_top_of_forall_exists_mem_frattini`. -/
theorem MulAction.smul_eq_self_of_forall_exists_mem_frattini {G X : Type*} [Group G]
    [IsCoatomic (Subgroup G)] [MulAction G X] {Φ : Subgroup G} (hΦ : Φ ≤ frattini G) {x : X}
    (h : ∀ g : G, ∃ k ∈ Φ, g • x = k • x) (g : G) : g • x = x :=
  mem_stabilizer_iff.mp (by rw [stabilizer_eq_top_of_forall_exists_mem_frattini hΦ h]; trivial)

/-- Surjective stabilizer-image criterion across a Frattini extension `π : G →* H` under
`[IsCoatomic (Subgroup G)]`: `(stabilizer G x).map π = ⊤ → stabilizer G x = ⊤`. -/
theorem MulAction.stabilizer_eq_top_of_map_eq_top {G H X : Type*} [Group G] [Group H]
    [IsCoatomic (Subgroup G)] [MulAction G X] {π : G →* H} (hπ : π.IsFrattiniExtension)
    {x : X} (hmap : (stabilizer G x).map π = ⊤) : stabilizer G x = ⊤ :=
  hπ.eq_top_of_map_eq_top hmap

/-- Pointwise fixedness corollary of `MulAction.stabilizer_eq_top_of_map_eq_top`. -/
theorem MulAction.smul_eq_self_of_map_stabilizer_eq_top {G H X : Type*} [Group G] [Group H]
    [IsCoatomic (Subgroup G)] [MulAction G X] {π : G →* H} (hπ : π.IsFrattiniExtension)
    {x : X} (hmap : (stabilizer G x).map π = ⊤) (g : G) : g • x = x :=
  mem_stabilizer_iff.mp (by rw [stabilizer_eq_top_of_map_eq_top hπ hmap]; trivial)

end FrattiniOrbitStabilizer

section FrattiniTotalRamification

private lemma orbit_eq_singleton_of_stabilizer_eq_top {G X : Type*} [Group G] [MulAction G X]
    {x : X} (h : stabilizer G x = ⊤) : orbit G x = {x} := by
  ext y; simp only [mem_orbit_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨g, hg⟩ ↦ hg ▸ mem_stabilizer_iff.mp (h ▸ Subgroup.mem_top g),
    fun hy ↦ ⟨1, by simp [hy]⟩⟩

namespace Ideal

/-- If `(p.primesOver C).Subsingleton`, any prime `q` over `p` has `stabilizer Gbar q = ⊤`. -/
theorem stabilizer_eq_top_of_primesOver_subsingleton {A C Gbar : Type*} [CommRing A] [CommRing C]
    [Algebra A C] [Group Gbar] [MulSemiringAction Gbar C] [SMulCommClass Gbar A C]
    (p : Ideal A) (q : Ideal C) [hL : q.LiesOver p] [hq : q.IsPrime]
    (hsub : (p.primesOver C).Subsingleton) : stabilizer Gbar q = ⊤ :=
  eq_top_iff.mpr fun g _ ↦ mem_stabilizer_iff.mpr (hsub ⟨hq.smul g, hL.smul g⟩ ⟨hq, hL⟩)

/-- **Decomposition subgroup stabilization across a Frattini invariant extension**: if
`π : G →* Gbar` is a Frattini extension of finite groups acting compatibly on `C → B` with
`[Algebra.IsInvariant C B π.ker]` and `stabilizer Gbar q = ⊤`, then `stabilizer G Q = ⊤`. -/
theorem stabilizer_eq_top_of_isFrattiniExtension {C B G Gbar : Type*} [CommRing C] [CommRing B]
    [Algebra C B] [Group G] [Group Gbar] [Finite G] [MulSemiringAction G B]
    [MulSemiringAction Gbar C] {π : G →* Gbar} (hπ : π.IsFrattiniExtension)
    [Algebra.IsInvariant C B π.ker]
    (hcompat : ∀ (g : G) (c : C), algebraMap C B (π g • c) = g • algebraMap C B c)
    (q : Ideal C) (Q : Ideal B) [Q.LiesOver q] [Q.IsPrime]
    (hq_stab : stabilizer Gbar q = ⊤) : stabilizer G Q = ⊤ :=
  hπ.eq_top_of_map_eq_top <| by
    rw [Ideal.map_stabilizer_of_surjective π π.ker q Q hπ.surjective le_rfl hcompat, hq_stab]

/-- **Uniqueness of prime ideals over `q` across a Frattini invariant extension**: under the
hypotheses of `Ideal.stabilizer_eq_top_of_isFrattiniExtension`, `q.primesOver B = {Q}`. -/
theorem primesOver_eq_singleton_of_isFrattiniExtension {C B G Gbar : Type*} [CommRing C]
    [CommRing B] [Algebra C B] [Group G] [Group Gbar] [Finite G] [MulSemiringAction G B]
    [MulSemiringAction Gbar C] {π : G →* Gbar} (hπ : π.IsFrattiniExtension)
    [Algebra.IsInvariant C B π.ker]
    (hcompat : ∀ (g : G) (c : C), algebraMap C B (π g • c) = g • algebraMap C B c)
    (q : Ideal C) (Q : Ideal B) [Q.LiesOver q] [Q.IsPrime]
    (hq_stab : stabilizer Gbar q = ⊤) : q.primesOver B = {Q} := by
  have hstab_G := stabilizer_eq_top_of_isFrattiniExtension hπ hcompat q Q hq_stab
  have hstab_ker : stabilizer π.ker Q = ⊤ := eq_top_iff.mpr fun k _ ↦ by
    have hk_top : (k : G) ∈ stabilizer G Q := hstab_G.symm ▸ Subgroup.mem_top (k : G)
    exact mem_stabilizer_iff.mpr (mem_stabilizer_iff.mp hk_top)
  have : SMulCommClass π.ker C B := ⟨fun h c b ↦ by
    have hπh : π h = 1 := h.property; simp [Algebra.smul_def, Subgroup.smul_def, ← hcompat, hπh]⟩
  rw [← Algebra.IsInvariant.orbit_eq_primesOver C B π.ker q Q]
  exact orbit_eq_singleton_of_stabilizer_eq_top hstab_ker

/-- **Uniqueness of prime ideals over the base prime `p` across `A → C → B`**: under
`[Algebra.IsInvariant A B G]` and `[Algebra.IsInvariant C B π.ker]`, `stabilizer Gbar q = ⊤` implies
`p.primesOver B = {Q}`. -/
theorem primesOver_base_eq_singleton_of_isFrattiniExtension {A C B G Gbar : Type*}
    [CommRing A] [CommRing C] [CommRing B] [Algebra A C] [Algebra C B] [Algebra A B]
    [IsScalarTower A C B] [Group G] [Group Gbar] [Finite G] [MulSemiringAction G B]
    [MulSemiringAction Gbar C] [SMulCommClass G A B] [Algebra.IsInvariant A B G]
    {π : G →* Gbar} (hπ : π.IsFrattiniExtension) [Algebra.IsInvariant C B π.ker]
    (hcompat : ∀ (g : G) (c : C), algebraMap C B (π g • c) = g • algebraMap C B c)
    (p : Ideal A) (q : Ideal C) [q.LiesOver p] (Q : Ideal B) [Q.LiesOver q] [Q.IsPrime]
    (hq_stab : stabilizer Gbar q = ⊤) : p.primesOver B = {Q} := by
  have : Q.LiesOver p := Ideal.LiesOver.trans Q q p
  rw [← Algebra.IsInvariant.orbit_eq_primesOver A B G p Q]
  exact orbit_eq_singleton_of_stabilizer_eq_top
    (stabilizer_eq_top_of_isFrattiniExtension hπ hcompat q Q hq_stab)

/-- Existence and uniqueness of a prime ideal `Q` of `B` over `q` when `[FaithfulSMul C B]`. -/
theorem exists_unique_primesOver_of_isFrattiniExtension {C B G Gbar : Type*} [CommRing C]
    [CommRing B] [Algebra C B] [FaithfulSMul C B] [Group G] [Group Gbar] [Finite G]
    [MulSemiringAction G B] [MulSemiringAction Gbar C] {π : G →* Gbar}
    (hπ : π.IsFrattiniExtension) [Algebra.IsInvariant C B π.ker]
    (hcompat : ∀ (g : G) (c : C), algebraMap C B (π g • c) = g • algebraMap C B c)
    (q : Ideal C) [q.IsPrime] (hq_stab : stabilizer Gbar q = ⊤) :
    ∃! Q : Ideal B, Q ∈ q.primesOver B ∧ stabilizer G Q = ⊤ := by
  have : Algebra.IsIntegral C B := Algebra.IsInvariant.isIntegral C B π.ker
  obtain ⟨⟨Q, _, _⟩⟩ : Nonempty (q.primesOver B) := Ideal.nonempty_primesOver q
  have hsing := primesOver_eq_singleton_of_isFrattiniExtension hπ hcompat q Q hq_stab
  exact ⟨Q, ⟨hsing ▸ Set.mem_singleton Q,
    stabilizer_eq_top_of_isFrattiniExtension hπ hcompat q Q hq_stab⟩,
    fun _ ⟨hR_mem, _⟩ ↦ by rwa [hsing, Set.mem_singleton_iff] at hR_mem⟩

/-- **Frattini lifting of full inertia (`Q.inertia G = ⊤`)**: if `π : G →* Gbar` is a Frattini
extension of finite groups acting compatibly on `C → B` with `[Algebra.IsInvariant C B π.ker]` and
`q.inertia Gbar = ⊤`, then `Q.inertia G = ⊤` for every prime ideal `Q` of `B` lying over `q`. -/
theorem inertia_eq_top_of_isFrattiniExtension {C B G Gbar : Type*} [CommRing C] [CommRing B]
    [Algebra C B] [Group G] [Group Gbar] [Finite G] [MulSemiringAction G B]
    [MulSemiringAction Gbar C] {π : G →* Gbar} (hπ : π.IsFrattiniExtension)
    [Algebra.IsInvariant C B π.ker]
    (hcompat : ∀ (g : G) (c : C), algebraMap C B (π g • c) = g • algebraMap C B c)
    (q : Ideal C) (Q : Ideal B) [Q.LiesOver q] [Q.IsPrime]
    (hq_inertia : q.inertia Gbar = ⊤) : Q.inertia G = ⊤ :=
  hπ.eq_top_of_map_eq_top <| by
    rw [Ideal.map_inertia_of_surjective π π.ker q Q hπ.surjective le_rfl hcompat, hq_inertia]

/-- **Residue inertia degree `Q.inertiaDeg A = 1` across a Frattini extension**: for `A → C → B`
with `[IsGaloisGroup G A B]`, `[Algebra.IsInvariant C B π.ker]`, and
`[Algebra.HasSeparableResidueFieldsAt A B p]`, `q.inertia Gbar = ⊤` implies `Q.inertiaDeg A = 1`. -/
theorem inertiaDeg_eq_one_of_isFrattiniExtension {A C B G Gbar : Type*}
    [CommRing A] [CommRing C] [CommRing B] [Algebra A C] [Algebra C B] [Algebra A B]
    [IsScalarTower A C B] [Group G] [Group Gbar] [Finite G] [MulSemiringAction G B]
    [MulSemiringAction Gbar C] [IsGaloisGroup G A B] {π : G →* Gbar} (hπ : π.IsFrattiniExtension)
    [Algebra.IsInvariant C B π.ker]
    (hcompat : ∀ (g : G) (c : C), algebraMap C B (π g • c) = g • algebraMap C B c)
    (p : Ideal A) [p.IsPrime] (q : Ideal C) [q.LiesOver p] (Q : Ideal B) [Q.LiesOver q] [Q.IsPrime]
    [Algebra.HasSeparableResidueFieldsAt A B p] (hq_inertia : q.inertia Gbar = ⊤) :
    Q.inertiaDeg A = 1 := by
  have : Q.LiesOver p := Ideal.LiesOver.trans Q q p
  have hQ_in : Q.inertia G = ⊤ := inertia_eq_top_of_isFrattiniExtension hπ hcompat q Q hq_inertia
  have hcard_in : Nat.card (Q.inertia G) = Nat.card G :=
    hQ_in ▸ Nat.card_congr Subgroup.topEquiv.toEquiv
  have hcard_stab : Nat.card (stabilizer G Q) = Nat.card G :=
    top_unique (hQ_in ▸ Q.inertia_le_stabilizer) ▸ Nat.card_congr Subgroup.topEquiv.toEquiv
  have hstab_eq := Ideal.card_stabilizer_eq_card_inertia_mul_finrank (G := G) p Q
  rw [hcard_stab, hcard_in] at hstab_eq
  have hG_pos : 0 < Nat.card G := Nat.card_pos
  nlinarith

/-- **Total ramification index `Q.ramificationIdx A = Nat.card G` across a Frattini extension**: for
finite flat Galois domain extensions `A → C → B` with separable residue fields at `p`,
`q.inertia Gbar = ⊤` implies `Q.ramificationIdx A = Nat.card G`. -/
theorem ramificationIdx_eq_card_of_isFrattiniExtension {A C B G Gbar : Type*}
    [CommRing A] [CommRing C] [CommRing B] [IsDomain A] [IsDomain B]
    [Algebra A C] [Algebra C B] [Algebra A B] [IsScalarTower A C B]
    [Module.Finite A B] [Module.Flat A B] [Group G] [Group Gbar] [Finite G]
    [MulSemiringAction G B] [MulSemiringAction Gbar C] [IsGaloisGroup G A B] {π : G →* Gbar}
    (hπ : π.IsFrattiniExtension) [Algebra.IsInvariant C B π.ker]
    (hcompat : ∀ (g : G) (c : C), algebraMap C B (π g • c) = g • algebraMap C B c)
    (p : Ideal A) [p.IsPrime] (q : Ideal C) [q.LiesOver p] (Q : Ideal B) [Q.LiesOver q] [Q.IsPrime]
    [Algebra.HasSeparableResidueFieldsAt A B p] (hq_inertia : q.inertia Gbar = ⊤) :
    Q.ramificationIdx A = Nat.card G := by
  have : Q.LiesOver p := Ideal.LiesOver.trans Q q p
  rw [← Ideal.ramificationIdxIn_eq_ramificationIdx p Q G,
    ← Ideal.card_inertia_eq_ramificationIdxIn (G := G) p Q,
    inertia_eq_top_of_isFrattiniExtension hπ hcompat q Q hq_inertia]
  exact Nat.card_congr Subgroup.topEquiv.toEquiv

end Ideal
end FrattiniTotalRamification
end
