module

public import PaperLib.GroupTheory.Order.FrobeniusCount
public import PaperLib.GroupTheory.PowerGraph.Basic
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SpecificGroups.Quaternion

import PaperLib.GroupTheory.Order.TSolvable.BurnsidePGroup
import PaperLib.GroupTheory.SpecificGroups.Quaternion

/-!
# Intersection Power Graphs, Prime-Order Subgroup Counts, and Dominating Vertices

This module develops the theory of the intersection power graph `Group.intersectionPowerGraph G`
of a group `G`, generalized quaternion $2$-groups `Group.IsGeneralizedQuaternion G`, Frobenius
congruences and Burnside's theorem on the prime-order subgroup locus `Group.primeOrderSubgroups p G`
of a finite $p$-group, Bera's completeness characterization for `intersectionPowerGraph G`, and the
Cameron–Jafari classification of dominating vertices in `Group.powerGraph G`:

1. **Intersection power graph and subgroup compatibility**: defines `Group.intersectionPowerGraph G`
   (distinct elements `x, y : G` with `x = 1`, `y = 1`, or
   `Subgroup.zpowers x ⊓ Subgroup.zpowers y ≠ ⊥`), proves identity domination, spanning-subgraph
   inclusion `powerGraph G ≤ intersectionPowerGraph G`, connectedness, functorial isomorphism
   transport (`MulEquiv.intersectionPowerGraphIso`), and induced-subgraph embeddings from subgroups
   (`Subgroup.intersectionPowerGraphEmbedding`).
2. **Generalized quaternion groups**: defines `Group.IsGeneralizedQuaternion G` via isomorphism with
   `QuaternionGroup (2 ^ (m - 1))` for `2 ≤ m` (equivalently `QuaternionGroup (2 ^ k)` for `1 ≤ k`),
   and establishes finiteness, $2$-power cardinality $2^n$ (`3 ≤ n`), `IsPGroup 2 G`,
   non-cyclicity, and uniqueness of the element of order `2`.
3. **Prime-order subgroup counts and Burnside's theorem**: defines `Group.primeOrderSubgroups p G`,
   relates its cardinality to `Monoid.powSolSet p G` by
   `|S_p(G)| = 1 + (p - 1) * |primeOrderSubgroups p G|`, deduces from Frobenius's theorem that
   `|primeOrderSubgroups p G| ≡ 1 [MOD p]` (and hence equals `1` or is at least `p + 1 ≥ 3`) for
   nontrivial finite $p$-groups, and proves Burnside's unique-order-$p$-subgroup dichotomy.
4. **Bera's completeness theorem**: proves that for any finite group `G`,
   `intersectionPowerGraph G = ⊤` if and only if `G` is cyclic of trivial or prime-power order or
   `G` is a generalized quaternion group.
5. **Cameron–Jafari dominating vertices**: defines `Group.IsPowerDominating G x` and proves the
   four-branch classification on finite groups (`x = 1`, `Subgroup.zpowers x = ⊤`, cyclic of
   prime-power order, or generalized quaternion with `orderOf x = 2`), together with concrete
   separating and branch-overlap witnesses on `QuaternionGroup 2` and `Multiplicative (ZMod 4)`.

## Main declarations

- `Group.intersectionPowerGraph`, `Group.intersectionPowerGraph_adj`,
  `Group.intersectionPowerGraph_adj_one_left`, `Group.intersectionPowerGraph_adj_one_right`,
  `Group.powerGraph_le_intersectionPowerGraph`, `Group.connected_intersectionPowerGraph`,
  `MulEquiv.intersectionPowerGraphIso`, `Subgroup.intersectionPowerGraphEmbedding`,
  `Subgroup.intersectionPowerGraph_adj_iff`.
- `Group.IsGeneralizedQuaternion`, `Group.isGeneralizedQuaternion_iff`,
  `Group.isGeneralizedQuaternion_iff_exists_pos`, `MulEquiv.isGeneralizedQuaternion_iff`,
  `Group.IsGeneralizedQuaternion.finite`, `Group.IsGeneralizedQuaternion.natCard_eq_two_pow`,
  `Group.IsGeneralizedQuaternion.isPGroup_two`, `Group.IsGeneralizedQuaternion.not_isCyclic`,
  `Group.IsGeneralizedQuaternion.existsUnique_orderOf_eq_two`,
  `Group.isGeneralizedQuaternion_quaternionGroup_two_pow`.
- `Group.primeOrderSubgroups`, `Group.mem_primeOrderSubgroups_iff`,
  `Group.natCard_powSolSet_prime_eq`,
  `Group.natCard_primeOrderSubgroups_eq_zero_of_subsingleton`,
  `Group.natCard_primeOrderSubgroups_modEq_one_of_isPGroup`,
  `Group.natCard_primeOrderSubgroups_eq_one_or_add_one_le`,
  `Group.natCard_primeOrderSubgroups_eq_one_or_three_le`,
  `Group.isCyclic_of_isPGroup_of_natCard_primeOrderSubgroups_le_one`,
  `Group.isCyclic_or_isGeneralizedQuaternion_of_isPGroup`,
  `Group.add_one_le_natCard_primeOrderSubgroups_of_not_isCyclic`,
  `Group.three_le_natCard_primeOrderSubgroups_of_not_isCyclic`.
- `Group.intersectionPowerGraph_eq_top_of_isGeneralizedQuaternion`,
  `Group.intersectionPowerGraph_eq_top_iff`,
  `Group.intersectionPowerGraph_eq_top_iff_of_nontrivial`.
- `Group.IsPowerDominating`, `Group.isPowerDominating_iff`, `MulEquiv.isPowerDominating_iff`,
  `Group.isPowerDominating_iff_classification`.
- `Group.isGeneralizedQuaternion_quaternionGroup_two`,
  `Group.intersectionPowerGraph_quaternionGroup_two_eq_top`,
  `Group.powerGraph_quaternionGroup_two_ne_top`,
  `Group.powerGraph_lt_intersectionPowerGraph_quaternionGroup_two`,
  `Group.natCard_primeOrderSubgroups_quaternionGroup_two`,
  `Group.isPowerDominating_zmod_four`, `Group.isPowerDominating_two_zmod_four`,
  `Group.isPowerDominating_a_two_quaternionGroup_two`,
  `Group.not_isPowerDominating_xa_zero_quaternionGroup_two`.

## References

* Sudip Bera, Peter J. Cameron, *On the difference of the intersection power graph and the power
  graph of a finite group*, arXiv:2509.03919 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Group

/-! ### 1. Intersection Power Graph and Basic Properties -/

section IntersectionPowerGraph

variable {G : Type*} [Group G]

variable (G) in
/-- The intersection power graph $\mathcal{G}_I(G)$ of a group `G`: two elements `x, y : G` are
adjacent if and only if `x ≠ y` and either `x = 1`, `y = 1`, or their generated cyclic subgroups
intersect nontrivially (`Subgroup.zpowers x ⊓ Subgroup.zpowers y ≠ ⊥`). -/
def intersectionPowerGraph : SimpleGraph G where
  Adj x y := x ≠ y ∧ (x = 1 ∨ y = 1 ∨ Subgroup.zpowers x ⊓ Subgroup.zpowers y ≠ ⊥)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by
    rcases h.2 with hx | hy | hinf
    · exact Or.inr (Or.inl hx)
    · exact Or.inl hy
    · exact Or.inr (Or.inr (by rwa [inf_comm]))⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

variable (G) in
/-- Definitional expansion of `Group.intersectionPowerGraph`. -/
lemma intersectionPowerGraph_def :
    intersectionPowerGraph G =
      { Adj := fun x y ↦ x ≠ y ∧ (x = 1 ∨ y = 1 ∨ Subgroup.zpowers x ⊓ Subgroup.zpowers y ≠ ⊥)
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by
          rcases h.2 with hx | hy | hinf
          · exact Or.inr (Or.inl hx)
          · exact Or.inl hy
          · exact Or.inr (Or.inr (by rwa [inf_comm]))⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

@[simp, grind =]
theorem intersectionPowerGraph_adj {x y : G} :
    (intersectionPowerGraph G).Adj x y ↔
      x ≠ y ∧ (x = 1 ∨ y = 1 ∨ Subgroup.zpowers x ⊓ Subgroup.zpowers y ≠ ⊥) :=
  Iff.rfl

/-- In `Group.intersectionPowerGraph G`, `1` is adjacent to `x` if and only if `x ≠ 1`. -/
theorem intersectionPowerGraph_adj_one_left {x : G} :
    (intersectionPowerGraph G).Adj 1 x ↔ x ≠ 1 := by
  simp [ne_comm]

/-- In `Group.intersectionPowerGraph G`, `x` is adjacent to `1` if and only if `x ≠ 1`. -/
theorem intersectionPowerGraph_adj_one_right {x : G} :
    (intersectionPowerGraph G).Adj x 1 ↔ x ≠ 1 := by
  simp

variable (G) in
/-- The power graph `Group.powerGraph G` is a spanning subgraph of
`Group.intersectionPowerGraph G`. -/
theorem powerGraph_le_intersectionPowerGraph : powerGraph G ≤ intersectionPowerGraph G := by
  intro x y h
  refine ⟨h.1, ?_⟩
  by_cases hx : x = 1
  · exact Or.inl hx
  · by_cases hy : y = 1
    · exact Or.inr (Or.inl hy)
    · refine Or.inr (Or.inr fun hbot ↦ ?_)
      rcases h.2 with hxy | hyx
      · have hmem : x ∈ (⊥ : Subgroup G) := hbot ▸ ⟨Subgroup.mem_zpowers x, hxy⟩
        exact hx (Subgroup.mem_bot.mp hmem)
      · have hmem : y ∈ (⊥ : Subgroup G) := hbot ▸ ⟨hyx, Subgroup.mem_zpowers y⟩
        exact hy (Subgroup.mem_bot.mp hmem)

variable (G) in
/-- The intersection power graph of any group `G` is connected. -/
theorem connected_intersectionPowerGraph : (intersectionPowerGraph G).Connected :=
  (connected_powerGraph G).mono (powerGraph_le_intersectionPowerGraph G)

end IntersectionPowerGraph

end Group

/-! ### Functorial Isomorphisms and Subgroup Induced Embeddings -/

namespace MulEquiv

section IntersectionGraphIso

variable {G H K : Type*} [Group G] [Group H] [Group K]

private lemma zpowers_inf_ne_bot_map_iff (e : G ≃* H) {x y : G} :
    Subgroup.zpowers (e x) ⊓ Subgroup.zpowers (e y) ≠ ⊥ ↔
      Subgroup.zpowers x ⊓ Subgroup.zpowers y ≠ ⊥ := by
  simp only [ne_eq, Subgroup.eq_bot_iff_forall, not_forall, Subgroup.mem_inf,
    Subgroup.mem_zpowers_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨w, ⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hw1⟩
    refine ⟨e.symm w, ⟨⟨a, e.injective ?_⟩, ⟨b, e.injective ?_⟩⟩, fun h1 ↦ hw1 ?_⟩
    · simpa [map_zpow] using ha
    · simpa [map_zpow] using hb
    · simpa using congrArg e h1
  · rintro ⟨z, ⟨⟨a, rfl⟩, ⟨b, hzb⟩⟩, hz1⟩
    refine ⟨e (x ^ a), ⟨⟨a, by simp [map_zpow]⟩, ⟨b, ?_⟩⟩, ?_⟩
    · simpa [map_zpow] using congrArg e hzb
    · exact fun h1 ↦ hz1 (e.injective (by simpa using h1))

/-- A group isomorphism `e : G ≃* H` induces a graph isomorphism between
`Group.intersectionPowerGraph G` and `Group.intersectionPowerGraph H`. -/
def intersectionPowerGraphIso (e : G ≃* H) :
    Group.intersectionPowerGraph G ≃g Group.intersectionPowerGraph H where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro x y
    simp only [toEquiv_eq_coe, EquivLike.coe_coe, Group.intersectionPowerGraph_adj,
      ne_eq, e.injective.eq_iff, map_eq_one_iff e e.injective]
    exact and_congr_right fun _ ↦ or_congr_right (or_congr_right (zpowers_inf_ne_bot_map_iff e))

/-- Definitional expansion of `MulEquiv.intersectionPowerGraphIso` on vertices. -/
lemma intersectionPowerGraphIso_def (e : G ≃* H) :
    (e.intersectionPowerGraphIso : G → H) = e := rfl

@[simp, grind =]
theorem intersectionPowerGraphIso_apply (e : G ≃* H) (x : G) :
    e.intersectionPowerGraphIso x = e x := rfl

@[simp, grind =]
theorem intersectionPowerGraphIso_symm_apply (e : G ≃* H) (y : H) :
    e.intersectionPowerGraphIso.symm y = e.symm y := rfl

@[simp]
theorem intersectionPowerGraphIso_refl :
    (MulEquiv.refl G).intersectionPowerGraphIso = SimpleGraph.Iso.refl := rfl

@[simp]
theorem intersectionPowerGraphIso_symm (e : G ≃* H) :
    e.symm.intersectionPowerGraphIso = e.intersectionPowerGraphIso.symm := rfl

@[simp]
theorem intersectionPowerGraphIso_trans (e₁ : G ≃* H) (e₂ : H ≃* K) :
    (e₁.trans e₂).intersectionPowerGraphIso =
      e₁.intersectionPowerGraphIso.trans e₂.intersectionPowerGraphIso := rfl

end IntersectionGraphIso

end MulEquiv

namespace Subgroup

section IntersectionGraphEmbedding

variable {G : Type*} [Group G]

/-- Adjacency in `Group.intersectionPowerGraph H` on a subgroup `H ≤ G` coincides with adjacency
of the underlying elements in `Group.intersectionPowerGraph G`. -/
theorem intersectionPowerGraph_adj_iff (H : Subgroup G) {a b : H} :
    (Group.intersectionPowerGraph H).Adj a b ↔
      (Group.intersectionPowerGraph G).Adj a.val b.val := by
  simp only [Group.intersectionPowerGraph_adj, ne_eq, Subtype.ext_iff, OneMemClass.coe_one,
    Subgroup.eq_bot_iff_forall, not_forall, Subgroup.mem_inf, Subgroup.mem_zpowers_iff]
  refine and_congr_right fun _ ↦ or_congr_right (or_congr_right ⟨?_, ?_⟩)
  · rintro ⟨w, ⟨⟨k, hk⟩, ⟨m, hm⟩⟩, hw1⟩
    exact ⟨w.val, ⟨⟨k, by simpa using hk⟩, ⟨m, by simpa using hm⟩⟩, hw1⟩
  · rintro ⟨g, ⟨⟨k, rfl⟩, ⟨m, hgm⟩⟩, hg1⟩
    exact ⟨⟨a.val ^ k, H.zpow_mem a.property k⟩, ⟨⟨k, by simp⟩, ⟨m, by simpa using hgm⟩⟩, hg1⟩

/-- Subgroup inclusion `H ↪ G` defines an induced-subgraph embedding from
`Group.intersectionPowerGraph H` into `Group.intersectionPowerGraph G`. -/
def intersectionPowerGraphEmbedding (H : Subgroup G) :
    Group.intersectionPowerGraph H ↪g Group.intersectionPowerGraph G where
  toEmbedding := Function.Embedding.subtype _
  map_rel_iff' := (H.intersectionPowerGraph_adj_iff).symm

/-- Definitional expansion of `Subgroup.intersectionPowerGraphEmbedding` on vertices. -/
lemma intersectionPowerGraphEmbedding_def (H : Subgroup G) :
    (H.intersectionPowerGraphEmbedding : H → G) = Subtype.val := rfl

@[simp, grind =]
theorem intersectionPowerGraphEmbedding_apply (H : Subgroup G) (a : H) :
    H.intersectionPowerGraphEmbedding a = (a : G) := rfl

end IntersectionGraphEmbedding

end Subgroup

/-! ### 2. Generalized Quaternion Groups -/

namespace Group

section GeneralizedQuaternion

/-- A group `G` is a *generalized quaternion group* if `G` is isomorphic to
`QuaternionGroup (2 ^ (m - 1))` for some `m ≥ 2` (so `Nat.card G = 2 ^ (m + 1) ≥ 8`). -/
def IsGeneralizedQuaternion (G : Type*) [Group G] : Prop :=
  ∃ m : ℕ, 2 ≤ m ∧ Nonempty (G ≃* QuaternionGroup (2 ^ (m - 1)))

/-- Definitional expansion of `Group.IsGeneralizedQuaternion`. -/
lemma isGeneralizedQuaternion_def (G : Type*) [Group G] :
    IsGeneralizedQuaternion G ↔
      ∃ m : ℕ, 2 ≤ m ∧ Nonempty (G ≃* QuaternionGroup (2 ^ (m - 1))) :=
  Iff.rfl

@[simp, grind =]
theorem isGeneralizedQuaternion_iff {G : Type*} [Group G] :
    IsGeneralizedQuaternion G ↔
      ∃ m : ℕ, 2 ≤ m ∧ Nonempty (G ≃* QuaternionGroup (2 ^ (m - 1))) :=
  Iff.rfl

/-- Equivalent positive-exponent parameterization: `G` is generalized quaternion if and only if
`G ≃* QuaternionGroup (2 ^ k)` for some `k ≥ 1`. -/
theorem isGeneralizedQuaternion_iff_exists_pos {G : Type*} [Group G] :
    IsGeneralizedQuaternion G ↔
      ∃ k : ℕ, 1 ≤ k ∧ Nonempty (G ≃* QuaternionGroup (2 ^ k)) := by
  rw [isGeneralizedQuaternion_iff]
  refine ⟨fun ⟨m, hm, he⟩ ↦ ⟨m - 1, by omega, he⟩,
    fun ⟨k, hk, he⟩ ↦ ⟨k + 1, by omega, by simpa using he⟩⟩

/-- Every generalized quaternion group is finite. -/
theorem IsGeneralizedQuaternion.finite {G : Type*} [Group G] (hG : IsGeneralizedQuaternion G) :
    Finite G := by
  obtain ⟨k, _, ⟨e⟩⟩ := isGeneralizedQuaternion_iff_exists_pos.mp hG
  have : NeZero (2 ^ k) := ⟨by positivity⟩
  exact Finite.of_equiv _ e.symm.toEquiv

/-- Every generalized quaternion group has cardinality $2^n$ for some $n \ge 3$. -/
theorem IsGeneralizedQuaternion.natCard_eq_two_pow {G : Type*} [Group G]
    (hG : IsGeneralizedQuaternion G) :
    ∃ n : ℕ, 3 ≤ n ∧ Nat.card G = 2 ^ n := by
  obtain ⟨k, hk, ⟨e⟩⟩ := isGeneralizedQuaternion_iff_exists_pos.mp hG
  refine ⟨k + 2, by omega, ?_⟩
  rw [Nat.card_congr e.toEquiv, QuaternionGroup.nat_card_two_pow k]

/-- Every generalized quaternion group is a $2$-group (`IsPGroup 2 G`). -/
theorem IsGeneralizedQuaternion.isPGroup_two {G : Type*} [Group G]
    (hG : IsGeneralizedQuaternion G) :
    IsPGroup 2 G := by
  obtain ⟨n, _, hcard⟩ := hG.natCard_eq_two_pow
  exact IsPGroup.of_card hcard

/-- No generalized quaternion group is cyclic. -/
theorem IsGeneralizedQuaternion.not_isCyclic {G : Type*} [Group G]
    (hG : IsGeneralizedQuaternion G) :
    ¬ IsCyclic G := by
  obtain ⟨k, hk, ⟨e⟩⟩ := isGeneralizedQuaternion_iff_exists_pos.mp hG
  intro hcyc
  have hcycQ : IsCyclic (QuaternionGroup (2 ^ k)) := isCyclic_of_surjective e e.surjective
  have heq : 2 ^ k = 1 := QuaternionGroup.isCyclic_iff.mp hcycQ
  have hge : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  omega

/-- Every generalized quaternion group possesses a unique element of order `2`. -/
theorem IsGeneralizedQuaternion.existsUnique_orderOf_eq_two {G : Type*} [Group G]
    (hG : IsGeneralizedQuaternion G) :
    ∃! x : G, orderOf x = 2 := by
  obtain ⟨k, _, ⟨e⟩⟩ := isGeneralizedQuaternion_iff_exists_pos.mp hG
  obtain ⟨z, hz, huniq⟩ := QuaternionGroup.existsUnique_orderOf_eq_two (n := 2 ^ k) (by positivity)
  refine ⟨e.symm z, ?_, fun y hy ↦ ?_⟩
  · dsimp only
    rwa [MulEquiv.orderOf_eq]
  · dsimp only at hy
    apply e.injective
    rw [e.apply_symm_apply]
    exact huniq (e y) (by dsimp only; rwa [MulEquiv.orderOf_eq])

/-- For every `k ≥ 1`, `QuaternionGroup (2 ^ k)` is a generalized quaternion group. -/
theorem isGeneralizedQuaternion_quaternionGroup_two_pow {k : ℕ} (hk : 1 ≤ k) :
    IsGeneralizedQuaternion (QuaternionGroup (2 ^ k)) :=
  isGeneralizedQuaternion_iff_exists_pos.mpr ⟨k, hk, ⟨MulEquiv.refl _⟩⟩

end GeneralizedQuaternion

end Group

namespace MulEquiv

/-- Being a generalized quaternion group is preserved and reflected by group isomorphisms. -/
theorem isGeneralizedQuaternion_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Group.IsGeneralizedQuaternion G ↔ Group.IsGeneralizedQuaternion H := by
  simp only [Group.isGeneralizedQuaternion_iff]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨f⟩ ↦ ⟨e.symm.trans f⟩, fun ⟨f⟩ ↦ ⟨e.trans f⟩⟩

end MulEquiv

namespace Group

/-! ### 3. Prime-Order Subgroup Counts and Burnside's Dichotomy -/

section PrimeOrderSubgroups

/-- The set of subgroups of `G` having cardinality `p` (for prime `p`, the subgroups of
order `p`). -/
def primeOrderSubgroups (p : ℕ) (G : Type*) [Group G] : Set (Subgroup G) :=
  {H : Subgroup G | Nat.card H = p}

/-- Definitional expansion of `Group.primeOrderSubgroups`. -/
lemma primeOrderSubgroups_def (p : ℕ) (G : Type*) [Group G] :
    primeOrderSubgroups p G = {H : Subgroup G | Nat.card H = p} := rfl

variable {G : Type*} [Group G]

@[simp, grind =]
theorem mem_primeOrderSubgroups_iff {p : ℕ} {H : Subgroup G} :
    H ∈ primeOrderSubgroups p G ↔ Nat.card H = p :=
  Iff.rfl

private lemma orderOf_eq_prime_and_zpowers_eq_iff {p : ℕ} (hp : p.Prime)
    {H : Subgroup G} (hH : Nat.card H = p) {x : G} :
    (orderOf x = p ∧ Subgroup.zpowers x = H) ↔ x ∈ H ∧ x ≠ 1 := by
  refine ⟨fun ⟨hord, hz⟩ ↦ ⟨hz ▸ Subgroup.mem_zpowers x, fun hx1 ↦ ?_⟩, fun ⟨hxH, hx1⟩ ↦ ?_⟩
  · rw [hx1, orderOf_one] at hord
    exact hp.ne_one hord.symm
  · have : Finite H := Nat.finite_of_card_ne_zero (hH ▸ hp.ne_zero)
    have hdvd : orderOf x ∣ p := by
      rw [← hH, show x = ((⟨x, hxH⟩ : H) : G) from rfl, Subgroup.orderOf_coe]
      exact orderOf_dvd_natCard _
    have hne1 : orderOf x ≠ 1 := mt orderOf_eq_one_iff.mp hx1
    have hord : orderOf x = p := (hp.dvd_iff_eq hne1).mp hdvd |>.symm
    refine ⟨hord, Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hxH) ?_⟩
    rw [Nat.card_zpowers, hord, hH]

/-- For any finite group `G` and prime `p`, the cardinality of the $p$-th power-solution locus
`Monoid.powSolSet p G = {x : G | x ^ p = 1}` satisfies
`|S_p(G)| = 1 + (p - 1) * |primeOrderSubgroups p G|`. -/
theorem natCard_powSolSet_prime_eq [Finite G] {p : ℕ} (hp : p.Prime) :
    Nat.card (Monoid.powSolSet p G) = 1 + (p - 1) * Nat.card (primeOrderSubgroups p G) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have : Finite (Subgroup G) := Finite.of_injective _ SetLike.coe_injective
  have : Fintype (Subgroup G) := Fintype.ofFinite (Subgroup G)
  rw [Monoid.natCard_powSolSet_eq_sum_divisors hp.ne_zero, hp.divisors,
    Finset.sum_pair hp.ne_one.symm, Monoid.orderSlice_one]
  have h1 : Nat.card ({(1 : G)} : Set G) = 1 := by simp
  rw [h1]
  congr 1
  let Ω : Finset G := Finset.univ.filter fun x : G ↦ orderOf x = p
  let S : Finset (Subgroup G) := Finset.univ.filter fun H : Subgroup G ↦ Nat.card H = p
  have hΩ_card : Nat.card (Monoid.orderSlice p G) = Ω.card := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card (Monoid.orderSlice p G)]
    congr 1; ext; simp [Ω]
  have hS_card : Nat.card (primeOrderSubgroups p G) = S.card := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card (primeOrderSubgroups p G)]
    congr 1; ext; simp [S]
  have hmaps : ∀ x ∈ Ω, Subgroup.zpowers x ∈ S := fun x hx ↦ by
    have hx_ord : orderOf x = p := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Nat.card_zpowers, hx_ord]⟩
  have hfib : ∀ H ∈ S, (Ω.filter fun x ↦ Subgroup.zpowers x = H).card = p - 1 := fun H hH ↦ by
    have hH_card : Nat.card H = p := (Finset.mem_filter.mp hH).2
    have heq : (Ω.filter fun x ↦ Subgroup.zpowers x = H) =
        (Finset.univ.filter fun x : G ↦ x ∈ H).erase 1 := by
      ext x
      simp only [Ω, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
      rw [orderOf_eq_prime_and_zpowers_eq_iff hp hH_card, and_comm]
    have hH_fin : (Finset.univ.filter fun x : G ↦ x ∈ H).card = p := by
      rw [← hH_card, Nat.card_eq_fintype_card, ← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun x ↦ ⟨x.val, (Finset.mem_filter.mp x.property).2⟩
          invFun := fun x ↦ ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, one_mem H⟩),
      hH_fin]
  rw [hΩ_card, hS_card, Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_congr rfl hfib,
    Finset.sum_const, smul_eq_mul, mul_comm]

/-- In a trivial group (`Subsingleton G`), there are `0` subgroups of prime order `p`. -/
theorem natCard_primeOrderSubgroups_eq_zero_of_subsingleton [Subsingleton G] {p : ℕ}
    (hp : p.Prime) :
    Nat.card (primeOrderSubgroups p G) = 0 := by
  have hemp : IsEmpty (primeOrderSubgroups p G) := ⟨fun ⟨H, hH⟩ ↦ by
    have h1 : Nat.card H = 1 := Nat.card_unique
    exact hp.ne_one (hH.symm.trans h1)⟩
  exact @Nat.card_of_isEmpty _ hemp

/-- For any nontrivial finite $p$-group `G` (`p` prime), the number of subgroups of `G` of order `p`
is congruent to `1` modulo `p`. -/
theorem natCard_primeOrderSubgroups_modEq_one_of_isPGroup [Finite G] [Nontrivial G] {p : ℕ}
    (hp : p.Prime) (hG : IsPGroup p G) :
    Nat.card (primeOrderSubgroups p G) ≡ 1 [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, hcard⟩ := hG.exists_card_eq
  have hm_ne : m ≠ 0 := by
    intro hm0
    have hgt1 : 1 < Nat.card G := Finite.one_lt_card
    rw [hcard, hm0, pow_zero] at hgt1
    omega
  have hp_dvd_card : p ∣ Nat.card G := hcard ▸ dvd_pow_self p hm_ne
  have hp_dvd_sol : p ∣ 1 + (p - 1) * Nat.card (primeOrderSubgroups p G) := by
    rw [← natCard_powSolSet_prime_eq (G := G) hp]
    exact dvd_natCard_powSolSet hp_dvd_card
  set k := Nat.card (primeOrderSubgroups p G)
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    rw [hk_eq, mul_zero, add_zero] at hp_dvd_sol
    exact hp.not_dvd_one hp_dvd_sol
  have hsum : (1 + (p - 1) * k) + (k - 1) = p * k := by
    have hp1 : 1 ≤ p := hp.pos
    calc (1 + (p - 1) * k) + (k - 1)
        = (p - 1) * k + 1 * k := by omega
      _ = (p - 1 + 1) * k := (add_mul (p - 1) 1 k).symm
      _ = p * k := by rw [Nat.sub_add_cancel hp1]
  have hp_dvd_sub : p ∣ k - 1 :=
    (Nat.dvd_add_right hp_dvd_sol).mp (hsum ▸ dvd_mul_right p k)
  exact (Nat.modEq_iff_dvd' hk_pos).mpr hp_dvd_sub |>.symm

/-- **Bera–Dey prime-order subgroup count** (sharp form): in any nontrivial finite $p$-group `G`
(`p` prime), the number of subgroups of order `p` is either `1` or at least `p + 1`. -/
theorem natCard_primeOrderSubgroups_eq_one_or_add_one_le [Finite G] [Nontrivial G] {p : ℕ}
    (hp : p.Prime) (hG : IsPGroup p G) :
    Nat.card (primeOrderSubgroups p G) = 1 ∨ p + 1 ≤ Nat.card (primeOrderSubgroups p G) := by
  have hmod := natCard_primeOrderSubgroups_modEq_one_of_isPGroup hp hG
  set k := Nat.card (primeOrderSubgroups p G)
  rcases eq_or_lt_of_le (Nat.zero_le k) with hk0 | hk_pos
  · exfalso
    rw [← hk0] at hmod
    have hdvd : p ∣ 1 - 0 := (Nat.modEq_iff_dvd' (by omega)).mp hmod
    exact hp.not_dvd_one hdvd
  · obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hk_pos).mp hmod.symm
    rcases eq_or_lt_of_le (Nat.zero_le q) with rfl | hq_pos
    · left; omega
    · right
      have : p ≤ p * q := Nat.le_mul_of_pos_right p hq_pos
      omega

/-- **Bera–Dey Lemma 3.10**: in any nontrivial finite $p$-group `G` (`p` prime), the number of
subgroups of order `p` is either `1` or at least `3`. -/
theorem natCard_primeOrderSubgroups_eq_one_or_three_le [Finite G] [Nontrivial G] {p : ℕ}
    (hp : p.Prime) (hG : IsPGroup p G) :
    Nat.card (primeOrderSubgroups p G) = 1 ∨ 3 ≤ Nat.card (primeOrderSubgroups p G) := by
  rcases natCard_primeOrderSubgroups_eq_one_or_add_one_le hp hG with h1 | hge
  · exact Or.inl h1
  · have := hp.two_le
    exact Or.inr (by omega)

private lemma no_elemAbelian_sq_of_subsingleton_primeOrderSubgroups {p : ℕ} (hp : p.Prime)
    (hsub : Subsingleton (primeOrderSubgroups p G)) (H : Subgroup G) :
    ¬ Nonempty (H ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p)) := by
  rintro ⟨e⟩
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  let u₁ : Multiplicative (ZMod p) × Multiplicative (ZMod p) := (Multiplicative.ofAdd 1, 1)
  let u₂ : Multiplicative (ZMod p) × Multiplicative (ZMod p) := (1, Multiplicative.ofAdd 1)
  have hu₁_ord : orderOf u₁ = p := by
    refine orderOf_eq_prime ?_ ?_
    · ext
      · change Multiplicative.ofAdd (p • (1 : ZMod p)) = 1; simp
      · simp [u₁]
    · intro h
      have h1 : (1 : ZMod p) = 0 := Multiplicative.ofAdd.injective (congrArg Prod.fst h)
      exact one_ne_zero h1
  have hu₂_ord : orderOf u₂ = p := by
    refine orderOf_eq_prime ?_ ?_
    · ext
      · simp [u₂]
      · change Multiplicative.ofAdd (p • (1 : ZMod p)) = 1; simp
    · intro h
      have h1 : (1 : ZMod p) = 0 := Multiplicative.ofAdd.injective (congrArg Prod.snd h)
      exact one_ne_zero h1
  let x₁ : G := (e.symm u₁ : H)
  let x₂ : G := (e.symm u₂ : H)
  have hx₁_ord : orderOf x₁ = p := by
    rw [Subgroup.orderOf_coe, MulEquiv.orderOf_eq, hu₁_ord]
  have hx₂_ord : orderOf x₂ = p := by
    rw [Subgroup.orderOf_coe, MulEquiv.orderOf_eq, hu₂_ord]
  let K₁ : primeOrderSubgroups p G :=
    ⟨Subgroup.zpowers x₁, by rw [mem_primeOrderSubgroups_iff, Nat.card_zpowers, hx₁_ord]⟩
  let K₂ : primeOrderSubgroups p G :=
    ⟨Subgroup.zpowers x₂, by rw [mem_primeOrderSubgroups_iff, Nat.card_zpowers, hx₂_ord]⟩
  have hK_eq : Subgroup.zpowers x₁ = Subgroup.zpowers x₂ := congrArg Subtype.val (hsub.elim K₁ K₂)
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hK_eq ▸ Subgroup.mem_zpowers x₁)
  have hm_H : (e.symm u₂) ^ m = e.symm u₁ := Subtype.ext hm
  have hm_prod : u₂ ^ m = u₁ := by
    simpa [map_zpow] using congrArg e hm_H
  have hfst : (1 : Multiplicative (ZMod p)) = Multiplicative.ofAdd 1 := by
    simpa [u₁, u₂] using congrArg Prod.fst hm_prod
  exact zero_ne_one (Multiplicative.ofAdd.injective hfst)

/-- **Burnside's Unique-Prime-Subgroup Theorem (odd-prime subsingleton form)**: a finite $p$-group
($p \neq 2$ prime) with at most one subgroup of order $p$ is cyclic. -/
theorem isCyclic_of_isPGroup_of_subsingleton_primeOrderSubgroups [Finite G] {p : ℕ}
    (hp : p.Prime) (hp_odd : p ≠ 2) (hG : IsPGroup p G)
    (hsub : Subsingleton (primeOrderSubgroups p G)) :
    IsCyclic G := by
  have : Fact p.Prime := ⟨hp⟩
  exact IsPGroup.isCyclic_of_odd_of_no_elemAbelian_sq hp_odd hG
    (no_elemAbelian_sq_of_subsingleton_primeOrderSubgroups hp hsub)

private lemma subsingleton_of_natCard_le_one {α : Type*} [Finite α] (h : Nat.card α ≤ 1) :
    Subsingleton α := by
  classical
  have : Fintype α := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card] at h
  exact Fintype.card_le_one_iff_subsingleton.mp h

/-- **Burnside's Unique-Prime-Subgroup Theorem (odd-prime cardinality form)**: if `G` is a finite
$p$-group ($p \neq 2$ prime) with `Nat.card (primeOrderSubgroups p G) ≤ 1`, then `G` is cyclic. -/
theorem isCyclic_of_isPGroup_of_natCard_primeOrderSubgroups_le_one [Finite G] {p : ℕ}
    (hp : p.Prime) (hp_odd : p ≠ 2) (hG : IsPGroup p G)
    (hle : Nat.card (primeOrderSubgroups p G) ≤ 1) :
    IsCyclic G := by
  have : Finite (Subgroup G) := Finite.of_injective _ SetLike.coe_injective
  exact isCyclic_of_isPGroup_of_subsingleton_primeOrderSubgroups hp hp_odd hG
    (subsingleton_of_natCard_le_one hle)

/-- **Burnside's Unique-Prime-Subgroup Theorem (subsingleton form)**: a finite $p$-group (`p` prime)
with at most one subgroup of order `p` is either cyclic or a generalized quaternion group. -/
theorem isCyclic_or_isGeneralizedQuaternion_of_subsingleton_primeOrderSubgroups [Finite G] {p : ℕ}
    (hp : p.Prime) (hG : IsPGroup p G) (hsub : Subsingleton (primeOrderSubgroups p G)) :
    IsCyclic G ∨ IsGeneralizedQuaternion G := by
  by_cases hp2 : p = 2
  · subst hp2
    rcases IsPGroup.isCyclic_or_quaternion_of_two_of_no_elemAbelian_sq hG
      (no_elemAbelian_sq_of_subsingleton_primeOrderSubgroups Nat.prime_two hsub) with hcyc | hquat
    · exact Or.inl hcyc
    · exact Or.inr (isGeneralizedQuaternion_iff_exists_pos.mpr hquat)
  · exact Or.inl (isCyclic_of_isPGroup_of_subsingleton_primeOrderSubgroups hp hp2 hG hsub)

/-- **Burnside's Unique-Prime-Subgroup Theorem (cardinality form)**: if `G` is a finite $p$-group
(`p` prime) with `Nat.card (primeOrderSubgroups p G) ≤ 1`, then `G` is either cyclic or a
generalized quaternion group. -/
theorem isCyclic_or_isGeneralizedQuaternion_of_isPGroup [Finite G] {p : ℕ} (hp : p.Prime)
    (hG : IsPGroup p G) (hle : Nat.card (primeOrderSubgroups p G) ≤ 1) :
    IsCyclic G ∨ IsGeneralizedQuaternion G := by
  have : Finite (Subgroup G) := Finite.of_injective _ SetLike.coe_injective
  exact isCyclic_or_isGeneralizedQuaternion_of_subsingleton_primeOrderSubgroups hp hG
    (subsingleton_of_natCard_le_one hle)

/-- Every finite $p$-group (`p` prime) that is neither cyclic nor a generalized quaternion group
has at least `p + 1` subgroups of order `p`. -/
theorem add_one_le_natCard_primeOrderSubgroups_of_not_isCyclic [Finite G] {p : ℕ} (hp : p.Prime)
    (hG : IsPGroup p G) (hnc : ¬ IsCyclic G) (hnq : ¬ IsGeneralizedQuaternion G) :
    p + 1 ≤ Nat.card (primeOrderSubgroups p G) := by
  have hnt : Nontrivial G := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    exact hnc isCyclic_of_subsingleton
  rcases natCard_primeOrderSubgroups_eq_one_or_add_one_le hp hG with h1 | hge
  · exfalso
    rcases isCyclic_or_isGeneralizedQuaternion_of_isPGroup hp hG h1.le with hcyc | hquat
    · exact hnc hcyc
    · exact hnq hquat
  · exact hge

/-- Every finite $p$-group (`p` prime) that is neither cyclic nor a generalized quaternion group
has at least `3` subgroups of order `p`. -/
theorem three_le_natCard_primeOrderSubgroups_of_not_isCyclic [Finite G] {p : ℕ} (hp : p.Prime)
    (hG : IsPGroup p G) (hnc : ¬ IsCyclic G) (hnq : ¬ IsGeneralizedQuaternion G) :
    3 ≤ Nat.card (primeOrderSubgroups p G) := by
  have hge := add_one_le_natCard_primeOrderSubgroups_of_not_isCyclic hp hG hnc hnq
  have := hp.two_le
  omega

end PrimeOrderSubgroups

/-! ### 4. Bera's Completeness Theorem for Intersection Power Graphs -/

section BeraCompleteness

variable {G : Type*} [Group G]

private lemma orderOf_dvd_of_mem_zpowers {u v : G} (h : u ∈ Subgroup.zpowers v) :
    orderOf u ∣ orderOf v := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp h
  rw [← orderOf_pow_natAbs]
  exact orderOf_pow_dvd k.natAbs

private lemma mem_zpowers_involution_of_isPGroup_two (hP2 : IsPGroup 2 G) {z : G}
    (hz_uniq : ∀ w : G, orderOf w = 2 → w = z) {x : G} (hx : x ≠ 1) :
    z ∈ Subgroup.zpowers x := by
  obtain ⟨k, hk⟩ := hP2 x
  obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hk)
  have ha_pos : 1 ≤ a := by
    by_contra ha0
    have : a = 0 := by omega
    rw [this, pow_zero] at ha
    exact hx (orderOf_eq_one_iff.mp ha)
  have hw_ord : orderOf (x ^ (2 ^ (a - 1))) = 2 := by
    rw [orderOf_pow' x (Nat.two_pow_pos (a - 1)).ne', ha,
      Nat.gcd_eq_right (Nat.pow_dvd_pow 2 (by omega : a - 1 ≤ a)),
      Nat.pow_div (by omega) (by decide), show a - (a - 1) = 1 by omega, pow_one]
  rw [← hz_uniq _ hw_ord]
  exact Subgroup.npow_mem_zpowers x _

/-- For any generalized quaternion group `G`, `Group.intersectionPowerGraph G` is complete. -/
theorem intersectionPowerGraph_eq_top_of_isGeneralizedQuaternion (hG : IsGeneralizedQuaternion G) :
    intersectionPowerGraph G = ⊤ := by
  obtain ⟨z, hz_ord, hz_uniq⟩ := hG.existsUnique_orderOf_eq_two
  have hz_ne1 : z ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hz_ord; omega
  have hP2 := hG.isPGroup_two
  ext x y
  simp only [intersectionPowerGraph_adj, SimpleGraph.top_adj, and_iff_left_iff_imp]
  intro _
  by_cases hx : x = 1
  · exact Or.inl hx
  · by_cases hy : y = 1
    · exact Or.inr (Or.inl hy)
    · refine Or.inr (Or.inr fun hbot ↦ hz_ne1 ?_)
      have hz_mem : z ∈ Subgroup.zpowers x ⊓ Subgroup.zpowers y :=
        ⟨mem_zpowers_involution_of_isPGroup_two hP2 (fun w hw ↦ hz_uniq w hw) hx,
          mem_zpowers_involution_of_isPGroup_two hP2 (fun w hw ↦ hz_uniq w hw) hy⟩
      rwa [hbot, Subgroup.mem_bot] at hz_mem

private lemma exists_two_primes_dvd_of_not_isPrimePow {n : ℕ} (hn : 1 < n)
    (hnp : ¬ IsPrimePow n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ n ∧ q ∣ n := by
  have hn0 : n ≠ 0 := by omega
  have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hpdvd : n.minFac ∣ n := Nat.minFac_dvd n
  set p := n.minFac
  set k := n.factorization p
  set m := n / p ^ k
  have hkpos : 0 < k := hp.factorization_pos_of_dvd hn0 hpdvd
  have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
  have hmul : p ^ k * m = n := Nat.mul_div_cancel' hpk_dvd
  have hm_ne_one : m ≠ 1 := by
    intro hm1
    apply hnp
    rw [isPrimePow_nat_iff]
    exact ⟨p, k, hp, hkpos, by simpa [hm1] using hmul⟩
  obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hm_ne_one
  have hq_ne_p : q ≠ p := by
    rintro rfl
    exact Nat.not_dvd_ordCompl hp hn0 hqdvd
  exact ⟨p, q, hp, hq, hq_ne_p.symm, hpdvd, hqdvd.trans (Nat.div_dvd_of_dvd hpk_dvd)⟩

/-- **Bera's Completeness Theorem**: for any finite group `G`, the intersection power graph
`Group.intersectionPowerGraph G` is complete if and only if either `G` is cyclic with `G` trivial
(`Subsingleton G`) or `Nat.card G` a prime power, or `G` is a generalized quaternion group. -/
theorem intersectionPowerGraph_eq_top_iff [Finite G] :
    intersectionPowerGraph G = ⊤ ↔
      (IsCyclic G ∧ (Subsingleton G ∨ IsPrimePow (Nat.card G))) ∨ IsGeneralizedQuaternion G := by
  refine ⟨fun htop ↦ ?_, ?_⟩
  · by_cases hsub : Subsingleton G
    · exact Or.inl ⟨isCyclic_of_subsingleton, Or.inl hsub⟩
    · have hnt : Nontrivial G := not_subsingleton_iff_nontrivial.mp hsub
      have hcard_gt1 : 1 < Nat.card G := Finite.one_lt_card
      have hpp : IsPrimePow (Nat.card G) := by
        by_contra hnp
        obtain ⟨p, q, hp, hq, hpq, hpdvd, hqdvd⟩ :=
          exists_two_primes_dvd_of_not_isPrimePow hcard_gt1 hnp
        have : Fact p.Prime := ⟨hp⟩
        have : Fact q.Prime := ⟨hq⟩
        obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) p hpdvd
        obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := G) q hqdvd
        have hx1 : x ≠ 1 := fun h ↦ hp.ne_one (by rw [h, orderOf_one] at hx; exact hx.symm)
        have hy1 : y ≠ 1 := fun h ↦ hq.ne_one (by rw [h, orderOf_one] at hy; exact hy.symm)
        have hxy : x ≠ y := fun h ↦ hpq (hx.symm.trans ((congrArg orderOf h).trans hy))
        have hadj : (intersectionPowerGraph G).Adj x y := by rw [htop]; exact hxy
        have hne_bot : Subgroup.zpowers x ⊓ Subgroup.zpowers y ≠ ⊥ :=
          (hadj.2.resolve_left hx1).resolve_left hy1
        have ⟨w, hw_mem, hw1⟩ : ∃ w ∈ Subgroup.zpowers x ⊓ Subgroup.zpowers y, w ≠ 1 := by
          by_contra hall
          push Not at hall
          exact hne_bot ((Subgroup.eq_bot_iff_forall _).mpr hall)
        have hdvd_p : orderOf w ∣ p := hx ▸ orderOf_dvd_of_mem_zpowers hw_mem.1
        have hdvd_q : orderOf w ∣ q := hy ▸ orderOf_dvd_of_mem_zpowers hw_mem.2
        have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
        have hdvd1 : orderOf w ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd_p hdvd_q
        exact hw1 (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hdvd1))
      obtain ⟨p, k, hp, _, hpk⟩ := (isPrimePow_nat_iff (Nat.card G)).mp hpp
      have hPG : IsPGroup p G := IsPGroup.of_card hpk.symm
      have hsub_pos : Subsingleton (primeOrderSubgroups p G) := ⟨fun ⟨H₁, hH₁⟩ ⟨H₂, hH₂⟩ ↦ by
        apply Subtype.ext
        by_contra hne
        have : Fact p.Prime := ⟨hp⟩
        have hcyc₁ : IsCyclic H₁ := isCyclic_of_prime_card hH₁
        have hcyc₂ : IsCyclic H₂ := isCyclic_of_prime_card hH₂
        obtain ⟨x, rfl⟩ := H₁.isCyclic_iff_exists_zpowers_eq.mp hcyc₁
        obtain ⟨y, rfl⟩ := H₂.isCyclic_iff_exists_zpowers_eq.mp hcyc₂
        have hx_ord : orderOf x = p := by rw [← Nat.card_zpowers]; exact hH₁
        have hy_ord : orderOf y = p := by rw [← Nat.card_zpowers]; exact hH₂
        have hx1 : x ≠ 1 := fun h ↦ hp.ne_one (by rw [h, orderOf_one] at hx_ord; exact hx_ord.symm)
        have hy1 : y ≠ 1 := fun h ↦ hp.ne_one (by rw [h, orderOf_one] at hy_ord; exact hy_ord.symm)
        have hxy : x ≠ y := fun h ↦ hne (congrArg Subgroup.zpowers h)
        have hadj : (intersectionPowerGraph G).Adj x y := by rw [htop]; exact hxy
        have hne_bot : Subgroup.zpowers x ⊓ Subgroup.zpowers y ≠ ⊥ :=
          (hadj.2.resolve_left hx1).resolve_left hy1
        have hdvd : Nat.card ↥(Subgroup.zpowers x ⊓ Subgroup.zpowers y) ∣ p := by
          rw [← hH₁]
          exact Subgroup.card_dvd_of_le inf_le_left
        rcases (Nat.dvd_prime hp).mp hdvd with h1 | hp_eq
        · exact hne_bot (Subgroup.card_eq_one.mp h1)
        · have heq₁ : Subgroup.zpowers x ⊓ Subgroup.zpowers y = Subgroup.zpowers x :=
            Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hH₁, hp_eq])
          have hle : Subgroup.zpowers x ≤ Subgroup.zpowers y := heq₁ ▸ inf_le_right
          exact hne (Subgroup.eq_of_le_of_card_ge hle (by rw [hH₂, hH₁]))⟩
      rcases isCyclic_or_isGeneralizedQuaternion_of_subsingleton_primeOrderSubgroups hp hPG
        hsub_pos with hcyc | hquat
      · exact Or.inl ⟨hcyc, Or.inr hpp⟩
      · exact Or.inr hquat
  · rintro (h | hquat)
    · exact top_unique ((powerGraph_eq_top_iff.mpr h).symm.le.trans
        (powerGraph_le_intersectionPowerGraph G))
    · exact intersectionPowerGraph_eq_top_of_isGeneralizedQuaternion hquat

/-- **Bera's Completeness Theorem (nontrivial form)**: for any finite nontrivial group `G`,
`Group.intersectionPowerGraph G` is complete if and only if `G` is cyclic of prime-power order or
`G` is a generalized quaternion group. -/
theorem intersectionPowerGraph_eq_top_iff_of_nontrivial [Finite G] [Nontrivial G] :
    intersectionPowerGraph G = ⊤ ↔
      (IsCyclic G ∧ IsPrimePow (Nat.card G)) ∨ IsGeneralizedQuaternion G := by
  have hnsub : ¬ Subsingleton G := not_subsingleton_iff_nontrivial.mpr ‹Nontrivial G›
  simp [intersectionPowerGraph_eq_top_iff, hnsub]

end BeraCompleteness

/-! ### 5. Cameron–Jafari Classification of Dominating Vertices in Power Graphs -/

section DominatingVertices

/-- An element `x : G` is a *dominating vertex* of `Group.powerGraph G` if `x` is adjacent in
`powerGraph G` to every element `y ≠ x`. -/
def IsPowerDominating (G : Type*) [Group G] (x : G) : Prop :=
  ∀ y : G, y ≠ x → (powerGraph G).Adj x y

/-- Definitional expansion of `Group.IsPowerDominating`. -/
lemma isPowerDominating_def (G : Type*) [Group G] (x : G) :
    IsPowerDominating G x ↔ ∀ y : G, y ≠ x → (powerGraph G).Adj x y :=
  Iff.rfl

@[simp, grind =]
theorem isPowerDominating_iff {G : Type*} [Group G] {x : G} :
    IsPowerDominating G x ↔ ∀ y : G, x ∈ Subgroup.zpowers y ∨ y ∈ Subgroup.zpowers x := by
  refine ⟨fun h y ↦ ?_, fun h y hy ↦ ⟨hy.symm, h y⟩⟩
  by_cases hy : y = x
  · exact Or.inl (hy ▸ Subgroup.mem_zpowers x)
  · exact (h y hy).2

end DominatingVertices

end Group

namespace MulEquiv

/-- Power-graph domination is preserved and reflected by group isomorphisms. -/
theorem isPowerDominating_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) {x : G} :
    Group.IsPowerDominating H (e x) ↔ Group.IsPowerDominating G x := by
  simp only [Group.isPowerDominating_iff]
  refine ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
  · rcases h (e y) with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact Or.inl ⟨k, e.injective (by simpa [map_zpow] using hk)⟩
    · exact Or.inr ⟨k, e.injective (by simpa [map_zpow] using hk)⟩
  · rcases h (e.symm y) with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact Or.inl ⟨k, by simpa [map_zpow] using congrArg e hk⟩
    · exact Or.inr ⟨k, by simpa [map_zpow] using congrArg e hk⟩

end MulEquiv

namespace Group

section CameronJafari

variable {G : Type*} [Group G]

private lemma exists_prime_pow_notMem_of_ne_top [Finite G] {K : Subgroup G} (hK : K ≠ ⊤) :
    ∃ p k : ℕ, p.Prime ∧ ∃ y : G, y ∉ K ∧ y ^ p ^ k = 1 := by
  by_contra hnone
  push Not at hnone
  have hn0 : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have hm0 : Nat.card K ≠ 0 := Nat.card_pos.ne'
  have hfac : (Nat.card G).factorization ≤ (Nat.card K).factorization := fun p ↦ by
    by_cases hp : p.Prime
    · have : Fact p.Prime := ⟨hp⟩
      let P : Sylow p G := Classical.arbitrary (Sylow p G)
      have hPK : (P : Subgroup G) ≤ K := fun y hy ↦ by
        obtain ⟨k, hk⟩ := P.isPGroup ⟨y, hy⟩
        have hy_pow : y ^ p ^ k = 1 := congrArg Subtype.val hk
        by_contra hyK
        exact hnone p k hp y hyK hy_pow
      have hdvd : p ^ (Nat.card G).factorization p ∣ Nat.card K := by
        rw [← P.card_eq_multiplicity]
        exact Subgroup.card_dvd_of_le hPK
      exact (hp.pow_dvd_iff_le_factorization hm0).mp hdvd
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have hdvd : Nat.card G ∣ Nat.card K := (Nat.factorization_le_iff_dvd hn0 hm0).mp hfac
  have heq : Nat.card K = Nat.card G := Nat.dvd_antisymm (Subgroup.card_subgroup_dvd_card K) hdvd
  exact hK (Subgroup.eq_top_of_card_eq K heq)

private lemma mem_zpowers_of_orderOf_dvd_of_isCyclic_local {C : Type*} [Group C] [Finite C]
    [IsCyclic C] {u v : C} (hdvd : orderOf u ∣ orderOf v) :
    u ∈ Subgroup.zpowers v := by
  classical
  have : Fintype C := Fintype.ofFinite C
  have hsub : (Subgroup.zpowers v : Set C).toFinset ⊆
      Finset.univ.filter (fun a : C ↦ a ^ orderOf v = 1) := fun a ha ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ a,
      orderOf_dvd_iff_pow_eq_one.mp (orderOf_dvd_of_mem_zpowers (Set.mem_toFinset.mp ha))⟩
  have hcard : (Finset.univ.filter (fun a : C ↦ a ^ orderOf v = 1)).card ≤
      (Subgroup.zpowers v : Set C).toFinset.card := by
    calc (Finset.univ.filter (fun a : C ↦ a ^ orderOf v = 1)).card ≤ orderOf v :=
          IsCyclic.card_pow_eq_one_le (orderOf_pos v)
      _ = Nat.card (Subgroup.zpowers v) := (Nat.card_zpowers v).symm
      _ = (Subgroup.zpowers v : Set C).toFinset.card := by
          rw [Nat.card_eq_fintype_card, Set.toFinset_card]
          exact Fintype.card_congr (Equiv.refl _)
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have hu : u ∈ Finset.univ.filter (fun a : C ↦ a ^ orderOf v = 1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ u, orderOf_dvd_iff_pow_eq_one.mp hdvd⟩
  rw [← heq, Set.mem_toFinset] at hu
  exact hu

private lemma orderOf_eq_two_of_isPowerDominating_quaternionGroup {n : ℕ} (hn2 : 2 ≤ n)
    {q : QuaternionGroup n} (hdom : IsPowerDominating (QuaternionGroup n) q) (hq1 : q ≠ 1) :
    orderOf q = 2 := by
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < 2 * n) := ⟨by omega⟩
  rcases q with i | i
  · have hd := isPowerDominating_iff.mp hdom
    let y : QuaternionGroup n := .xa 0
    have hy_not : y ∉ TauCeti.quaternionRotations n := TauCeti.xa_notMem_quaternionRotations 0
    have ha_mem : QuaternionGroup.a i ∈ TauCeti.quaternionRotations n :=
      TauCeti.a_mem_quaternionRotations i
    have hy_not_zp : y ∉ Subgroup.zpowers (QuaternionGroup.a i) :=
      fun hyz ↦ hy_not (Subgroup.zpowers_le.mpr ha_mem hyz)
    have ha_in_y : QuaternionGroup.a i ∈ Subgroup.zpowers y := (hd y).resolve_right hy_not_zp
    have hy_ord : orderOf y = 4 := by rw [QuaternionGroup.orderOf_xa]
    have hdvd4 : orderOf (QuaternionGroup.a i) ∣ 4 :=
      hy_ord ▸ orderOf_dvd_of_mem_zpowers ha_in_y
    have hpos : 0 < orderOf (QuaternionGroup.a i) :=
      orderOf_pos_iff.mpr (isOfFinOrder_of_finite _)
    have hne1 : orderOf (QuaternionGroup.a i) ≠ 1 := mt orderOf_eq_one_iff.mp hq1
    have hne4 : orderOf (QuaternionGroup.a i) ≠ 4 := fun h4 ↦ by
      have heq : Subgroup.zpowers (QuaternionGroup.a i) = Subgroup.zpowers y :=
        Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr ha_in_y)
          (by rw [Nat.card_zpowers, Nat.card_zpowers, h4, hy_ord])
      exact hy_not_zp (heq ▸ Subgroup.mem_zpowers y)
    have hle4 : orderOf (QuaternionGroup.a i) ≤ 4 := Nat.le_of_dvd (by decide) hdvd4
    have hd_cases : orderOf (QuaternionGroup.a i) = 2 ∨ orderOf (QuaternionGroup.a i) = 3 := by
      omega
    rcases hd_cases with hd2 | hd3
    · exact hd2
    · exfalso
      rw [hd3] at hdvd4
      exact absurd hdvd4 (by decide)
  · exfalso
    have hd := isPowerDominating_iff.mp hdom
    let y : QuaternionGroup n := .xa (i + 1)
    have hx_ord : orderOf (QuaternionGroup.xa i) = 4 := by rw [QuaternionGroup.orderOf_xa]
    have hy_ord : orderOf y = 4 := by rw [QuaternionGroup.orderOf_xa]
    have hy_in_x : y ∈ Subgroup.zpowers (QuaternionGroup.xa i) := by
      rcases hd y with hxy | hyx
      · have heq : Subgroup.zpowers (QuaternionGroup.xa i) = Subgroup.zpowers y :=
          Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hxy)
            (by rw [Nat.card_zpowers, Nat.card_zpowers, hx_ord, hy_ord])
        exact heq ▸ Subgroup.mem_zpowers y
      · exact hyx
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hy_in_x
    rw [← zpow_mod_orderOf, hx_ord] at hm
    have hm0 : 0 ≤ m % (4 : ℤ) := Int.emod_nonneg m (by norm_num)
    have hm4 : m % (4 : ℤ) < 4 := Int.emod_lt_of_pos m (by norm_num)
    have hcases : m % (4 : ℤ) = 0 ∨ m % (4 : ℤ) = 1 ∨ m % (4 : ℤ) = 2 ∨ m % (4 : ℤ) = 3 := by
      omega
    rcases hcases with h | h | h | h
    · rw [show m % ((4 : ℕ) : ℤ) = 0 from h, zpow_zero, QuaternionGroup.one_def] at hm
      nomatch hm
    · rw [show m % ((4 : ℕ) : ℤ) = 1 from h, zpow_one] at hm
      have h1 : (1 : ZMod (2 * n)) = 0 := by
        have := QuaternionGroup.xa.inj hm
        linear_combination -this
      exact one_ne_zero h1
    · rw [show m % ((4 : ℕ) : ℤ) = 2 from h] at hm
      change (QuaternionGroup.xa i) ^ (2 : ℕ) = y at hm
      rw [QuaternionGroup.xa_sq] at hm
      nomatch hm
    · rw [show m % ((4 : ℕ) : ℤ) = 3 from h] at hm
      change (QuaternionGroup.xa i) ^ (2 : ℕ) * QuaternionGroup.xa i = y at hm
      rw [QuaternionGroup.xa_sq, QuaternionGroup.a_mul_xa] at hm
      have hn1 : ((n + 1 : ℕ) : ZMod (2 * n)) = 0 := by
        have := QuaternionGroup.xa.inj hm
        push_cast
        linear_combination -this
      have hdvd : 2 * n ∣ n + 1 := (ZMod.natCast_eq_zero_iff _ _).mp hn1
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega

/-- **Cameron–Jafari Dominating-Vertex Classification Theorem**: for any finite group `G` and
`x : G`, `x` is a dominating vertex of `Group.powerGraph G` if and only if:
1. `x = 1`,
2. `Subgroup.zpowers x = ⊤` (`G` is cyclic and generated by `x`),
3. `G` is cyclic and `Nat.card G` is a prime power, or
4. `G` is a generalized quaternion group and `orderOf x = 2`. -/
theorem isPowerDominating_iff_classification [Finite G] (x : G) :
    IsPowerDominating G x ↔
      x = 1 ∨ Subgroup.zpowers x = ⊤ ∨
        (IsCyclic G ∧ IsPrimePow (Nat.card G)) ∨
        (IsGeneralizedQuaternion G ∧ orderOf x = 2) := by
  refine ⟨fun hdom ↦ ?_, fun h ↦ ?_⟩
  · by_cases hx1 : x = 1
    · exact Or.inl hx1
    · by_cases hxtop : Subgroup.zpowers x = ⊤
      · exact Or.inr (Or.inl hxtop)
      · refine Or.inr (Or.inr ?_)
        have hd := isPowerDominating_iff.mp hdom
        obtain ⟨p, k, hp, y, hy_not, hyp⟩ := exists_prime_pow_notMem_of_ne_top hxtop
        have hx_in_y : x ∈ Subgroup.zpowers y := (hd y).resolve_right hy_not
        have hx_dvd : orderOf x ∣ p ^ k :=
          (orderOf_dvd_of_mem_zpowers hx_in_y).trans (orderOf_dvd_of_pow_eq_one hyp)
        obtain ⟨r, _, hxr⟩ := (Nat.dvd_prime_pow hp).mp hx_dvd
        have hr_pos : 1 ≤ r := by
          by_contra hr0
          have : r = 0 := by omega
          rw [this, pow_zero] at hxr
          exact hx1 (orderOf_eq_one_iff.mp hxr)
        have hnt : Nontrivial G := ⟨⟨x, 1, hx1⟩⟩
        have hn_gt1 : 1 < Nat.card G := Finite.one_lt_card
        have hn0 : Nat.card G ≠ 0 := by omega
        have hordCompl : ordCompl[p] (Nat.card G) = 1 := by
          by_contra hne1
          obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hne1
          have hqp : q ≠ p := fun h ↦ by subst h; exact Nat.not_dvd_ordCompl hp hn0 hqdvd
          have hqG : q ∣ Nat.card G := hqdvd.trans (Nat.ordCompl_dvd (Nat.card G) p)
          have : Fact q.Prime := ⟨hq⟩
          obtain ⟨w, hw⟩ := exists_prime_orderOf_dvd_card' (G := G) q hqG
          rcases hd w with hxw | hwx
          · have h1 : p ∣ q :=
              (dvd_pow_self p (by omega : r ≠ 0)).trans (hxr ▸ hw ▸ orderOf_dvd_of_mem_zpowers hxw)
            exact hqp ((hq.dvd_iff_eq hp.ne_one).mp h1)
          · have h1 : q ∣ p ^ r := hw ▸ hxr ▸ orderOf_dvd_of_mem_zpowers hwx
            exact hqp ((hp.dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow h1)).symm
        set m := (Nat.card G).factorization p
        have hcard_pm : p ^ m = Nat.card G := by
          have := Nat.ordProj_mul_ordCompl_eq_self (Nat.card G) p
          rwa [hordCompl, mul_one] at this
        have hm_pos : 0 < m := by
          by_contra hm0
          have : m = 0 := by omega
          rw [this, pow_zero] at hcard_pm
          omega
        have hpp : IsPrimePow (Nat.card G) :=
          (isPrimePow_nat_iff (Nat.card G)).mpr ⟨p, m, hp, hm_pos, hcard_pm⟩
        by_cases hcyc : IsCyclic G
        · exact Or.inl ⟨hcyc, hpp⟩
        · right
          have hPG : IsPGroup p G := IsPGroup.of_card hcard_pm.symm
          let z₀ : G := x ^ (p ^ (r - 1))
          have hz₀_ord : orderOf z₀ = p := by
            rw [orderOf_pow' x (pow_pos hp.pos (r - 1)).ne', hxr,
              Nat.gcd_eq_right (Nat.pow_dvd_pow p (by omega : r - 1 ≤ r)),
              Nat.pow_div (by omega) hp.pos, show r - (r - 1) = 1 by omega, pow_one]
          have hz₀_mem : z₀ ∈ Subgroup.zpowers x := Subgroup.npow_mem_zpowers x _
          have hsub_pos : Subsingleton (primeOrderSubgroups p G) := by
            refine ⟨fun ⟨H₁, hH₁⟩ ⟨H₂, hH₂⟩ ↦ ?_⟩
            have h_eq : ∀ H : Subgroup G, Nat.card H = p → H = Subgroup.zpowers z₀ := by
              intro H hH
              have : Fact p.Prime := ⟨hp⟩
              obtain ⟨u, rfl⟩ := H.isCyclic_iff_exists_zpowers_eq.mp (isCyclic_of_prime_card hH)
              have hu_ord : orderOf u = p := by rw [← Nat.card_zpowers]; exact hH
              have hu_mem : u ∈ Subgroup.zpowers x := by
                by_contra hu_not
                have hx_in_u : x ∈ Subgroup.zpowers u := (hd u).resolve_right hu_not
                have hdvd_p : p ^ r ∣ p := hxr ▸ hu_ord ▸ orderOf_dvd_of_mem_zpowers hx_in_u
                have hr_le : r ≤ 1 := by
                  have hle := Nat.le_of_dvd hp.pos hdvd_p
                  by_contra hgt
                  have : p ^ 2 ≤ p ^ r := Nat.pow_le_pow_right hp.pos (by omega)
                  have := hp.two_le
                  nlinarith
                have hr1 : r = 1 := by omega
                have hx_ord_p : orderOf x = p := by rw [hxr, hr1, pow_one]
                have heq_xu : Subgroup.zpowers x = Subgroup.zpowers u :=
                  Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hx_in_u)
                    (by rw [Nat.card_zpowers, Nat.card_zpowers, hx_ord_p, hu_ord])
                exact hu_not (heq_xu.symm ▸ Subgroup.mem_zpowers u)
              have hu_sub : (⟨u, hu_mem⟩ : Subgroup.zpowers x) ∈
                  Subgroup.zpowers (⟨z₀, hz₀_mem⟩ : Subgroup.zpowers x) := by
                refine mem_zpowers_of_orderOf_dvd_of_isCyclic_local ?_
                rw [← Subgroup.orderOf_coe, ← Subgroup.orderOf_coe, hu_ord, hz₀_ord]
              obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp hu_sub
              have hu_z₀ : u ∈ Subgroup.zpowers z₀ :=
                ⟨t, by simpa using congrArg Subtype.val ht⟩
              exact Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hu_z₀)
                (by rw [hH, Nat.card_zpowers, hz₀_ord])
            exact Subtype.ext ((h_eq H₁ hH₁).trans (h_eq H₂ hH₂).symm)
          have hquat : IsGeneralizedQuaternion G :=
            (isCyclic_or_isGeneralizedQuaternion_of_subsingleton_primeOrderSubgroups hp hPG
              hsub_pos).resolve_left hcyc
          obtain ⟨k_q, hk_q, ⟨e⟩⟩ := isGeneralizedQuaternion_iff_exists_pos.mp hquat
          have hex_dom : IsPowerDominating (QuaternionGroup (2 ^ k_q)) (e x) :=
            (e.isPowerDominating_iff).mpr hdom
          have hex_ne1 : e x ≠ 1 := by rwa [ne_eq, map_eq_one_iff e e.injective]
          have h2le : 2 ≤ 2 ^ k_q := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ k_q := Nat.pow_le_pow_right (by norm_num) hk_q
          have hord2 : orderOf x = 2 := by
            rw [← e.orderOf_eq]
            exact orderOf_eq_two_of_isPowerDominating_quaternionGroup h2le hex_dom hex_ne1
          exact ⟨hquat, hord2⟩
  · rw [isPowerDominating_iff]
    rcases h with rfl | hxtop | ⟨hcyc, hpp⟩ | ⟨hquat, hx2⟩
    · exact fun y ↦ Or.inl (one_mem _)
    · exact fun y ↦ Or.inr (hxtop ▸ Subgroup.mem_top y)
    · have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp hpp.one_lt
      have htop : powerGraph G = ⊤ := powerGraph_eq_top_iff_of_nontrivial.mpr ⟨hcyc, hpp⟩
      intro y
      by_cases hyx : x = y
      · exact Or.inl (hyx ▸ Subgroup.mem_zpowers x)
      · have hadj : (powerGraph G).Adj x y := by rw [htop]; exact hyx
        exact hadj.2
    · obtain ⟨z, _, hz_uniq⟩ := hquat.existsUnique_orderOf_eq_two
      have hxz : x = z := hz_uniq x hx2
      intro y
      by_cases hy1 : y = 1
      · exact Or.inr (hy1 ▸ one_mem _)
      · left
        rw [hxz]
        exact mem_zpowers_involution_of_isPGroup_two hquat.isPGroup_two
          (fun w hw ↦ hz_uniq w hw) hy1

end CameronJafari

/-! ### 6. Concrete Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- The quaternion group `QuaternionGroup 2` ($Q_8$ of order $8$) is a generalized quaternion
group. -/
theorem isGeneralizedQuaternion_quaternionGroup_two :
    IsGeneralizedQuaternion (QuaternionGroup 2) :=
  isGeneralizedQuaternion_quaternionGroup_two_pow (k := 1) le_rfl

/-- On `QuaternionGroup 2`, the intersection power graph is complete. -/
theorem intersectionPowerGraph_quaternionGroup_two_eq_top :
    intersectionPowerGraph (QuaternionGroup 2) = ⊤ :=
  intersectionPowerGraph_eq_top_of_isGeneralizedQuaternion
    isGeneralizedQuaternion_quaternionGroup_two

/-- On `QuaternionGroup 2`, the power graph is not complete. -/
theorem powerGraph_quaternionGroup_two_ne_top :
    powerGraph (QuaternionGroup 2) ≠ ⊤ := by
  intro htop
  have hcyc : IsCyclic (QuaternionGroup 2) :=
    (powerGraph_eq_top_iff.mp htop).1
  exact isGeneralizedQuaternion_quaternionGroup_two.not_isCyclic hcyc

/-- Separation witness: on `QuaternionGroup 2`, `Group.powerGraph` is a strict spanning subgraph of
`Group.intersectionPowerGraph`. -/
theorem powerGraph_lt_intersectionPowerGraph_quaternionGroup_two :
    powerGraph (QuaternionGroup 2) < intersectionPowerGraph (QuaternionGroup 2) := by
  refine lt_of_le_of_ne (powerGraph_le_intersectionPowerGraph _) ?_
  rw [intersectionPowerGraph_quaternionGroup_two_eq_top]
  exact powerGraph_quaternionGroup_two_ne_top

/-- `QuaternionGroup 2` has a unique subgroup of order `2`. -/
theorem natCard_primeOrderSubgroups_quaternionGroup_two :
    Nat.card (primeOrderSubgroups 2 (QuaternionGroup 2)) = 1 := by
  have hnt : Nontrivial (QuaternionGroup 2) :=
    ⟨⟨.a 0, .xa 0, fun h ↦ by nomatch h⟩⟩
  rcases natCard_primeOrderSubgroups_eq_one_or_three_le Nat.prime_two
    isGeneralizedQuaternion_quaternionGroup_two.isPGroup_two with h1 | hge3
  · exact h1
  · exfalso
    have hsub : Subsingleton (primeOrderSubgroups 2 (QuaternionGroup 2)) :=
      ⟨fun ⟨H₁, hH₁⟩ ⟨H₂, hH₂⟩ ↦ Subtype.ext <|
        ((QuaternionGroup.natCard_subgroup_eq_two_iff (by decide)).mp hH₁).trans
          ((QuaternionGroup.natCard_subgroup_eq_two_iff (by decide)).mp hH₂).symm⟩
    classical
    have : Finite (Subgroup (QuaternionGroup 2)) := Finite.of_injective _ SetLike.coe_injective
    have : Fintype (primeOrderSubgroups 2 (QuaternionGroup 2)) := Fintype.ofFinite _
    have hle1 : Nat.card (primeOrderSubgroups 2 (QuaternionGroup 2)) ≤ 1 := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_le_one_iff_subsingleton.mpr hsub
    omega

/-- Every element of the cyclic $2$-group `Multiplicative (ZMod 4)` is a dominating vertex of
`Group.powerGraph (Multiplicative (ZMod 4))`. -/
theorem isPowerDominating_zmod_four (x : Multiplicative (ZMod 4)) :
    IsPowerDominating (Multiplicative (ZMod 4)) x := by
  have hcyc : IsCyclic (Multiplicative (ZMod 4)) := isAddCyclic_additive_iff.mp inferInstance
  have hcard : Nat.card (Multiplicative (ZMod 4)) = 4 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hpp : IsPrimePow (Nat.card (Multiplicative (ZMod 4))) :=
    (isPrimePow_nat_iff _).mpr ⟨2, 2, Nat.prime_two, by decide, by rw [hcard]; norm_num⟩
  exact (isPowerDominating_iff_classification x).mpr (Or.inr (Or.inr (Or.inl ⟨hcyc, hpp⟩)))

/-- Branch-(3) isolation witness on `Multiplicative (ZMod 4)`: the non-generator involution
`Multiplicative.ofAdd 2` is power-dominating solely via the cyclic prime-power branch (failing
`x = 1`, `Subgroup.zpowers x = ⊤`, and `IsGeneralizedQuaternion`). -/
theorem isPowerDominating_two_zmod_four :
    let x : Multiplicative (ZMod 4) := Multiplicative.ofAdd 2
    IsPowerDominating (Multiplicative (ZMod 4)) x ∧
      x ≠ 1 ∧
      Subgroup.zpowers x ≠ ⊤ ∧
      ¬ IsGeneralizedQuaternion (Multiplicative (ZMod 4)) := by
  refine ⟨isPowerDominating_zmod_four _, ?_, ?_, ?_⟩
  · intro h
    have h' : (2 : ZMod 4) = 0 := Multiplicative.ofAdd.injective h
    exact absurd h' (by decide)
  · intro htop
    have hcard_zp : Nat.card (Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4))) = 2 := by
      rw [Nat.card_zpowers]
      refine orderOf_eq_prime (p := 2) (hp := ⟨Nat.prime_two⟩) ?_ ?_
      · change Multiplicative.ofAdd ((2 : ℕ) • (2 : ZMod 4)) = Multiplicative.ofAdd 0
        decide
      · intro h
        have h' : (2 : ZMod 4) = 0 := Multiplicative.ofAdd.injective h
        exact absurd h' (by decide)
    rw [htop, Subgroup.card_top, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at hcard_zp
    omega
  · intro hquat
    have hcyc : IsCyclic (Multiplicative (ZMod 4)) := isAddCyclic_additive_iff.mp inferInstance
    exact hquat.not_isCyclic hcyc

/-- Branch-(4) isolation witness on `QuaternionGroup 2`: the unique involution `.a 2` is a
dominating vertex of `Group.powerGraph (QuaternionGroup 2)`, while failing branches (1)–(3). -/
theorem isPowerDominating_a_two_quaternionGroup_two :
    IsPowerDominating (QuaternionGroup 2) (.a 2) ∧
      (QuaternionGroup.a 2 : QuaternionGroup 2) ≠ 1 ∧
      Subgroup.zpowers (QuaternionGroup.a 2 : QuaternionGroup 2) ≠ ⊤ ∧
      ¬ IsCyclic (QuaternionGroup 2) := by
  have hord2 : orderOf (QuaternionGroup.a 2 : QuaternionGroup 2) = 2 :=
    (QuaternionGroup.orderOf_eq_two_iff (by decide)).mpr rfl
  have hnc : ¬ IsCyclic (QuaternionGroup 2) :=
    isGeneralizedQuaternion_quaternionGroup_two.not_isCyclic
  refine ⟨(isPowerDominating_iff_classification _).mpr
    (Or.inr (Or.inr (Or.inr ⟨isGeneralizedQuaternion_quaternionGroup_two, hord2⟩))),
    ?_, ?_, hnc⟩
  · intro h1
    rw [h1, orderOf_one] at hord2
    omega
  · intro htop
    exact hnc (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨.a 2, htop⟩)

/-- Negative witness on `QuaternionGroup 2`: `.xa 0` (of order `4`) is not a dominating vertex of
`Group.powerGraph (QuaternionGroup 2)`. -/
theorem not_isPowerDominating_xa_zero_quaternionGroup_two :
    ¬ IsPowerDominating (QuaternionGroup 2) (.xa 0) := by
  intro hdom
  have hord4 : orderOf (QuaternionGroup.xa 0 : QuaternionGroup 2) = 4 := by
    rw [QuaternionGroup.orderOf_xa]
  have hne1 : (QuaternionGroup.xa 0 : QuaternionGroup 2) ≠ 1 := by
    intro h1; rw [h1, orderOf_one] at hord4; omega
  have hord2 := orderOf_eq_two_of_isPowerDominating_quaternionGroup (n := 2) le_rfl hdom hne1
  omega

end Witnesses

end Group

end
