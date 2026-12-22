module

public import PaperLib.GroupTheory.PGroup.AgemoOhm
public import Mathlib.GroupTheory.Frattini
public import Mathlib.GroupTheory.Rank
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.GroupTheory.QuotientGroup.MulAut

import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.IndexNormal
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.Algebra.Module.ZMod.Dual
import TauCeti.Algebra.Module.ZMod.MulAut
import TauCeti.GroupTheory.ExponentPrime.Automorphisms
import TauCeti.GroupTheory.ExponentPrime.Basic
import TauCeti.GroupTheory.Frattini

/-!
# The Discrete Frattini Subgroup, Burnside's Basis Theorem, and Automorphisms

For a finite $p$-group $G$ ($p$ prime), Burnside identified the Frattini subgroup $\Phi(G)$
(`frattini G`) verbally as $\mho_1(p, G) \cdot [G, G] = \lambda_1(p, G)$, making $G / \Phi(G)$ an
$(\mathbb{Z} / p\mathbb{Z})$-vector space of dimension $\mathrm{rank}(G)$ (`Group.rank G`). We
establish: (1) normality and prime index of maximal subgroups in nilpotent $p$-groups, Burnside's
verbal formula, elementary abelian quotient criteria, and surjective functoriality; (2) Burnside's
basis theorem, basis extraction, minimal generating set cardinality, and cyclic rank criteria;
(3) Huppert's maximal-subgroup counting identity $|\mathcal{M}(G)| = \sum_{i < d} p^i$;
(4) the Burnside–Hall automorphism theorem ($|\ker(\rho)| \mid |\Phi(G)|^d$, faithfulness of
$p'$-automorphisms, and $|\mathrm{Aut}(G)| \mid |\Phi(G)|^d |\mathrm{GL}_d(\mathbb{F}_p)|$,
complementing `IsPGroup.isPGroup_ker_mapQuotient_frattini`); and (5) concrete $2$-group witnesses
on `Multiplicative (ZMod 4)`, `Multiplicative (ZMod 2 × ZMod 2)`, and `DihedralGroup 4`.

## Main declarations

* `IsPGroup.normal_and_index_eq_prime_of_isCoatom`,
  `IsPGroup.frattini_eq_top_agemo_sup_commutator`,
  `IsPGroup.frattini_eq_top_pLowerCentralSeries_one`, `IsPGroup.top_agemo_one_le_frattini`,
  `IsPGroup.commutator_le_frattini`, `IsPGroup.frattini_le_iff`,
  `IsPGroup.frattini_le_iff_exponent_dvd`, `IsPGroup.isMulCommutative_quotient_frattini`,
  `IsPGroup.quotient_frattini_pow_eq_one`, `IsPGroup.mk_quotient_frattini_pow_eq_one`,
  `IsPGroup.exponent_quotient_frattini_dvd`, `IsPGroup.frattini_eq_bot_iff`,
  `IsPGroup.frattini_eq_top_agemo_one`, `IsPGroup.map_frattini_eq_of_surjective`,
  `IsPGroup.comap_frattini_eq_of_surjective`.
* `Subgroup.closure_eq_top_iff_quotient_frattini`, `Group.rank_quotient_frattini`,
  `Group.isCyclic_iff_rank_le_one`, `Group.isCyclic_iff_rank_eq_one`,
  `IsPGroup.natCard_quotient_frattini_eq_pow_rank`, `IsPGroup.index_frattini_eq_pow_rank`,
  `IsPGroup.nonempty_quotient_frattini_mulEquiv`,
  `IsPGroup.exists_subset_closure_eq_top_card_eq_rank`,
  `IsPGroup.card_eq_rank_of_minimal_closure_eq_top`,
  `IsPGroup.isCyclic_iff_natCard_quotient_frattini_le`,
  `IsPGroup.isCyclic_iff_index_frattini_le`,
  `IsPGroup.isCyclic_iff_natCard_quotient_frattini_eq_prime`,
  `IsPGroup.isCyclic_iff_index_frattini_eq_prime`.
* `IsPGroup.pred_prime_mul_natCard_isCoatom_add_one`, `IsPGroup.natCard_isCoatom_eq_geom_sum`.
* `MulAut.natCard_ker_mapQuotient_frattini_dvd`,
  `IsPGroup.eq_one_of_mem_ker_mapQuotient_frattini_of_coprime`,
  `IsPGroup.mapQuotient_frattini_domRestrict_injective_of_not_dvd_card`,
  `IsPGroup.nonempty_mulAut_quotient_frattini_mulEquiv_gl`,
  `IsPGroup.natCard_mulAut_quotient_frattini`, `IsPGroup.natCard_mulAut_dvd`.
* `isPGroup_two_multiplicative_zmod_four`, `frattini_multiplicative_zmod_four`,
  `natCard_frattini_multiplicative_zmod_four`, `rank_multiplicative_zmod_four`,
  `natCard_isCoatom_multiplicative_zmod_four`, `natCard_mulAut_multiplicative_zmod_four`,
  `isPGroup_two_multiplicative_zmod_two_prod`, `frattini_multiplicative_zmod_two_prod`,
  `rank_multiplicative_zmod_two_prod`, `natCard_isCoatom_multiplicative_zmod_two_prod`,
  `natCard_mulAut_multiplicative_zmod_two_prod`,
  `exists_orderOf_eq_three_mapQuotient_frattini_ne_one_zmod_two_prod`,
  `frattini_dihedralGroup_four`, `natCard_frattini_dihedralGroup_four`,
  `rank_dihedralGroup_four`, `natCard_isCoatom_dihedralGroup_four`,
  `natCard_mulAut_dihedralGroup_four`, `natCard_ker_mapQuotient_frattini_dihedralGroup_four`.
-/

public section

open scoped commutatorElement

namespace IsPGroup

section VerbalAndFunctorial

variable {G : Type*} [Group G] {p : ℕ}

private lemma agemo_sup_commutator_le_iff {N : Subgroup G} [N.Normal] :
    (⊤ : Subgroup G).agemo p 1 ⊔ commutator G ≤ N ↔
      IsMulCommutative (G ⧸ N) ∧ ∀ q : G ⧸ N, q ^ p = 1 := by
  rw [sup_le_iff, Subgroup.top_agemo_le_iff_forall_quotient_pow_eq_one, pow_one,
    ← Subgroup.Normal.quotient_commutative_iff_commutator_le, and_comm]

variable [Fact p.Prime]

/-- In a nilpotent $p$-group (not assumed finite), every maximal proper subgroup $M < G$ is normal
in $G$ and has prime index $[G : M] = p$. -/
theorem normal_and_index_eq_prime_of_isCoatom [Group.IsNilpotent G] (hG : IsPGroup p G)
    {M : Subgroup G} (hM : IsCoatom M) : M.Normal ∧ M.index = p :=
  ⟨Subgroup.NormalizerCondition.normal_of_coatom M Group.normalizerCondition_of_isNilpotent hM,
    hG.isCoatom_iff_index_eq_prime.mp hM⟩

/-- **Burnside's verbal formula for the Frattini subgroup**: in a finite $p$-group $G$ ($p$ prime),
$\Phi(G)$ equals `(⊤ : Subgroup G).agemo p 1 ⊔ commutator G`. -/
theorem frattini_eq_top_agemo_sup_commutator [Finite G] (hG : IsPGroup p G) :
    frattini G = (⊤ : Subgroup G).agemo p 1 ⊔ commutator G := by
  let L : Subgroup G := (⊤ : Subgroup G).agemo p 1 ⊔ commutator G
  apply le_antisymm
  · intro x hx
    by_contra hxL
    obtain ⟨hcomm, hpow⟩ := (agemo_sup_commutator_le_iff (G := G) (p := p) (N := L)).mp le_rfl
    have hexp : Monoid.exponent (G ⧸ L) ∣ p := Monoid.exponent_dvd_of_forall_pow_eq_one hpow
    let π : G →* G ⧸ L := QuotientGroup.mk' L
    obtain ⟨K, hKidx, hxK⟩ := TauCeti.exists_index_eq_notMem_of_exponent_dvd
      (Fact.out : p.Prime) hexp (mt (QuotientGroup.eq_one_iff x).mp hxL)
    have hMidx : (K.comap π).index = p :=
      (K.index_comap_of_surjective (QuotientGroup.mk'_surjective L)).trans hKidx
    have hM : IsCoatom (K.comap π) :=
      Subgroup.isCoatom_of_index_prime (by rw [hMidx]; exact Fact.out)
    exact hxK (frattini_le_coatom hM hx)
  · have : Group.IsNilpotent G := hG.isNilpotent
    rw [frattini, Order.radical]
    refine le_iInf₂ fun M hM ↦ ?_
    obtain ⟨hMnorm, hMidx⟩ := hG.normal_and_index_eq_prime_of_isCoatom hM
    have hcard : Nat.card (G ⧸ M) = p := M.index_eq_card.symm.trans hMidx
    have hcyc : IsCyclic (G ⧸ M) := isCyclic_of_prime_card hcard
    have hcomm : IsMulCommutative (G ⧸ M) := ⟨⟨(IsCyclic.commGroup (α := G ⧸ M)).mul_comm⟩⟩
    exact (agemo_sup_commutator_le_iff (G := G) (p := p) (N := M)).mpr
      ⟨hcomm, fun q ↦ hcard ▸ pow_card_eq_one' (x := q)⟩

/-- In a finite $p$-group $G$ ($p$ prime), $\Phi(G)$ coincides with the first step
`(⊤ : Subgroup G).pLowerCentralSeries p 1` of the lower $p$-central series. -/
theorem frattini_eq_top_pLowerCentralSeries_one [Finite G] (hG : IsPGroup p G) :
    frattini G = (⊤ : Subgroup G).pLowerCentralSeries p 1 := by
  rw [hG.frattini_eq_top_agemo_sup_commutator,
    Subgroup.top_pLowerCentralSeries_one_eq_agemo_sup_commutator]

/-- In a finite $p$-group $G$ ($p$ prime), `(⊤ : Subgroup G).agemo p 1 ≤ frattini G`. -/
theorem top_agemo_one_le_frattini [Finite G] (hG : IsPGroup p G) :
    (⊤ : Subgroup G).agemo p 1 ≤ frattini G :=
  hG.frattini_eq_top_agemo_sup_commutator.symm ▸ le_sup_left

/-- In a finite $p$-group $G$ ($p$ prime), `commutator G ≤ frattini G`. -/
theorem commutator_le_frattini [Finite G] (hG : IsPGroup p G) :
    commutator G ≤ frattini G :=
  hG.frattini_eq_top_agemo_sup_commutator.symm ▸ le_sup_right

/-- For a finite $p$-group $G$ ($p$ prime) and $N \trianglelefteq G$, $\Phi(G) \le N$ holds if and
only if $G / N$ is commutative and satisfies $q^p = 1$ for all $q \in G / N$. -/
theorem frattini_le_iff [Finite G] (hG : IsPGroup p G) {N : Subgroup G} [N.Normal] :
    frattini G ≤ N ↔ IsMulCommutative (G ⧸ N) ∧ ∀ q : G ⧸ N, q ^ p = 1 := by
  rw [hG.frattini_eq_top_agemo_sup_commutator, agemo_sup_commutator_le_iff]

/-- Exponent form of `IsPGroup.frattini_le_iff` for $N \trianglelefteq G$ in a finite $p$-group. -/
theorem frattini_le_iff_exponent_dvd [Finite G] (hG : IsPGroup p G) {N : Subgroup G} [N.Normal] :
    frattini G ≤ N ↔ IsMulCommutative (G ⧸ N) ∧ Monoid.exponent (G ⧸ N) ∣ p := by
  rw [hG.frattini_le_iff, Monoid.exponent_dvd_iff_forall_pow_eq_one]

/-- The Frattini quotient $G / \Phi(G)$ of a finite $p$-group $G$ ($p$ prime) is commutative. -/
theorem isMulCommutative_quotient_frattini [Finite G] (hG : IsPGroup p G) :
    IsMulCommutative (G ⧸ frattini G) :=
  ((hG.frattini_le_iff (N := frattini G)).mp le_rfl).1

/-- Every element of $G / \Phi(G)$ for a finite $p$-group $G$ ($p$ prime) satisfies $q^p = 1$. -/
theorem quotient_frattini_pow_eq_one [Finite G] (hG : IsPGroup p G) (q : G ⧸ frattini G) :
    q ^ p = 1 :=
  ((hG.frattini_le_iff (N := frattini G)).mp le_rfl).2 q

/-- Every coset `(x : G ⧸ frattini G)` of a finite $p$-group $G$ satisfies `x ^ p = 1`. -/
@[simp]
theorem mk_quotient_frattini_pow_eq_one [Finite G] (hG : IsPGroup p G) (x : G) :
    (x : G ⧸ frattini G) ^ p = 1 :=
  hG.quotient_frattini_pow_eq_one x

/-- The exponent of $G / \Phi(G)$ for a finite $p$-group $G$ ($p$ prime) divides $p$. -/
theorem exponent_quotient_frattini_dvd [Finite G] (hG : IsPGroup p G) :
    Monoid.exponent (G ⧸ frattini G) ∣ p :=
  Monoid.exponent_dvd_of_forall_pow_eq_one hG.quotient_frattini_pow_eq_one

/-- A finite $p$-group $G$ ($p$ prime) satisfies $\Phi(G) = \bot$ if and only if $G$ is
commutative and satisfies $g^p = 1$ for all $g \in G$. -/
theorem frattini_eq_bot_iff [Finite G] (hG : IsPGroup p G) :
    frattini G = ⊥ ↔ IsMulCommutative G ∧ ∀ g : G, g ^ p = 1 := by
  rw [← le_bot_iff, hG.frattini_le_iff]
  let e := QuotientGroup.quotientBot (G := G)
  refine ⟨fun ⟨hcomm, hpow⟩ ↦ ⟨⟨⟨fun a b ↦ e.symm.injective ?_⟩⟩, fun g ↦ e.symm.injective ?_⟩,
    fun ⟨hcomm, hpow⟩ ↦ ⟨⟨⟨fun a b ↦ e.injective ?_⟩⟩, fun q ↦ e.injective ?_⟩⟩ <;>
    [rw [map_mul, map_mul, mul_comm']; rw [map_pow, hpow, map_one];
     rw [map_mul, map_mul, mul_comm']; rw [map_pow, hpow, map_one]]

/-- In a finite commutative $p$-group $G$ ($p$ prime), $\Phi(G) = \mho_1(p, G)$. -/
theorem frattini_eq_top_agemo_one [Finite G] [IsMulCommutative G] (hG : IsPGroup p G) :
    frattini G = (⊤ : Subgroup G).agemo p 1 := by
  rw [hG.frattini_eq_top_agemo_sup_commutator,
    le_bot_iff.mp (Group.Abelianization.commutator_le_ker (MonoidHom.id G)), sup_bot_eq]

/-- Surjective homomorphisms out of a finite $p$-group $G$ ($p$ prime) map $\Phi(G)$ onto
$\Phi(H)$. -/
theorem map_frattini_eq_of_surjective [Finite G] (hG : IsPGroup p G)
    {H : Type*} [Group H] {f : G →* H} (hf : Function.Surjective f) :
    (frattini G).map f = frattini H := by
  have : Finite H := Finite.of_surjective f hf
  have hH : IsPGroup p H := hG.of_surjective f hf
  rw [hG.frattini_eq_top_agemo_sup_commutator, hH.frattini_eq_top_agemo_sup_commutator,
    Subgroup.map_sup, Subgroup.map_agemo, _root_.commutator_def, _root_.commutator_def,
    Subgroup.map_commutator, Subgroup.map_top_of_surjective f hf]

/-- For a surjective homomorphism $f : G \twoheadrightarrow H$ out of a finite $p$-group $G$ ($p$
prime), `(frattini H).comap f = frattini G ⊔ f.ker`. -/
theorem comap_frattini_eq_of_surjective [Finite G] (hG : IsPGroup p G)
    {H : Type*} [Group H] {f : G →* H} (hf : Function.Surjective f) :
    (frattini H).comap f = frattini G ⊔ f.ker := by
  rw [← hG.map_frattini_eq_of_surjective hf, Subgroup.comap_map_eq]

end VerbalAndFunctorial

end IsPGroup

namespace Subgroup

/-- When `Subgroup G` is coatomic (in particular when $G$ is finite), a subset $S \subseteq G$
generates $G$ if and only if its image in $G / \Phi(G)$ generates $G / \Phi(G)$. -/
theorem closure_eq_top_iff_quotient_frattini {G : Type*} [Group G] [IsCoatomic (Subgroup G)]
    {S : Set G} :
    Subgroup.closure S = ⊤ ↔
      Subgroup.closure ((QuotientGroup.mk' (frattini G)) '' S) = ⊤ := by
  let π := QuotientGroup.mk' (frattini G)
  rw [← MonoidHom.map_closure]
  refine ⟨fun h ↦ h ▸ Subgroup.map_top_of_surjective π (QuotientGroup.mk'_surjective _),
    fun h ↦ frattini_nongenerating ?_⟩
  have hcomap := congrArg (Subgroup.comap π) h
  rwa [Subgroup.comap_map_eq, QuotientGroup.ker_mk', Subgroup.comap_top] at hcomap

end Subgroup

namespace Group

section FrattiniAndCyclicRank

variable {G : Type*} [Group G] [Group.FG G]

/-- For any finitely generated group $G$ whose subgroup lattice is coatomic (in particular any
finite group), `Group.rank (G ⧸ frattini G) = Group.rank G`. -/
theorem rank_quotient_frattini [IsCoatomic (Subgroup G)] :
    Group.rank (G ⧸ frattini G) = Group.rank G := by
  classical
  let π := QuotientGroup.mk' (frattini G)
  refine le_antisymm (Group.rank_le_of_surjective π (QuotientGroup.mk'_surjective _)) ?_
  obtain ⟨B, hBcard, hBcl⟩ := Group.rank_spec (G ⧸ frattini G)
  let sec (q : G ⧸ frattini G) : G := Classical.choose (QuotientGroup.mk'_surjective (frattini G) q)
  have hπS : π '' ((B.image sec : Finset G) : Set G) = (B : Set (G ⧸ frattini G)) := by
    rw [Finset.coe_image, ← Set.image_comp, show π ∘ sec = id from funext fun q ↦
      Classical.choose_spec (QuotientGroup.mk'_surjective _ q), Set.image_id]
  have hScl := (Subgroup.closure_eq_top_iff_quotient_frattini (G := G)).mpr (hπS ▸ hBcl)
  exact (Group.rank_le hScl).trans (Finset.card_image_le.trans_eq hBcard)

/-- A finitely generated group $G$ is cyclic if and only if `Group.rank G ≤ 1`. -/
theorem isCyclic_iff_rank_le_one : IsCyclic G ↔ Group.rank G ≤ 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
    have hcl : Subgroup.closure (({g} : Finset G) : Set G) = ⊤ := by
      rw [Finset.coe_singleton, ← Subgroup.zpowers_eq_closure, Subgroup.eq_top_iff']
      exact hg
    exact (Group.rank_le hcl).trans_eq (Finset.card_singleton g)
  · obtain ⟨S, hScard, hScl⟩ := Group.rank_spec G
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hScard.trans_le h) with h0 | h1
    · rw [Finset.card_eq_zero.mp h0, Finset.coe_empty, Subgroup.closure_empty] at hScl
      have : Subsingleton G := Subgroup.subsingleton_iff.mp (subsingleton_of_bot_eq_top hScl)
      infer_instance
    · obtain ⟨g, rfl⟩ := Finset.card_eq_one.mp h1
      rw [Finset.coe_singleton, ← Subgroup.zpowers_eq_closure] at hScl
      exact isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g, hScl⟩

/-- A nontrivial finitely generated group $G$ is cyclic if and only if `Group.rank G = 1`. -/
theorem isCyclic_iff_rank_eq_one [Nontrivial G] : IsCyclic G ↔ Group.rank G = 1 := by
  have hpos : 0 < Group.rank G := Group.rank_pos G
  rw [isCyclic_iff_rank_le_one]; omega

end FrattiniAndCyclicRank

end Group

namespace IsPGroup

section BurnsideBasis

variable {G : Type*} [Group G] {p : ℕ} [Fact p.Prime] [Finite G]

private lemma exists_subset_closure_eq_top_natCard_quotient_eq_pow (hG : IsPGroup p G)
    {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤) :
    ∃ T ⊆ S, Subgroup.closure (T : Set G) = ⊤ ∧ Nat.card (G ⧸ frattini G) = p ^ T.card := by
  classical
  have := hG.isMulCommutative_quotient_frattini
  let π := QuotientGroup.mk' (frattini G)
  have hπS := (Subgroup.closure_eq_top_iff_quotient_frattini (G := G)).mp hS
  obtain ⟨B, hBS, hBcl, hBcard⟩ := TauCeti.exists_finset_subset_closure_eq_natCard_eq_pow
    (Fact.out : p.Prime) hG.exponent_quotient_frattini_dvd (π '' (S : Set G))
  rw [hπS] at hBcl hBcard
  let liftFn (b : B) : G := Classical.choose (hBS b.property)
  have hlift_mem (b : B) : liftFn b ∈ S :=
    Finset.mem_coe.mp (Classical.choose_spec (hBS b.property)).1
  have hlift_eq (b : B) : π (liftFn b) = b.val := (Classical.choose_spec (hBS b.property)).2
  have hlift_inj : Function.Injective liftFn := fun b₁ b₂ h ↦
    Subtype.ext (by rw [← hlift_eq b₁, ← hlift_eq b₂, h])
  let T : Finset G := B.attach.image liftFn
  have hπT : π '' (T : Set G) = (B : Set (G ⧸ frattini G)) := by
    ext q
    simp only [T, Finset.coe_image, Finset.coe_attach, Set.image_univ, Set.mem_image,
      Set.mem_range, exists_exists_eq_and, Finset.mem_coe]
    exact ⟨fun ⟨b, hb⟩ ↦ by rw [← hb, hlift_eq]; exact b.property, fun hq ↦ ⟨⟨q, hq⟩, hlift_eq ⟨q,
      hq⟩⟩⟩
  refine ⟨T, Finset.image_subset_iff.mpr fun b _ ↦ hlift_mem b,
    (Subgroup.closure_eq_top_iff_quotient_frattini (G := G)).mpr (hπT ▸ hBcl), ?_⟩
  rw [← Subgroup.card_top (G := G ⧸ frattini G), hBcard,
    Finset.card_image_of_injective _ hlift_inj, Finset.card_attach]

/-- **Burnside's basis theorem (cardinality)**: for a finite $p$-group $G$ ($p$ prime),
$|G / \Phi(G)| = p^{\mathrm{rank}(G)}$. -/
theorem natCard_quotient_frattini_eq_pow_rank (hG : IsPGroup p G) :
    Nat.card (G ⧸ frattini G) = p ^ Group.rank G := by
  obtain ⟨S, hScard, hScl⟩ := Group.rank_spec G
  obtain ⟨T, hTS, hTcl, hcard⟩ := hG.exists_subset_closure_eq_top_natCard_quotient_eq_pow hScl
  rw [hcard, le_antisymm ((Finset.card_le_card hTS).trans_eq hScard) (Group.rank_le hTcl)]

/-- **Burnside's basis theorem (index)**: in a finite $p$-group $G$ ($p$ prime),
$[G : \Phi(G)] = p^{\mathrm{rank}(G)}$. -/
theorem index_frattini_eq_pow_rank (hG : IsPGroup p G) :
    (frattini G).index = p ^ Group.rank G :=
  (frattini G).index_eq_card.trans hG.natCard_quotient_frattini_eq_pow_rank

/-- **Burnside's basis theorem (vector-space isomorphism)**: for a finite $p$-group $G$ ($p$ prime),
$G / \Phi(G) \cong (\mathbb{Z} / p\mathbb{Z})^{\mathrm{rank}(G)}$ written multiplicatively. -/
theorem nonempty_quotient_frattini_mulEquiv (hG : IsPGroup p G) :
    Nonempty ((G ⧸ frattini G) ≃* Multiplicative (Fin (Group.rank G) → ZMod p)) :=
  have := hG.isMulCommutative_quotient_frattini
  TauCeti.nonempty_mulEquiv_of_exponent_dvd_of_natCard_eq_pow (Fact.out : p.Prime)
    hG.exponent_quotient_frattini_dvd hG.natCard_quotient_frattini_eq_pow_rank

/-- **Burnside's basis theorem (basis extraction)**: every finite generating set $S$ of a finite
$p$-group $G$ ($p$ prime) contains a generating subset $T \subseteq S$ with
`T.card = Group.rank G`. -/
theorem exists_subset_closure_eq_top_card_eq_rank (hG : IsPGroup p G) {S : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) :
    ∃ T ⊆ S, Subgroup.closure (T : Set G) = ⊤ ∧ T.card = Group.rank G := by
  obtain ⟨T, hTS, hTcl, hcard⟩ := hG.exists_subset_closure_eq_top_natCard_quotient_eq_pow hS
  rw [hG.natCard_quotient_frattini_eq_pow_rank] at hcard
  exact ⟨T, hTS, hTcl, (Nat.pow_right_injective (Fact.out : p.Prime).two_le hcard).symm⟩

/-- **Burnside's basis theorem (irredundant generating sets)**: every minimal finite generating set
$S$ of a finite $p$-group $G$ ($p$ prime) satisfies `S.card = Group.rank G`. -/
theorem card_eq_rank_of_minimal_closure_eq_top (hG : IsPGroup p G) {S : Finset G}
    (hS : Minimal (fun T : Finset G ↦ Subgroup.closure (T : Set G) = ⊤) S) :
    S.card = Group.rank G := by
  obtain ⟨T, hTS, hTcl, hTcard⟩ := hG.exists_subset_closure_eq_top_card_eq_rank hS.prop
  rw [← hS.eq_of_le hTcl hTS, hTcard]

/-- A finite $p$-group $G$ ($p$ prime) is cyclic if and only if $|G / \Phi(G)| \le p$. -/
theorem isCyclic_iff_natCard_quotient_frattini_le (hG : IsPGroup p G) :
    IsCyclic G ↔ Nat.card (G ⧸ frattini G) ≤ p := by
  rw [Group.isCyclic_iff_rank_le_one, hG.natCard_quotient_frattini_eq_pow_rank]
  nth_rw 2 [← pow_one p]
  exact (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).symm

/-- A finite $p$-group $G$ ($p$ prime) is cyclic if and only if $[G : \Phi(G)] \le p$. -/
theorem isCyclic_iff_index_frattini_le (hG : IsPGroup p G) :
    IsCyclic G ↔ (frattini G).index ≤ p := by
  rw [Subgroup.index_eq_card, hG.isCyclic_iff_natCard_quotient_frattini_le]

/-- A nontrivial finite $p$-group $G$ ($p$ prime) is cyclic if and only if $|G / \Phi(G)| = p$. -/
theorem isCyclic_iff_natCard_quotient_frattini_eq_prime [Nontrivial G] (hG : IsPGroup p G) :
    IsCyclic G ↔ Nat.card (G ⧸ frattini G) = p := by
  rw [Group.isCyclic_iff_rank_eq_one, hG.natCard_quotient_frattini_eq_pow_rank]
  nth_rw 2 [← pow_one p]
  exact (Nat.pow_right_injective (Fact.out : p.Prime).two_le).eq_iff.symm

/-- A nontrivial finite $p$-group $G$ ($p$ prime) is cyclic if and only if $[G : \Phi(G)] = p$. -/
theorem isCyclic_iff_index_frattini_eq_prime [Nontrivial G] (hG : IsPGroup p G) :
    IsCyclic G ↔ (frattini G).index = p := by
  rw [Subgroup.index_eq_card, hG.isCyclic_iff_natCard_quotient_frattini_eq_prime]

end BurnsideBasis

section MaximalSubgroupCount

variable {G : Type*} [Group G] {p : ℕ} [Fact p.Prime] [Finite G]

private lemma natCard_hom_multiplicative_zmod {Q : Type*} [Group Q] [IsMulCommutative Q]
    (hpow : ∀ q : Q, q ^ p = 1) :
    Nat.card (Q →* Multiplicative (ZMod p)) = Nat.card Q := by
  open scoped IsMulCommutative in
  have hnsmul : ∀ x : Additive Q, p • x = 0 := fun x ↦ by
    rw [← ofMul_toMul x, ← ofMul_pow, hpow, ofMul_one]
  exact (Nat.card_congr MonoidHom.toAdditive).trans <|
    ((AddEquiv.additiveMultiplicative (ZMod p)).natCard_addMonoidHom_zmod hnsmul).trans
      (Nat.card_congr Additive.toMul)

private lemma natCard_subtype_ne_add_one {α : Type*} [Finite α] (a : α) :
    Nat.card {x : α // x ≠ a} + 1 = Nat.card α := by
  let _ := Fintype.ofFinite α
  classical
  simpa only [Nat.card_eq_fintype_card, Fintype.card_option] using
    Fintype.card_congr (Equiv.optionSubtypeNe a)

private def quotientHomEquiv (N : Subgroup G) [N.Normal] {A : Type*} [Group A] :
    ((G ⧸ N) →* A) ≃ {φ : G →* A // N ≤ φ.ker} where
  toFun ψ := ⟨ψ.comp (QuotientGroup.mk' N), fun x hx ↦ by
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      (QuotientGroup.eq_one_iff x).mpr hx, map_one]⟩
  invFun φ := QuotientGroup.lift N φ.val φ.property
  left_inv ψ := MonoidHom.ext fun q ↦ by obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q; rfl
  right_inv φ := Subtype.ext (MonoidHom.ext fun _ ↦ rfl)

/-- **Huppert's maximal-subgroup counting identity (multiplicative form)**: for a finite $p$-group
$G$ ($p$ prime), $(p - 1) |\mathcal{M}(G)| + 1 = p^{\mathrm{rank}(G)}$. -/
theorem pred_prime_mul_natCard_isCoatom_add_one (hG : IsPGroup p G) :
    (p - 1) * Nat.card {M : Subgroup G | IsCoatom M} + 1 = p ^ Group.rank G := by
  classical
  have hp : p.Prime := Fact.out
  have : Group.IsNilpotent G := hG.isNilpotent
  have hfrat_le_ker : ∀ φ : G →* Multiplicative (ZMod p), frattini G ≤ φ.ker := fun φ ↦ by
    rw [hG.frattini_eq_top_agemo_sup_commutator, sup_le_iff]
    refine ⟨Subgroup.agemo_le_iff.mpr fun x _ ↦ ?_, Group.Abelianization.commutator_le_ker φ⟩
    rw [pow_one, MonoidHom.mem_ker, map_pow, ← ofAdd_toAdd (φ x), ← ofAdd_nsmul,
      ZModModule.char_nsmul_eq_zero, ofAdd_zero]
  have := hG.isMulCommutative_quotient_frattini
  have hcard_hom : Nat.card (G →* Multiplicative (ZMod p)) = p ^ Group.rank G := by
    rw [← Nat.card_congr ((quotientHomEquiv (frattini G)).trans
      (Equiv.subtypeUnivEquiv hfrat_le_ker)),
      natCard_hom_multiplicative_zmod hG.quotient_frattini_pow_eq_one,
      hG.natCard_quotient_frattini_eq_pow_rank]
  have : Finite (G →* Multiplicative (ZMod p)) :=
    Nat.finite_of_card_ne_zero (by rw [hcard_hom]; exact pow_ne_zero _ hp.ne_zero)
  let _ := Fintype.ofFinite (G →* Multiplicative (ZMod p))
  let _ := Fintype.ofFinite (Subgroup G)
  have hker_coatom : ∀ φ : G →* Multiplicative (ZMod p), φ ≠ 1 → IsCoatom φ.ker := fun φ hφ ↦ by
    apply Subgroup.isCoatom_of_index_prime
    rw [Subgroup.index_ker]
    have hdvd : Nat.card φ.range ∣ p := by
      simpa [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] using
        Subgroup.card_subgroup_dvd_card φ.range
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
    · exfalso; apply hφ
      have htop : φ.ker = ⊤ := Subgroup.index_eq_one.mp (by rw [Subgroup.index_ker, h1])
      exact MonoidHom.ext fun x ↦ MonoidHom.mem_ker.mp (htop.symm ▸ Subgroup.mem_top x)
    · rw [hp']; exact hp
  let X := {φ : G →* Multiplicative (ZMod p) // φ ≠ 1}
  let Y := {M : Subgroup G | IsCoatom M}
  let kerMap : X → Y := fun φ ↦ ⟨φ.val.ker, hker_coatom φ.val φ.property⟩
  have hfiber : ∀ M : Y, Fintype.card {φ : X // kerMap φ = M} = p - 1 := by
    intro ⟨M, hM⟩
    obtain ⟨hMnorm, hMidx⟩ := hG.normal_and_index_eq_prime_of_isCoatom hM
    have hcardQM : Nat.card (G ⧸ M) = p := M.index_eq_card.symm.trans hMidx
    have hcycQM : IsCyclic (G ⧸ M) := isCyclic_of_prime_card hcardQM
    have hcommQM : IsMulCommutative (G ⧸ M) := ⟨⟨(IsCyclic.commGroup (α := G ⧸ M)).mul_comm⟩⟩
    let fibEquiv : {ψ : (G ⧸ M) →* Multiplicative (ZMod p) // ψ ≠ 1} ≃
        {φ : X // kerMap φ = ⟨M, hM⟩} :=
      { toFun := fun ψ ↦
          have hne : (quotientHomEquiv M ψ.val).val ≠ 1 := fun h1 ↦
            ψ.property ((quotientHomEquiv M).injective (Subtype.ext h1))
          have hker : (quotientHomEquiv M ψ.val).val.ker = M :=
            (hM.le_iff.mp (quotientHomEquiv M ψ.val).property).resolve_left fun htop ↦
              hne (MonoidHom.ext fun x ↦ MonoidHom.mem_ker.mp (htop.symm ▸ Subgroup.mem_top x))
          ⟨⟨(quotientHomEquiv M ψ.val).val, hne⟩, Subtype.ext hker⟩
        invFun := fun φ ↦ ⟨(quotientHomEquiv M).symm ⟨φ.val.val,
          (congrArg Subtype.val φ.property).symm.le⟩,
          fun h1 ↦ φ.val.property (congrArg Subtype.val ((quotientHomEquiv M).symm_apply_eq.mp h1))⟩
        left_inv := fun ψ ↦ Subtype.ext ((quotientHomEquiv M).left_inv ψ.val)
        right_inv := fun φ ↦ Subtype.ext (Subtype.ext (MonoidHom.ext fun _ ↦ rfl)) }
    have hcardQM_hom : Nat.card ((G ⧸ M) →* Multiplicative (ZMod p)) = p := by
      rw [natCard_hom_multiplicative_zmod (fun q ↦ hcardQM ▸ pow_card_eq_one' (x := q)), hcardQM]
    have : Finite ((G ⧸ M) →* Multiplicative (ZMod p)) :=
      Nat.finite_of_card_ne_zero (by rw [hcardQM_hom]; exact hp.ne_zero)
    have hsub := natCard_subtype_ne_add_one (1 : (G ⧸ M) →* Multiplicative (ZMod p))
    rw [hcardQM_hom, Nat.card_congr fibEquiv, Nat.card_eq_fintype_card] at hsub
    omega
  have hsum : Fintype.card X = Fintype.card Y * (p - 1) := by
    rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv kerMap), Fintype.card_sigma]
    simp [hfiber]
  have htot : Fintype.card X + 1 = p ^ Group.rank G := by
    rw [← Nat.card_eq_fintype_card, natCard_subtype_ne_add_one, hcard_hom]
  rw [Nat.card_eq_fintype_card, mul_comm, ← hsum, htot]

/-- **Huppert's maximal-subgroup counting identity**: a finite $p$-group $G$ ($p$ prime) has
exactly $\sum_{i=0}^{\mathrm{rank}(G) - 1} p^i$ maximal proper subgroups. -/
theorem natCard_isCoatom_eq_geom_sum (hG : IsPGroup p G) :
    Nat.card {M : Subgroup G | IsCoatom M} = ∑ i ∈ Finset.range (Group.rank G), p ^ i := by
  have hp : p.Prime := Fact.out
  have hgeom : ∀ d : ℕ, (p - 1) * (∑ i ∈ Finset.range d, p ^ i) + 1 = p ^ d := fun d ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Finset.sum_range_succ, mul_add, add_right_comm, ih, pow_succ']
      calc p ^ d + (p - 1) * p ^ d = (1 + (p - 1)) * p ^ d := by ring
        _ = p * p ^ d := by rw [Nat.add_sub_of_le hp.pos]
  have heq := hG.pred_prime_mul_natCard_isCoatom_add_one.trans (hgeom (Group.rank G)).symm
  exact Nat.mul_left_cancel (Nat.sub_pos_of_lt hp.one_lt) (Nat.add_right_cancel heq)

end MaximalSubgroupCount

end IsPGroup

namespace MulAut

/-- For any finitely generated group $G$ whose subgroup lattice is coatomic (in particular any
finite group), $|\ker(\mathrm{Aut}(G) \to \mathrm{Aut}(G / \Phi(G)))| \mid
|\Phi(G)|^{\mathrm{rank}(G)}$. -/
theorem natCard_ker_mapQuotient_frattini_dvd {G : Type*} [Group G] [IsCoatomic (Subgroup G)]
    [Group.FG G] :
    Nat.card (MulAut.mapQuotient (frattini G)).ker ∣ Nat.card (frattini G) ^ Group.rank G := by
  obtain ⟨S, hScard, hScl⟩ := Group.rank_spec G
  have hrange : Subgroup.closure (Set.range (Subtype.val : S → G)) = ⊤ := by
    rwa [Subtype.range_coe_subtype, Finset.setOfPred_mem]
  have hdvd := TauCeti.card_dvd_card_pow_of_le_frattini (H := (MulAut.mapQuotient (frattini G)).ker)
    hrange le_rfl fun α hα ↦ (MulAut.mem_ker_mapQuotient_iff (frattini G)).mp hα
  rwa [Nat.card_eq_fintype_card (α := S), Fintype.card_coe, hScard] at hdvd

end MulAut

namespace IsPGroup

section HallAutomorphism

variable {G : Type*} [Group G] {p : ℕ} [Fact p.Prime] [Finite G]

/-- **Burnside's $p'$-automorphism theorem (elementwise)**: any automorphism $\alpha \in
\mathrm{Aut}(G)$ of a finite $p$-group $G$ ($p$ prime) of order coprime to $p$ that acts trivially
on $G / \Phi(G)$ equals $1$. -/
theorem eq_one_of_mem_ker_mapQuotient_frattini_of_coprime (hG : IsPGroup p G) {α : MulAut G}
    (hα : α ∈ (MulAut.mapQuotient (frattini G)).ker) (hcop : (orderOf α).Coprime p) : α = 1 := by
  obtain ⟨k, hk⟩ := hG.isPGroup_ker_mapQuotient_frattini ⟨α, hα⟩
  exact orderOf_eq_one_iff.mp
    ((hcop.pow_right k).eq_one_of_dvd (orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hk)))

/-- **Burnside's $p'$-automorphism theorem (subgroup form)**: for any subgroup
$H \le \mathrm{Aut}(G)$ of a finite $p$-group $G$ ($p$ prime) with $p \nmid |H|$, the domain
restriction of `MulAut.mapQuotient (frattini G)` to $H$ is injective. -/
theorem mapQuotient_frattini_domRestrict_injective_of_not_dvd_card (hG : IsPGroup p G)
    {H : Subgroup (MulAut G)} (hH : ¬ p ∣ Nat.card H) :
    Function.Injective ((MulAut.mapQuotient (frattini G)).domRestrict H) := by
  rw [injective_iff_map_eq_one]
  intro α hα
  have hcop : (orderOf (α : MulAut G)).Coprime p := by
    rw [Nat.coprime_comm, (Fact.out : p.Prime).coprime_iff_not_dvd, Subgroup.orderOf_coe]
    exact fun hdvd ↦ hH (hdvd.trans (orderOf_dvd_natCard α))
  exact Subtype.ext
    (hG.eq_one_of_mem_ker_mapQuotient_frattini_of_coprime (MonoidHom.mem_ker.mpr hα) hcop)

/-- For a finite $p$-group $G$ ($p$ prime) of rank $d = \mathrm{rank}(G)$,
$\mathrm{Aut}(G / \Phi(G)) \cong \mathrm{GL}_d(\mathbb{Z} / p\mathbb{Z})$. -/
theorem nonempty_mulAut_quotient_frattini_mulEquiv_gl (hG : IsPGroup p G) :
    Nonempty (MulAut (G ⧸ frattini G) ≃*
      Matrix.GeneralLinearGroup (Fin (Group.rank G)) (ZMod p)) := by
  obtain ⟨eQuot⟩ := hG.nonempty_quotient_frattini_mulEquiv
  let V := Fin (Group.rank G) → ZMod p
  let Q := Multiplicative V
  let eAdd : Additive Q ≃+ V := AddEquiv.additiveMultiplicative V
  have _ : Module (ZMod p) (Additive Q) := AddCommGroup.zmodModule fun x ↦
    eAdd.injective (by rw [map_nsmul, map_zero, ZModModule.char_nsmul_eq_zero p])
  let eLin : Additive Q ≃ₗ[ZMod p] V := eAdd.toLinearEquiv (ZMod.map_smul eAdd)
  exact ⟨(MulAut.congr eQuot).trans <| (TauCeti.mulAutEquivZModLinearEquiv p Q).trans <|
    (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod p) (Additive Q)).symm.trans <|
      (LinearMap.GeneralLinearGroup.congrLinearEquiv eLin).trans
        Matrix.GeneralLinearGroup.toLin.symm⟩

/-- For a finite $p$-group $G$ ($p$ prime), $|\mathrm{Aut}(G / \Phi(G))| =
|\mathrm{GL}_{\mathrm{rank}(G)}(\mathbb{Z} / p\mathbb{Z})|$. -/
theorem natCard_mulAut_quotient_frattini (hG : IsPGroup p G) :
    Nat.card (MulAut (G ⧸ frattini G)) =
      Nat.card (Matrix.GeneralLinearGroup (Fin (Group.rank G)) (ZMod p)) :=
  let ⟨e⟩ := hG.nonempty_mulAut_quotient_frattini_mulEquiv_gl; Nat.card_congr e.toEquiv

/-- **Hall's automorphism order bound**: for a finite $p$-group $G$ ($p$ prime) of rank
$d = \mathrm{rank}(G)$, $|\mathrm{Aut}(G)| \mid |\Phi(G)|^d \cdot
|\mathrm{GL}_d(\mathbb{Z} / p\mathbb{Z})|$. -/
theorem natCard_mulAut_dvd (hG : IsPGroup p G) :
    Nat.card (MulAut G) ∣
      Nat.card (frattini G) ^ Group.rank G *
        Nat.card (Matrix.GeneralLinearGroup (Fin (Group.rank G)) (ZMod p)) := by
  let ρ := MulAut.mapQuotient (frattini G)
  rw [← ρ.ker.card_mul_index, Subgroup.index_ker, ← hG.natCard_mulAut_quotient_frattini]
  exact mul_dvd_mul MulAut.natCard_ker_mapQuotient_frattini_dvd
    (Subgroup.card_subgroup_dvd_card ρ.range)

end HallAutomorphism

end IsPGroup

/-! ### Concrete `2`-group witnesses on `ℤ/4ℤ`, `(ℤ/2ℤ)²`, and `D₈` -/

section Witnesses

private lemma mem_zpowers_iff_of_sq_eq_one {G : Type*} [Group G] {a x : G} (ha : a ^ 2 = 1) :
    x ∈ Subgroup.zpowers a ↔ x = 1 ∨ x = a := by
  have haz : a ^ (2 : ℤ) = 1 := by exact_mod_cast ha
  rw [Subgroup.mem_zpowers_iff]
  refine ⟨?_, fun h ↦ h.elim (fun h1 ↦ ⟨0, by simp [h1]⟩) (fun ha' ↦ ⟨1, by simp [ha']⟩)⟩
  rintro ⟨k, rfl⟩
  rcases Int.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · left; rw [← two_mul, zpow_mul, haz, one_zpow]
  · right; rw [zpow_add, zpow_mul, zpow_one, haz, one_zpow, one_mul]

/-- The cyclic group `Multiplicative (ZMod 4)` of order $4 = 2^2$ is a $2$-group. -/
theorem isPGroup_two_multiplicative_zmod_four : IsPGroup 2 (Multiplicative (ZMod 4)) :=
  IsPGroup.of_card (n := 2) (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]; rfl)

/-- In `Multiplicative (ZMod 4)`, $\Phi = \langle 2 \rangle$. -/
theorem frattini_multiplicative_zmod_four :
    frattini (Multiplicative (ZMod 4)) =
      Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [isPGroup_two_multiplicative_zmod_four.frattini_eq_top_agemo_one]
  ext x
  rw [Subgroup.mem_top_agemo_iff_exists_pow, pow_one,
    mem_zpowers_iff_of_sq_eq_one (by decide : (Multiplicative.ofAdd (2 : ZMod 4)) ^ 2 = 1)]
  revert x; decide

/-- The Frattini subgroup of `Multiplicative (ZMod 4)` has cardinality $2$. -/
theorem natCard_frattini_multiplicative_zmod_four :
    Nat.card (frattini (Multiplicative (ZMod 4))) = 2 := by
  rw [frattini_multiplicative_zmod_four, Nat.card_zpowers]
  exact orderOf_eq_prime (by decide) (by decide)

/-- The cyclic $2$-group `Multiplicative (ZMod 4)` has generator rank $1$. -/
theorem rank_multiplicative_zmod_four : Group.rank (Multiplicative (ZMod 4)) = 1 := by
  have : Nontrivial (Multiplicative (ZMod 4)) :=
    ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩⟩
  refine Group.isCyclic_iff_rank_eq_one.mp (isCyclic_iff_exists_zpowers_eq_top.mpr ?_)
  refine ⟨Multiplicative.ofAdd 1, (Subgroup.eq_top_iff' _).mpr fun x ↦ ?_⟩
  exact ⟨x.toAdd.val, by revert x; decide⟩

/-- `Multiplicative (ZMod 4)` has a unique maximal proper subgroup (`Nat.card = 1`). -/
theorem natCard_isCoatom_multiplicative_zmod_four :
    Nat.card {M : Subgroup (Multiplicative (ZMod 4)) | IsCoatom M} = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [isPGroup_two_multiplicative_zmod_four.natCard_isCoatom_eq_geom_sum,
    rank_multiplicative_zmod_four]; rfl

/-- `Multiplicative (ZMod 4)` has automorphism group of order
$2 = 2^1 \cdot |\mathrm{GL}_1(\mathbb{Z} / 2\mathbb{Z})|$. -/
theorem natCard_mulAut_multiplicative_zmod_four :
    Nat.card (MulAut (Multiplicative (ZMod 4))) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hdvd := isPGroup_two_multiplicative_zmod_four.natCard_mulAut_dvd
  rw [natCard_frattini_multiplicative_zmod_four, rank_multiplicative_zmod_four, pow_one,
    Matrix.card_GL_field, show (∏ i : Fin 1, (Fintype.card (ZMod 2) ^ 1 -
      Fintype.card (ZMod 2) ^ (i : ℕ))) = 1 by decide, mul_one] at hdvd
  let invAut : MulAut (Multiplicative (ZMod 4)) :=
    ⟨⟨fun x ↦ x⁻¹, fun x ↦ x⁻¹, inv_inv, inv_inv⟩, fun x y ↦ mul_inv x y⟩
  have hne : invAut ≠ 1 := fun h ↦ by
    have h1 := DFunLike.congr_fun h (Multiplicative.ofAdd (1 : ZMod 4)); revert h1; decide
  have : Finite (MulAut (Multiplicative (ZMod 4))) :=
    Nat.finite_of_card_ne_zero fun h0 ↦ absurd (h0 ▸ hdvd) (by decide)
  have hgt : 1 < Nat.card (MulAut (Multiplicative (ZMod 4))) :=
    @Finite.one_lt_card _ _ ⟨⟨invAut, 1, hne⟩⟩
  exact (Nat.Prime.eq_one_or_self_of_dvd Nat.prime_two _ hdvd).resolve_left (by omega)

/-- The Klein four-group `Multiplicative (ZMod 2 × ZMod 2)` is a $2$-group. -/
theorem isPGroup_two_multiplicative_zmod_two_prod :
    IsPGroup 2 (Multiplicative (ZMod 2 × ZMod 2)) :=
  IsPGroup.of_card (n := 2)
    (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod]; rfl)

/-- `Multiplicative (ZMod 2 × ZMod 2)` has trivial Frattini subgroup $\Phi = \bot$. -/
theorem frattini_multiplicative_zmod_two_prod :
    frattini (Multiplicative (ZMod 2 × ZMod 2)) = ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact isPGroup_two_multiplicative_zmod_two_prod.frattini_eq_bot_iff.mpr ⟨inferInstance, by decide⟩

/-- `Multiplicative (ZMod 2 × ZMod 2)` has generator rank $2$. -/
theorem rank_multiplicative_zmod_two_prod :
    Group.rank (Multiplicative (ZMod 2 × ZMod 2)) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard := isPGroup_two_multiplicative_zmod_two_prod.index_frattini_eq_pow_rank
  rw [frattini_multiplicative_zmod_two_prod, Subgroup.index_bot,
    Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod] at hcard
  exact (Nat.pow_right_injective (by decide : 2 ≤ 2) hcard).symm

/-- `Multiplicative (ZMod 2 × ZMod 2)` has $1 + 2 = 3$ maximal proper subgroups. -/
theorem natCard_isCoatom_multiplicative_zmod_two_prod :
    Nat.card {M : Subgroup (Multiplicative (ZMod 2 × ZMod 2)) | IsCoatom M} = 3 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [isPGroup_two_multiplicative_zmod_two_prod.natCard_isCoatom_eq_geom_sum,
    rank_multiplicative_zmod_two_prod]; rfl

/-- `Multiplicative (ZMod 2 × ZMod 2)` has automorphism group of order
$6 = |\mathrm{GL}_2(\mathbb{Z} / 2\mathbb{Z})|$. -/
theorem natCard_mulAut_multiplicative_zmod_two_prod :
    Nat.card (MulAut (Multiplicative (ZMod 2 × ZMod 2))) = 6 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let G₂ := Multiplicative (ZMod 2 × ZMod 2)
  let eQuot : G₂ ≃* (G₂ ⧸ frattini G₂) := (QuotientGroup.quotientBot (G := G₂)).symm.trans
    (QuotientGroup.quotientMulEquivOfEq frattini_multiplicative_zmod_two_prod.symm)
  rw [Nat.card_congr (MulAut.congr eQuot).toEquiv,
    isPGroup_two_multiplicative_zmod_two_prod.natCard_mulAut_quotient_frattini,
    rank_multiplicative_zmod_two_prod, Matrix.card_GL_field]; decide

private def orderThreeAutZModTwoProd : MulAut (Multiplicative (ZMod 2 × ZMod 2)) where
  toFun x := Multiplicative.ofAdd (x.toAdd.2, x.toAdd.1 + x.toAdd.2)
  invFun y := Multiplicative.ofAdd (y.toAdd.1 + y.toAdd.2, y.toAdd.1)
  left_inv := by decide
  right_inv := by decide
  map_mul' := by decide

/-- Witness for Burnside's $p'$-automorphism theorem on `Multiplicative (ZMod 2 × ZMod 2)`: there
exists an automorphism of odd order $3$ acting nontrivially on $G / \Phi(G)$. -/
theorem exists_orderOf_eq_three_mapQuotient_frattini_ne_one_zmod_two_prod :
    ∃ α : MulAut (Multiplicative (ZMod 2 × ZMod 2)),
      orderOf α = 3 ∧
        MulAut.mapQuotient (frattini (Multiplicative (ZMod 2 × ZMod 2))) α ≠ 1 := by
  have hpow3 : orderThreeAutZModTwoProd ^ 3 = 1 := MulEquiv.ext (by decide)
  have hne1 : orderThreeAutZModTwoProd ≠ 1 := fun h ↦ by
    have h1 := DFunLike.congr_fun h (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2))
    revert h1; decide
  have hord : orderOf orderThreeAutZModTwoProd = 3 := orderOf_eq_prime hpow3 hne1
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨orderThreeAutZModTwoProd, hord, fun htriv ↦ hne1 <|
    isPGroup_two_multiplicative_zmod_two_prod.eq_one_of_mem_ker_mapQuotient_frattini_of_coprime
      (MonoidHom.mem_ker.mpr htriv) (by rw [hord]; decide)⟩

private lemma isPGroup_two_dihedral_four : IsPGroup 2 (DihedralGroup 4) :=
  IsPGroup.of_card (n := 3) (by rw [DihedralGroup.nat_card]; decide)

/-- In $D_8$ (`DihedralGroup 4`), $\Phi(D_8) = \langle r^2 \rangle$. -/
theorem frattini_dihedralGroup_four :
    frattini (DihedralGroup 4) = Subgroup.zpowers (DihedralGroup.r 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [isPGroup_two_dihedral_four.frattini_eq_top_agemo_sup_commutator]
  refine le_antisymm ?_ (Subgroup.zpowers_le.mpr ?_)
  · rw [sup_le_iff, Subgroup.agemo_le_iff, pow_one, _root_.commutator_def, Subgroup.commutator_le]
    refine ⟨fun x _ ↦ ?_, fun x _ y _ ↦ ?_⟩
    · have hmem : x ^ 2 = 1 ∨ x ^ 2 = DihedralGroup.r 2 := by
        rcases x with i | i <;> fin_cases i <;> decide
      exact hmem.elim (fun h ↦ h ▸ one_mem _) (fun h ↦ h ▸ Subgroup.mem_zpowers _)
    · have hmem : ⁅x, y⁆ = 1 ∨ ⁅x, y⁆ = DihedralGroup.r 2 := by
        rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;> decide
      exact hmem.elim (fun h ↦ h ▸ one_mem _) (fun h ↦ h ▸ Subgroup.mem_zpowers _)
  · rw [show DihedralGroup.r (2 : ZMod 4) = (DihedralGroup.r 1) ^ (2 ^ 1) by decide]
    exact Subgroup.mem_sup_left (Subgroup.pow_mem_agemo (Subgroup.mem_top _))

/-- The Frattini subgroup of `DihedralGroup 4` has cardinality $2$. -/
theorem natCard_frattini_dihedralGroup_four :
    Nat.card (frattini (DihedralGroup 4)) = 2 := by
  rw [frattini_dihedralGroup_four, Nat.card_zpowers]; exact orderOf_eq_prime (by decide) (by decide)

/-- `DihedralGroup 4` has generator rank $2$. -/
theorem rank_dihedralGroup_four : Group.rank (DihedralGroup 4) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmul := (frattini (DihedralGroup 4)).card_mul_index
  rw [natCard_frattini_dihedralGroup_four, isPGroup_two_dihedral_four.index_frattini_eq_pow_rank,
    DihedralGroup.nat_card] at hmul
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) (by omega : 2 ^ Group.rank _ = 2 ^ 2)

/-- `DihedralGroup 4` has $1 + 2 = 3$ maximal proper subgroups. -/
theorem natCard_isCoatom_dihedralGroup_four :
    Nat.card {M : Subgroup (DihedralGroup 4) | IsCoatom M} = 3 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [isPGroup_two_dihedral_four.natCard_isCoatom_eq_geom_sum, rank_dihedralGroup_four]; rfl

private def dihedralFourAut (u : (ZMod 4)ˣ) (k : ZMod 4) : MulAut (DihedralGroup 4) where
  toFun | .r i => .r ((u : ZMod 4) * i) | .sr i => .sr (k + (u : ZMod 4) * i)
  invFun | .r i => .r ((↑u⁻¹ : ZMod 4) * i) | .sr i => .sr ((↑u⁻¹ : ZMod 4) * (i - k))
  left_inv x := by rcases x with i | i <;> simp [← mul_assoc]
  right_inv x := by
    rcases x with i | i
    · simp [← mul_assoc]
    · simp only; congr 1
      calc k + (u : ZMod 4) * ((↑u⁻¹ : ZMod 4) * (i - k))
          = k + ((u : ZMod 4) * (↑u⁻¹ : ZMod 4)) * (i - k) := by ring
        _ = i := by rw [Units.mul_inv]; ring
  map_mul' x y := by
    rcases x with i | i <;> rcases y with j | j <;>
      simp only [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
        DihedralGroup.sr_mul_sr, DihedralGroup.r.injEq, DihedralGroup.sr.injEq] <;> ring

private lemma units_zmod_four (u : (ZMod 4)ˣ) : (u : ZMod 4) = 1 ∨ (u : ZMod 4) = 3 := by
  rcases u with ⟨v, w, hvw, _⟩; revert w hvw; fin_cases v <;> decide

private lemma dihedralFour_closure_r1_sr0 :
    Subgroup.closure ({DihedralGroup.r 1, DihedralGroup.sr 0} : Set (DihedralGroup 4)) = ⊤ := by
  rw [Subgroup.eq_top_iff']; intro x
  have hr1 := Subgroup.subset_closure
    (Set.mem_insert (DihedralGroup.r 1) ({DihedralGroup.sr (0 : ZMod 4)} : Set _))
  have hsr0 := Subgroup.subset_closure
    (Set.mem_insert_of_mem (DihedralGroup.r (1 : ZMod 4)) (rfl : DihedralGroup.sr 0 ∈ {_}))
  rcases x with i | i
  · exact (by fin_cases i <;> decide : DihedralGroup.r i = (.r 1) ^ i.val) ▸ pow_mem hr1 _
  · exact (by fin_cases i <;> decide : DihedralGroup.sr i = .sr 0 * (.r 1) ^ i.val) ▸
      mul_mem hsr0 (pow_mem hr1 _)

private lemma dihedralFourAut_bijective :
    Function.Bijective (fun p : (ZMod 4)ˣ × ZMod 4 ↦ dihedralFourAut p.1 p.2) := by
  refine ⟨fun ⟨u₁, k₁⟩ ⟨u₂, k₂⟩ h ↦ ?_, fun α ↦ ?_⟩
  · have hr1 := DFunLike.congr_fun h (.r 1)
    have hsr0 := DFunLike.congr_fun h (.sr 0)
    simp only [dihedralFourAut, MulEquiv.coe_mk, Equiv.coe_fn_mk, mul_one, mul_zero, add_zero,
      DihedralGroup.r.injEq, DihedralGroup.sr.injEq] at hr1 hsr0
    exact Prod.ext (Units.ext hr1) hsr0
  · have hsq_ne : (α (.r 1)) ^ 2 ≠ 1 := fun h1 ↦ (by decide : (DihedralGroup.r 1 : _) ^ 2 ≠ 1)
      (α.injective ((map_pow α _ 2).trans (h1.trans (map_one α).symm)))
    have hr1 : α (.r 1) = .r 1 ∨ α (.r 1) = .r 3 := by
      revert hsq_ne; generalize α (.r 1) = g; rcases g with i | i <;> fin_cases i <;> decide
    have hsr0 : ∃ k : ZMod 4, α (.sr 0) = .sr k := by
      rcases h : α (.sr 0) with k | k
      · exfalso
        have hcomm : α (.r 1) * α (.sr 0) = α (.sr 0) * α (.r 1) := by
          rcases hr1 with h1 | h3 <;> [rw [h1, h]; rw [h3, h]] <;> fin_cases k <;> decide
        exact (by decide : DihedralGroup.r (1 : ZMod 4) * .sr 0 ≠ .sr 0 * .r 1)
          (α.injective (by rw [map_mul, map_mul, hcomm]))
      · exact ⟨k, rfl⟩
    obtain ⟨k, hk⟩ := hsr0
    let u : (ZMod 4)ˣ := if α (.r 1) = .r 1 then 1 else ⟨3, 3, by decide, by decide⟩
    have hu_r1 : dihedralFourAut u k (.r 1) = α (.r 1) := by
      rcases hr1 with h1 | h3
      · simp [u, h1, dihedralFourAut]
      · simp [u, h3, show DihedralGroup.r (3 : ZMod 4) ≠ .r 1 by decide, dihedralFourAut]
    refine ⟨(u, k), MulEquiv.toMonoidHom_injective <|
      MonoidHom.eq_of_eqOn_dense dihedralFour_closure_r1_sr0 fun x hx ↦ ?_⟩
    rcases hx with rfl | hx0
    · exact hu_r1
    · rw [Set.mem_singleton_iff] at hx0; subst hx0; simp [dihedralFourAut, hk]

/-- The automorphism group of `DihedralGroup 4` has cardinality $8$. -/
theorem natCard_mulAut_dihedralGroup_four :
    Nat.card (MulAut (DihedralGroup 4)) = 8 := by
  rw [← Nat.card_congr (Equiv.ofBijective _ dihedralFourAut_bijective), Nat.card_prod,
    Nat.card_zmod, show Nat.card (ZMod 4)ˣ = 2 by rw [Nat.card_eq_fintype_card]; decide]

private lemma dihedralFourAut_mem_ker_iff (u : (ZMod 4)ˣ) (k : ZMod 4) :
    dihedralFourAut u k ∈ (MulAut.mapQuotient (frattini (DihedralGroup 4))).ker ↔
      k = 0 ∨ k = 2 := by
  rw [MulAut.mem_ker_mapQuotient_iff]
  simp_rw [QuotientGroup.eq, frattini_dihedralGroup_four,
    mem_zpowers_iff_of_sq_eq_one (by decide : (DihedralGroup.r 2 : DihedralGroup 4) ^ 2 = 1)]
  refine ⟨fun h ↦ ?_, fun hk x ↦ ?_⟩
  · have h0 := h (.sr 0)
    change (DihedralGroup.sr (k + (u : ZMod 4) * 0))⁻¹ * .sr 0 = 1 ∨
      (DihedralGroup.sr (k + (u : ZMod 4) * 0))⁻¹ * .sr 0 = .r 2 at h0
    simp only [mul_zero, add_zero, DihedralGroup.inv_sr, DihedralGroup.sr_mul_sr,
      DihedralGroup.one_def, DihedralGroup.r.injEq, zero_sub, neg_eq_zero] at h0
    exact h0.imp id fun h2 ↦ (neg_eq_iff_eq_neg.mp h2).trans (by decide : -(2 : ZMod 4) = 2)
  · rcases x with i | i
    · change (DihedralGroup.r ((u : ZMod 4) * i))⁻¹ * .r i = 1 ∨
        (DihedralGroup.r ((u : ZMod 4) * i))⁻¹ * .r i = .r 2
      simp only [DihedralGroup.inv_r, DihedralGroup.r_mul_r]
      rcases units_zmod_four u with hu | hu <;> rw [hu] <;> fin_cases i <;> decide
    · change (DihedralGroup.sr (k + (u : ZMod 4) * i))⁻¹ * .sr i = 1 ∨
        (DihedralGroup.sr (k + (u : ZMod 4) * i))⁻¹ * .sr i = .r 2
      simp only [DihedralGroup.inv_sr, DihedralGroup.sr_mul_sr]
      rcases hk with rfl | rfl <;>
        (rcases units_zmod_four u with hu | hu <;> rw [hu] <;> fin_cases i <;> decide)

/-- In `DihedralGroup 4`, $|\ker(\mathrm{Aut}(D_8) \to \mathrm{Aut}(D_8 / \Phi(D_8)))| = 4 =
|\Phi(D_8)|^{\mathrm{rank}(D_8)}$, witnessing sharpness of
`MulAut.natCard_ker_mapQuotient_frattini_dvd`. -/
theorem natCard_ker_mapQuotient_frattini_dihedralGroup_four :
    Nat.card (MulAut.mapQuotient (frattini (DihedralGroup 4))).ker = 4 := by
  let eParam := Equiv.ofBijective _ dihedralFourAut_bijective
  let eKer := Equiv.subtypeEquiv eParam fun p ↦ (dihedralFourAut_mem_ker_iff p.1 p.2).symm
  rw [← Nat.card_congr eKer, Nat.card_eq_fintype_card]; decide

end Witnesses

end
