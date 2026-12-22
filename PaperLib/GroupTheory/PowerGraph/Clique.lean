module

public import PaperLib.GroupTheory.PowerGraph.Complement
public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# Cliques, Maximal Cliques, and Independence Numbers of Enhanced Power Graphs

For a finite group `G`, this module establishes the subgroup-lattice characterizations of cliques,
maximal cliques, maximum cliques, and clique numbers of `Group.enhancedPowerGraph G`, together
with the dual characterizations for `(Group.enhancedPowerGraph G)ᶜ` (P. J. Cameron, *Graphs
defined on groups*, International Journal of Group Theory 11(2):53–107, 2022, Proposition 2.4):

1. **Cliques generate cyclic subgroups**: for `S : Set G` in a finite group `G`, `S` is a clique
   of `Group.enhancedPowerGraph G` (or an independent set of `(Group.enhancedPowerGraph G)ᶜ`) iff
   `Subgroup.closure S` is cyclic, hence `S` lies in some `Subgroup.zpowers z`.
2. **Maximal cliques and maximal cyclic subgroups**: inclusion-maximal cliques of
   `Group.enhancedPowerGraph G` (and inclusion-maximal independent sets of
   `(Group.enhancedPowerGraph G)ᶜ`) are the carriers `(M : Set G)` of maximal cyclic subgroups
   `M ≤ G`, inducing `Group.maximalCliqueEnhancedPowerGraphEquiv` and
   `Group.maximalIndepSetEnhancedPowerGraphComplEquiv` onto `Group.maximalCyclicSubgroups G`.
3. **Maximum cliques, `cliqueNum`, and `indepNum`**: for `g : G` of maximum order
   (`∀ x : G, orderOf x ≤ orderOf g`), `(Set.toFinite (Subgroup.zpowers g : Set G)).toFinset` is
   a maximum clique of `Group.enhancedPowerGraph G` and a maximum independent set of
   `(Group.enhancedPowerGraph G)ᶜ`, so `(enhancedPowerGraph G).cliqueNum = orderOf g` and
   `((enhancedPowerGraph G)ᶜ).indepNum = orderOf g`.

## Main declarations

- `Group.isCyclic_closure_of_isClique_enhancedPowerGraph`,
  `Group.isClique_enhancedPowerGraph_iff_isCyclic_closure`,
  `Group.exists_subset_zpowers_of_isClique_enhancedPowerGraph`,
  `Group.isIndepSet_enhancedPowerGraph_compl_iff_isCyclic_closure`.
- `Group.maximal_isClique_enhancedPowerGraph_iff`,
  `Group.maximal_isIndepSet_enhancedPowerGraph_compl_iff`,
  `Group.maximalCliqueEnhancedPowerGraphEquiv`,
  `Group.maximalIndepSetEnhancedPowerGraphComplEquiv` (with `@[simp]` coercion lemmas).
- `Group.isMaximumClique_enhancedPowerGraph_zpowers_of_max_orderOf`,
  `Group.isMaximumIndepSet_enhancedPowerGraph_compl_zpowers_of_max_orderOf`,
  `Group.cliqueNum_enhancedPowerGraph_eq_of_max_orderOf`,
  `Group.indepNum_enhancedPowerGraph_compl_eq_of_max_orderOf`.

## References

* Marco Barbieri, Kamilla Rekvényi, *Elementary proofs of the diameter bounds for the power
  graphs*, arXiv:2411.05429 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Group

/-! ### 1. Cliques of the Enhanced Power Graph Generate Cyclic Subgroups -/

section CliqueClosure
variable {G : Type*} [Group G]

private lemma orderOf_dvd_of_mem_zpowers {u v : G} (h : u ∈ Subgroup.zpowers v) :
    orderOf u ∣ orderOf v := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp h
  rw [← orderOf_pow_natAbs]; exact orderOf_pow_dvd k.natAbs

private lemma mem_zpowers_of_orderOf_dvd_of_isCyclic {C : Type*} [Group C] [Finite C]
    [IsCyclic C] {u v : C} (hdvd : orderOf u ∣ orderOf v) : u ∈ Subgroup.zpowers v := by
  classical
  let _ : Fintype C := Fintype.ofFinite C
  have hsub : (Subgroup.zpowers v : Set C).toFinset ⊆
      Finset.univ.filter (fun a : C ↦ a ^ orderOf v = 1) := fun a ha ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ a,
      orderOf_dvd_iff_pow_eq_one.mp (orderOf_dvd_of_mem_zpowers (Set.mem_toFinset.mp ha))⟩
  have hcard : (Finset.univ.filter (fun a : C ↦ a ^ orderOf v = 1)).card ≤
      (Subgroup.zpowers v : Set C).toFinset.card :=
    (IsCyclic.card_pow_eq_one_le (orderOf_pos v)).trans_eq <|
      (Nat.card_zpowers v).symm.trans <| by
        rw [Nat.card_eq_fintype_card, Set.toFinset_card]; exact Fintype.card_congr (Equiv.refl _)
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have hu : u ∈ Finset.univ.filter (fun a : C ↦ a ^ orderOf v = 1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ u, orderOf_dvd_iff_pow_eq_one.mp hdvd⟩
  exact Set.mem_toFinset.mp (heq ▸ hu)

private lemma mem_zpowers_prime_part_of_clique [Finite G] {S : Set G}
    (hS : (enhancedPowerGraph G).IsClique S) {x y : G} (hx : x ∈ S) (hy : y ∈ S) {p : ℕ}
    (hle : (orderOf x).factorization p ≤ (orderOf y).factorization p) :
    x ^ (orderOf x / p ^ ((orderOf x).factorization p)) ∈
      Subgroup.zpowers (y ^ (orderOf y / p ^ ((orderOf y).factorization p))) := by
  by_cases hxy : x = y
  · exact hxy ▸ Subgroup.mem_zpowers _
  · have hcyc : IsCyclic (Subgroup.closure ({x, y} : Set G)) :=
      (enhancedPowerGraph_adj_iff_isCyclic_closure.mp (hS hx hy hxy)).2
    let C : Subgroup G := Subgroup.closure ({x, y} : Set G)
    let xc : C := ⟨x, Subgroup.subset_closure (by simp)⟩
    let yc : C := ⟨y, Subgroup.subset_closure (by simp)⟩
    set ex := (orderOf x).factorization p
    set ey := (orderOf y).factorization p
    have hxc_ord : orderOf (xc ^ (orderOf x / p ^ ex)) = p ^ ex := by
      rw [← Subgroup.orderOf_coe, Subgroup.coe_pow]
      exact orderOf_pow_orderOf_div (orderOf_pos x).ne' (Nat.ordProj_dvd (orderOf x) p)
    have hyc_ord : orderOf (yc ^ (orderOf y / p ^ ey)) = p ^ ey := by
      rw [← Subgroup.orderOf_coe, Subgroup.coe_pow]
      exact orderOf_pow_orderOf_div (orderOf_pos y).ne' (Nat.ordProj_dvd (orderOf y) p)
    have hmemC : xc ^ (orderOf x / p ^ ex) ∈ Subgroup.zpowers (yc ^ (orderOf y / p ^ ey)) :=
      mem_zpowers_of_orderOf_dvd_of_isCyclic
        (by rw [hxc_ord, hyc_ord]; exact Nat.pow_dvd_pow p hle)
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hmemC
    exact Subgroup.mem_zpowers_iff.mpr ⟨m, congr_arg Subtype.val hm⟩

private def pComplTorsionSubgroup (A : Type*) [Group A] [IsMulCommutative A] {p : ℕ}
    (hp : p.Prime) : Subgroup A where
  carrier := {a : A | ¬ p ∣ orderOf a}
  one_mem' := by simpa using hp.not_dvd_one
  mul_mem' {a b} ha hb hdvd := by
    have hab : Commute a b := isMulCommutative_iff.mp ‹_› a b
    have hpow : (a * b) ^ (orderOf a * orderOf b) = 1 := by
      rw [hab.mul_pow, pow_mul, pow_orderOf_eq_one, one_pow, one_mul, mul_comm (orderOf a),
        pow_mul, pow_orderOf_eq_one, one_pow]
    exact (hp.dvd_mul.mp (hdvd.trans (orderOf_dvd_of_pow_eq_one hpow))).elim ha hb
  inv_mem' {a} ha := by simpa [orderOf_inv] using ha

private lemma not_dvd_card_pComplTorsionSubgroup (A : Type*) [Group A] [IsMulCommutative A]
    [Finite A] {p : ℕ} (hp : p.Prime) : ¬ p ∣ Nat.card (pComplTorsionSubgroup A hp) :=
  fun hdvd ↦ by
    let _ : Fact p.Prime := ⟨hp⟩
    obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' p hdvd
    exact u.property ⟨1, by rw [(Subgroup.orderOf_coe u).trans hu, mul_one]⟩

private lemma prime_pow_dvd_exponent_closure_of_isClique [Finite G] {S : Set G}
    (hS : (enhancedPowerGraph G).IsClique S) (hSne : S.Nonempty)
    [IsMulCommutative (Subgroup.closure S)] {p k : ℕ} (hp : p.Prime)
    (hk : p ^ k ∣ Nat.card (Subgroup.closure S)) :
    p ^ k ∣ Monoid.exponent (Subgroup.closure S) := by
  classical
  let H : Subgroup G := Subgroup.closure S
  let K : Subgroup H := pComplTorsionSubgroup H hp
  obtain ⟨y, hy_fin, hymax⟩ := Finset.exists_max_image (Set.toFinite S).toFinset
    (fun x : G ↦ (orderOf x).factorization p) ((Set.toFinite S).toFinset_nonempty.mpr hSne)
  have hy : y ∈ S := (Set.toFinite S).mem_toFinset.mp hy_fin
  set ey := (orderOf y).factorization p
  let yp : H := (⟨y, Subgroup.subset_closure hy⟩ : H) ^ (orderOf y / p ^ ey)
  have hyp_ord : orderOf yp = p ^ ey := by
    rw [← Subgroup.orderOf_coe, Subgroup.coe_pow]
    exact orderOf_pow_orderOf_div (orderOf_pos y).ne' (Nat.ordProj_dvd (orderOf y) p)
  have hcommH := isMulCommutative_iff.mp (inferInstance : IsMulCommutative H)
  let φ : Subgroup.zpowers yp × K →* H :=
    { toFun := fun q ↦ q.1.val * q.2.val
      map_one' := mul_one 1
      map_mul' := fun q r ↦ by
        change (q.1.val * r.1.val) * (q.2.val * r.2.val) = (q.1.val * q.2.val) * (r.1.val * r.2.val)
        rw [mul_assoc, ← mul_assoc r.1.val, hcommH r.1.val q.2.val, mul_assoc, mul_assoc] }
  have hsurj : Function.Surjective φ := by
    rw [← MonoidHom.range_eq_top, Subgroup.eq_top_iff']
    have hS_sub : S ⊆ (φ.range.map H.subtype : Set G) := fun x hx ↦ by
      let xH : H := ⟨x, Subgroup.subset_closure hx⟩
      suffices hx_mem : xH ∈ φ.range from ⟨xH, hx_mem, rfl⟩
      set ex := (orderOf x).factorization p
      set mx := orderOf x / p ^ ex
      have hex_le : ex ≤ ey := hymax x ((Set.toFinite S).mem_toFinset.mpr hx)
      have hxp_mem : xH ^ mx ∈ Subgroup.zpowers yp := by
        obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp
          (mem_zpowers_prime_part_of_clique hS hx hy hex_le)
        exact Subgroup.mem_zpowers_iff.mpr ⟨m, Subtype.ext hm⟩
      have hxk_mem : xH ^ (p ^ ex) ∈ K := by
        change ¬ p ∣ orderOf (xH ^ (p ^ ex))
        have hpow1 : (xH ^ (p ^ ex)) ^ mx = 1 := by
          rw [← pow_mul, Nat.mul_div_cancel' (Nat.ordProj_dvd (orderOf x) p),
            show orderOf x = orderOf xH from Subgroup.orderOf_coe xH, pow_orderOf_eq_one]
        exact fun hdvd ↦ Nat.not_dvd_ordCompl hp (orderOf_pos x).ne'
          (hdvd.trans (orderOf_dvd_of_pow_eq_one hpow1))
      have hxp_range : xH ^ mx ∈ φ.range := ⟨(⟨xH ^ mx, hxp_mem⟩, 1), mul_one _⟩
      have hxk_range : xH ^ (p ^ ex) ∈ φ.range := ⟨(1, ⟨xH ^ (p ^ ex), hxk_mem⟩), one_mul _⟩
      have hcop : (p ^ ex).Coprime mx :=
        (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp (orderOf_pos x).ne')).pow_left ex
      let a : ℤ := Nat.gcdA (p ^ ex) mx
      let b : ℤ := Nat.gcdB (p ^ ex) mx
      have hbez : (1 : ℤ) = ((p ^ ex : ℕ) : ℤ) * a + (mx : ℤ) * b := by
        rw [← Int.ofNat_one, ← hcop.gcd_eq_one]; exact Nat.gcd_eq_gcd_ab (p ^ ex) mx
      have hx_eq : xH = (xH ^ (p ^ ex)) ^ a * (xH ^ mx) ^ b := by
        conv_lhs =>
          rw [← zpow_one xH, hbez, zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
      exact hx_eq ▸ φ.range.mul_mem (φ.range.zpow_mem hxk_range a) (φ.range.zpow_mem hxp_range b)
    intro h
    obtain ⟨u, hu, huv⟩ := (Subgroup.closure_le _).mpr hS_sub h.property
    exact Subtype.ext huv ▸ hu
  have hcard_dvd : Nat.card H ∣ p ^ ey * Nat.card K := by
    have hquot : Nat.card ((Subgroup.zpowers yp × K) ⧸ φ.ker) = Nat.card H :=
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv
    have hlagr := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
    rw [hquot, Nat.card_prod, Nat.card_zpowers, hyp_ord] at hlagr
    exact ⟨Nat.card φ.ker, hlagr⟩
  have hcop_K : (p ^ k).Coprime (Nat.card K) :=
    (hp.coprime_iff_not_dvd.mpr (not_dvd_card_pComplTorsionSubgroup H hp)).pow_left k
  exact (hcop_K.dvd_of_dvd_mul_right (hk.trans hcard_dvd)).trans
    (hyp_ord ▸ Monoid.order_dvd_exponent yp)

/-- Every clique `S` of `Group.enhancedPowerGraph G` in a finite group `G` generates a cyclic
subgroup `Subgroup.closure S` (Cameron 2022). -/
theorem isCyclic_closure_of_isClique_enhancedPowerGraph [Finite G] {S : Set G}
    (hS : (enhancedPowerGraph G).IsClique S) : IsCyclic (Subgroup.closure S) := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · rw [Subgroup.closure_empty]; infer_instance
  · have hcomm : S.Pairwise Commute := fun a ha b hb hab ↦ by
      obtain ⟨z, ⟨m, rfl⟩, ⟨n, rfl⟩⟩ := (hS ha hb hab).2
      exact Commute.zpow_zpow_self z m n
    let H : Subgroup G := Subgroup.closure S
    have hHcomm : IsMulCommutative H := Subgroup.isMulCommutative_closure hcomm
    let cH : CommGroup H :=
      { (inferInstance : Group H) with mul_comm := isMulCommutative_iff.mp hHcomm }
    have hexp_dvd : Monoid.exponent H ∣ Nat.card H := Group.exponent_dvd_nat_card
    have hcard_ne : Nat.card H ≠ 0 := Nat.card_pos.ne'
    have hexp_ne : Monoid.exponent H ≠ 0 := ne_zero_of_dvd_ne_zero hcard_ne hexp_dvd
    have hcard_dvd : Nat.card H ∣ Monoid.exponent H := by
      rw [← Nat.factorization_le_iff_dvd hcard_ne hexp_ne]
      intro p
      by_cases hp : p.Prime
      · exact (hp.pow_dvd_iff_le_factorization hexp_ne).mp
          (prime_pow_dvd_exponent_closure_of_isClique hS hSne hp (Nat.ordProj_dvd (Nat.card H) p))
      · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact @IsCyclic.of_exponent_eq_card H cH inferInstance (Nat.dvd_antisymm hexp_dvd hcard_dvd)

/-- In a finite group `G`, a subset `S : Set G` is a clique of `Group.enhancedPowerGraph G` if
and only if `Subgroup.closure S` is cyclic. -/
theorem isClique_enhancedPowerGraph_iff_isCyclic_closure [Finite G] {S : Set G} :
    (enhancedPowerGraph G).IsClique S ↔ IsCyclic (Subgroup.closure S) :=
  ⟨isCyclic_closure_of_isClique_enhancedPowerGraph,
    fun hcyc ↦ (isClique_enhancedPowerGraph_of_isCyclic hcyc).subset Subgroup.subset_closure⟩

/-- Every clique `S` of `Group.enhancedPowerGraph G` in a finite group `G` is contained in a
single cyclic subgroup `Subgroup.zpowers z`. -/
theorem exists_subset_zpowers_of_isClique_enhancedPowerGraph [Finite G] {S : Set G}
    (hS : (enhancedPowerGraph G).IsClique S) :
    ∃ z : G, S ⊆ (Subgroup.zpowers z : Set G) := by
  obtain ⟨z, hz⟩ := (Subgroup.closure S).isCyclic_iff_exists_zpowers_eq.mp
    (isCyclic_closure_of_isClique_enhancedPowerGraph hS)
  exact ⟨z, Subgroup.subset_closure.trans hz.symm.le⟩

/-- In a finite group `G`, a subset `S : Set G` is an independent set of
`(Group.enhancedPowerGraph G)ᶜ` if and only if `Subgroup.closure S` is cyclic. -/
theorem isIndepSet_enhancedPowerGraph_compl_iff_isCyclic_closure [Finite G] {S : Set G} :
    ((enhancedPowerGraph G)ᶜ).IsIndepSet S ↔ IsCyclic (Subgroup.closure S) := by
  rw [SimpleGraph.isIndepSet_compl, isClique_enhancedPowerGraph_iff_isCyclic_closure]

end CliqueClosure

/-! ### 2. Maximal Cliques, Maximal Independent Sets, and Maximal Cyclic Subgroups -/

section MaximalCliques
variable {G : Type*} [Group G]

/-- In a finite group `G`, a subset `S : Set G` is an inclusion-maximal clique of
`Group.enhancedPowerGraph G` if and only if `S` is the underlying carrier of a maximal cyclic
subgroup of `G`. -/
theorem maximal_isClique_enhancedPowerGraph_iff [Finite G] {S : Set G} :
    Maximal (enhancedPowerGraph G).IsClique S ↔
      ∃ M : Subgroup G, IsMaximalCyclicSubgroup M ∧ (M : Set G) = S := by
  rw [SimpleGraph.isMaximalClique_iff]
  refine ⟨fun ⟨hS, hmax⟩ ↦ ?_, ?_⟩
  · let M : Subgroup G := Subgroup.closure S
    have hMcyc : IsCyclic M := isCyclic_closure_of_isClique_enhancedPowerGraph hS
    have hMS : (M : Set G) = S :=
      le_antisymm (hmax (M : Set G) (isClique_enhancedPowerGraph_of_isCyclic hMcyc)
        Subgroup.subset_closure) Subgroup.subset_closure
    refine ⟨M, ⟨hMcyc, fun K hK hMK ↦ le_antisymm hMK ?_⟩, hMS⟩
    rw [← SetLike.coe_subset_coe, hMS]
    exact hmax (K : Set G) (isClique_enhancedPowerGraph_of_isCyclic hK) (hMS ▸ hMK)
  · rintro ⟨M, hM, rfl⟩
    refine ⟨isClique_enhancedPowerGraph_of_isCyclic hM.isCyclic, fun T hT hMT ↦ ?_⟩
    have heq : M = Subgroup.closure T :=
      hM.eq_of_le (isCyclic_closure_of_isClique_enhancedPowerGraph hT)
        (hMT.trans Subgroup.subset_closure)
    exact heq ▸ Subgroup.subset_closure

/-- In a finite group `G`, a subset `S : Set G` is an inclusion-maximal independent set of
`(Group.enhancedPowerGraph G)ᶜ` if and only if `S` is the underlying carrier of a maximal cyclic
subgroup of `G`. -/
theorem maximal_isIndepSet_enhancedPowerGraph_compl_iff [Finite G] {S : Set G} :
    Maximal ((enhancedPowerGraph G)ᶜ).IsIndepSet S ↔
      ∃ M : Subgroup G, IsMaximalCyclicSubgroup M ∧ (M : Set G) = S := by
  have hpred : ((enhancedPowerGraph G)ᶜ).IsIndepSet = (enhancedPowerGraph G).IsClique :=
    funext fun T ↦ propext (enhancedPowerGraph G).isIndepSet_compl
  rw [hpred, maximal_isClique_enhancedPowerGraph_iff]

variable (G) in
/-- Canonical equivalence between the maximal cliques of `Group.enhancedPowerGraph G` and
`Group.maximalCyclicSubgroups G` for a finite group `G`, sending `S` to `Subgroup.closure S` and
`M` to `(M : Set G)`. -/
def maximalCliqueEnhancedPowerGraphEquiv [Finite G] :
    {S : Set G // Maximal (enhancedPowerGraph G).IsClique S} ≃ maximalCyclicSubgroups G where
  toFun S := ⟨Subgroup.closure S.val, by
    obtain ⟨M, hM, hMS⟩ := maximal_isClique_enhancedPowerGraph_iff.mp S.property
    rw [mem_maximalCyclicSubgroups_iff, ← hMS, Subgroup.closure_eq]; exact hM⟩
  invFun M := ⟨(M.val : Set G),
    maximal_isClique_enhancedPowerGraph_iff.mpr ⟨M.val, mem_maximalCyclicSubgroups_iff.mp
        M.property, rfl⟩⟩
  left_inv S := by
    ext x; obtain ⟨M, -, hMS⟩ := maximal_isClique_enhancedPowerGraph_iff.mp S.property; simp [← hMS]
  right_inv M := by ext x; simp

/-- Forward coercion of `Group.maximalCliqueEnhancedPowerGraphEquiv` is `Subgroup.closure`. -/
@[simp] theorem maximalCliqueEnhancedPowerGraphEquiv_apply_coe [Finite G]
    (S : {S : Set G // Maximal (enhancedPowerGraph G).IsClique S}) :
    (maximalCliqueEnhancedPowerGraphEquiv G S : Subgroup G) = Subgroup.closure (S : Set G) := by
  rfl

/-- Inverse coercion of `Group.maximalCliqueEnhancedPowerGraphEquiv` is the underlying set. -/
@[simp] theorem maximalCliqueEnhancedPowerGraphEquiv_symm_apply_coe [Finite G]
    (M : maximalCyclicSubgroups G) :
    ((maximalCliqueEnhancedPowerGraphEquiv G).symm M : Set G) = ((M : Subgroup G) : Set G) := by
  rfl

variable (G) in
/-- Canonical equivalence between the maximal independent sets of `(Group.enhancedPowerGraph G)ᶜ`
and `Group.maximalCyclicSubgroups G` for a finite group `G`, sending `S` to `Subgroup.closure S`
and `M` to `(M : Set G)`. -/
def maximalIndepSetEnhancedPowerGraphComplEquiv [Finite G] :
    {S : Set G // Maximal ((enhancedPowerGraph G)ᶜ).IsIndepSet S} ≃ maximalCyclicSubgroups G where
  toFun S := ⟨Subgroup.closure S.val, by
    obtain ⟨M, hM, hMS⟩ := maximal_isIndepSet_enhancedPowerGraph_compl_iff.mp S.property
    rw [mem_maximalCyclicSubgroups_iff, ← hMS, Subgroup.closure_eq]; exact hM⟩
  invFun M := ⟨(M.val : Set G), maximal_isIndepSet_enhancedPowerGraph_compl_iff.mpr
    ⟨M.val, mem_maximalCyclicSubgroups_iff.mp M.property, rfl⟩⟩
  left_inv S := by
    ext x
    obtain ⟨M, -, hMS⟩ := maximal_isIndepSet_enhancedPowerGraph_compl_iff.mp S.property
    simp [← hMS]
  right_inv M := by ext x; simp

/-- Forward coercion of `Group.maximalIndepSetEnhancedPowerGraphComplEquiv` is
`Subgroup.closure`. -/
@[simp] theorem maximalIndepSetEnhancedPowerGraphComplEquiv_apply_coe [Finite G]
    (S : {S : Set G // Maximal ((enhancedPowerGraph G)ᶜ).IsIndepSet S}) :
    (maximalIndepSetEnhancedPowerGraphComplEquiv G S : Subgroup G) =
      Subgroup.closure (S : Set G) := by rfl

/-- Inverse coercion of `Group.maximalIndepSetEnhancedPowerGraphComplEquiv` is the underlying
set. -/
@[simp] theorem maximalIndepSetEnhancedPowerGraphComplEquiv_symm_apply_coe [Finite G]
    (M : maximalCyclicSubgroups G) :
    ((maximalIndepSetEnhancedPowerGraphComplEquiv G).symm M : Set G) =
      ((M : Subgroup G) : Set G) := by rfl

end MaximalCliques

/-! ### 3. Maximum Cliques, Maximum Independent Sets, `cliqueNum`, and `indepNum` -/

section MaximumCliques
variable {G : Type*} [Group G]

private lemma card_toFinset_zpowers [Finite G] (x : G) :
    (Set.toFinite (Subgroup.zpowers x : Set G)).toFinset.card = orderOf x := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  exact (Set.Finite.card_toFinset _).trans
    (Nat.card_eq_fintype_card.symm.trans (Nat.card_zpowers x))

/-- In a finite group `G`, if `g : G` has maximum order (`∀ x : G, orderOf x ≤ orderOf g`), then
`(Set.toFinite (Subgroup.zpowers g : Set G)).toFinset` is a maximum clique of
`Group.enhancedPowerGraph G`. -/
theorem isMaximumClique_enhancedPowerGraph_zpowers_of_max_orderOf [Finite G] {g : G}
    (hg : ∀ x : G, orderOf x ≤ orderOf g) :
    (enhancedPowerGraph G).IsMaximumClique
      (Set.toFinite (Subgroup.zpowers g : Set G)).toFinset := by
  rw [SimpleGraph.isMaximumClique_iff]
  refine ⟨(Set.Finite.coe_toFinset _).symm ▸ isClique_enhancedPowerGraph_zpowers g, fun t ht ↦ ?_⟩
  obtain ⟨z, hz⟩ := exists_subset_zpowers_of_isClique_enhancedPowerGraph ht
  exact (Finset.card_le_card ((Set.toFinite _).subset_toFinset.mpr hz)).trans
    ((card_toFinset_zpowers z).trans_le ((hg z).trans_eq (card_toFinset_zpowers g).symm))

/-- In a finite group `G`, if `g : G` has maximum order (`∀ x : G, orderOf x ≤ orderOf g`), then
`(Set.toFinite (Subgroup.zpowers g : Set G)).toFinset` is a maximum independent set of
`(Group.enhancedPowerGraph G)ᶜ`. -/
theorem isMaximumIndepSet_enhancedPowerGraph_compl_zpowers_of_max_orderOf [Finite G] {g : G}
    (hg : ∀ x : G, orderOf x ≤ orderOf g) :
    ((enhancedPowerGraph G)ᶜ).IsMaximumIndepSet
      (Set.toFinite (Subgroup.zpowers g : Set G)).toFinset :=
  ((enhancedPowerGraph G).isMaximumIndepSet_compl _).mpr
    (isMaximumClique_enhancedPowerGraph_zpowers_of_max_orderOf hg)

/-- In a finite group `G`, if `g : G` has maximum order (`∀ x : G, orderOf x ≤ orderOf g`), then
`(Group.enhancedPowerGraph G).cliqueNum = orderOf g`. -/
theorem cliqueNum_enhancedPowerGraph_eq_of_max_orderOf [Finite G] {g : G}
    (hg : ∀ x : G, orderOf x ≤ orderOf g) : (enhancedPowerGraph G).cliqueNum = orderOf g :=
  ((enhancedPowerGraph G).maximumClique_card_eq_cliqueNum _
    (isMaximumClique_enhancedPowerGraph_zpowers_of_max_orderOf hg)).symm.trans
    (card_toFinset_zpowers g)

/-- In a finite group `G`, if `g : G` has maximum order (`∀ x : G, orderOf x ≤ orderOf g`), then
`((Group.enhancedPowerGraph G)ᶜ).indepNum = orderOf g`. -/
theorem indepNum_enhancedPowerGraph_compl_eq_of_max_orderOf [Finite G] {g : G}
    (hg : ∀ x : G, orderOf x ≤ orderOf g) : ((enhancedPowerGraph G)ᶜ).indepNum = orderOf g :=
  SimpleGraph.indepNum_compl.trans (cliqueNum_enhancedPowerGraph_eq_of_max_orderOf hg)

end MaximumCliques

/-! ### 4. Concrete Non-Vacuity Witnesses on the Klein Four-Group -/

section KleinFourWitnesses

private lemma sq_eq_one_klein_four
    (w : Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) : w ^ 2 = 1 := by revert w; decide

private lemma mem_zpowers_klein_four_iff
    (z x : Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :
    x ∈ Subgroup.zpowers z ↔ x = 1 ∨ x = z := by
  refine ⟨fun hx ↦ ?_, by rintro (rfl | rfl); exacts [one_mem _, Subgroup.mem_zpowers _]⟩
  obtain ⟨n, hn⟩ := mem_powers_iff_mem_zpowers.mpr hx
  dsimp only at hn; subst hn
  have hpow : z ^ n = z ^ (n % 2) := by
    conv_lhs => rw [← Nat.div_add_mod n 2]
    rw [pow_add, pow_mul, sq_eq_one_klein_four z, one_pow, one_mul]
  rw [hpow]; rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

/-- In the Klein four-group `Multiplicative (ZMod 2) × Multiplicative (ZMod 2)`, the full vertex
set `Set.univ` is not a clique of `Group.enhancedPowerGraph`. -/
theorem not_isClique_enhancedPowerGraph_univ_klein_four :
    ¬ (enhancedPowerGraph (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))).IsClique
      Set.univ := by
  intro hcliq
  let u : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) := (Multiplicative.ofAdd 1, 1)
  let v : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) := (1, Multiplicative.ofAdd 1)
  have huv : u ≠ v := by decide
  obtain ⟨z, huz, hvz⟩ := (hcliq (Set.mem_univ u) (Set.mem_univ v) huv).2
  have huz' : u = z := ((mem_zpowers_klein_four_iff z u).mp huz).resolve_left (by decide)
  have hvz' : v = z := ((mem_zpowers_klein_four_iff z v).mp hvz).resolve_left (by decide)
  exact huv (huz'.trans hvz'.symm)

/-- In the Klein four-group `Multiplicative (ZMod 2) × Multiplicative (ZMod 2)`, the cyclic
subgroup generated by `(Multiplicative.ofAdd 1, 1)` is an inclusion-maximal clique of
`Group.enhancedPowerGraph`. -/
theorem maximal_isClique_enhancedPowerGraph_zpowers_fst_klein_four :
    Maximal
      (enhancedPowerGraph (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))).IsClique
      (Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod 2), (1 : Multiplicative (ZMod 2))) :
        Set (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) := by
  let u : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) := (Multiplicative.ofAdd 1, 1)
  rw [maximal_isClique_enhancedPowerGraph_iff]
  refine ⟨Subgroup.zpowers u, ⟨Subgroup.isCyclic_zpowers u, fun K hK hle ↦ ?_⟩, rfl⟩
  obtain ⟨z, rfl⟩ := K.isCyclic_iff_exists_zpowers_eq.mp hK
  rw [((mem_zpowers_klein_four_iff z u).mp (hle (Subgroup.mem_zpowers u))).resolve_left (by decide)]

end KleinFourWitnesses

end Group
