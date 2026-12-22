module

public import PaperLib.GroupTheory.PGroup.Frattini
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.GroupTheory.PGroup

import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra

/-!
# Subgroup-Level Congruences and the Möbius Function of Finite $p$-Groups

For a finite $p$-group $G$ ($p$ prime), we establish:
1. Index-$p$ normalizer containment (`K ≤ H.normalizer` when `H ≤ K` and `[K : H] = p`),
   existence of index-$p$ overgroups (`H < L ≤ K` with `|L| = p |H|`), and conjugation parity
   (`|S| ≡ |{H ∈ S | H ◁ G}| (mod p)` for any conjugation-invariant family `S` of subgroups).
2. Sylow–Kulakoff–Berkovich subgroup-level congruences: for every subgroup `H ≤ G` and every
   `k` with `|H| ≤ p^k ≤ |G|`, the number of subgroups `K` with `H ≤ K` and `|K| = p^k` is
   congruent to `1 (mod p)`, with specializations to all subgroups and normal subgroups of
   order `p^k`.
3. The Hall–Kratzer–Thévenaz formula for the Möbius function `IncidenceAlgebra.mu ℤ H K` on
   the subgroup lattice `Subgroup G`: `μ(H, K) = 0` unless `Φ(K) ≤ H`, in which case
   `μ(H, K) = (-1)^r p^{r choose 2}` where `[K : H] = p^r`, yielding `p ∣ μ(H, K)` whenever
   `p^2 |H| ≤ |K|`.
4. Concrete finite $2$-group witnesses on `Multiplicative (ZMod 2 × ZMod 2)` and
   `DihedralGroup 4`.

All results are proved under standard Lean axioms.

## Main declarations

* `IsPGroup.normal_subgroupOf_of_card_eq_prime_mul`,
  `IsPGroup.le_normalizer_of_card_eq_prime_mul`,
  `IsPGroup.exists_lt_card_eq_prime_mul`,
  `IsPGroup.card_eq_card_normal_modEq`,
  `IsPGroup.prime_dvd_card_nonnormal`.
* `IsPGroup.card_isCoatom_ge_modEq_one`,
  `IsPGroup.card_subgroups_ge_card_eq_pow_modEq_one`,
  `IsPGroup.card_subgroups_card_eq_pow_modEq_one`,
  `IsPGroup.card_normal_subgroups_card_eq_pow_modEq_one`.
* `IsPGroup.mu_of_card_eq_prime_mul`, `IsPGroup.mu_eq_zero_of_not_frattini_le`,
  `IsPGroup.mu_eq_neg_one_pow_mul_prime_pow`, `IsPGroup.mu_eq_ite`,
  `IsPGroup.prime_dvd_mu_of_prime_sq_mul_le`.
* `IsPGroup.mu_bot_top_multiplicative_zmod_two_prod`,
  `IsPGroup.mu_bot_top_dihedralGroup_four`,
  `IsPGroup.mu_frattini_top_dihedralGroup_four`,
  `IsPGroup.card_subgroups_card_eq_two_dihedralGroup_four_modEq_one`.

## References

* Stefanos Aivazidis, Maria Loukaki, *Subgroup congruences for groups of prime power order*,
  arXiv:2201.07504 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace IsPGroup

section IndexPrimeAndConjugation

variable {G : Type*} [Group G] {p : ℕ} [Fact p.Prime]

private lemma natCard_subgroupOf_of_le {H K : Subgroup G} (hHK : H ≤ K) :
    Nat.card (H.subgroupOf K) = Nat.card H :=
  Nat.card_congr (Subgroup.subgroupOfEquivOfLe hHK).toEquiv

/-- In a finite $p$-group, if $H \le K$ and $|K| = p |H|$, then $H$ is normal in $K$. -/
theorem normal_subgroupOf_of_card_eq_prime_mul [Finite G] (hG : IsPGroup p G)
    {H K : Subgroup G} (hHK : H ≤ K) (hcard : Nat.card K = p * Nat.card H) :
    (H.subgroupOf K).Normal := by
  have hK : IsPGroup p K := hG.to_subgroup K
  have : Group.IsNilpotent K := hK.isNilpotent
  have hidx : (H.subgroupOf K).index = p := by
    have hmul := (H.subgroupOf K).index_mul_card
    rw [natCard_subgroupOf_of_le hHK, hcard] at hmul
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos hmul
  have hcoatom : IsCoatom (H.subgroupOf K) :=
    Subgroup.isCoatom_of_index_prime (by rw [hidx]; exact Fact.out)
  exact (hK.normal_and_index_eq_prime_of_isCoatom hcoatom).1

/-- In a finite $p$-group, if $H \le K$ and $|K| = p |H|$, then $K \le N_G(H)$. -/
theorem le_normalizer_of_card_eq_prime_mul [Finite G] (hG : IsPGroup p G)
    {H K : Subgroup G} (hHK : H ≤ K) (hcard : Nat.card K = p * Nat.card H) :
    K ≤ Subgroup.normalizer (H : Set G) := by
  have hnorm : (H.subgroupOf K).Normal :=
    hG.normal_subgroupOf_of_card_eq_prime_mul hHK hcard
  intro k hk
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · intro hx
    have hmem : (⟨x, hHK hx⟩ : K) ∈ H.subgroupOf K := hx
    exact hnorm.conj_mem ⟨x, hHK hx⟩ hmem ⟨k, hk⟩
  · intro hkx
    have hmem : (⟨k * x * k⁻¹, hHK hkx⟩ : K) ∈ H.subgroupOf K := hkx
    have hconj := hnorm.conj_mem ⟨k * x * k⁻¹, hHK hkx⟩ hmem ⟨k⁻¹, K.inv_mem hk⟩
    change k⁻¹ * (k * x * k⁻¹) * (k⁻¹)⁻¹ ∈ H at hconj
    simpa [mul_assoc] using hconj

/-- In a finite $p$-group, every strict inclusion $H < K$ admits an intermediate subgroup
$H < L \le K$ with $|L| = p |H|$. -/
theorem exists_lt_card_eq_prime_mul [Finite G] (hG : IsPGroup p G)
    {H K : Subgroup G} (hHK : H < K) :
    ∃ L : Subgroup G, H < L ∧ L ≤ K ∧ Nat.card L = p * Nat.card H := by
  have hK : IsPGroup p K := hG.to_subgroup K
  have : Group.IsNilpotent K := hK.isNilpotent
  have hH'_lt : H.subgroupOf K < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    apply hHK.ne
    have h1 : (H.subgroupOf K).map K.subtype = K := by
      rw [htop, Subgroup.map_top, Subgroup.range_subtype]
    rw [Subgroup.map_subgroupOf_eq_of_le hHK.le] at h1
    exact h1
  have hlt_norm : H.subgroupOf K < Subgroup.normalizer (H.subgroupOf K : Set K) :=
    Group.normalizerCondition_of_isNilpotent _ hH'_lt
  let N : Subgroup G := (Subgroup.normalizer (H.subgroupOf K : Set K)).map K.subtype
  have hHN : H < N := by
    rw [← Subgroup.map_subgroupOf_eq_of_le hHK.le]
    refine lt_of_le_of_ne (Subgroup.map_mono hlt_norm.le) fun heq ↦ hlt_norm.ne ?_
    exact Subgroup.map_injective K.subtype_injective heq
  have hNK : N ≤ K := by
    rintro _ ⟨x, -, rfl⟩
    exact x.property
  have hnorm : (H.subgroupOf N).Normal := by
    refine ⟨fun x hx g ↦ ?_⟩
    rcases g.property with ⟨k, hk, hkg⟩
    have hmem : (⟨(x : G), hHK.le hx⟩ : K) ∈ H.subgroupOf K := hx
    have hconj : k * ⟨(x : G), hHK.le hx⟩ * k⁻¹ ∈ H.subgroupOf K :=
      (Subgroup.mem_normalizer_iff.mp hk ⟨(x : G), hHK.le hx⟩).mp hmem
    change (g : G) * (x : G) * (g : G)⁻¹ ∈ H
    rw [← hkg]
    exact hconj
  have hQ_p : IsPGroup p (N ⧸ H.subgroupOf N) := (hG.to_subgroup N).to_quotient _
  have hQ_nontriv : Nontrivial (N ⧸ H.subgroupOf N) := by
    rw [QuotientGroup.nontrivial_iff]
    intro htop
    apply hHN.ne
    have h1 : (H.subgroupOf N).map N.subtype = N := by
      rw [htop, Subgroup.map_top, Subgroup.range_subtype]
    rw [Subgroup.map_subgroupOf_eq_of_le hHN.le] at h1
    exact h1
  have hp_dvd : p ∣ Nat.card (N ⧸ H.subgroupOf N) := by
    rcases hQ_p.card_eq_or_dvd with h1 | hdvd
    · exfalso
      have hcard_gt : 1 < Nat.card (N ⧸ H.subgroupOf N) := Finite.one_lt_card
      omega
    · exact hdvd
  obtain ⟨q, hq⟩ := exists_prime_orderOf_dvd_card' p hp_dvd
  let P : Subgroup (N ⧸ H.subgroupOf N) := Subgroup.zpowers q
  have hP_card : Nat.card P = p := by
    rw [Nat.card_zpowers, hq]
  let L₀ : Subgroup N := P.comap (QuotientGroup.mk' (H.subgroupOf N))
  let L : Subgroup G := L₀.map N.subtype
  have hHL : H ≤ L := by
    intro x hx
    refine ⟨⟨x, hHN.le hx⟩, ?_, rfl⟩
    change QuotientGroup.mk' (H.subgroupOf N) ⟨x, hHN.le hx⟩ ∈ P
    have h1 : QuotientGroup.mk' (H.subgroupOf N) ⟨x, hHN.le hx⟩ = 1 :=
      (QuotientGroup.eq_one_iff _).mpr hx
    rw [h1]
    exact P.one_mem
  have hLK : L ≤ K := le_trans (by rintro _ ⟨x, -, rfl⟩; exact x.property) hNK
  have hL_card : Nat.card L = p * Nat.card H := by
    have h1 : Nat.card L = Nat.card L₀ :=
      Nat.card_congr (Subgroup.equivMapOfInjective L₀ N.subtype N.subtype_injective).symm.toEquiv
    have hker : (H.subgroupOf N) ≤ L₀ := by
      intro x hx
      change QuotientGroup.mk' (H.subgroupOf N) x ∈ P
      have hq1 : QuotientGroup.mk' (H.subgroupOf N) x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
      rw [hq1]
      exact P.one_mem
    have h2 : Nat.card L₀ = Nat.card P * Nat.card (H.subgroupOf N) := by
      let f : L₀ →* P :=
        ((QuotientGroup.mk' (H.subgroupOf N)).comp L₀.subtype).codRestrict P fun x ↦ x.property
      have hfsurj : Function.Surjective f := by
        rintro ⟨y, hy⟩
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (H.subgroupOf N) y
        exact ⟨⟨x, hy⟩, rfl⟩
      have hker_eq : f.ker = (H.subgroupOf N).subgroupOf L₀ := by
        ext ⟨x, hx⟩
        rw [MonoidHom.mem_ker, Subtype.ext_iff]
        change QuotientGroup.mk' (H.subgroupOf N) x = 1 ↔ x ∈ H.subgroupOf N
        exact QuotientGroup.eq_one_iff x
      have hcard_quot := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
      have hquot : Nat.card (L₀ ⧸ f.ker) = Nat.card P :=
        Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hfsurj).toEquiv
      rw [hquot, hker_eq, natCard_subgroupOf_of_le hker] at hcard_quot
      exact hcard_quot
    rw [h1, h2, hP_card, natCard_subgroupOf_of_le hHN.le]
  have hHL_lt : H < L := by
    refine lt_of_le_of_ne hHL fun heq ↦ ?_
    rw [heq] at hL_card
    have hpos : 0 < Nat.card L := Nat.card_pos
    have hp_gt : 1 < p := (Fact.out : p.Prime).one_lt
    nlinarith
  exact ⟨L, hHL_lt, hLK, hL_card⟩

private lemma normal_iff_forall_conj_map_eq (H : Subgroup G) :
    H.Normal ↔ ∀ g : G, H.map (MulAut.conj g).toMonoidHom = H := by
  constructor
  · intro hN g
    ext x
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hN.conj_mem y hy g
    · intro hx
      refine ⟨g⁻¹ * x * g, ?_, by group⟩
      simpa using hN.conj_mem x hx g⁻¹
  · intro h
    refine ⟨fun n hn g ↦ ?_⟩
    rw [← h g]
    exact ⟨n, hn, rfl⟩

/-- **Conjugation parity on subgroups**: if $S$ is a conjugation-invariant family of subgroups of a
finite $p$-group $G$, then $|S| \equiv |\{H \in S \mid H \trianglelefteq G\}| \pmod{p}$. -/
theorem card_eq_card_normal_modEq [Finite G] (hG : IsPGroup p G) (S : Set (Subgroup G))
    (hS : ∀ (g : G) (H : Subgroup G), H ∈ S → H.map (MulAut.conj g).toMonoidHom ∈ S) :
    Nat.card S ≡ Nat.card {H : Subgroup G | H ∈ S ∧ H.Normal} [MOD p] := by
  let : MulAction G S :=
    { smul := fun g H ↦ ⟨H.val.map (MulAut.conj g).toMonoidHom, hS g H.val H.property⟩
      one_smul := fun H ↦ Subtype.ext <| by
        change H.val.map (MulAut.conj 1).toMonoidHom = H.val
        rw [map_one]
        exact Subgroup.map_id H.val
      mul_smul := fun g₁ g₂ H ↦ Subtype.ext <| by
        change H.val.map (MulAut.conj (g₁ * g₂)).toMonoidHom =
          (H.val.map (MulAut.conj g₂).toMonoidHom).map (MulAut.conj g₁).toMonoidHom
        rw [map_mul, Subgroup.map_map]
        rfl }
  have hmod := hG.card_modEq_card_fixedPoints (α := S)
  have heq : Nat.card (MulAction.fixedPoints G S) =
      Nat.card {H : Subgroup G | H ∈ S ∧ H.Normal} := by
    refine Nat.card_congr
      { toFun := fun x ↦ ⟨x.val.val, x.val.property,
          (normal_iff_forall_conj_map_eq x.val.val).mpr fun g ↦
          congrArg Subtype.val (x.property g)⟩
        invFun := fun y ↦ ⟨⟨y.val, y.property.1⟩, fun g ↦ Subtype.ext <|
          (normal_iff_forall_conj_map_eq y.val).mp y.property.2 g⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rwa [heq] at hmod

/-- If a conjugation-invariant family of subgroups of a finite $p$-group contains no normal
subgroup, then $p$ divides its cardinality. -/
theorem prime_dvd_card_nonnormal [Finite G] (hG : IsPGroup p G) (S : Set (Subgroup G))
    (hS : ∀ (g : G) (H : Subgroup G), H ∈ S → H.map (MulAut.conj g).toMonoidHom ∈ S)
    (hnon : ∀ H ∈ S, ¬ H.Normal) : p ∣ Nat.card S := by
  have hmod := hG.card_eq_card_normal_modEq S hS
  have hempty : IsEmpty {H : Subgroup G | H ∈ S ∧ H.Normal} :=
    ⟨fun ⟨H, hHS, hHN⟩ ↦ hnon H hHS hHN⟩
  have h0 : Nat.card {H : Subgroup G | H ∈ S ∧ H.Normal} = 0 := Nat.card_of_isEmpty
  rw [h0] at hmod
  exact Nat.modEq_zero_iff_dvd.mp hmod

end IndexPrimeAndConjugation

section SubgroupLevelCongruence

universe u

variable {p : ℕ} [Fact p.Prime]

private lemma normal_of_commutator_le {G : Type*} [Group G] {N : Subgroup G}
    (hN : commutator G ≤ N) : N.Normal := by
  refine ⟨fun x hx g ↦ ?_⟩
  have hcomm := Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top x)
  rw [commutatorElement_def] at hcomm
  have hmul : (g * x * g⁻¹ * x⁻¹) * x ∈ N := N.mul_mem (hN hcomm) hx
  simpa [mul_assoc] using hmul

private lemma isCoatom_comap_mk'_iff {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (M : Subgroup (G ⧸ N)) :
    IsCoatom (M.comap (QuotientGroup.mk' N)) ↔ IsCoatom M := by
  let e := QuotientGroup.comapMk'OrderIso N
  constructor
  · intro hM
    refine ⟨fun htop ↦ hM.1 ?_, fun L hML ↦ ?_⟩
    · rw [htop, Subgroup.comap_top]
    · have hlt : M.comap (QuotientGroup.mk' N) < L.comap (QuotientGroup.mk' N) :=
        e.strictMono hML
      have htop : L.comap (QuotientGroup.mk' N) = ⊤ := hM.2 _ hlt
      exact e.injective (Subtype.ext <| by
        change L.comap (QuotientGroup.mk' N) = (⊤ : Subgroup (G ⧸ N)).comap (QuotientGroup.mk' N)
        rw [htop, Subgroup.comap_top])
  · intro hM
    refine ⟨fun htop ↦ hM.1 ?_, fun L hML ↦ ?_⟩
    · exact e.injective (Subtype.ext <| by
        change M.comap (QuotientGroup.mk' N) = (⊤ : Subgroup (G ⧸ N)).comap (QuotientGroup.mk' N)
        rw [htop, Subgroup.comap_top])
    · have hNL : N ≤ L := le_trans (QuotientGroup.le_comap_mk' N M) hML.le
      let L' : Subgroup (G ⧸ N) := e.symm ⟨L, hNL⟩
      have hL'_eq : L'.comap (QuotientGroup.mk' N) = L :=
        congrArg Subtype.val (e.apply_symm_apply ⟨L, hNL⟩)
      have hML' : M < L' := by
        rw [← e.lt_iff_lt]
        exact Subtype.mk_lt_mk.mpr (by simpa [e, hL'_eq] using hML)
      have hL'_top : L' = ⊤ := hM.2 _ hML'
      rw [← hL'_eq, hL'_top, Subgroup.comap_top]

/-- For every proper subgroup $H < G$ of a finite $p$-group $G$, the number of maximal subgroups
containing $H$ is congruent to $1 \pmod{p}$. -/
theorem card_isCoatom_ge_modEq_one {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G)
    {H : Subgroup G} (hH : H < ⊤) :
    Nat.card {M : Subgroup G | H ≤ M ∧ IsCoatom M} ≡ 1 [MOD p] := by
  let N : Subgroup G := H ⊔ frattini G
  have hN_norm : N.Normal :=
    normal_of_commutator_le (le_trans hG.commutator_le_frattini le_sup_right)
  have hN_lt : N < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    exact hH.ne (frattini_nongenerating htop)
  have hcard_eq : Nat.card {M : Subgroup G | H ≤ M ∧ IsCoatom M} =
      Nat.card {M' : Subgroup (G ⧸ N) | IsCoatom M'} := by
    let e := QuotientGroup.comapMk'OrderIso N
    refine Nat.card_congr
      { toFun := fun M ↦
          let x : Set.Ici N :=
              ⟨M.val, Set.mem_Ici.mpr (sup_le M.property.1 (frattini_le_coatom M.property.2))⟩
          ⟨e.symm x, by
            change IsCoatom (e.symm x)
            rw [← isCoatom_comap_mk'_iff N]
            have hval : (e.symm x).comap (QuotientGroup.mk' N) = M.val :=
              congrArg Subtype.val (e.apply_symm_apply x)
            rw [hval]
            exact M.property.2⟩
        invFun := fun M' ↦ ⟨M'.val.comap (QuotientGroup.mk' N),
          le_trans le_sup_left (QuotientGroup.le_comap_mk' N M'.val),
          (isCoatom_comap_mk'_iff N M'.val).mpr M'.property⟩
        left_inv := fun M ↦ Subtype.ext <| by
          let x : Set.Ici N :=
              ⟨M.val, Set.mem_Ici.mpr (sup_le M.property.1 (frattini_le_coatom M.property.2))⟩
          exact congrArg (Subtype.val : Set.Ici N → Subgroup G) (e.apply_symm_apply x)
        right_inv := fun M' ↦ Subtype.ext (e.symm_apply_apply M'.val) }
  rw [hcard_eq]
  have hQ : IsPGroup p (G ⧸ N) := hG.to_quotient N
  rw [hQ.natCard_isCoatom_eq_geom_sum]
  have hQ_nontriv : Nontrivial (G ⧸ N) := by
    rw [QuotientGroup.nontrivial_iff]
    exact hN_lt.ne
  have hrank_pos : 0 < Group.rank (G ⧸ N) := by
    by_contra h0
    have hr : Group.rank (G ⧸ N) = 0 := Nat.eq_zero_of_not_pos h0
    have hidx := hQ.index_frattini_eq_pow_rank
    rw [hr, pow_zero] at hidx
    have hfrat_top : frattini (G ⧸ N) = ⊤ := Subgroup.index_eq_one.mp hidx
    have hbot_top : (⊥ : Subgroup (G ⧸ N)) = ⊤ :=
      frattini_nongenerating (by simp [hfrat_top])
    exact (bot_ne_top (α := Subgroup (G ⧸ N))) hbot_top
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hrank_pos.ne'
  rw [hd, Finset.sum_range_succ', pow_zero]
  have hsum_dvd : p ∣ ∑ i ∈ Finset.range d, p ^ (i + 1) := by
    refine Finset.dvd_sum fun i _ ↦ ?_
    rw [pow_succ']
    exact dvd_mul_right p (p ^ i)
  obtain ⟨m, hm⟩ := hsum_dvd
  rw [hm]
  change (p * m + 1) % p = 1 % p
  rw [Nat.mul_add_mod]

omit [Fact p.Prime] in
private lemma sum_modEq_card_of_forall_modEq_one {α : Type*} (s : Finset α) (f : α → ℕ)
    (hf : ∀ x ∈ s, f x ≡ 1 [MOD p]) :
    ∑ x ∈ s, f x ≡ s.card [MOD p] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 : f a ≡ 1 [MOD p] := hf a (Finset.mem_insert_self a s)
    have h2 : ∑ x ∈ s, f x ≡ s.card [MOD p] :=
      ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    simpa [add_comm] using h1.add h2

/-- **Sylow–Kulakoff–Berkovich subgroup-level congruence**: in a finite $p$-group $G$, for every
subgroup $H \le G$ and every $k \in \mathbb{N}$ with $|H| \le p^k \le |G|$, the number of
subgroups $K$ with $H \le K$ and $|K| = p^k$ is congruent to $1 \pmod{p}$. -/
theorem card_subgroups_ge_card_eq_pow_modEq_one {G : Type u} [Group G] [Finite G]
    (hG : IsPGroup p G) (H : Subgroup G) {k : ℕ} (hH : Nat.card H ≤ p ^ k)
    (hG' : p ^ k ≤ Nat.card G) :
    Nat.card {K : Subgroup G | H ≤ K ∧ Nat.card K = p ^ k} ≡ 1 [MOD p] := by
  suffices hmain : ∀ n : ℕ, ∀ (G : Type u) [Group G] [Finite G],
      Nat.card G = n → IsPGroup p G → ∀ (H : Subgroup G),
      Nat.card H ≤ p ^ k → p ^ k ≤ Nat.card G →
      Nat.card {K : Subgroup G | H ≤ K ∧ Nat.card K = p ^ k} ≡ 1 [MOD p] from
    hmain (Nat.card G) G rfl hG H hH hG'
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ hcardG hG H hH hG'
    classical
    rcases eq_or_lt_of_le hG' with heq | hlt
    · have huniq : {K : Subgroup G | H ≤ K ∧ Nat.card K = p ^ k} = {⊤} := by
        ext K
        simp only [Set.mem_singleton_iff]
        constructor
        · rintro ⟨-, hKcard⟩
          exact Subgroup.eq_top_of_card_eq K (hKcard.trans heq)
        · rintro rfl
          exact ⟨le_top, by rw [Subgroup.card_top, heq]⟩
      rw [huniq, Nat.card_unique]
    · let S : Set (Subgroup G) := {K : Subgroup G | H ≤ K ∧ Nat.card K = p ^ k}
      let T : Set (Subgroup G) := {M : Subgroup G | H ≤ M ∧ IsCoatom M}
      have : Fintype (Subgroup G) := Fintype.ofFinite (Subgroup G)
      let s : Finset (Subgroup G) := S.toFinset
      let t : Finset (Subgroup G) := T.toFinset
      have hH_lt : H < ⊤ := by
        rw [lt_top_iff_ne_top]
        intro htop
        rw [htop, Subgroup.card_top] at hH
        omega
      have hdouble :
          ∑ K ∈ s, (t.filter (fun M ↦ K ≤ M)).card =
            ∑ M ∈ t, (s.filter (fun K ↦ K ≤ M)).card := by
        simp_rw [Finset.card_filter]
        rw [Finset.sum_comm]
      have hlhs : ∑ K ∈ s, (t.filter (fun M ↦ K ≤ M)).card ≡ s.card [MOD p] := by
        refine sum_modEq_card_of_forall_modEq_one s _ fun K hKs ↦ ?_
        have hKS : K ∈ S := Set.mem_toFinset.mp hKs
        have hK_lt : K < ⊤ := by
          rw [lt_top_iff_ne_top]
          intro htop
          have hKcard : Nat.card K = p ^ k := hKS.2
          rw [htop, Subgroup.card_top] at hKcard
          omega
        have hcard_flt : (t.filter (fun M ↦ K ≤ M)).card =
            Nat.card {M : Subgroup G | K ≤ M ∧ IsCoatom M} := by
          rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
          congr 1
          ext M
          simp only [Finset.mem_filter, Set.mem_toFinset, t, T]
          exact ⟨fun ⟨⟨_, hM⟩, hKM⟩ ↦ ⟨hKM, hM⟩,
            fun ⟨hKM, hM⟩ ↦ ⟨⟨le_trans hKS.1 hKM, hM⟩, hKM⟩⟩
        rw [hcard_flt]
        exact hG.card_isCoatom_ge_modEq_one hK_lt
      have hrhs : ∑ M ∈ t, (s.filter (fun K ↦ K ≤ M)).card ≡ t.card [MOD p] := by
        refine sum_modEq_card_of_forall_modEq_one t _ fun M hMt ↦ ?_
        have hMT : M ∈ T := Set.mem_toFinset.mp hMt
        have : Group.IsNilpotent G := hG.isNilpotent
        have hMidx : M.index = p := (hG.normal_and_index_eq_prime_of_isCoatom hMT.2).2
        have hMmul : p * Nat.card M = Nat.card G := by
          rw [← hMidx]
          exact M.index_mul_card
        have hM_lt_n : Nat.card M < n := by
          rw [← hcardG, ← hMmul]
          have hpos : 0 < Nat.card M := Nat.card_pos
          have hp_gt : 1 < p := (Fact.out : p.Prime).one_lt
          nlinarith
        have hpk_le_M : p ^ k ≤ Nat.card M := by
          obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp hG
          rw [hm] at hlt hMmul
          have hkm : k < m := (Nat.pow_lt_pow_iff_right (Fact.out : p.Prime).one_lt).mp hlt
          have hpow : p * p ^ k ≤ p ^ m := by
            rw [← pow_succ']
            exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos hkm
          rw [← hMmul] at hpow
          exact Nat.le_of_mul_le_mul_left hpow (Fact.out : p.Prime).pos
        have hH'_le : Nat.card (H.subgroupOf M) ≤ p ^ k := by
          rwa [natCard_subgroupOf_of_le hMT.1]
        have hIH := ih (Nat.card M) hM_lt_n M rfl (hG.to_subgroup M) (H.subgroupOf M)
          hH'_le hpk_le_M
        have hcard_flt : (s.filter (fun K ↦ K ≤ M)).card =
            Nat.card {K' : Subgroup M | H.subgroupOf M ≤ K' ∧ Nat.card K' = p ^ k} := by
          rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
          refine Nat.card_congr
            { toFun := fun K ↦
                let hKM : K.val ≤ M := (Finset.mem_filter.mp K.property).2
                let hKS : K.val ∈ S := Set.mem_toFinset.mp (Finset.mem_filter.mp K.property).1
                ⟨K.val.subgroupOf M, Subgroup.comap_mono hKS.1,
                  (natCard_subgroupOf_of_le hKM).trans hKS.2⟩
              invFun := fun K' ↦
                ⟨K'.val.map M.subtype, Finset.mem_filter.mpr
                  ⟨Set.mem_toFinset.mpr
                    ⟨calc H = (H.subgroupOf M).map M.subtype :=
                          (Subgroup.map_subgroupOf_eq_of_le hMT.1).symm
                        _ ≤ K'.val.map M.subtype := Subgroup.map_mono K'.property.1,
                     by
                      have h1 : Nat.card (K'.val.map M.subtype) = Nat.card K'.val :=
                        Nat.card_congr
                          (Subgroup.equivMapOfInjective K'.val M.subtype
                            M.subtype_injective).symm.toEquiv
                      exact h1.trans K'.property.2⟩,
                   by rintro _ ⟨x, -, rfl⟩; exact x.property⟩⟩
              left_inv := fun K ↦ Subtype.ext <|
                Subgroup.map_subgroupOf_eq_of_le (Finset.mem_filter.mp K.property).2
              right_inv := fun K' ↦ Subtype.ext <|
                Subgroup.comap_map_eq_self_of_injective M.subtype_injective K'.val }
        rw [hcard_flt]
        exact hIH
      have ht_mod : t.card ≡ 1 [MOD p] := by
        have ht_eq : t.card = Nat.card T := by
          rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
        rw [ht_eq]
        exact hG.card_isCoatom_ge_modEq_one hH_lt
      have hs_eq : s.card = Nat.card S := by
        rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
      rw [← hs_eq]
      exact hlhs.symm.trans (by rw [hdouble]; exact hrhs.trans ht_mod)

/-- In a finite $p$-group $G$, for every $k$ with $p^k \le |G|$, the number of subgroups of order
$p^k$ is congruent to $1 \pmod{p}$. -/
theorem card_subgroups_card_eq_pow_modEq_one {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) {k : ℕ} (hG' : p ^ k ≤ Nat.card G) :
    Nat.card {K : Subgroup G | Nat.card K = p ^ k} ≡ 1 [MOD p] := by
  have h1 : Nat.card (⊥ : Subgroup G) ≤ p ^ k := by
    rw [Subgroup.card_bot]
    exact Nat.one_le_pow k p (Fact.out : p.Prime).pos
  have h := hG.card_subgroups_ge_card_eq_pow_modEq_one ⊥ h1 hG'
  have heq : {K : Subgroup G | (⊥ : Subgroup G) ≤ K ∧ Nat.card K = p ^ k} =
      {K : Subgroup G | Nat.card K = p ^ k} := by
    ext K
    simp
  rwa [heq] at h

/-- In a finite $p$-group $G$, for every $k$ with $p^k \le |G|$, the number of normal subgroups of
order $p^k$ is congruent to $1 \pmod{p}$. -/
theorem card_normal_subgroups_card_eq_pow_modEq_one {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) {k : ℕ} (hG' : p ^ k ≤ Nat.card G) :
    Nat.card {K : Subgroup G | K.Normal ∧ Nat.card K = p ^ k} ≡ 1 [MOD p] := by
  let S : Set (Subgroup G) := {K : Subgroup G | Nat.card K = p ^ k}
  have hS : ∀ (g : G) (H : Subgroup G), H ∈ S → H.map (MulAut.conj g).toMonoidHom ∈ S := by
    intro g H hH
    change Nat.card (H.map (MulAut.conj g).toMonoidHom) = p ^ k
    have hcard : Nat.card (H.map (MulAut.conj g).toMonoidHom) = Nat.card H :=
      Nat.card_congr
        (Subgroup.equivMapOfInjective H (MulAut.conj g).toMonoidHom
          (MulAut.conj g).injective).symm.toEquiv
    exact hcard.trans hH
  have hpar := hG.card_eq_card_normal_modEq S hS
  have hall := hG.card_subgroups_card_eq_pow_modEq_one hG'
  have heq : {K : Subgroup G | K ∈ S ∧ K.Normal} =
      {K : Subgroup G | K.Normal ∧ Nat.card K = p ^ k} := by
    ext K
    exact and_comm
  rw [heq] at hpar
  exact hpar.symm.trans hall

end SubgroupLevelCongruence

section HallMobius

private lemma mu_submodule_fin_zmod {p : ℕ} [Fact p.Prime] :
    ∀ (n : ℕ) [LocallyFiniteOrder (Submodule (ZMod p) (Fin n → ZMod p))]
      [DecidableEq (Submodule (ZMod p) (Fin n → ZMod p))],
      IncidenceAlgebra.mu ℤ (⊥ : Submodule (ZMod p) (Fin n → ZMod p)) ⊤ =
        (-1 : ℤ) ^ n * (p : ℤ) ^ (n.choose 2) := by
  intro n
  induction n with
  | zero =>
    intro _ _
    have hbt : (⊥ : Submodule (ZMod p) (Fin 0 → ZMod p)) = ⊤ := Subsingleton.elim _ _
    rw [hbt, IncidenceAlgebra.mu_self]
    simp
  | succ n ih =>
    intro _ _
    classical
    let _ : Fintype (Submodule (ZMod p) (Fin n → ZMod p)) := Fintype.ofFinite _
    let _ : LocallyFiniteOrder (Submodule (ZMod p) (Fin n → ZMod p)) :=
      Fintype.toLocallyFiniteOrder
    let V := Fin (n + 1) → ZMod p
    let consV (a : ZMod p) (u : Fin n → ZMod p) : V := Fin.cons a u
    let e0 : V := Pi.single 0 1
    let L : Submodule (ZMod p) V := Submodule.span (ZMod p) {e0}
    have hL_not_bot : ¬ L ≤ (⊥ : Submodule (ZMod p) V) := by
      intro hle
      have h0 : e0 = 0 := hle (Submodule.subset_span (Set.mem_singleton e0))
      have h00 : e0 0 = 0 := congrFun h0 0
      simp [e0] at h00
    have hweis := IncidenceAlgebra.sum_filter_sup_eq_mu_eq_zero (𝕜 := ℤ)
      (d := (⊤ : Submodule (ZMod p) V)) hL_not_bot
    let F : Finset (Submodule (ZMod p) V) :=
      (Finset.Icc (⊥ : Submodule (ZMod p) V) ⊤).filter (fun W ↦ W ⊔ L = ⊤)
    have htop_mem : (⊤ : Submodule (ZMod p) V) ∈ F := by
      simp [F]
    have hsplit : IncidenceAlgebra.mu ℤ (⊥ : Submodule (ZMod p) V) ⊤ +
        ∑ W ∈ F.erase ⊤, IncidenceAlgebra.mu ℤ (⊥ : Submodule (ZMod p) V) W = 0 := by
      rw [Finset.add_sum_erase F _ htop_mem]
      exact hweis
    let kerOf (f : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) : Submodule (ZMod p) V :=
      LinearMap.ker
        ({ toFun := fun v ↦ v 0 - f (Fin.tail v)
           map_add' := fun u v ↦ by
             have htail : Fin.tail (u + v) = Fin.tail u + Fin.tail v := rfl
             rw [htail, map_add]
             change (u 0 + v 0) - (f (Fin.tail u) + f (Fin.tail v)) =
               (u 0 - f (Fin.tail u)) + (v 0 - f (Fin.tail v))
             ring
           map_smul' := fun c v ↦ by
             have htail : Fin.tail (c • v) = c • Fin.tail v := rfl
             rw [htail, map_smul]
             have h0 : (c • v) 0 = c * v 0 := rfl
             rw [h0]
             simp only [smul_eq_mul, RingHom.id_apply]
             ring } : V →ₗ[ZMod p] ZMod p)
    have hkerOf_mem_iff : ∀ f v, v ∈ kerOf f ↔ v 0 = f (Fin.tail v) := fun f v ↦ by
      change v 0 - f (Fin.tail v) = 0 ↔ v 0 = f (Fin.tail v)
      exact sub_eq_zero
    have hkerOf_mem_F : ∀ f, kerOf f ∈ F.erase ⊤ := by
      intro f
      rw [Finset.mem_erase]
      refine ⟨?_, ?_⟩
      · intro htop
        have hmem : e0 ∈ kerOf f := by rw [htop]; trivial
        rw [hkerOf_mem_iff] at hmem
        have htail : Fin.tail e0 = 0 := by
          ext i
          simp [e0, Fin.tail, Fin.succ_ne_zero]
        rw [htail, map_zero] at hmem
        simp [e0] at hmem
      · simp only [F, Finset.mem_filter, Finset.mem_Icc, bot_le, le_top, true_and]
        rw [eq_top_iff]
        intro v _
        let w : V := consV (f (Fin.tail v)) (Fin.tail v)
        have hw : w ∈ kerOf f := by
          rw [hkerOf_mem_iff]
          simp [w, consV]
        have hdiff : (v 0 - f (Fin.tail v)) • e0 ∈ L :=
          Submodule.smul_mem L _ (Submodule.subset_span (Set.mem_singleton e0))
        have hv : v = w + (v 0 - f (Fin.tail v)) • e0 := by
          ext i
          refine Fin.cases ?_ ?_ i
          · change v 0 = w 0 + (v 0 - f (Fin.tail v)) * e0 0
            simp [w, consV, e0]
          · intro j
            change v j.succ = w j.succ + (v 0 - f (Fin.tail v)) * e0 j.succ
            simp [w, consV, e0, Fin.tail, Fin.succ_ne_zero]
        rw [hv]
        exact Submodule.add_mem_sup hw hdiff
    have hkerOf_inj : Function.Injective kerOf := by
      intro f g hfg
      apply LinearMap.ext
      intro u
      have hmem : consV (f u) u ∈ kerOf f := by
        rw [hkerOf_mem_iff]
        simp [consV]
      rw [hfg, hkerOf_mem_iff] at hmem
      simpa [consV] using hmem
    have hkerOf_surj : ∀ W ∈ F.erase ⊤, ∃ f, kerOf f = W := by
      intro W hW
      rw [Finset.mem_erase] at hW
      rcases hW with ⟨hWne, hWF⟩
      simp only [F, Finset.mem_filter, Finset.mem_Icc, bot_le, le_top, true_and] at hWF
      have he0_not : e0 ∉ W := by
        intro he0
        apply hWne
        have hLW : L ≤ W := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he0)
        rw [← hWF, sup_eq_left.mpr hLW]
      have hex_uniq : ∀ u : Fin n → ZMod p, ∃! a : ZMod p, consV a u ∈ W := by
        intro u
        have hmem : consV 0 u ∈ W ⊔ L := by rw [hWF]; trivial
        obtain ⟨w, hw, l, hl, hwl⟩ := Submodule.mem_sup.mp hmem
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hl
        have heq : consV (-c) u = w := by
          ext i
          refine Fin.cases ?_ ?_ i
          · have h0 : w 0 + c * e0 0 = 0 := by
              have h := congrFun hwl 0
              change w 0 + c * e0 0 = consV 0 u 0 at h
              simpa [consV] using h
            simp only [e0, Pi.single_eq_same, mul_one] at h0
            change -c = w 0
            exact (eq_neg_of_add_eq_zero_left h0).symm
          · intro j
            have hj : w j.succ + c * e0 j.succ = u j := by
              have h := congrFun hwl j.succ
              change w j.succ + c * e0 j.succ = consV 0 u j.succ at h
              simpa [consV] using h
            simp only [e0, Pi.single_eq_of_ne (Fin.succ_ne_zero j), mul_zero, add_zero] at hj
            change u j = w j.succ
            exact hj.symm
        have hmc : consV (-c) u ∈ W := heq ▸ hw
        refine ⟨-c, hmc, ?_⟩
        intro a ha
        have hsub : consV a u - consV (-c) u ∈ W := W.sub_mem ha hmc
        have hsmul : consV a u - consV (-c) u = (a - (-c)) • e0 := by
          ext i
          refine Fin.cases ?_ ?_ i
          · change consV a u 0 - consV (-c) u 0 = (a - (-c)) * e0 0
            simp [consV, e0]
          · intro j
            change consV a u j.succ - consV (-c) u j.succ = (a - (-c)) * e0 j.succ
            simp [consV, e0, Fin.succ_ne_zero]
        rw [hsmul] at hsub
        by_contra hne
        have hne0 : a - (-c) ≠ 0 := sub_ne_zero.mpr hne
        have h1 : e0 ∈ W := by
          have := W.smul_mem (a - (-c))⁻¹ hsub
          rwa [smul_smul, inv_mul_cancel₀ hne0, one_smul] at this
        exact he0_not h1
      let f : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p :=
        { toFun := fun u ↦ (hex_uniq u).choose
          map_add' := fun u₁ u₂ ↦ by
            have h1 := (hex_uniq u₁).choose_spec.1
            have h2 := (hex_uniq u₂).choose_spec.1
            have hsum : consV ((hex_uniq u₁).choose + (hex_uniq u₂).choose) (u₁ + u₂) ∈ W := by
              have heq : consV ((hex_uniq u₁).choose + (hex_uniq u₂).choose) (u₁ + u₂) =
                  consV (hex_uniq u₁).choose u₁ + consV (hex_uniq u₂).choose u₂ := by
                ext i
                refine Fin.cases ?_ ?_ i
                · change (hex_uniq u₁).choose + (hex_uniq u₂).choose =
                    consV (hex_uniq u₁).choose u₁ 0 + consV (hex_uniq u₂).choose u₂ 0
                  simp [consV]
                · intro j
                  change (u₁ + u₂) j =
                    consV (hex_uniq u₁).choose u₁ j.succ + consV (hex_uniq u₂).choose u₂ j.succ
                  simp [consV]
              rw [heq]
              exact W.add_mem h1 h2
            exact ((hex_uniq (u₁ + u₂)).choose_spec.2 _ hsum).symm
          map_smul' := fun c u ↦ by
            have h1 := (hex_uniq u).choose_spec.1
            have hsm : consV (c * (hex_uniq u).choose) (c • u) ∈ W := by
              have heq : consV (c * (hex_uniq u).choose) (c • u) =
                  c • consV (hex_uniq u).choose u := by
                ext i
                refine Fin.cases ?_ ?_ i
                · change c * (hex_uniq u).choose = c * consV (hex_uniq u).choose u 0
                  simp [consV]
                · intro j
                  change (c • u) j = c * consV (hex_uniq u).choose u j.succ
                  simp [consV]
              rw [heq]
              exact W.smul_mem c h1
            exact ((hex_uniq (c • u)).choose_spec.2 _ hsm).symm }
      refine ⟨f, ?_⟩
      ext v
      rw [hkerOf_mem_iff]
      have hv_eq : v = consV (v 0) (Fin.tail v) := (Fin.cons_self_tail v).symm
      constructor
      · intro hv
        rw [hv_eq, hv]
        exact (hex_uniq (Fin.tail v)).choose_spec.1
      · intro hv
        rw [hv_eq] at hv
        exact (hex_uniq (Fin.tail v)).choose_spec.2 (v 0) hv
    have hmu_kerOf : ∀ f : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p,
        IncidenceAlgebra.mu ℤ (⊥ : Submodule (ZMod p) V) (kerOf f) =
          (-1 : ℤ) ^ n * (p : ℤ) ^ (n.choose 2) := by
      intro f
      let eW : (Fin n → ZMod p) ≃ₗ[ZMod p] kerOf f :=
        { toFun := fun u ↦ ⟨consV (f u) u, (hkerOf_mem_iff f _).mpr (by simp [consV])⟩
          invFun := fun v ↦ Fin.tail v.val
          map_add' := fun u₁ u₂ ↦ Subtype.ext <| by
            ext i
            refine Fin.cases ?_ ?_ i
            · change f (u₁ + u₂) = consV (f u₁) u₁ 0 + consV (f u₂) u₂ 0
              simp [consV, map_add]
            · intro j
              change (u₁ + u₂) j = consV (f u₁) u₁ j.succ + consV (f u₂) u₂ j.succ
              simp [consV]
          map_smul' := fun c u ↦ Subtype.ext <| by
            ext i
            refine Fin.cases ?_ ?_ i
            · change f (c • u) = c * consV (f u) u 0
              simp [consV, map_smul]
            · intro j
              change (c • u) j = c * consV (f u) u j.succ
              simp [consV]
          left_inv := fun u ↦ by ext i; simp [consV, Fin.tail]
          right_inv := fun v ↦ Subtype.ext <| by
            have hv := (hkerOf_mem_iff f v.val).mp v.property
            ext i
            refine Fin.cases ?_ ?_ i
            · simp [consV, hv]
            · intro j; simp [consV, Fin.tail] }
      have hinj : Function.Injective ((kerOf f).subtype.comp eW.toLinearMap) := by
        intro u₁ u₂ h
        exact eW.injective (Subtype.ext h)
      let eSub : Submodule (ZMod p) (Fin n → ZMod p) ≃o Set.Iic (kerOf f) :=
        { toFun := fun U ↦ ⟨U.map ((kerOf f).subtype.comp eW.toLinearMap), by
            rintro _ ⟨x, -, rfl⟩; exact (eW x).property⟩
          invFun := fun U ↦ U.val.comap ((kerOf f).subtype.comp eW.toLinearMap)
          left_inv := fun U ↦ Submodule.comap_map_eq_of_injective hinj U
          right_inv := fun U ↦ Subtype.ext <| by
            ext x
            simp only [Submodule.mem_map, Submodule.mem_comap, LinearMap.coe_comp,
              Submodule.coe_subtype, Function.comp_apply, LinearEquiv.coe_toLinearMap]
            constructor
            · rintro ⟨y, hy, rfl⟩; exact hy
            · intro hx
              refine ⟨eW.symm ⟨x, U.property hx⟩, ?_, ?_⟩
              · simpa using hx
              · simp
          map_rel_iff' := fun {U₁ U₂} ↦ by
            change U₁.map _ ≤ U₂.map _ ↔ U₁ ≤ U₂
            exact Submodule.map_le_map_iff_of_injective hinj U₁ U₂ }
      let botIic : Set.Iic (kerOf f) := ⟨⊥, Set.mem_Iic.mpr bot_le⟩
      let topIic : Set.Iic (kerOf f) := ⟨kerOf f, Set.mem_Iic.mpr le_rfl⟩
      have h1 : IncidenceAlgebra.mu ℤ (⊥ : Submodule (ZMod p) V) (kerOf f) =
          IncidenceAlgebra.mu ℤ botIic topIic :=
        (IncidenceAlgebra.mu_subtype botIic topIic).symm
      have he_bot : eSub ⊥ = botIic := Subtype.ext (by simp [eSub, botIic])
      have he_top : eSub ⊤ = topIic := Subtype.ext <| by
        ext x
        change x ∈ Submodule.map ((kerOf f).subtype.comp eW.toLinearMap) ⊤ ↔ x ∈ kerOf f
        rw [Submodule.mem_map]
        constructor
        · rintro ⟨y, -, rfl⟩; exact (eW y).property
        · intro hx
          exact ⟨eW.symm ⟨x, hx⟩, trivial, congrArg Subtype.val (eW.apply_symm_apply ⟨x, hx⟩)⟩
      rw [h1, ← he_bot, ← he_top, eSub.mu_map]
      exact ih
    let eLin : ((Fin n → ZMod p) →ₗ[ZMod p] ZMod p) ≃ (Fin n → ZMod p) :=
      { toFun := fun f i ↦ f (Pi.single i 1)
        invFun := fun c ↦
          { toFun := fun u ↦ ∑ i : Fin n, c i * u i
            map_add' := fun u v ↦ by simp [mul_add, Finset.sum_add_distrib]
            map_smul' := fun a u ↦ by
              simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ by ring }
        left_inv := fun f ↦ by
          apply LinearMap.ext
          intro u
          have hu : u = ∑ i : Fin n, u i • Pi.single i (1 : ZMod p) := by
            ext j
            simp [Finset.sum_apply, Pi.single_apply]
          conv_rhs => rw [hu]
          simp [map_sum, map_smul, mul_comm]
        right_inv := fun c ↦ by
          ext j
          simp [Pi.single_apply] }
    let _ : Fintype ((Fin n → ZMod p) →ₗ[ZMod p] ZMod p) := Fintype.ofEquiv _ eLin.symm
    have hF_eq : F.erase ⊤ = Finset.univ.image kerOf := by
      ext W
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun hW ↦ hkerOf_surj W hW, fun ⟨f, hf⟩ ↦ hf ▸ hkerOf_mem_F f⟩
    have hsum_val : ∑ W ∈ F.erase ⊤,
        IncidenceAlgebra.mu ℤ (⊥ : Submodule (ZMod p) V) W =
        (p : ℤ) ^ n * ((-1 : ℤ) ^ n * (p : ℤ) ^ (n.choose 2)) := by
      rw [hF_eq, Finset.sum_image (fun f _ g _ h ↦ hkerOf_inj h)]
      simp_rw [hmu_kerOf, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hcard_lin : Fintype.card ((Fin n → ZMod p) →ₗ[ZMod p] ZMod p) = p ^ n := by
        rw [Fintype.card_congr eLin, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, ZMod.card]
      rw [Finset.card_univ, hcard_lin, Nat.cast_pow]
    rw [hsum_val] at hsplit
    have hch : (n + 1).choose 2 = n.choose 2 + n := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    have hneg := eq_neg_of_add_eq_zero_left hsplit
    rw [hneg, hch, pow_add, pow_succ]
    ring

private lemma mu_subgroup_multiplicative_fin_zmod {p : ℕ} [Fact p.Prime] (n : ℕ)
    [LocallyFiniteOrder (Subgroup (Multiplicative (Fin n → ZMod p)))]
    [DecidableEq (Subgroup (Multiplicative (Fin n → ZMod p)))] :
    IncidenceAlgebra.mu ℤ (⊥ : Subgroup (Multiplicative (Fin n → ZMod p))) ⊤ =
      (-1 : ℤ) ^ n * (p : ℤ) ^ (n.choose 2) := by
  classical
  let _ : Fintype (Submodule (ZMod p) (Fin n → ZMod p)) := Fintype.ofFinite _
  let _ : LocallyFiniteOrder (Submodule (ZMod p) (Fin n → ZMod p)) :=
    Fintype.toLocallyFiniteOrder
  let e : Subgroup (Multiplicative (Fin n → ZMod p)) ≃o
      Submodule (ZMod p) (Fin n → ZMod p) :=
    { toFun := fun H ↦
        { carrier := Multiplicative.toAdd '' (H : Set (Multiplicative (Fin n → ZMod p)))
          add_mem' := by
            rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
            exact ⟨a * b, H.mul_mem ha hb, rfl⟩
          zero_mem' := ⟨1, H.one_mem, rfl⟩
          smul_mem' := by
            rintro c _ ⟨a, ha, rfl⟩
            refine ⟨a ^ c.val, H.pow_mem ha c.val, ?_⟩
            change (c.val : ℕ) • Multiplicative.toAdd a = c • Multiplicative.toAdd a
            rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val] }
      invFun := fun W ↦
        { carrier := Multiplicative.ofAdd '' (W : Set (Fin n → ZMod p))
          mul_mem' := by
            rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
            exact ⟨a + b, W.add_mem ha hb, rfl⟩
          one_mem' := ⟨0, W.zero_mem, rfl⟩
          inv_mem' := by
            rintro _ ⟨a, ha, rfl⟩
            exact ⟨-a, W.neg_mem ha, rfl⟩ }
      left_inv := fun H ↦ by
        ext x
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, hyx⟩
          have : y = x := Multiplicative.ofAdd.injective (by simpa using hyx)
          rwa [← this]
        · intro hx
          exact ⟨Multiplicative.toAdd x, ⟨x, hx, rfl⟩, rfl⟩
      right_inv := fun W ↦ by
        ext x
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, hyx⟩
          have : y = x := by simpa using hyx
          rwa [← this]
        · intro hx
          exact ⟨Multiplicative.ofAdd x, ⟨x, hx, rfl⟩, rfl⟩
      map_rel_iff' := fun {H₁ H₂} ↦ by
        change (Multiplicative.toAdd '' (H₁ : Set (Multiplicative (Fin n → ZMod p)))) ⊆
            (Multiplicative.toAdd '' (H₂ : Set (Multiplicative (Fin n → ZMod p)))) ↔
          H₁ ≤ H₂
        constructor
        · intro h x hx
          rcases h ⟨x, hx, rfl⟩ with ⟨y, hy, hyx⟩
          have : y = x := Multiplicative.toAdd.injective hyx
          rwa [← this]
        · rintro h _ ⟨x, hx, rfl⟩
          exact ⟨x, h hx, rfl⟩ }
  have hbot : e ⊥ = ⊥ := by
    ext x
    simp [e]
  have htop : e ⊤ = ⊤ := by
    ext x
    simp [e]
  rw [← e.mu_map, hbot, htop]
  exact mu_submodule_fin_zmod n

/-- If $H \le K$ are subgroups of a finite group with $|K| = p |H|$ ($p$ prime), then
$\mu(H, K) = -1$. -/
theorem mu_of_card_eq_prime_mul {G : Type*} [Group G] [Finite G]
    [LocallyFiniteOrder (Subgroup G)] [DecidableEq (Subgroup G)]
    {p : ℕ} [Fact p.Prime] {H K : Subgroup G} (hHK : H ≤ K)
    (hcard : Nat.card K = p * Nat.card H) :
    IncidenceAlgebra.mu ℤ H K = -1 := by
  have hp : p.Prime := Fact.out
  have hlt : H < K := by
    refine lt_of_le_of_ne hHK fun heq ↦ ?_
    rw [heq] at hcard
    have hpos : 0 < Nat.card K := Nat.card_pos
    have hp_gt : 1 < p := hp.one_lt
    nlinarith
  have hcov : H ⋖ K := by
    refine ⟨hlt, fun L hHL hLK ↦ ?_⟩
    have hd1 : Nat.card H ∣ Nat.card L := Subgroup.card_dvd_of_le hHL.le
    have hd2 : Nat.card L ∣ Nat.card K := Subgroup.card_dvd_of_le hLK.le
    obtain ⟨a, ha⟩ := hd1
    rw [hcard, ha] at hd2
    have ha_dvd : a ∣ p := by
      rcases hd2 with ⟨b, hb⟩
      refine ⟨b, ?_⟩
      have hpos : 0 < Nat.card H := Nat.card_pos
      have : p * Nat.card H = (a * b) * Nat.card H := by linarith
      exact Nat.eq_of_mul_eq_mul_right hpos this
    rcases hp.eq_one_or_self_of_dvd a ha_dvd with rfl | rfl
    · rw [mul_one] at ha
      exact hHL.ne (Subgroup.eq_of_le_of_card_ge hHL.le ha.le)
    · rw [mul_comm] at ha
      have heq : Nat.card L = Nat.card K := ha.trans hcard.symm
      exact hLK.ne (Subgroup.eq_of_le_of_card_ge hLK.le heq.ge)
  exact IncidenceAlgebra.mu_eq_neg_one_of_covBy ℤ hcov

/-- **Weisner–Hall vanishing criterion**: in any finite group $G$, if $H \le K$ and
$\Phi(K) \not\le H$, then $\mu(H, K) = 0$. -/
theorem mu_eq_zero_of_not_frattini_le {G : Type*} [Group G] [Finite G]
    [LocallyFiniteOrder (Subgroup G)] [DecidableEq (Subgroup G)]
    {H K : Subgroup G} (hHK : H ≤ K) (hΦ : ¬ (frattini K).map K.subtype ≤ H) :
    IncidenceAlgebra.mu ℤ H K = 0 := by
  let ΦK : Subgroup G := (frattini K).map K.subtype
  have hweis := IncidenceAlgebra.sum_filter_sup_eq_mu_eq_zero (𝕜 := ℤ) (d := K) hΦ
  have hflt : (Finset.Icc H K).filter (fun L ↦ L ⊔ ΦK = K) = {K} := by
    ext L
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨-, hLK⟩, hsup⟩
      have hmap_eq : (L.subgroupOf K ⊔ frattini K).map K.subtype =
          (⊤ : Subgroup K).map K.subtype := by
        rw [Subgroup.map_sup, Subgroup.map_subgroupOf_eq_of_le hLK, Subgroup.map_top,
          Subgroup.range_subtype]
        exact hsup
      have htop_K : L.subgroupOf K ⊔ frattini K = ⊤ :=
        Subgroup.map_injective K.subtype_injective hmap_eq
      have hL_top : L.subgroupOf K = ⊤ := frattini_nongenerating htop_K
      have hL_eq := congrArg (Subgroup.map K.subtype) hL_top
      rw [Subgroup.map_subgroupOf_eq_of_le hLK, Subgroup.map_top,
        Subgroup.range_subtype] at hL_eq
      exact hL_eq
    · rintro rfl
      refine ⟨⟨hHK, le_rfl⟩, sup_eq_left.mpr ?_⟩
      rintro _ ⟨x, -, rfl⟩
      exact x.property
  rw [hflt, Finset.sum_singleton] at hweis
  exact hweis

/-- **Hall–Kratzer–Thévenaz Möbius formula (non-vanishing case)**: in a finite $p$-group $G$, if
$H \le K$, $\Phi(K) \le H$, and $|K| = p^r |H|$, then $\mu(H, K) = (-1)^r p^{\binom{r}{2}}$. -/
theorem mu_eq_neg_one_pow_mul_prime_pow {G : Type*} [Group G] [Finite G]
    [LocallyFiniteOrder (Subgroup G)] [DecidableEq (Subgroup G)]
    {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G) {H K : Subgroup G} (hHK : H ≤ K)
    (hΦ : (frattini K).map K.subtype ≤ H) {r : ℕ} (hcard : Nat.card K = p ^ r * Nat.card H) :
    IncidenceAlgebra.mu ℤ H K = (-1 : ℤ) ^ r * (p : ℤ) ^ (r.choose 2) := by
  classical
  let _ : LocallyFiniteOrder (Subgroup (Multiplicative (Fin r → ZMod p))) :=
    Fintype.toLocallyFiniteOrder
  have hK : IsPGroup p K := hG.to_subgroup K
  let H' : Subgroup K := H.subgroupOf K
  have hΦ_le : frattini K ≤ H' := by
    intro x hx
    exact hΦ ⟨x, hx, rfl⟩
  have hH'_norm : H'.Normal :=
    normal_of_commutator_le (le_trans hK.commutator_le_frattini hΦ_le)
  have hQ : IsPGroup p (K ⧸ H') := hK.to_quotient H'
  have hQ_el : IsMulCommutative (K ⧸ H') ∧ ∀ q : K ⧸ H', q ^ p = 1 :=
    (hK.frattini_le_iff).mp hΦ_le
  have hQ_frat : frattini (K ⧸ H') = ⊥ :=
    hQ.frattini_eq_bot_iff.mpr hQ_el
  have hQ_card : Nat.card (K ⧸ H') = p ^ r := by
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup H'
    rw [natCard_subgroupOf_of_le hHK, hcard] at hlag
    exact (Nat.eq_of_mul_eq_mul_right Nat.card_pos hlag).symm
  have hrank : Group.rank (K ⧸ H') = r := by
    have h1 := hQ.natCard_quotient_frattini_eq_pow_rank
    have h2 : Nat.card ((K ⧸ H') ⧸ frattini (K ⧸ H')) = Nat.card (K ⧸ H') := by
      rw [hQ_frat]
      exact Nat.card_congr (QuotientGroup.quotientBot (G := K ⧸ H')).toEquiv
    rw [h2, hQ_card] at h1
    exact Nat.pow_right_injective (Fact.out : p.Prime).two_le h1.symm
  obtain ⟨eQ⟩ := hQ.nonempty_quotient_frattini_mulEquiv
  let eBot : (K ⧸ H') ≃* ((K ⧸ H') ⧸ frattini (K ⧸ H')) :=
    (QuotientGroup.quotientBot (G := K ⧸ H')).symm.trans
      (QuotientGroup.quotientMulEquivOfEq hQ_frat.symm)
  let eFin : Multiplicative (Fin (Group.rank (K ⧸ H')) → ZMod p) ≃*
      Multiplicative (Fin r → ZMod p) :=
    hrank ▸ MulEquiv.refl _
  let eMul : (K ⧸ H') ≃* Multiplicative (Fin r → ZMod p) :=
    (eBot.trans eQ).trans eFin
  let e1 : Set.Icc H K ≃o Set.Ici H' :=
    { toFun := fun L ↦ ⟨L.val.subgroupOf K, Subgroup.comap_mono L.property.1⟩
      invFun := fun L' ↦ ⟨L'.val.map K.subtype,
        by rw [← Subgroup.map_subgroupOf_eq_of_le hHK]; exact Subgroup.map_mono L'.property,
        by rintro _ ⟨x, -, rfl⟩; exact x.property⟩
      left_inv := fun L ↦ Subtype.ext (Subgroup.map_subgroupOf_eq_of_le L.property.2)
      right_inv := fun L' ↦ Subtype.ext
        (Subgroup.comap_map_eq_self_of_injective K.subtype_injective L'.val)
      map_rel_iff' := fun {L₁ L₂} ↦ by
        change L₁.val.subgroupOf K ≤ L₂.val.subgroupOf K ↔ L₁.val ≤ L₂.val
        constructor
        · intro h x hx
          have hxK : x ∈ K := L₁.property.2 hx
          exact h (show (⟨x, hxK⟩ : K) ∈ L₁.val.subgroupOf K from hx)
        · exact fun h ↦ Subgroup.comap_mono h }
  let e2 : Set.Ici H' ≃o Subgroup (K ⧸ H') := (QuotientGroup.comapMk'OrderIso H').symm
  let e3 : Subgroup (K ⧸ H') ≃o Subgroup (Multiplicative (Fin r → ZMod p)) :=
    { toFun := Subgroup.map eMul.toMonoidHom
      invFun := Subgroup.comap eMul.toMonoidHom
      left_inv := fun L ↦ Subgroup.comap_map_eq_self_of_injective eMul.injective L
      right_inv := fun L ↦ Subgroup.map_comap_eq_self_of_surjective eMul.surjective L
      map_rel_iff' := fun {L₁ L₂} ↦ Subgroup.map_le_map_iff_of_injective eMul.injective }
  let eAll : Set.Icc H K ≃o Subgroup (Multiplicative (Fin r → ZMod p)) :=
    (e1.trans e2).trans e3
  have he2_bot : e2 ⟨H', Set.mem_Ici.mpr le_rfl⟩ = ⊥ := by
    apply e2.symm.injective
    rw [e2.symm_apply_apply]
    apply Subtype.ext
    change H' = (⊥ : Subgroup (K ⧸ H')).comap (QuotientGroup.mk' H')
    ext x
    simp
  have he2_top : e2 ⟨⊤, Set.mem_Ici.mpr le_top⟩ = ⊤ := by
    apply e2.symm.injective
    rw [e2.symm_apply_apply]
    apply Subtype.ext
    change (⊤ : Subgroup K) = (⊤ : Subgroup (K ⧸ H')).comap (QuotientGroup.mk' H')
    simp
  let botIcc : Set.Icc H K := ⟨H, Set.mem_Icc.mpr ⟨le_rfl, hHK⟩⟩
  let topIcc : Set.Icc H K := ⟨K, Set.mem_Icc.mpr ⟨hHK, le_rfl⟩⟩
  have he_bot : eAll botIcc = ⊥ := by
    change e3 (e2 ⟨H', Set.mem_Ici.mpr le_rfl⟩) = ⊥
    rw [he2_bot]
    exact Subgroup.map_bot _
  have he_top : eAll topIcc = ⊤ := by
    have hK_top : e1 topIcc = ⟨⊤, Set.mem_Ici.mpr le_top⟩ := by
      apply Subtype.ext
      exact Subgroup.subgroupOf_self K
    change e3 (e2 (e1 topIcc)) = ⊤
    rw [hK_top, he2_top]
    exact Subgroup.map_top_of_surjective _ eMul.surjective
  have hsub : IncidenceAlgebra.mu ℤ H K = IncidenceAlgebra.mu ℤ botIcc topIcc :=
    (IncidenceAlgebra.mu_subtype botIcc topIcc).symm
  rw [hsub, ← eAll.mu_map, he_bot, he_top]
  exact mu_subgroup_multiplicative_fin_zmod r

/-- **Hall–Kratzer–Thévenaz Möbius formula (combined form)**: in a finite $p$-group $G$, for
$H \le K$ with $|K| = p^r |H|$, $\mu(H, K) = (-1)^r p^{\binom{r}{2}}$ if $\Phi(K) \le H$ and
$0$ otherwise. -/
theorem mu_eq_ite {G : Type*} [Group G] [Finite G]
    [LocallyFiniteOrder (Subgroup G)] [DecidableEq (Subgroup G)] [DecidableLE (Subgroup G)]
    {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G) {H K : Subgroup G} (hHK : H ≤ K)
    {r : ℕ} (hcard : Nat.card K = p ^ r * Nat.card H) :
    IncidenceAlgebra.mu ℤ H K =
      if (frattini K).map K.subtype ≤ H then (-1 : ℤ) ^ r * (p : ℤ) ^ (r.choose 2) else 0 := by
  split_ifs with hΦ
  · exact hG.mu_eq_neg_one_pow_mul_prime_pow hHK hΦ hcard
  · exact mu_eq_zero_of_not_frattini_le hHK hΦ

/-- In a finite $p$-group $G$, if $H \le K$ and $p^2 |H| \le |K|$, then $p \mid \mu(H, K)$ in
$\mathbb{Z}$. -/
theorem prime_dvd_mu_of_prime_sq_mul_le {G : Type*} [Group G] [Finite G]
    [LocallyFiniteOrder (Subgroup G)] [DecidableEq (Subgroup G)]
    {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G) {H K : Subgroup G} (hHK : H ≤ K)
    (hcard : p ^ 2 * Nat.card H ≤ Nat.card K) :
    (p : ℤ) ∣ IncidenceAlgebra.mu ℤ H K := by
  by_cases hΦ : (frattini K).map K.subtype ≤ H
  · have hK : IsPGroup p K := hG.to_subgroup K
    obtain ⟨r, hr⟩ := hK.index (H.subgroupOf K)
    have hKcard : Nat.card K = p ^ r * Nat.card H := by
      have hmul := (H.subgroupOf K).index_mul_card
      rw [hr, natCard_subgroupOf_of_le hHK] at hmul
      exact hmul.symm
    rw [hG.mu_eq_neg_one_pow_mul_prime_pow hHK hΦ hKcard]
    have hpr : p ^ 2 ≤ p ^ r := by
      rw [hKcard] at hcard
      exact Nat.le_of_mul_le_mul_right hcard Nat.card_pos
    have h2r : 2 ≤ r := (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp hpr
    have hch : 1 ≤ r.choose 2 := Nat.choose_pos h2r
    have hdvd : (p : ℤ) ∣ (p : ℤ) ^ (r.choose 2) := dvd_pow_self (p : ℤ) (by omega)
    exact dvd_mul_of_dvd_right hdvd _
  · rw [mu_eq_zero_of_not_frattini_le hHK hΦ]
    exact dvd_zero _

end HallMobius

section ConcreteWitnesses

/-- In the Klein four-group `Multiplicative (ZMod 2 × ZMod 2)`, $\mu(\bot, \top) = 2$. -/
theorem mu_bot_top_multiplicative_zmod_two_prod :
    let _ : DecidableEq (Subgroup (Multiplicative (ZMod 2 × ZMod 2))) := Classical.decEq _
    let _ : DecidableLE (Subgroup (Multiplicative (ZMod 2 × ZMod 2))) := Classical.decRel _
    let _ : DecidableLT (Subgroup (Multiplicative (ZMod 2 × ZMod 2))) := Classical.decRel _
    let _ : Fintype (Subgroup (Multiplicative (ZMod 2 × ZMod 2))) := Fintype.ofFinite _
    let _ : LocallyFiniteOrder (Subgroup (Multiplicative (ZMod 2 × ZMod 2))) :=
      Fintype.toLocallyFiniteOrder
    IncidenceAlgebra.mu ℤ (⊥ : Subgroup (Multiplicative (ZMod 2 × ZMod 2))) ⊤ = 2 := by
  intro _ _ _ _ _
  have hG : IsPGroup 2 (Multiplicative (ZMod 2 × ZMod 2)) :=
    isPGroup_two_multiplicative_zmod_two_prod
  have hΦ : (frattini (⊤ : Subgroup (Multiplicative (ZMod 2 × ZMod 2)))).map
      (⊤ : Subgroup (Multiplicative (ZMod 2 × ZMod 2))).subtype ≤ ⊥ := by
    have hsub : (frattini (⊤ : Subgroup (Multiplicative (ZMod 2 × ZMod 2)))).map
        (⊤ : Subgroup (Multiplicative (ZMod 2 × ZMod 2))).subtype =
        frattini (Multiplicative (ZMod 2 × ZMod 2)) :=
      (hG.to_subgroup ⊤).map_frattini_eq_of_surjective fun x ↦ ⟨⟨x, trivial⟩, rfl⟩
    rw [hsub, frattini_multiplicative_zmod_two_prod]
  have hcard : Nat.card (⊤ : Subgroup (Multiplicative (ZMod 2 × ZMod 2))) =
      2 ^ 2 * Nat.card (⊥ : Subgroup (Multiplicative (ZMod 2 × ZMod 2))) := by
    rw [Subgroup.card_top, Subgroup.card_bot, mul_one, Nat.card_eq_fintype_card]
    decide
  rw [hG.mu_eq_neg_one_pow_mul_prime_pow (r := 2) bot_le hΦ hcard]
  norm_num

/-- In the dihedral group `DihedralGroup 4` of order $8$, $\mu(\bot, \top) = 0$ because
$\Phi(D_4) \ne \bot$. -/
theorem mu_bot_top_dihedralGroup_four :
    let _ : DecidableEq (Subgroup (DihedralGroup 4)) := Classical.decEq _
    let _ : DecidableLE (Subgroup (DihedralGroup 4)) := Classical.decRel _
    let _ : DecidableLT (Subgroup (DihedralGroup 4)) := Classical.decRel _
    let _ : Fintype (Subgroup (DihedralGroup 4)) := Fintype.ofFinite _
    let _ : LocallyFiniteOrder (Subgroup (DihedralGroup 4)) := Fintype.toLocallyFiniteOrder
    IncidenceAlgebra.mu ℤ (⊥ : Subgroup (DihedralGroup 4)) ⊤ = 0 := by
  intro _ _ _ _ _
  have hG : IsPGroup 2 (DihedralGroup 4) := by
    refine IsPGroup.of_card (n := 3) ?_
    rw [Nat.card_eq_fintype_card, DihedralGroup.card]
    norm_num
  have hsub : (frattini (⊤ : Subgroup (DihedralGroup 4))).map
      (⊤ : Subgroup (DihedralGroup 4)).subtype = frattini (DihedralGroup 4) :=
    (hG.to_subgroup ⊤).map_frattini_eq_of_surjective fun x ↦ ⟨⟨x, trivial⟩, rfl⟩
  have hΦ : ¬ (frattini (⊤ : Subgroup (DihedralGroup 4))).map
      (⊤ : Subgroup (DihedralGroup 4)).subtype ≤ ⊥ := by
    rw [hsub, frattini_dihedralGroup_four]
    intro hle
    have hmem : DihedralGroup.r (2 : ZMod 4) ∈ (⊥ : Subgroup (DihedralGroup 4)) :=
      hle (Subgroup.mem_zpowers _)
    rw [Subgroup.mem_bot] at hmem
    exact (by decide : DihedralGroup.r (2 : ZMod 4) ≠ 1) hmem
  exact mu_eq_zero_of_not_frattini_le bot_le hΦ

/-- In `DihedralGroup 4`, $\mu(\Phi(D_4), \top) = 2$. -/
theorem mu_frattini_top_dihedralGroup_four :
    let _ : DecidableEq (Subgroup (DihedralGroup 4)) := Classical.decEq _
    let _ : DecidableLE (Subgroup (DihedralGroup 4)) := Classical.decRel _
    let _ : DecidableLT (Subgroup (DihedralGroup 4)) := Classical.decRel _
    let _ : Fintype (Subgroup (DihedralGroup 4)) := Fintype.ofFinite _
    let _ : LocallyFiniteOrder (Subgroup (DihedralGroup 4)) := Fintype.toLocallyFiniteOrder
    IncidenceAlgebra.mu ℤ (frattini (DihedralGroup 4)) ⊤ = 2 := by
  intro _ _ _ _ _
  have hG : IsPGroup 2 (DihedralGroup 4) := by
    refine IsPGroup.of_card (n := 3) ?_
    rw [Nat.card_eq_fintype_card, DihedralGroup.card]
    norm_num
  have hsub : (frattini (⊤ : Subgroup (DihedralGroup 4))).map
      (⊤ : Subgroup (DihedralGroup 4)).subtype = frattini (DihedralGroup 4) :=
    (hG.to_subgroup ⊤).map_frattini_eq_of_surjective fun x ↦ ⟨⟨x, trivial⟩, rfl⟩
  have hΦ : (frattini (⊤ : Subgroup (DihedralGroup 4))).map
      (⊤ : Subgroup (DihedralGroup 4)).subtype ≤ frattini (DihedralGroup 4) :=
    hsub.le
  have hcard : Nat.card (⊤ : Subgroup (DihedralGroup 4)) =
      2 ^ 2 * Nat.card (frattini (DihedralGroup 4)) := by
    rw [Subgroup.card_top, natCard_frattini_dihedralGroup_four, Nat.card_eq_fintype_card,
      DihedralGroup.card]
    norm_num
  rw [hG.mu_eq_neg_one_pow_mul_prime_pow (r := 2) le_top hΦ hcard]
  norm_num

/-- In `DihedralGroup 4`, the number of subgroups of order $2$ is odd. -/
theorem card_subgroups_card_eq_two_dihedralGroup_four_modEq_one :
    Nat.card {K : Subgroup (DihedralGroup 4) | Nat.card K = 2} ≡ 1 [MOD 2] := by
  have hG : IsPGroup 2 (DihedralGroup 4) := by
    refine IsPGroup.of_card (n := 3) ?_
    rw [Nat.card_eq_fintype_card, DihedralGroup.card]
    norm_num
  have hle : 2 ^ 1 ≤ Nat.card (DihedralGroup 4) := by
    rw [Nat.card_eq_fintype_card, DihedralGroup.card]
    decide
  simpa using hG.card_subgroups_card_eq_pow_modEq_one (k := 1) hle

end ConcreteWitnesses

end IsPGroup
