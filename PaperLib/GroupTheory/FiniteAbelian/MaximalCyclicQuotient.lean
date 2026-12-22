module

public import PaperLib.GroupTheory.Torsion.PrimaryDecomposition

import PaperLib.GroupTheory.FiniteAbelian.PrimaryUlm
import TauCeti.Algebra.Group.Primary.Basic
import TauCeti.GroupTheory.Torsion.Basic
import TauCeti.GroupTheory.Torsion.Decomposition

/-!
# Isomorphic Subgroup Counts, Maximal-Order Cyclic Quotients, and Bounded-Exponent Torsion

Reusable structure and counting theory for finite additive abelian groups:

1. **Isomorphic subgroup counts & primary multiplicativity**: `AddCommGroup.isoSubgroupCount`,
   `AddCommGroup.zmodPowSubgroupCount`, coprime product multiplicativity, and primary factorization.
2. **Maximal-exponent cyclic summand splitting & quotient uniqueness**: every cyclic subgroup
   $C \le G$ of order $\exp(G)$ in a finite additive abelian group $G$ splits as a direct summand
   ($G \simeq_+ C \times (G / C)$), so all quotients $G / C$ by cyclic subgroups of order $\exp(G)$
   are isomorphic, with a sharpness counterexample on $\mathbb{Z}/2\mathbb{Z} \times
   \mathbb{Z}/4\mathbb{Z}$.
3. **Bounded-exponent torsion & maximal homocyclic divisor**: `AddCommGroup.nsmulKerSubgroup G d`
   and, for finite $G$ annihilated by $n > 0$ and any $M \in \mathbb{N}$, a divisor $d \mid n$ with
   $\exp(G[d]) = d$, a copy of $(\mathbb{Z}/d\mathbb{Z})^M$ in $G[d]$, and
   $|G| \le n^{M - 1}\,|G[d]|$.

## Main declarations

- `AddCommGroup.isoSubgroupCount`, `AddCommGroup.isoSubgroupCount_prod_of_areCoprime`,
  `AddCommGroup.isoSubgroupCount_eq_prod_primaryComponent`, `AddCommGroup.zmodPowSubgroupCount`,
  `AddCommGroup.zmodPowSubgroupCount_eq_prod_primeFactors`.
- `AddCommGroup.exists_isCompl_of_isAddCyclic_card_eq_exponent`,
  `AddCommGroup.nonempty_addEquiv_prod_quotient_of_isAddCyclic_card_eq_exponent`,
  `AddCommGroup.nonempty_quotient_addEquiv_of_isAddCyclic_card_eq_exponent`,
  `AddCommGroup.nonempty_quotient_addEquiv_of_addEquiv_zmod_exponent`,
  `AddCommGroup.isoSubgroupCount_quotient_eq_of_isAddCyclic_card_eq_exponent`,
  `AddCommGroup.zmodPowSubgroupCount_quotient_eq_of_addEquiv_zmod_exponent`,
  `AddCommGroup.exists_isAddCyclic_nonMaximal_isEmpty_quotient_addEquiv`.
- `AddCommGroup.nsmulKerSubgroup`, `AddEquiv.nsmulKerSubgroupCongr`,
  `AddCommGroup.exponent_nsmulKerSubgroup_dvd`,
  `AddCommGroup.exists_divisor_nsmulKerSubgroup_card_bound`,
  `AddCommGroup.zmodPowSubgroupCount_zmod_six_six_one`,
  `AddCommGroup.zmodPowSubgroupCount_klein_two_one`.
-/

public section

open scoped DirectSum

namespace AddCommGroup

/-! ### 1. Isomorphic subgroup counts and primary multiplicativity -/

section IsoSubgroupCount

private def addSubgroupOrderIsoOfAddEquiv {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) : AddSubgroup G ≃o AddSubgroup H where
  toFun K := K.map (e : G →+ H)
  invFun L := L.map (e.symm : H →+ G)
  left_inv K := by change (K.map _).map _ = K; rw [AddSubgroup.map_map]; ext x; simp
  right_inv L := by change (L.map _).map _ = L; rw [AddSubgroup.map_map]; ext y; simp
  map_rel_iff' :=
    ⟨fun h _ hx ↦ let ⟨_, hy, hyx⟩ := h ⟨_, hx, rfl⟩; e.injective hyx ▸ hy, AddSubgroup.map_mono⟩

variable (G H : Type*) [AddCommGroup G] [AddCommGroup H]

/-- The number of additive subgroups $K \le G$ additively isomorphic to $H$. -/
noncomputable def isoSubgroupCount : ℕ :=
  Nat.card {K : AddSubgroup G // Nonempty (K ≃+ H)}

/-- Definitional unfolding of `AddCommGroup.isoSubgroupCount`. -/
theorem isoSubgroupCount_def :
    isoSubgroupCount G H = Nat.card {K : AddSubgroup G // Nonempty (K ≃+ H)} := (rfl)

/-- Every group $G$ has a unique subgroup ($\bot$) isomorphic to any subsingleton group $H$. -/
@[simp] theorem isoSubgroupCount_subsingleton_right [Subsingleton H] :
    isoSubgroupCount G H = 1 := by
  let ebot : (⊥ : AddSubgroup G) ≃+ H :=
    { toFun := fun _ ↦ 0, invFun := fun _ ↦ 0, left_inv := fun _ ↦ Subsingleton.elim _ _,
      right_inv := fun _ ↦ Subsingleton.elim _ _, map_add' := fun _ _ ↦ Subsingleton.elim _ _ }
  have : Unique {K : AddSubgroup G // Nonempty (K ≃+ H)} :=
    { default := ⟨⊥, ⟨ebot⟩⟩
      uniq := fun ⟨K, ⟨e⟩⟩ ↦ Subtype.ext <| (AddSubgroup.eq_bot_iff_forall K).mpr fun x hx ↦
        congrArg Subtype.val (e.injective (Subsingleton.elim (e ⟨x, hx⟩) (e 0))) }
  rw [isoSubgroupCount_def, Nat.card_unique]

/-- A subsingleton group $G$ contains no subgroup isomorphic to a nontrivial group $H$. -/
theorem isoSubgroupCount_of_subsingleton_left [Subsingleton G] [Nontrivial H] :
    isoSubgroupCount G H = 0 := by
  have : IsEmpty {K : AddSubgroup G // Nonempty (K ≃+ H)} :=
    ⟨fun ⟨_, ⟨e⟩⟩ ↦ have : Subsingleton H := e.symm.injective.subsingleton
      false_of_nontrivial_of_subsingleton H⟩
  simp [isoSubgroupCount_def]

/-- The number of additive subgroups of $G$ isomorphic to $(\mathbb{Z}/n\mathbb{Z})^M$. -/
noncomputable def zmodPowSubgroupCount (n M : ℕ) : ℕ :=
  isoSubgroupCount G (Fin M → ZMod n)

/-- Definitional unfolding of `AddCommGroup.zmodPowSubgroupCount`. -/
theorem zmodPowSubgroupCount_def (n M : ℕ) :
    zmodPowSubgroupCount G n M = isoSubgroupCount G (Fin M → ZMod n) := (rfl)

/-- Every group $G$ has a unique subgroup isomorphic to $(\mathbb{Z}/n\mathbb{Z})^0$. -/
@[simp] theorem zmodPowSubgroupCount_zero_right (n : ℕ) :
    zmodPowSubgroupCount G n 0 = 1 := isoSubgroupCount_subsingleton_right G _

/-- Every group $G$ has a unique subgroup isomorphic to $(\mathbb{Z}/1\mathbb{Z})^M$. -/
@[simp] theorem zmodPowSubgroupCount_one_left (M : ℕ) :
    zmodPowSubgroupCount G 1 M = 1 := isoSubgroupCount_subsingleton_right G _

variable {G H}

/-- Isomorphic additive abelian groups have equal isomorphic subgroup counts. -/
theorem isoSubgroupCount_congr {G' H' : Type*} [AddCommGroup G'] [AddCommGroup H']
    (eG : G ≃+ G') (eH : H ≃+ H') : isoSubgroupCount G H = isoSubgroupCount G' H' := by
  let o := addSubgroupOrderIsoOfAddEquiv eG
  rw [isoSubgroupCount_def, isoSubgroupCount_def]
  exact Nat.card_congr
    { toFun := fun ⟨K, h⟩ ↦ ⟨o K, h.map fun e ↦ (eG.addSubgroupMap K).symm.trans (e.trans eH)⟩
      invFun := fun ⟨K', h⟩ ↦
        ⟨o.symm K', h.map fun e ↦ (eG.symm.addSubgroupMap K').symm.trans (e.trans eH.symm)⟩
      left_inv := fun ⟨K, _⟩ ↦ Subtype.ext (o.symm_apply_apply K)
      right_inv := fun ⟨K', _⟩ ↦ Subtype.ext (o.apply_symm_apply K') }

/-- In a finite group $G$, `isoSubgroupCount G H > 0` iff $G$ has a subgroup isomorphic to $H$. -/
theorem isoSubgroupCount_pos_iff [Finite G] :
    0 < isoSubgroupCount G H ↔ ∃ K : AddSubgroup G, Nonempty (K ≃+ H) := by
  rw [isoSubgroupCount_def, Nat.card_pos_iff]
  exact ⟨fun ⟨⟨K, hK⟩, _⟩ ↦ ⟨K, hK⟩, fun ⟨K, hK⟩ ↦ ⟨⟨K, hK⟩, inferInstance⟩⟩

/-- If $G$ has no subgroup isomorphic to $H$, then `isoSubgroupCount G H = 0`. -/
theorem isoSubgroupCount_eq_zero_of_not_exists
    (h : ¬ ∃ K : AddSubgroup G, Nonempty (K ≃+ H)) : isoSubgroupCount G H = 0 := by
  have : IsEmpty {K : AddSubgroup G // Nonempty (K ≃+ H)} := ⟨fun ⟨K, hK⟩ ↦ h ⟨K, hK⟩⟩
  simp [isoSubgroupCount_def]

/-- Additive equivalences preserve `zmodPowSubgroupCount`. -/
theorem zmodPowSubgroupCount_congr {G' : Type*} [AddCommGroup G']
    (e : G ≃+ G') (n M : ℕ) : zmodPowSubgroupCount G n M = zmodPowSubgroupCount G' n M :=
  isoSubgroupCount_congr e (AddEquiv.refl _)

/-- In a finite group $G$, `zmodPowSubgroupCount G n M > 0` iff $G$ has a subgroup isomorphic to
$(\mathbb{Z}/n\mathbb{Z})^M$. -/
theorem zmodPowSubgroupCount_pos_iff [Finite G] (n M : ℕ) :
    0 < zmodPowSubgroupCount G n M ↔ ∃ K : AddSubgroup G, Nonempty (K ≃+ (Fin M → ZMod n)) :=
  isoSubgroupCount_pos_iff

private lemma areCoprimeAddTorsion_addSubgroup_left
    (hGH : AreCoprimeAddTorsion G H) (K : AddSubgroup G) : AreCoprimeAddTorsion K H :=
  ⟨fun x ↦ AddSubmonoid.isOfFinAddOrder_coe.mp (hGH.1 x.val), hGH.2.1, fun x y ↦ by
    simpa only [AddSubgroup.addOrderOf_coe] using hGH.2.2 x.val y⟩

/-- **Coprime direct-product multiplicativity**: under `AreCoprimeAddTorsion` between $G_1, G_2$
and crosswise between $G_1, H_2$ and $G_2, H_1$, isomorphic subgroup counts factor across direct
products. -/
theorem isoSubgroupCount_prod_of_areCoprime {G₁ G₂ H₁ H₂ : Type*} [AddCommGroup G₁]
    [AddCommGroup G₂] [AddCommGroup H₁] [AddCommGroup H₂]
    (hG : AreCoprimeAddTorsion G₁ G₂) (hGH₁₂ : AreCoprimeAddTorsion G₁ H₂)
    (hGH₂₁ : AreCoprimeAddTorsion G₂ H₁) :
    isoSubgroupCount (G₁ × G₂) (H₁ × H₂) = isoSubgroupCount G₁ H₁ * isoSubgroupCount G₂ H₂ := by
  rw [isoSubgroupCount_def, isoSubgroupCount_def, isoSubgroupCount_def, ← Nat.card_prod]
  have hiff (K₁ : AddSubgroup G₁) (K₂ : AddSubgroup G₂) :
      Nonempty (↥(K₁.prod K₂) ≃+ (H₁ × H₂)) ↔ Nonempty (K₁ ≃+ H₁) ∧ Nonempty (K₂ ≃+ H₂) := by
    let eprod := AddSubgroup.prodEquiv K₁ K₂
    let eeq := coprimeProdAddEquiv (areCoprimeAddTorsion_addSubgroup_left hGH₁₂ K₁)
      (areCoprimeAddTorsion_addSubgroup_left hGH₂₁ K₂)
    exact ⟨fun ⟨e⟩ ↦ ⟨⟨(eeq (eprod.symm.trans e)).1⟩, ⟨(eeq (eprod.symm.trans e)).2⟩⟩,
      fun ⟨⟨e₁⟩, ⟨e₂⟩⟩ ↦ ⟨eprod.trans (e₁.prodCongr e₂)⟩⟩
  refine Nat.card_congr
    { toFun := fun ⟨K, hK⟩ ↦
        let P := hG.addSubgroupOrderIso K
        have hKP : Nonempty (↥(P.1.prod P.2) ≃+ (H₁ × H₂)) := by
          rwa [← hG.addSubgroupOrderIso_symm_apply P, hG.addSubgroupOrderIso.symm_apply_apply]
        ⟨⟨P.1, ((hiff P.1 P.2).mp hKP).1⟩, ⟨P.2, ((hiff P.1 P.2).mp hKP).2⟩⟩
      invFun := fun ⟨⟨K₁, h₁⟩, ⟨K₂, h₂⟩⟩ ↦ ⟨K₁.prod K₂, (hiff K₁ K₂).mpr ⟨h₁, h₂⟩⟩
      left_inv := fun ⟨K, _⟩ ↦ Subtype.ext (hG.addSubgroupOrderIso.symm_apply_apply K)
      right_inv := fun ⟨⟨K₁, _⟩, ⟨K₂, _⟩⟩ ↦ by
        have hr := hG.addSubgroupOrderIso.apply_symm_apply (K₁, K₂)
        exact Prod.ext (Subtype.ext (congrArg Prod.fst hr)) (Subtype.ext (congrArg Prod.snd hr)) }

private noncomputable def primaryComponentDirectSumEquivOfSubset (A : Type*) [AddCommGroup A]
    [Finite A] {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (hsub : (Nat.card A).primeFactors ⊆ S) :
    (⨁ p : S, primaryComponent A p.val) ≃+ A := by
  classical
  let toF : (⨁ p : S, primaryComponent A p.val) →+
      ⨁ p : (Nat.card A).primeFactors, primaryComponent A p.val :=
    DirectSum.toAddMonoid fun p ↦ if hp : p.val ∈ (Nat.card A).primeFactors then
      DirectSum.of (fun q : (Nat.card A).primeFactors ↦ primaryComponent A q.val) ⟨p.val, hp⟩ else 0
  let invF : (⨁ p : (Nat.card A).primeFactors, primaryComponent A p.val) →+
      ⨁ p : S, primaryComponent A p.val :=
    DirectSum.toAddMonoid fun q ↦ DirectSum.of
        (fun p : S ↦ primaryComponent A p.val) ⟨q.val, hsub q.property⟩
  have hL : invF.comp toF = AddMonoidHom.id _ := DirectSum.addHom_ext fun p a ↦ by
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, toF, invF, DirectSum.toAddMonoid_of]
    split_ifs with hp
    · rw [DirectSum.toAddMonoid_of]
    · have hbot := primaryComponent_eq_bot_of_not_dvd (G := A) (hS p.val p.property) fun hdvd ↦
        hp (Nat.mem_primeFactors.mpr ⟨hS p.val p.property, hdvd, Nat.card_pos.ne'⟩)
      have ha0 : a = 0 := Subtype.ext (AddSubgroup.mem_bot.mp (hbot ▸ a.property))
      rw [AddMonoidHom.zero_apply, map_zero, ha0, map_zero]
  have hR : toF.comp invF = AddMonoidHom.id _ := DirectSum.addHom_ext fun q a ↦ by
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, toF, invF, DirectSum.toAddMonoid_of]
    split_ifs with hp
    · rfl
    · exact (hp q.property).elim
  exact AddEquiv.trans
    { toFun := toF, invFun := invF, map_add' := toF.map_add,
      left_inv := DFunLike.congr_fun hL, right_inv := DFunLike.congr_fun hR }
    (primaryComponentDirectSumEquiv A)

private noncomputable def directSumSubgroupEquiv {ι : Type*} [DecidableEq ι] {A : ι → Type*}
    [∀ i, AddCommGroup (A i)] (hA : IsPairwiseCoprimeAddTorsion A)
    (H : ∀ i, AddSubgroup (A i)) : ↥(hA.directSumAddSubgroupOrderIso.symm H) ≃+ ⨁ i, H i := by
  classical
  let f : (⨁ i, H i) →+ ⨁ i, A i := DirectSum.map fun i ↦ (H i).subtype
  have hfinj : Function.Injective f :=
    (DirectSum.map_injective (f := fun i ↦ (H i).subtype)).mpr fun i ↦ (H i).subtype_injective
  have hrange : f.range = hA.directSumAddSubgroupOrderIso.symm H := by
    ext x; rw [AddMonoidHom.mem_range, hA.mem_directSumAddSubgroupOrderIso_symm_iff]
    refine ⟨fun ⟨y, hy⟩ i ↦ by rw [← hy, DirectSum.map_apply]; exact (y i).property, fun hx ↦
      ⟨∑ i ∈ x.support, DirectSum.of (fun j ↦ H j) i ⟨x i, hx i⟩, by
        rw [map_sum]; conv_rhs => rw [← DFinsupp.sum_single (f := x)]
        exact Finset.sum_congr rfl fun i _ ↦
          DirectSum.map_of (fun j ↦ (H j).subtype) i ⟨x i, hx i⟩⟩⟩
  exact ((AddEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h ↦ hfinj (congrArg Subtype.val h), f.rangeRestrict_surjective⟩).trans
      (AddEquiv.addSubgroupCongr hrange)).symm

private lemma areCoprimeAddTorsion_primaryComponent {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) : AreCoprimeAddTorsion (primaryComponent G p) (primaryComponent H q) :=
  ⟨fun ⟨_, k, hk⟩ ↦ isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨p ^ k, pow_pos hp.pos k, Subtype.ext hk⟩,
   fun ⟨_, k, hk⟩ ↦ isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨q ^ k, pow_pos hq.pos k, Subtype.ext hk⟩,
   fun ⟨_, kx, hkx⟩ ⟨_, ky, hky⟩ ↦
     (((((Nat.coprime_primes hp hq).mpr hpq).pow_left kx).pow_right ky).coprime_dvd_left
       (addOrderOf_dvd_of_nsmul_eq_zero (Subtype.ext hkx))).coprime_dvd_right
       (addOrderOf_dvd_of_nsmul_eq_zero (Subtype.ext hky))⟩

variable (G H)

/-- **Primary-component multiplicativity**: for finite additive abelian groups $G$ and $H$,
`isoSubgroupCount G H` equals the product of `isoSubgroupCount (primaryComponent G p)
(primaryComponent H p)` over all primes $p \mid |G| \cdot |H|$. -/
theorem isoSubgroupCount_eq_prod_primaryComponent [Finite G] [Finite H] :
    isoSubgroupCount G H = ∏ p ∈ (Nat.card G * Nat.card H).primeFactors,
      isoSubgroupCount (primaryComponent G p) (primaryComponent H p) := by
  classical
  set S := (Nat.card G * Nat.card H).primeFactors
  have hS : ∀ p ∈ S, p.Prime := fun p hp ↦ Nat.prime_of_mem_primeFactors hp
  have hne : Nat.card G * Nat.card H ≠ 0 := mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne'
  rw [isoSubgroupCount_congr
      (primaryComponentDirectSumEquivOfSubset G hS
        (Nat.primeFactors_mono (dvd_mul_right _ _) hne)).symm
      (primaryComponentDirectSumEquivOfSubset H hS
        (Nat.primeFactors_mono (dvd_mul_left _ _) hne)).symm, isoSubgroupCount_def]
  have hpair := isPairwiseCoprimeAddTorsion_primaryComponent G (I := (S : Set ℕ)) (fun p ↦ hS p)
  let o := hpair.directSumAddSubgroupOrderIso
  have hiff (K : ∀ p : S, AddSubgroup (primaryComponent G p.val)) :
      Nonempty (↥(o.symm K) ≃+ (⨁ p : S, primaryComponent H p.val)) ↔
        ∀ p : S, Nonempty (K p ≃+ primaryComponent H p.val) := by
    let eK := directSumSubgroupEquiv hpair K
    let eDS := directSumAddEquiv (A := fun p : S ↦ K p) (B := fun p : S ↦ primaryComponent H p.val)
      fun p q hpq ↦ areCoprimeAddTorsion_addSubgroup_left
        (areCoprimeAddTorsion_primaryComponent (hS p.val p.property) (hS q.val q.property)
          (Subtype.ext_iff.not.mp hpq)) (K p)
    exact ⟨fun ⟨e⟩ p ↦ ⟨eDS (eK.symm.trans e) p⟩, fun h ↦ ⟨eK.trans (eDS.symm fun p ↦ (h p).some)⟩⟩
  rw [Nat.card_congr (show {L : AddSubgroup (⨁ p : S, primaryComponent G p.val) //
        Nonempty (L ≃+ ⨁ p : S, primaryComponent H p.val)} ≃
        ∀ p : S, {Kp : AddSubgroup (primaryComponent G p.val) //
          Nonempty (Kp ≃+ primaryComponent H p.val)} from
      { toFun := fun ⟨L, hL⟩ p ↦ ⟨o L p, (hiff _).mp (by rwa [o.symm_apply_apply]) p⟩
        invFun := fun f ↦ ⟨o.symm (fun p ↦ (f p).val), (hiff _).mpr fun p ↦ (f p).property⟩
        left_inv := fun ⟨L, _⟩ ↦ Subtype.ext (o.symm_apply_apply L)
        right_inv := fun f ↦ funext fun p ↦ Subtype.ext <|
          congrFun (o.apply_symm_apply fun q ↦ (f q).val) p }), Nat.card_pi]
  simp_rw [← isoSubgroupCount_def]
  exact Finset.prod_coe_sort S fun p ↦
    isoSubgroupCount (primaryComponent G p) (primaryComponent H p)

private noncomputable def primaryComponentZModEquiv {p n : ℕ} (hp : p.Prime) (hn : 0 < n) :
    primaryComponent (ZMod n) p ≃+ ZMod (p ^ n.factorization p) := by
  have : NeZero n := ⟨hn.ne'⟩
  have hcyc : IsAddCyclic (primaryComponent (ZMod n) p) :=
    isAddCyclic_of_injective (primaryComponent (ZMod n) p).subtype
      (primaryComponent (ZMod n) p).subtype_injective
  have hcard : Nat.card (primaryComponent (ZMod n) p) = p ^ n.factorization p := by
    rw [TauCeti.AddCommGroup.natCard_primaryComponent (ZMod n) hp, Nat.card_zmod]
  exact (zmodAddCyclicAddEquiv hcyc).symm.trans (ZMod.ringEquivCongr hcard).toAddEquiv

private def primaryComponentPiEquiv {ι : Type*} [Finite ι] (A : ι → Type*)
    [∀ i, AddCommGroup (A i)] (p : ℕ) :
    primaryComponent (∀ i, A i) p ≃+ ∀ i, primaryComponent (A i) p where
  toFun x i := ⟨x.val i, (mem_primaryComponent.mp x.property).elim fun k hk ↦
    mem_primaryComponent.mpr ⟨k, congrFun hk i⟩⟩
  invFun f := ⟨fun i ↦ (f i).val, by
    classical
    let _ := Fintype.ofFinite ι
    choose k hk using fun i ↦ mem_primaryComponent.mp (f i).property
    refine mem_primaryComponent.mpr ⟨Finset.univ.sup k, funext fun i ↦ ?_⟩
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := k) (Finset.mem_univ i))
    simp only [Pi.smul_apply, Pi.zero_apply]
    rw [hd, pow_add, mul_comm, mul_nsmul', hk i, nsmul_zero]⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl

/-- **Prime-power factorization of homocyclic subgroup counts**: for any finite additive abelian
group $G$, positive integer $n > 0$, and $M \in \mathbb{N}$, `zmodPowSubgroupCount G n M` equals
the product of `zmodPowSubgroupCount (primaryComponent G p) (p ^ n.factorization p) M` over
$p \in n.\mathrm{primeFactors}$. -/
theorem zmodPowSubgroupCount_eq_prod_primeFactors [Finite G] {n : ℕ} (hn : 0 < n) (M : ℕ) :
    zmodPowSubgroupCount G n M = ∏ p ∈ n.primeFactors,
      zmodPowSubgroupCount (primaryComponent G p) (p ^ n.factorization p) M := by
  rcases Nat.eq_zero_or_pos M with rfl | hM; · simp
  have : NeZero n := ⟨hn.ne'⟩
  have hcardH : Nat.card (Fin M → ZMod n) = n ^ M := by simp
  have hsub : n.primeFactors ⊆ (Nat.card G * Nat.card (Fin M → ZMod n)).primeFactors := by
    rw [hcardH]; exact Nat.primeFactors_mono (dvd_mul_of_dvd_right (dvd_pow_self n hM.ne') _)
      (mul_ne_zero Nat.card_pos.ne' (pow_ne_zero M hn.ne'))
  rw [zmodPowSubgroupCount_def, isoSubgroupCount_eq_prod_primaryComponent G (Fin M → ZMod n),
    ← Finset.prod_subset hsub]
  · refine Finset.prod_congr rfl fun p hp ↦ isoSubgroupCount_congr (AddEquiv.refl _) <|
      (primaryComponentPiEquiv _ p).trans
        (AddEquiv.piCongrRight fun _ ↦
          primaryComponentZModEquiv (Nat.prime_of_mem_primeFactors hp) hn)
  · intro p hpS hpn
    have hp_prime := Nat.prime_of_mem_primeFactors hpS
    have hndvd : ¬ p ∣ Nat.card (Fin M → ZMod n) := fun hdvd ↦
      hpn (Nat.mem_primeFactors.mpr ⟨hp_prime, hp_prime.dvd_of_dvd_pow (hcardH ▸ hdvd), hn.ne'⟩)
    have : Subsingleton (primaryComponent (Fin M → ZMod n) p) := by
      rw [primaryComponent_eq_bot_of_not_dvd hp_prime hndvd]; infer_instance
    exact isoSubgroupCount_subsingleton_right _ _

end IsoSubgroupCount

/-! ### 2. Maximal-exponent cyclic summand splitting and quotient uniqueness -/

section MaximalCyclicQuotient

private lemma isCompl_map_iff {α β : Type*} [Lattice α] [BoundedOrder α] [Lattice β]
    [BoundedOrder β] (e : α ≃o β) {x y : α} : IsCompl (e x) (e y) ↔ IsCompl x y := by
  simp only [isCompl_iff, disjoint_iff, codisjoint_iff, ← map_inf, ← map_sup,
    ← OrderIso.map_bot e, ← OrderIso.map_top e, EmbeddingLike.apply_eq_iff_eq]

private lemma exists_pi_zmod_pow_of_isAddPGroup {G : Type*} [AddCommGroup G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hG : IsAddPGroup p G) :
    ∃ (ι : Type) (e : ι → ℕ), Finite ι ∧ (∀ i, 0 < e i) ∧
      Nonempty (G ≃+ ∀ i, ZMod (p ^ e i)) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨ι, q, e, _, hq, he, ⟨iso⟩⟩ := exists_pi_zmod_prime_pow_pos_addEquiv G
  let _ := Fintype.ofFinite ι
  have hqp (i : ι) : q i = p := by
    have : NeZero (q i ^ e i) := ⟨pow_ne_zero (e i) (hq i).ne_zero⟩
    have hcardG : Nat.card G = ∏ j : ι, q j ^ e j := by
      rw [Nat.card_congr iso.toEquiv, Nat.card_pi]; simp
    obtain ⟨m, hm⟩ := hG.exists_card_eq
    exact (Nat.prime_dvd_prime_iff_eq (hq i) hp).mp ((hq i).dvd_of_dvd_pow
      (dvd_trans (dvd_pow_self (q i) (he i).ne')
        (hm ▸ hcardG ▸ Finset.dvd_prod_of_mem (fun j ↦ q j ^ e j) (Finset.mem_univ i))))
  exact ⟨ι, e, inferInstance, he, ⟨iso.trans
    (AddEquiv.piCongrRight fun i ↦ (ZMod.ringEquivCongr (by rw [hqp i])).toAddEquiv)⟩⟩

private lemma exponent_pi_zmod_prime_pow {ι : Type*} [Fintype ι] [Nonempty ι] {p : ℕ}
    (hp : p.Prime) {e : ι → ℕ} :
    AddMonoid.exponent (∀ i : ι, ZMod (p ^ e i)) = p ^ (Finset.univ.sup e) := by
  have : ∀ i, NeZero (p ^ e i) := fun i ↦ ⟨pow_ne_zero (e i) hp.ne_zero⟩
  rw [AddMonoid.exponent_pi]
  refine Nat.dvd_antisymm (Finset.lcm_dvd fun i _ ↦
    ZMod.exponent _ ▸ Nat.pow_dvd_pow p (Finset.le_sup (Finset.mem_univ i))) ?_
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty e
  rw [hi₀, ← ZMod.exponent (p ^ e i₀)]; exact Finset.dvd_lcm (Finset.mem_univ i₀)

private lemma isUnit_zmod_prime_pow_of_pow_pred_nsmul_ne_zero {p k : ℕ} (hp : p.Prime)
    (hk : 0 < k) {a : ZMod (p ^ k)} (ha : p ^ (k - 1) • a ≠ 0) : IsUnit a := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val a, ZMod.isUnit_iff_coprime]
  refine (hp.coprime_iff_not_dvd.mpr fun ⟨t, ht⟩ ↦ ha ?_).symm.pow_right k
  calc p ^ (k - 1) • a = ((p ^ (k - 1) * a.val : ℕ) : ZMod (p ^ k)) := by
          rw [Nat.cast_mul, ZMod.natCast_zmod_val, nsmul_eq_mul]
    _ = ((p ^ k * t : ℕ) : ZMod (p ^ k)) := by
          rw [ht, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hk]
    _ = 0 := by rw [Nat.cast_mul, ZMod.natCast_self, zero_mul]

private lemma exists_isCompl_pi_zmod_prime_pow {ι : Type*} [Finite ι] {p : ℕ} (hp : p.Prime)
    {e : ι → ℕ} (he : ∀ i, 0 < e i) {g : ∀ i : ι, ZMod (p ^ e i)}
    (hg : addOrderOf g = AddMonoid.exponent (∀ i : ι, ZMod (p ^ e i))) :
    ∃ K : AddSubgroup (∀ i : ι, ZMod (p ^ e i)), IsCompl (AddSubgroup.zmultiples g) K := by
  classical
  let _ := Fintype.ofFinite ι
  rcases isEmpty_or_nonempty ι with _ | hNonempty
  · exact ⟨⊤, by rw [Subsingleton.elim (AddSubgroup.zmultiples g) ⊥]; exact isCompl_bot_top⟩
  set m := Finset.univ.sup e
  have hm_pos : 0 < m :=
    let ⟨i₁⟩ := hNonempty; lt_of_lt_of_le (he i₁) (Finset.le_sup (Finset.mem_univ i₁))
  have hg' : addOrderOf g = p ^ m := hg.trans (exponent_pi_zmod_prime_pow hp)
  have hne : p ^ (m - 1) • g ≠ 0 := fun h0 ↦ by
    have := Nat.le_of_dvd (pow_pos hp.pos _) (hg' ▸ addOrderOf_dvd_of_nsmul_eq_zero h0)
    have := Nat.pow_lt_pow_right hp.one_lt (Nat.sub_lt hm_pos zero_lt_one); omega
  obtain ⟨i₀, hi₀_ne⟩ : ∃ i₀ : ι, p ^ (m - 1) • g i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  have hei₀ : e i₀ = m := le_antisymm (Finset.le_sup (Finset.mem_univ i₀)) <| by
    by_contra hlt; push Not at hlt
    obtain ⟨t, ht⟩ := Nat.pow_dvd_pow p (show e i₀ ≤ m - 1 by omega)
    exact hi₀_ne (by rw [ht, mul_comm, mul_nsmul',
      show p ^ e i₀ • g i₀ = 0 from by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul], nsmul_zero])
  obtain ⟨u, hu⟩ : IsUnit (g i₀) := isUnit_zmod_prime_pow_of_pow_pred_nsmul_ne_zero hp (he i₀)
    (by rw [show p ^ (e i₀ - 1) = p ^ (m - 1) from by rw [hei₀]]; exact hi₀_ne)
  have : NeZero (p ^ e i₀) := ⟨pow_ne_zero (e i₀) hp.ne_zero⟩
  refine ⟨(Pi.evalAddMonoidHom (fun i ↦ ZMod (p ^ e i)) i₀).ker, isCompl_iff.mpr ⟨?_, ?_⟩⟩
  · rw [disjoint_iff, AddSubgroup.eq_bot_iff_forall]
    rintro _ ⟨⟨k, rfl⟩, hx0⟩
    have hk0 : (k : ZMod (p ^ e i₀)) = 0 := u.isUnit.mul_left_eq_zero.mp <| by
      change (k • g) i₀ = 0 at hx0; rwa [Pi.smul_apply, zsmul_eq_mul, ← hu] at hx0
    obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd k (p ^ e i₀)).mp hk0
    change k • g = 0
    rw [hq, mul_comm, mul_zsmul, natCast_zsmul, hei₀, ← hg', addOrderOf_nsmul_eq_zero, zsmul_zero]
  · rw [codisjoint_iff, eq_top_iff]; intro y _
    set c : ZMod (p ^ e i₀) := ((u⁻¹ : (ZMod (p ^ e i₀))ˣ) : ZMod (p ^ e i₀)) * y i₀
    have hb : y - c.val • g ∈ (Pi.evalAddMonoidHom (fun i ↦ ZMod (p ^ e i)) i₀).ker := by
      change (y - c.val • g) i₀ = 0
      rw [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_zmod_val, ← hu]
      dsimp only [c]
      rw [mul_right_comm, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, sub_self]
    rw [show y = c.val • g + (y - c.val • g) from (add_sub_cancel _ _).symm]
    exact AddSubgroup.add_mem_sup ⟨(c.val : ℤ), natCast_zsmul g c.val⟩ hb

private lemma exists_isCompl_of_isAddPGroup {G : Type*} [AddCommGroup G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hG : IsAddPGroup p G) {C : AddSubgroup G} (hC : IsAddCyclic C)
    (hcard : Nat.card C = AddMonoid.exponent G) : ∃ K : AddSubgroup G, IsCompl C K := by
  obtain ⟨ι, e, _, he, ⟨iso'⟩⟩ := exists_pi_zmod_pow_of_isAddPGroup hp hG
  obtain ⟨⟨g, hgC⟩, hgen⟩ := hC.exists_generator
  have hC_eq : C = AddSubgroup.zmultiples g := by
    ext x; exact ⟨fun hx ↦ let ⟨k, hk⟩ := hgen ⟨x, hx⟩; ⟨k, congrArg Subtype.val hk⟩,
      fun ⟨k, hk⟩ ↦ hk ▸ C.zsmul_mem hgC k⟩
  have hord : addOrderOf (iso' g) = AddMonoid.exponent (∀ i : ι, ZMod (p ^ e i)) := by
    rw [show addOrderOf (iso' g) = addOrderOf g from
        addOrderOf_injective iso'.toAddMonoidHom iso'.injective g,
      ← AddMonoid.exponent_eq_of_addEquiv iso', ← hcard, hC_eq, Nat.card_zmultiples]
  obtain ⟨K', hK'⟩ := exists_isCompl_pi_zmod_prime_pow hp he hord
  let o := addSubgroupOrderIsoOfAddEquiv iso'
  refine ⟨o.symm K', (isCompl_map_iff o).mp ?_⟩
  rw [o.apply_symm_apply, show o C = AddSubgroup.zmultiples (iso' g) from by
    change C.map iso'.toAddMonoidHom = _; rw [hC_eq, AddMonoidHom.map_zmultiples]; rfl]
  exact hK'

private lemma exponent_directSum_primaryComponent (G : Type*) [AddCommGroup G] [Finite G] :
    AddMonoid.exponent G =
      ∏ p : (Nat.card G).primeFactors, AddMonoid.exponent (primaryComponent G p.val) := by
  classical
  rw [AddMonoid.exponent_eq_of_addEquiv
      ((primaryComponentDirectSumEquiv G).symm.trans (DirectSum.addEquivProd _)),
    AddMonoid.exponent_pi]
  have hpair : Pairwise fun p q : (Nat.card G).primeFactors ↦
      Nat.Coprime (AddMonoid.exponent (primaryComponent G p.val))
        (AddMonoid.exponent (primaryComponent G q.val)) := fun p q hpq ↦ by
    have hp := Nat.prime_of_mem_primeFactors p.property; have hq :=
        Nat.prime_of_mem_primeFactors q.property
    exact ((((Nat.coprime_primes hp hq).mpr (Subtype.ext_iff.not.mp hpq)).pow _ _).coprime_dvd_left
      (TauCeti.AddCommGroup.natCard_primaryComponent G hp ▸
        AddGroup.exponent_dvd_nat_card)).coprime_dvd_right
      (TauCeti.AddCommGroup.natCard_primaryComponent G hq ▸ AddGroup.exponent_dvd_nat_card)
  induction (Finset.univ : Finset (Nat.card G).primeFactors) using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.lcm_insert, Finset.prod_insert has, ih]
    exact Nat.Coprime.lcm_eq_mul (Nat.Coprime.prod_right fun b hb ↦ hpair fun hab ↦ has (hab ▸ hb))

private lemma eq_of_le_of_prod_eq {ι : Type*} [Fintype ι] {f g : ι → ℕ}
    (hf : ∀ i, 0 < f i) (hle : ∀ i, f i ≤ g i) (hprod : ∏ i, f i = ∏ i, g i) (i : ι) :
    f i = g i := by
  classical
  by_contra hne
  exact (show (∏ j : ι, f j) < ∏ j : ι, g j by
    rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ i)]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne (hle i) hne)
      (Finset.prod_pos fun j _ ↦ hf j))
      (Nat.mul_le_mul_left (g i) (Finset.prod_le_prod fun j _ ↦ hle j))).ne hprod

private noncomputable def addEquivProdQuotientOfIsCompl {G : Type*} [AddCommGroup G]
    {C K : AddSubgroup G} (hCK : IsCompl C K) : G ≃+ C × (G ⧸ C) := by
  let f : C × K →+ G := C.subtype.coprod K.subtype
  let q : K →+ G ⧸ C := (QuotientAddGroup.mk' C).comp K.subtype
  have hf_bij : Function.Bijective f :=
    ⟨(injective_iff_map_eq_zero f).mpr fun ⟨⟨c, hc⟩, ⟨k, hk⟩⟩ h0 ↦ by
        change c + k = 0 at h0
        have hc0 : c = 0 := AddSubgroup.mem_bot.mp
          (hCK.inf_eq_bot ▸ ⟨hc, (eq_neg_of_add_eq_zero_left h0) ▸ K.neg_mem hk⟩)
        exact Prod.ext (Subtype.ext hc0) (Subtype.ext (by simpa [hc0] using h0)),
     fun x ↦
       let ⟨c, hc, k, hk, hck⟩ := AddSubgroup.mem_sup.mp (hCK.sup_eq_top ▸ AddSubgroup.mem_top x)
       ⟨(⟨c, hc⟩, ⟨k, hk⟩), hck⟩⟩
  have hq_bij : Function.Bijective q :=
    ⟨(injective_iff_map_eq_zero q).mpr fun ⟨k, hk⟩ h0 ↦ Subtype.ext <| AddSubgroup.mem_bot.mp
        (hCK.inf_eq_bot ▸ ⟨(QuotientAddGroup.eq_zero_iff k).mp h0, hk⟩),
     fun y ↦ by
       obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective C y
       obtain ⟨c, hc, k, hk, rfl⟩ := AddSubgroup.mem_sup.mp (hCK.sup_eq_top ▸ AddSubgroup.mem_top x)
       exact ⟨⟨k, hk⟩, by
         change QuotientAddGroup.mk' C k = QuotientAddGroup.mk' C (c + k)
         rw [map_add, show QuotientAddGroup.mk' C c = 0 from
           (QuotientAddGroup.eq_zero_iff c).mpr hc, zero_add]⟩⟩
  exact (AddEquiv.ofBijective f hf_bij).symm.trans
    ((AddEquiv.refl C).prodCongr (AddEquiv.ofBijective q hq_bij))

variable {G : Type*} [AddCommGroup G] [Finite G]

/-- **Maximal-exponent cyclic summand splitting**: in any finite additive abelian group $G$, every
cyclic subgroup $C \le G$ of order $|C| = \exp(G)$ admits a direct complement $K \le G$ with
`IsCompl C K`. -/
theorem exists_isCompl_of_isAddCyclic_card_eq_exponent {C : AddSubgroup G} (hC : IsAddCyclic C)
    (hcard : Nat.card C = AddMonoid.exponent G) : ∃ K : AddSubgroup G, IsCompl C K := by
  classical
  let eG := (primaryComponentDirectSumEquiv G).symm
  have hpair := isPairwiseCoprimeAddTorsion_primaryComponent G
    (I := ((Nat.card G).primeFactors : Set ℕ)) (fun p hp ↦ Nat.prime_of_mem_primeFactors hp)
  let o := (addSubgroupOrderIsoOfAddEquiv eG).trans hpair.directSumAddSubgroupOrderIso
  let Cf := o C
  have eC_ds : C ≃+ ⨁ p : (Nat.card G).primeFactors, Cf p :=
    (eG.addSubgroupMap C).trans <| (AddEquiv.addSubgroupCongr
      (hpair.directSumAddSubgroupOrderIso.symm_apply_apply _).symm).trans
        (directSumSubgroupEquiv hpair Cf)
  have hC_prod : ∏ p : (Nat.card G).primeFactors, Nat.card (Cf p) =
      ∏ p : (Nat.card G).primeFactors, AddMonoid.exponent (primaryComponent G p.val) := by
    rw [← exponent_directSum_primaryComponent G, ← hcard,
      Nat.card_congr (eC_ds.trans (DirectSum.addEquivProd _)).toEquiv, Nat.card_pi]
  have hCf_cyc (p : (Nat.card G).primeFactors) : IsAddCyclic (Cf p) :=
    isAddCyclic_of_injective (eC_ds.symm.toAddMonoidHom.comp (DirectSum.of (fun q ↦ Cf q) p))
      (eC_ds.symm.injective.comp (DirectSum.of_injective p))
  have hCf_le (p : (Nat.card G).primeFactors) :
      Nat.card (Cf p) ≤ AddMonoid.exponent (primaryComponent G p.val) := by
    have : IsAddCyclic (Cf p) := hCf_cyc p
    rw [← IsAddCyclic.exponent_eq_card]
    exact Nat.le_of_dvd
      (AddMonoid.exponent_pos_of_exists (Nat.card _) Nat.card_pos fun _ ↦ card_nsmul_eq_zero')
      (AddMonoid.exponent_dvd_of_addMonoidHom (Cf p).subtype (Cf p).subtype_injective)
  choose Kf hKf using fun p : (Nat.card G).primeFactors ↦
    exists_isCompl_of_isAddPGroup (Nat.prime_of_mem_primeFactors p.property)
      (fun x ↦ (mem_primaryComponent.mp x.property).elim fun k hk ↦ ⟨k, Subtype.ext hk⟩) (hCf_cyc p)
      (eq_of_le_of_prod_eq (fun _ ↦ Nat.card_pos) hCf_le hC_prod p)
  exact ⟨o.symm Kf, (isCompl_map_iff o).mp
    (by rw [o.apply_symm_apply]; exact Pi.isCompl_iff.mpr hKf)⟩

/-- Direct-product splitting $G \simeq_+ C \times (G / C)$ for any cyclic subgroup $C \le G$ of
maximal order $\exp(G)$ in a finite additive abelian group $G$. -/
theorem nonempty_addEquiv_prod_quotient_of_isAddCyclic_card_eq_exponent {C : AddSubgroup G}
    (hC : IsAddCyclic C) (hcard : Nat.card C = AddMonoid.exponent G) :
    Nonempty (G ≃+ C × (G ⧸ C)) :=
  let ⟨_, hCK⟩ := exists_isCompl_of_isAddCyclic_card_eq_exponent hC hcard
  ⟨addEquivProdQuotientOfIsCompl hCK⟩

/-- **Maximal-order cyclic quotient uniqueness**: if $C_1, C_2 \le G$ are cyclic subgroups of a
finite additive abelian group $G$ both of order $\exp(G)$, then $G / C_1 \simeq_+ G / C_2$. -/
theorem nonempty_quotient_addEquiv_of_isAddCyclic_card_eq_exponent {C₁ C₂ : AddSubgroup G}
    (hC₁ : IsAddCyclic C₁) (hC₂ : IsAddCyclic C₂)
    (hcard₁ : Nat.card C₁ = AddMonoid.exponent G)
    (hcard₂ : Nat.card C₂ = AddMonoid.exponent G) : Nonempty ((G ⧸ C₁) ≃+ (G ⧸ C₂)) := by
  obtain ⟨e₁⟩ := nonempty_addEquiv_prod_quotient_of_isAddCyclic_card_eq_exponent hC₁ hcard₁
  obtain ⟨e₂⟩ := nonempty_addEquiv_prod_quotient_of_isAddCyclic_card_eq_exponent hC₂ hcard₂
  let eC : C₁ ≃+ C₂ := (zmodAddCyclicAddEquiv hC₁).symm.trans <|
    (ZMod.ringEquivCongr (hcard₁.trans hcard₂.symm)).toAddEquiv.trans (zmodAddCyclicAddEquiv hC₂)
  rw [nonempty_addEquiv_iff_forall_prime_ulmInvariant_eq]
  intro p k hp
  have h1 := ulmInvariant_congr e₁ p k; have h2 := ulmInvariant_congr e₂ p k
  rw [ulmInvariant_prod hp k] at h1 h2; have := ulmInvariant_congr eC p k; omega

/-- Wrapper for maximal-order cyclic quotient uniqueness when $C_1, C_2 \simeq_+
\mathbb{Z}/\exp(G)\mathbb{Z}$. -/
theorem nonempty_quotient_addEquiv_of_addEquiv_zmod_exponent {C₁ C₂ : AddSubgroup G}
    (hC₁ : Nonempty (C₁ ≃+ ZMod (AddMonoid.exponent G)))
    (hC₂ : Nonempty (C₂ ≃+ ZMod (AddMonoid.exponent G))) : Nonempty ((G ⧸ C₁) ≃+ (G ⧸ C₂)) := by
  obtain ⟨e₁⟩ := hC₁; obtain ⟨e₂⟩ := hC₂
  have : NeZero (AddMonoid.exponent G) :=
    ⟨(AddMonoid.exponent_pos_of_exists (Nat.card G) Nat.card_pos fun _ ↦ card_nsmul_eq_zero').ne'⟩
  exact nonempty_quotient_addEquiv_of_isAddCyclic_card_eq_exponent
    (e₁.isAddCyclic.mpr inferInstance) (e₂.isAddCyclic.mpr inferInstance)
    ((Nat.card_congr e₁.toEquiv).trans (Nat.card_zmod _))
    ((Nat.card_congr e₂.toEquiv).trans (Nat.card_zmod _))

/-- Quotients by any two cyclic subgroups of order $\exp(G)$ have identical isomorphic subgroup
counts for every target group $H$. -/
theorem isoSubgroupCount_quotient_eq_of_isAddCyclic_card_eq_exponent (H : Type*) [AddCommGroup H]
    {C₁ C₂ : AddSubgroup G} (hC₁ : IsAddCyclic C₁) (hC₂ : IsAddCyclic C₂)
    (hcard₁ : Nat.card C₁ = AddMonoid.exponent G)
    (hcard₂ : Nat.card C₂ = AddMonoid.exponent G) :
    isoSubgroupCount (G ⧸ C₁) H = isoSubgroupCount (G ⧸ C₂) H :=
  let ⟨e⟩ := nonempty_quotient_addEquiv_of_isAddCyclic_card_eq_exponent hC₁ hC₂ hcard₁ hcard₂
  isoSubgroupCount_congr e (AddEquiv.refl H)

/-- Quotients by any two subgroups isomorphic to $\mathbb{Z}/\exp(G)\mathbb{Z}$ have identical
homocyclic subgroup counts `zmodPowSubgroupCount`. -/
theorem zmodPowSubgroupCount_quotient_eq_of_addEquiv_zmod_exponent {C₁ C₂ : AddSubgroup G}
    (hC₁ : Nonempty (C₁ ≃+ ZMod (AddMonoid.exponent G)))
    (hC₂ : Nonempty (C₂ ≃+ ZMod (AddMonoid.exponent G))) (n M : ℕ) :
    zmodPowSubgroupCount (G ⧸ C₁) n M = zmodPowSubgroupCount (G ⧸ C₂) n M :=
  let ⟨e⟩ := nonempty_quotient_addEquiv_of_addEquiv_zmod_exponent hC₁ hC₂
  zmodPowSubgroupCount_congr e n M

/-- **Sharpness counterexample**: on $G = \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}$
(of exponent $4$), there exist two cyclic subgroups $C_1, C_2 \simeq_+ \mathbb{Z}/2\mathbb{Z}$ of
non-maximal order $2 < 4$ whose quotients are $\mathbb{Z}/4\mathbb{Z}$ and
$\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$, hence non-isomorphic. -/
theorem exists_isAddCyclic_nonMaximal_isEmpty_quotient_addEquiv :
    ∃ C₁ C₂ : AddSubgroup (ZMod 2 × ZMod 4),
      Nonempty (C₁ ≃+ ZMod 2) ∧ Nonempty (C₂ ≃+ ZMod 2) ∧
      Nat.card C₁ < AddMonoid.exponent (ZMod 2 × ZMod 4) ∧
      Nonempty (((ZMod 2 × ZMod 4) ⧸ C₁) ≃+ ZMod 4) ∧
      Nonempty (((ZMod 2 × ZMod 4) ⧸ C₂) ≃+ (ZMod 2 × ZMod 2)) ∧
      IsEmpty (((ZMod 2 × ZMod 4) ⧸ C₁) ≃+ ((ZMod 2 × ZMod 4) ⧸ C₂)) := by
  let φ₁ : ZMod 2 × ZMod 4 →+ ZMod 4 := AddMonoidHom.snd (ZMod 2) (ZMod 4)
  let φ₂ : ZMod 2 × ZMod 4 →+ ZMod 2 × ZMod 2 :=
    (AddMonoidHom.id (ZMod 2)).prodMap (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2))
  let eQ₁ := QuotientAddGroup.quotientKerEquivOfSurjective φ₁ Prod.snd_surjective
  let eQ₂ := QuotientAddGroup.quotientKerEquivOfSurjective φ₂
    (Function.Surjective.prodMap Function.surjective_id
      (ZMod.castHom_surjective (by decide : 2 ∣ 4)))
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hker {Q : Type} [AddCommGroup Q] (C : AddSubgroup (ZMod 2 × ZMod 4))
      (e : ((ZMod 2 × ZMod 4) ⧸ C) ≃+ Q) (hQ : Nat.card Q = 4) :
      Nat.card C = 2 ∧ Nonempty (C ≃+ ZMod 2) := by
    have hmul := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup C
    rw [Nat.card_congr e.toEquiv, hQ, Nat.card_prod, Nat.card_zmod, Nat.card_zmod] at hmul
    have hc : Nat.card C = 2 := by omega
    exact ⟨hc, ⟨(zmodAddCyclicAddEquiv (isAddCyclic_of_prime_card hc)).symm.trans
      (ZMod.ringEquivCongr hc).toAddEquiv⟩⟩
  have h1 := hker φ₁.ker eQ₁ (Nat.card_zmod 4)
  have h2 := hker φ₂.ker eQ₂ (by simp)
  have hexp : AddMonoid.exponent (ZMod 2 × ZMod 4) = 4 := by
    rw [AddMonoid.exponent_prod, ZMod.exponent, ZMod.exponent]; decide
  exact ⟨φ₁.ker, φ₂.ker, h1.2, h2.2, by omega, ⟨eQ₁⟩, ⟨eQ₂⟩,
    ⟨fun e ↦ isEmpty_addEquiv_zmod_four_prod_zmod_two.false (eQ₁.symm.trans (e.trans eQ₂))⟩⟩

end MaximalCyclicQuotient

/-! ### 3. Bounded-exponent torsion subgroups and maximal homocyclic divisor -/

section NsmulKerSubgroup

variable (G : Type*) [AddCommGroup G]

/-- The *$d$-torsion subgroup* $G[d] = \{x \in G \mid d \cdot x = 0\}$, i.e.
`(nsmulAddMonoidHom d).ker`. -/
def nsmulKerSubgroup (d : ℕ) : AddSubgroup G := (nsmulAddMonoidHom d).ker

/-- Definitional unfolding of `AddCommGroup.nsmulKerSubgroup`. -/
theorem nsmulKerSubgroup_def (d : ℕ) : nsmulKerSubgroup G d = (nsmulAddMonoidHom d).ker := (rfl)

variable {G}

/-- Membership characterization for `AddCommGroup.nsmulKerSubgroup G d`. -/
@[simp, grind =]
theorem mem_nsmulKerSubgroup_iff {d : ℕ} {x : G} : x ∈ nsmulKerSubgroup G d ↔ d • x = 0 := Iff.rfl

/-- The $1$-torsion subgroup $G[1]$ is trivial. -/
@[simp] theorem nsmulKerSubgroup_one : nsmulKerSubgroup G 1 = ⊥ := by ext x; simp

/-- The $0$-torsion subgroup $G[0]$ is the whole group $G$. -/
@[simp] theorem nsmulKerSubgroup_zero : nsmulKerSubgroup G 0 = ⊤ := by ext x; simp

/-- The exponent of the $d$-torsion subgroup $G[d]$ divides $d$. -/
theorem exponent_nsmulKerSubgroup_dvd (d : ℕ) : AddMonoid.exponent (nsmulKerSubgroup G d) ∣ d :=
  AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero fun x ↦ Subtype.ext x.property

end NsmulKerSubgroup

end AddCommGroup

namespace AddEquiv

open AddCommGroup

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-- An additive equivalence $G \simeq_+ H$ restricts to $G[d] \simeq_+ H[d]$ for every $d$. -/
def nsmulKerSubgroupCongr (e : G ≃+ H) (d : ℕ) : nsmulKerSubgroup G d ≃+ nsmulKerSubgroup H d where
  toFun x := ⟨e x.val, mem_nsmulKerSubgroup_iff.mpr <| by
    rw [← map_nsmul, mem_nsmulKerSubgroup_iff.mp x.property, map_zero]⟩
  invFun x := ⟨e.symm x.val, mem_nsmulKerSubgroup_iff.mpr <| by
    rw [← map_nsmul, mem_nsmulKerSubgroup_iff.mp x.property, map_zero]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv x := Subtype.ext (e.apply_symm_apply x.val)
  map_add' x y := Subtype.ext (map_add e x.val y.val)

/-- Forward evaluation of `AddEquiv.nsmulKerSubgroupCongr` on the underlying element. -/
@[simp] theorem nsmulKerSubgroupCongr_apply_coe (e : G ≃+ H) (d : ℕ) (x : nsmulKerSubgroup G d) :
    (e.nsmulKerSubgroupCongr d x : H) = e x.val := (rfl)

/-- Inverse evaluation of `AddEquiv.nsmulKerSubgroupCongr` on the underlying element. -/
@[simp] theorem nsmulKerSubgroupCongr_symm_apply_coe (e : G ≃+ H) (d : ℕ)
    (x : nsmulKerSubgroup H d) : ((e.nsmulKerSubgroupCongr d).symm x : G) = e.symm x.val := (rfl)

end AddEquiv

namespace AddCommGroup

section BoundedExponentDivisor

private def nsmulKerSubgroupPiEquiv {ι : Type*} (A : ι → Type*) [∀ i, AddCommGroup (A i)]
    (d : ℕ) : nsmulKerSubgroup (∀ i, A i) d ≃+ ∀ i, nsmulKerSubgroup (A i) d where
  toFun x i := ⟨x.val i, congrFun x.property i⟩
  invFun f := ⟨fun i ↦ (f i).val, funext fun i ↦ (f i).property⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl

private lemma card_nsmulKerSubgroup_zmod_prime_pow {p a b : ℕ} (hp : p.Prime) :
    Nat.card (nsmulKerSubgroup (ZMod (p ^ b)) (p ^ a)) = p ^ min a b := by
  have : NeZero (p ^ b) := ⟨pow_ne_zero b hp.ne_zero⟩
  rw [nsmulKerSubgroup_def, IsAddCyclic.card_nsmulAddMonoidHom_ker, Nat.card_zmod, Nat.gcd_comm]
  rcases le_total a b with h | h
  · rw [min_eq_left h, Nat.gcd_eq_left (Nat.pow_dvd_pow p h)]
  · rw [min_eq_right h, Nat.gcd_eq_right (Nat.pow_dvd_pow p h)]

private lemma exists_zmodPow_in_nsmulKerSubgroup_pi {ι : Type*} [Fintype ι] {p a M : ℕ}
    (hp : p.Prime) {e : ι → ℕ} (hM : M ≤ (Finset.univ.filter fun i : ι ↦ a ≤ e i).card) :
    0 < zmodPowSubgroupCount (nsmulKerSubgroup (∀ i : ι, ZMod (p ^ e i)) (p ^ a)) (p ^ a) M := by
  classical
  have : ∀ i, NeZero (p ^ e i) := fun i ↦ ⟨pow_ne_zero (e i) hp.ne_zero⟩
  let S := Finset.univ.filter fun i : ι ↦ a ≤ e i
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card (Fin M) ≤ Fintype.card S
    by rw [Fintype.card_fin, Fintype.card_coe]; exact hM)
  let φ (j : Fin M) : ZMod (p ^ a) ≃+ nsmulKerSubgroup (ZMod (p ^ e (emb j).val)) (p ^ a) :=
    let K := nsmulKerSubgroup (ZMod (p ^ e (emb j).val)) (p ^ a)
    (ZMod.ringEquivCongr (show p ^ a = Nat.card K by
      rw [card_nsmulKerSubgroup_zmod_prime_pow hp, min_eq_left
        (Finset.mem_filter.mp (emb j).property).2])).toAddEquiv.trans
      (zmodAddCyclicAddEquiv (isAddCyclic_of_injective K.subtype K.subtype_injective))
  let Φ : (Fin M → ZMod (p ^ a)) →+ ∀ i : ι, nsmulKerSubgroup (ZMod (p ^ e i)) (p ^ a) :=
    { toFun := fun x ↦ ∑ j : Fin M,
        Pi.single (M :=
            fun i : ι ↦ nsmulKerSubgroup (ZMod (p ^ e i)) (p ^ a)) (emb j).val (φ j (x j))
      map_zero' := by simp
      map_add' := fun x y ↦ by simp [Pi.single_add, Finset.sum_add_distrib] }
  have hΦ_inj : Function.Injective Φ := fun x y hxy ↦ funext fun j ↦ (φ j).injective <| by
    have h := congrFun hxy (emb j).val
    simp only [Φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finset.sum_apply] at h
    have hne (k : Fin M) (hkj : k ≠ j) : (emb j).val ≠ (emb k).val :=
      fun heq ↦ hkj (emb.injective (Subtype.ext heq.symm))
    rwa [Finset.sum_eq_single j (fun k _ hkj ↦ Pi.single_eq_of_ne (hne k hkj) _) (by simp),
      Finset.sum_eq_single j (fun k _ hkj ↦ Pi.single_eq_of_ne (hne k hkj) _) (by simp),
      Pi.single_eq_same, Pi.single_eq_same] at h
  let eqPi := (nsmulKerSubgroupPiEquiv (fun i : ι ↦ ZMod (p ^ e i)) (p ^ a)).symm
  let Φ' := eqPi.toAddMonoidHom.comp Φ
  exact (zmodPowSubgroupCount_pos_iff _ _).mpr ⟨Φ'.range, ⟨(AddEquiv.ofBijective Φ'.rangeRestrict
    ⟨fun _ _ h ↦ eqPi.injective.comp hΦ_inj (congrArg Subtype.val h),
      Φ'.rangeRestrict_surjective⟩).symm⟩⟩

private lemma exists_pow_nsmulKerSubgroup_card_bound_pGroup {G : Type*} [AddCommGroup G] [Finite G]
    {p v M : ℕ} (hp : p.Prime) (hM : 1 ≤ M) (hkill : ∀ x : G, p ^ v • x = 0) :
    ∃ a ≤ v, 0 < zmodPowSubgroupCount (nsmulKerSubgroup G (p ^ a)) (p ^ a) M ∧
      Nat.card G ≤ (p ^ v) ^ (M - 1) * Nat.card (nsmulKerSubgroup G (p ^ a)) := by
  classical
  obtain ⟨ι, e, _, _, ⟨iso'⟩⟩ := exists_pi_zmod_pow_of_isAddPGroup hp (fun x ↦ ⟨v, hkill x⟩)
  let _ := Fintype.ofFinite ι
  have : ∀ i, NeZero (p ^ e i) := fun i ↦ ⟨pow_ne_zero (e i) hp.ne_zero⟩
  have hev (i : ι) : e i ≤ v := by
    have hkill' (x : ∀ j : ι, ZMod (p ^ e j)) : p ^ v • x = 0 := by
      simpa [map_nsmul] using congrArg iso' (hkill (iso'.symm x))
    have hi := congrFun (hkill' (Pi.single i (1 : ZMod (p ^ e i)))) i
    simp only [Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, mul_one, Pi.zero_apply,
      ZMod.natCast_eq_zero_iff] at hi
    exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hi
  let T := (Finset.range (v + 1)).filter fun k ↦ M ≤ (Finset.univ.filter fun i : ι ↦ k ≤ e i).card
  by_cases hT : T.Nonempty
  · set a := T.max' hT; have haT : a ∈ T := Finset.max'_mem T hT
    have ha_le : a ≤ v := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp haT).1)
    refine ⟨a, ha_le,
      (zmodPowSubgroupCount_congr (iso'.nsmulKerSubgroupCongr (p ^ a)) _ _).symm ▸
        exists_zmodPow_in_nsmulKerSubgroup_pi hp (Finset.mem_filter.mp haT).2, ?_⟩
    rw [show Nat.card G = p ^ ∑ i : ι, e i by
        rw [Nat.card_congr iso'.toEquiv, Nat.card_pi]; simp_rw [Nat.card_zmod]
        exact Finset.prod_pow_eq_pow_sum Finset.univ e p,
      show Nat.card (nsmulKerSubgroup G (p ^ a)) = p ^ ∑ i : ι, min a (e i) by
        rw [Nat.card_congr (iso'.nsmulKerSubgroupCongr (p ^ a)).toEquiv,
          Nat.card_congr (nsmulKerSubgroupPiEquiv (fun i : ι ↦ ZMod (p ^ e i)) (p ^ a)).toEquiv,
          Nat.card_pi]
        simp_rw [card_nsmulKerSubgroup_zmod_prime_pow hp]
        exact Finset.prod_pow_eq_pow_sum Finset.univ _ p, ← pow_mul, ← pow_add]
    refine Nat.pow_le_pow_right hp.pos ?_
    rw [show ∑ i : ι, e i = (∑ i : ι, (e i - a)) + ∑ i : ι, min a (e i) by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by omega]
    refine Nat.add_le_add_right ?_ _
    by_cases hav : a = v
    · rw [Finset.sum_eq_zero fun i _ ↦ Nat.sub_eq_zero_of_le (hav ▸ hev i)]; exact Nat.zero_le _
    · have hlt_M : (Finset.univ.filter fun i : ι ↦ a + 1 ≤ e i).card < M := by
        by_contra hge; push Not at hge
        have := Finset.le_max' T (a + 1)
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hge⟩); omega
      calc ∑ i : ι, (e i - a)
          = ∑ i ∈ Finset.univ.filter (fun i : ι ↦ a + 1 ≤ e i), (e i - a) := by
              symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
              exact Nat.sub_eq_zero_of_le (by omega)
        _ ≤ ∑ _i ∈ Finset.univ.filter (fun i : ι ↦ a + 1 ≤ e i), v :=
              Finset.sum_le_sum fun i _ ↦ le_trans (Nat.sub_le _ _) (hev i)
        _ ≤ v * (M - 1) := by
              rw [Finset.sum_const, smul_eq_mul, mul_comm]; exact Nat.mul_le_mul_left v (by omega)
  · refine ⟨0, Nat.zero_le v, by rw [pow_zero, zmodPowSubgroupCount_one_left]; omega, ?_⟩
    have hlt_M : Fintype.card ι < M := by
      by_contra hge; push Not at hge
      exact hT ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos v), by simpa⟩⟩
    have hcardG : Nat.card G ≤ (p ^ v) ^ (M - 1) := by
      calc Nat.card G = ∏ i : ι, p ^ e i := by
              rw [Nat.card_congr iso'.toEquiv, Nat.card_pi]; simp
        _ ≤ ∏ _i : ι, p ^ v := Finset.prod_le_prod fun i _ ↦ Nat.pow_le_pow_right hp.pos (hev i)
        _ ≤ (p ^ v) ^ (M - 1) := by
              rw [Finset.prod_const, Finset.card_univ]
              exact Nat.pow_le_pow_right (pow_pos hp.pos v) (by omega)
    exact le_trans hcardG (Nat.le_mul_of_pos_right _ Nat.card_pos)

private def primaryComponentNsmulKerEquiv {G : Type*} [AddCommGroup G] {p d : ℕ}
    (hp : p.Prime) (hd : 0 < d) :
    primaryComponent (nsmulKerSubgroup G d) p ≃+
      nsmulKerSubgroup (primaryComponent G p) (p ^ d.factorization p) where
  toFun x := ⟨⟨x.val.val, (mem_primaryComponent.mp x.property).elim fun k hk ↦
    mem_primaryComponent.mpr ⟨k, congrArg Subtype.val hk⟩⟩, Subtype.ext <|
    TauCeti.AddCommMonoid.pow_nsmul_eq_zero_of_mem_primaryComponent
      (Nat.coprime_ordCompl hp hd.ne')
      (by rw [Nat.ordProj_mul_ordCompl_eq_self]; exact x.val.property)
      ((mem_primaryComponent.mp x.property).elim fun k hk ↦
        mem_primaryComponent.mpr ⟨k, congrArg Subtype.val hk⟩)⟩
  invFun y := ⟨⟨y.val.val, by
    obtain ⟨m, hm⟩ := Nat.ordProj_dvd d p
    have hy2 : p ^ d.factorization p • (y.val.val : G) = 0 :=
      congrArg (fun z : primaryComponent G p ↦ z.val) y.property
    rw [mem_nsmulKerSubgroup_iff, show d • (y.val.val : G) =
        (p ^ d.factorization p * m) • y.val.val from
      congrArg (· • y.val.val) hm, mul_comm, mul_nsmul', hy2, nsmul_zero]⟩,
    (mem_primaryComponent.mp y.val.property).elim fun k hk ↦ mem_primaryComponent.mpr ⟨k,
        Subtype.ext hk⟩⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl

private lemma card_eq_prod_primaryComponent_of_subset (G : Type*) [AddCommGroup G] [Finite G]
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (hsub : (Nat.card G).primeFactors ⊆ S) :
    Nat.card G = ∏ p ∈ S, Nat.card (primaryComponent G p) := by
  classical
  rw [Nat.card_congr ((primaryComponentDirectSumEquivOfSubset G hS hsub).symm.trans
    (DirectSum.addEquivProd _)).toEquiv, Nat.card_pi]
  exact Finset.prod_coe_sort S fun p ↦ Nat.card (primaryComponent G p)

private lemma primeFactors_card_subset_of_forall_nsmul_eq_zero {G : Type*} [AddCommGroup G]
    [Finite G] {n : ℕ} (hn : 0 < n) (hG : ∀ x : G, n • x = 0) :
    (Nat.card G).primeFactors ⊆ n.primeFactors := fun p hp ↦ by
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have : Fact p.Prime := ⟨hp_prime⟩
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' p (Nat.dvd_of_mem_primeFactors hp)
  exact Nat.mem_primeFactors.mpr ⟨hp_prime, hx ▸ addOrderOf_dvd_of_nsmul_eq_zero (hG x), hn.ne'⟩

/-- **Maximal homocyclic divisor bound**: for any finite additive abelian group $G$, any positive
integer $n > 0$ annihilating $G$, and any $M \in \mathbb{N}$, there exists a divisor $d \mid n$
such that $G[d]$ has exact exponent $d$, contains a subgroup isomorphic to
$(\mathbb{Z}/d\mathbb{Z})^M$, and satisfies $|G| \le n^{M - 1}\,|G[d]|$. -/
theorem exists_divisor_nsmulKerSubgroup_card_bound (G : Type*) [AddCommGroup G] [Finite G]
    {n : ℕ} (hn : 0 < n) (hG : ∀ x : G, n • x = 0) (M : ℕ) :
    ∃ d : ℕ, d ∣ n ∧ 0 < zmodPowSubgroupCount (nsmulKerSubgroup G d) d M ∧
      Nat.card G ≤ n ^ (M - 1) * Nat.card (nsmulKerSubgroup G d) ∧
      AddMonoid.exponent (nsmulKerSubgroup G d) = d := by
  classical
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · have htop : nsmulKerSubgroup G (AddMonoid.exponent G) = ⊤ := by
      ext x; simp [AddMonoid.exponent_nsmul_eq_zero]
    exact ⟨AddMonoid.exponent G, AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero hG, by simp,
      by rw [htop, AddSubgroup.card_top]; simp,
      by rw [htop]; exact AddMonoid.exponent_eq_of_addEquiv AddSubgroup.topEquiv⟩
  choose a ha_le ha_pos ha_card using fun p : n.primeFactors ↦
    exists_pow_nsmulKerSubgroup_card_bound_pGroup
        (Nat.prime_of_mem_primeFactors p.property) hM fun x : primaryComponent G p.val ↦
      Subtype.ext <| TauCeti.AddCommMonoid.pow_nsmul_eq_zero_of_mem_primaryComponent
        (Nat.coprime_ordCompl (Nat.prime_of_mem_primeFactors p.property) hn.ne')
        (by rw [Nat.ordProj_mul_ordCompl_eq_self]; exact hG x.val) x.property
  let a' (p : ℕ) : ℕ := if hp : p ∈ n.primeFactors then a ⟨p, hp⟩ else 0
  let d : ℕ := ∏ p ∈ n.primeFactors, p ^ a' p
  have hn_prod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
    (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  have hd_dvd : d ∣ n := hn_prod ▸ Finset.prod_dvd_prod_of_dvd _ _ fun p hp ↦
    Nat.pow_dvd_pow p (by dsimp only [a']; split_ifs; exact ha_le ⟨p, hp⟩)
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hn
  have hd_fac (p : ℕ) (hp : p ∈ n.primeFactors) : d.factorization p = a ⟨p, hp⟩ := by
    rw [show d = ∏ q ∈ n.primeFactors, q ^ a' q from rfl,
      Nat.factorization_prod fun q hq ↦ pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero,
      sum_apply, Finset.sum_eq_single p]
    · rw [(Nat.prime_of_mem_primeFactors hp).factorization_pow, Finsupp.single_eq_same]
      dsimp only [a']; split_ifs; rfl
    · intro q hq hqp
      rw [(Nat.prime_of_mem_primeFactors hq).factorization_pow, Finsupp.single_eq_of_ne hqp.symm]
    · intro hnot; exact (hnot hp).elim
  have hcount_pos : 0 < zmodPowSubgroupCount (nsmulKerSubgroup G d) d M := by
    rw [zmodPowSubgroupCount_eq_prod_primeFactors _ hd_pos M]
    refine Finset.prod_pos fun p hp ↦ ?_
    have hpn : p ∈ n.primeFactors := Nat.primeFactors_mono hd_dvd hn.ne' hp
    rw [zmodPowSubgroupCount_congr
      (primaryComponentNsmulKerEquiv (Nat.prime_of_mem_primeFactors hpn) hd_pos), hd_fac p hpn]
    exact ha_pos ⟨p, hpn⟩
  refine ⟨d, hd_dvd, hcount_pos, ?_, Nat.dvd_antisymm (exponent_nsmulKerSubgroup_dvd d) ?_⟩
  · have hS_prime : ∀ p ∈ n.primeFactors, p.Prime := fun p hp ↦ Nat.prime_of_mem_primeFactors hp
    rw [card_eq_prod_primaryComponent_of_subset G hS_prime
        (primeFactors_card_subset_of_forall_nsmul_eq_zero hn hG),
      card_eq_prod_primaryComponent_of_subset (nsmulKerSubgroup G d) hS_prime
        (primeFactors_card_subset_of_forall_nsmul_eq_zero hn fun x ↦ Subtype.ext (hG x.val)),
      show n ^ (M - 1) = ∏ p ∈ n.primeFactors, (p ^ n.factorization p) ^ (M - 1) by
        rw [Finset.prod_pow, hn_prod], ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod fun p hp ↦ ?_
    rw [Nat.card_congr (primaryComponentNsmulKerEquiv (G := G)
      (Nat.prime_of_mem_primeFactors hp) hd_pos).toEquiv, hd_fac p hp]
    exact ha_card ⟨p, hp⟩
  · obtain ⟨K, ⟨eK⟩⟩ := (zmodPowSubgroupCount_pos_iff d M).mp hcount_pos
    have : NeZero d := ⟨hd_pos.ne'⟩
    refine dvd_trans ?_ (AddMonoid.exponent_dvd_of_addMonoidHom K.subtype K.subtype_injective)
    rw [AddMonoid.exponent_eq_of_addEquiv eK, AddMonoid.exponent_pi]
    exact (ZMod.exponent d).symm ▸ Finset.dvd_lcm (Finset.mem_univ (⟨0, hM⟩ : Fin M))

/-! ### 4. Concrete `[Nontrivial]` witnesses -/

/-- For every $n > 0$, $\mathbb{Z}/n\mathbb{Z}$ has a unique subgroup isomorphic to
$(\mathbb{Z}/n\mathbb{Z})^1$, namely $\top$. -/
theorem zmodPowSubgroupCount_zmod_self_one {n : ℕ} (hn : 0 < n) :
    zmodPowSubgroupCount (ZMod n) n 1 = 1 := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [zmodPowSubgroupCount_def,
    isoSubgroupCount_congr (AddEquiv.refl _) (AddEquiv.funUnique (Fin 1) (ZMod n)),
    isoSubgroupCount_def]
  have : Unique {K : AddSubgroup (ZMod n) // Nonempty (K ≃+ ZMod n)} :=
    { default := ⟨⊤, ⟨AddSubgroup.topEquiv⟩⟩
      uniq := fun ⟨K, ⟨e⟩⟩ ↦
        Subtype.ext (AddSubgroup.eq_top_of_card_eq K (Nat.card_congr e.toEquiv)) }
  exact Nat.card_unique

/-- Concrete evaluation: $\mathbb{Z}/6\mathbb{Z}$ has exactly $1$ subgroup isomorphic to
$(\mathbb{Z}/6\mathbb{Z})^1$. -/
theorem zmodPowSubgroupCount_zmod_six_six_one : zmodPowSubgroupCount (ZMod 6) 6 1 = 1 :=
  zmodPowSubgroupCount_zmod_self_one (by decide)

/-- Concrete evaluation: the Klein four-group $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$
has exactly $3$ subgroups isomorphic to $(\mathbb{Z}/2\mathbb{Z})^1$. -/
theorem zmodPowSubgroupCount_klein_two_one : zmodPowSubgroupCount (ZMod 2 × ZMod 2) 2 1 = 3 := by
  rw [zmodPowSubgroupCount_def,
    isoSubgroupCount_congr (AddEquiv.refl _) (AddEquiv.funUnique (Fin 1) (ZMod 2)),
    isoSubgroupCount_def]
  have h2 : ∀ x : ZMod 2 × ZMod 2, (2 : ℕ) • x = 0 := by decide
  have hcard_zm (x : ZMod 2 × ZMod 2) (hx : x ≠ 0) : Nat.card (AddSubgroup.zmultiples x) = 2 := by
    rw [Nat.card_zmultiples]
    exact (addOrderOf_eq_iff (by decide)).mpr ⟨h2 x, fun m _ _ ↦ by
      have hm1 : m = 1 := by omega
      simpa [hm1] using hx⟩
  have hmem_zm (x y : ZMod 2 × ZMod 2) (hy : y ∈ AddSubgroup.zmultiples x) : y = 0 ∨ y = x := by
    rcases hy with ⟨k, rfl⟩
    have hrem : k • x = (k % 2) • x := by
      conv_lhs => rw [← Int.mul_ediv_add_emod k 2, add_zsmul, mul_comm (2 : ℤ), mul_zsmul,
        show (2 : ℤ) • x = 0 from (natCast_zsmul x 2).trans (h2 x), zsmul_zero, zero_add]
    change k • x = 0 ∨ k • x = x; rw [hrem]
    rcases (show k % 2 = 0 ∨ k % 2 = 1 by omega) with h | h <;> simp [h]
  let f : {x : ZMod 2 × ZMod 2 // x ≠ 0} →
      {K : AddSubgroup (ZMod 2 × ZMod 2) // Nonempty (K ≃+ ZMod 2)} :=
    fun ⟨x, hx⟩ ↦ ⟨AddSubgroup.zmultiples x,
      ⟨(zmodAddCyclicAddEquiv (G := AddSubgroup.zmultiples x) inferInstance).symm.trans
        (ZMod.ringEquivCongr (hcard_zm x hx)).toAddEquiv⟩⟩
  have hf_bij : Function.Bijective f :=
    ⟨fun ⟨x, _⟩ ⟨y, hy⟩ hxy ↦ by
       have hsub : AddSubgroup.zmultiples x = AddSubgroup.zmultiples y := congrArg Subtype.val hxy
       exact Subtype.ext ((hmem_zm x y (hsub.symm ▸ AddSubgroup.mem_zmultiples y)).resolve_left hy
         |>.symm),
     fun ⟨K, ⟨e⟩⟩ ↦ by
       have hcardK : Nat.card K = 2 := (Nat.card_congr e.toEquiv).trans (Nat.card_zmod 2)
       have : Nontrivial K := Finite.one_lt_card_iff_nontrivial.mp (by omega)
       obtain ⟨⟨x, hxK⟩, hx0⟩ := exists_ne (0 : K)
       have hx_ne : x ≠ 0 := fun h ↦ hx0 (Subtype.ext h)
       exact ⟨⟨x, hx_ne⟩, Subtype.ext <| AddSubgroup.eq_of_le_of_card_ge
         (AddSubgroup.zmultiples_le.mpr hxK) (by rw [hcardK, hcard_zm x hx_ne])⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_eq_fintype_card]; decide

end BoundedExponentDivisor

end AddCommGroup

end
