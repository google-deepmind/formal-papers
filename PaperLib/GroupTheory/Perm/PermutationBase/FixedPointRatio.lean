module

public import PaperLib.GroupTheory.Perm.PermutationBase.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Group.ConjFinite
import Mathlib.GroupTheory.Perm.Fin

/-!
# Fixed Point Ratios, Prime-Order Zeta Sums, and Probabilistic Base Bounds

Fixed point ratios for finite permutation groups, the transitive conjugacy-class intersection
formula, the non-base tuple probability `Q(G, c)`, the prime-order union bound, the
conjugacy-class zeta function `η_G(t)`, the probabilistic base-size criterion, and the projective
quotient centralizer and conjugacy-class bounds.

## Main declarations

- `PaperLib.MulAction.fixedPointRatio`, `PaperLib.MulAction.fixedPointRatio_conj`,
  `PaperLib.MulAction.fixedPointRatio_of_isConj`, `PaperLib.MulAction.fixedPointRatio_congr`,
  `PaperLib.Subgroup.fixedPointRatio_quotientNormalCore_mk`: fixed point ratio `fpr(x)` and
  invariance.
- `PaperLib.MulAction.natCard_fixedBy_mul_conjClass`,
  `PaperLib.MulAction.fixedPointRatio_eq_conj_inter_div_conj`,
  `PaperLib.Subgroup.fixedPointRatio_quotient_eq`: transitive stabilizer formula
  `|x^G ∩ H| / |x^G|`.
- `PaperLib.MulAction.nonBaseProb`, `PaperLib.MulAction.baseSize_le_iff_nonBaseProb_lt_one`,
  `PaperLib.Group.primeOrderSet`,
  `PaperLib.MulAction.nonBaseProb_le_sum_primeOrder_fixedPointRatio_pow`,
  `PaperLib.Group.primeOrderConjClasses`,
  `PaperLib.MulAction.sum_primeOrder_fixedPointRatio_pow_eq_sum_conjClasses`,
  `PaperLib.Group.primeOrderZeta`, `PaperLib.Group.primeOrderZeta_antitone`,
  `PaperLib.Group.primeOrderZeta_strictAnti`,
  `PaperLib.MulAction.baseSize_le_of_fixedPointRatio_le_conj_rpow`,
  `PaperLib.MulAction.baseSize_le_of_fixedPointRatio_le_conj_rpow_of_lt`: probabilistic base-size
  bounds.
- `PaperLib.Subgroup.natCard_centralizer_le_quotient_center_mul_center`,
  `PaperLib.Subgroup.natCard_conjClass_quotient_center_le`: projective quotient centralizer and
  class bounds.

## References

* Nick Gill, Bianca Lodá, *Statistics for $S_n$ acting on $k$-sets*, arXiv:2101.08644 (2021)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace Group

section PrimeOrder
variable (G : Type*) [Group G]

/-- The set `𝒫(G)` of elements of prime order in `G`. -/
def primeOrderSet : Set G := {x : G | Nat.Prime (orderOf x)}

theorem primeOrderSet_def : primeOrderSet G = {x : G | Nat.Prime (orderOf x)} := by rfl

/-- The set `𝒞(G)` of conjugacy classes of elements of prime order in `G`. -/
def primeOrderConjClasses : Set (ConjClasses G) := ConjClasses.mk '' primeOrderSet G

theorem primeOrderConjClasses_def :
    primeOrderConjClasses G = ConjClasses.mk '' primeOrderSet G := by rfl

/-- The prime-order conjugacy-class zeta function `η_G(t) = ∑_{C ∈ 𝒞(G)} |C|^{-t}`. -/
noncomputable def primeOrderZeta (t : ℝ) : ℝ :=
  ∑ᶠ C ∈ primeOrderConjClasses G, (Nat.card C.carrier : ℝ) ^ (-t)

theorem primeOrderZeta_def (t : ℝ) :
    primeOrderZeta G t = ∑ᶠ C ∈ primeOrderConjClasses G, (Nat.card C.carrier : ℝ) ^ (-t) := by
  rfl
end PrimeOrder

section PrimeOrderLemmas
variable {G : Type*} [Group G]

@[simp, grind =]
theorem mem_primeOrderSet {x : G} : x ∈ primeOrderSet G ↔ Nat.Prime (orderOf x) := by rfl

theorem one_notMem_primeOrderSet : (1 : G) ∉ primeOrderSet G := by
  simp [mem_primeOrderSet, orderOf_one, Nat.not_prime_one]

/-- Conjugacy preserves membership in `primeOrderSet G`. -/
theorem mem_primeOrderSet_of_isConj {x y : G} (h : IsConj x y) :
    x ∈ primeOrderSet G ↔ y ∈ primeOrderSet G := by
  obtain ⟨g, rfl⟩ := isConj_iff.mp h
  have hord : orderOf (g * x * g⁻¹) = orderOf x := MulEquiv.orderOf_eq (MulAut.conj g) x
  rw [mem_primeOrderSet, mem_primeOrderSet, hord]

@[simp, grind =]
theorem mk_mem_primeOrderConjClasses {x : G} :
    ConjClasses.mk x ∈ primeOrderConjClasses G ↔ x ∈ primeOrderSet G :=
  ⟨fun ⟨_, hy, hyx⟩ ↦ (mem_primeOrderSet_of_isConj (ConjClasses.mk_eq_mk_iff_isConj.mp hyx)).mp hy,
    fun hx ↦ ⟨x, hx, rfl⟩⟩

/-- Every non-identity element of a finite group generates a subgroup containing an element of
prime order. -/
theorem exists_mem_primeOrderSet_zpowers_of_ne_one [Finite G] {g : G} (hg : g ≠ 1) :
    ∃ x ∈ primeOrderSet G, x ∈ Subgroup.zpowers g := by
  have hpos : 0 < orderOf g := orderOf_pos g
  have hne1 : orderOf g ≠ 1 := fun h1 ↦ hg (orderOf_eq_one_iff.mp h1)
  let p : ℕ := (orderOf g).minFac
  have hp : p.Prime := Nat.minFac_prime hne1
  have hdvd : p ∣ orderOf g := Nat.minFac_dvd (orderOf g)
  let k : ℕ := orderOf g / p
  have hkp : k * p = orderOf g := Nat.div_mul_cancel hdvd
  have hk_pos : 0 < k := Nat.div_pos (Nat.le_of_dvd hpos hdvd) hp.pos
  have hord : orderOf (g ^ k) = p := by
    rw [orderOf_pow_of_dvd hk_pos.ne' ⟨p, hkp.symm⟩]
    exact Nat.div_eq_of_eq_mul_left hk_pos (by rw [mul_comm, hkp])
  exact ⟨g ^ k, by rw [mem_primeOrderSet, hord]; exact hp, ⟨(k : ℤ), by simp⟩⟩

/-- The prime-order zeta function is nonnegative. -/
theorem primeOrderZeta_nonneg (t : ℝ) : 0 ≤ primeOrderZeta G t := by
  rw [primeOrderZeta_def]
  exact finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _

/-- For any finite group `G`, `primeOrderZeta G` is antitone on `ℝ`. -/
theorem primeOrderZeta_antitone [Finite G] : Antitone (primeOrderZeta G) := by
  intro t₁ t₂ ht
  have hfin := Set.toFinite (primeOrderConjClasses G)
  rw [primeOrderZeta_def, primeOrderZeta_def,
    finsum_mem_eq_finite_toFinset_sum _ hfin, finsum_mem_eq_finite_toFinset_sum _ hfin]
  refine Finset.sum_le_sum fun C _ ↦ ?_
  have h1 : (1 : ℝ) ≤ Nat.card C.carrier := by
    obtain ⟨x, rfl⟩ := ConjClasses.exists_rep C
    have : Nonempty (ConjClasses.mk x).carrier := ⟨⟨x, ConjClasses.mem_carrier_mk⟩⟩
    exact_mod_cast (Nat.card_pos : 0 < Nat.card (ConjClasses.mk x).carrier)
  exact Real.rpow_le_rpow_of_exponent_le h1 (neg_le_neg ht)

/-- If a finite group `G` contains a non-central element of prime order, then `primeOrderZeta G`
is strictly antitone on `ℝ`. -/
theorem primeOrderZeta_strictAnti [Finite G]
    (hnc : ∃ x ∈ primeOrderSet G, x ∉ Subgroup.center G) :
    StrictAnti (primeOrderZeta G) := by
  intro t₁ t₂ ht
  have hfin := Set.toFinite (primeOrderConjClasses G)
  rw [primeOrderZeta_def, primeOrderZeta_def,
    finsum_mem_eq_finite_toFinset_sum _ hfin, finsum_mem_eq_finite_toFinset_sum _ hfin]
  obtain ⟨x, hxP, hxZ⟩ := hnc
  refine Finset.sum_lt_sum (fun C _ ↦ ?_) ⟨ConjClasses.mk x, by simpa using hxP, ?_⟩
  · have h1 : (1 : ℝ) ≤ Nat.card C.carrier := by
      obtain ⟨y, rfl⟩ := ConjClasses.exists_rep C
      have : Nonempty (ConjClasses.mk y).carrier := ⟨⟨y, ConjClasses.mem_carrier_mk⟩⟩
      exact_mod_cast (Nat.card_pos : 0 < Nat.card (ConjClasses.mk y).carrier)
    exact Real.rpow_le_rpow_of_exponent_le h1 (neg_le_neg ht.le)
  · have hnat : 1 < Nat.card (ConjClasses.mk x).carrier := by
      by_contra hle; push Not at hle
      have hsub : Subsingleton (ConjClasses.mk x).carrier :=
        Finite.card_le_one_iff_subsingleton.mp hle
      apply hxZ
      rw [Subgroup.mem_center_iff]
      intro g
      have hconj : g * x * g⁻¹ ∈ (ConjClasses.mk x).carrier := by
        rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj]
        exact (isConj_iff.mpr ⟨g, rfl⟩).symm
      have heq : g * x * g⁻¹ = x :=
        congrArg Subtype.val (hsub.elim ⟨g * x * g⁻¹, hconj⟩ ⟨x, ConjClasses.mem_carrier_mk⟩)
      calc g * x = g * x * g⁻¹ * g := by group
        _ = x * g := by rw [heq]
    exact Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hnat) (neg_lt_neg ht)

/-- For a nontrivial finite group with trivial center, `primeOrderZeta G` is strictly antitone. -/
theorem primeOrderZeta_strictAnti_of_center_eq_bot [Finite G] [Nontrivial G]
    (hZ : Subgroup.center G = ⊥) : StrictAnti (primeOrderZeta G) := by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨x, hxP, -⟩ := exists_mem_primeOrderSet_zpowers_of_ne_one hg
  refine primeOrderZeta_strictAnti ⟨x, hxP, fun hxZ ↦ ?_⟩
  rw [hZ, Subgroup.mem_bot] at hxZ
  exact one_notMem_primeOrderSet (hxZ ▸ hxP)

end PrimeOrderLemmas
end Group

namespace MulAction

section FixedPointRatio
section
variable (G Ω : Type*) [Group G] [MulAction G Ω]

/-- The fixed point ratio `fpr(x) = |C_Ω(x)| / |Ω|` of `x : G` acting on `Ω`. -/
noncomputable def fixedPointRatio (x : G) : ℝ :=
  (Nat.card (MulAction.fixedBy Ω x) : ℝ) / (Nat.card Ω : ℝ)

theorem fixedPointRatio_def (x : G) :
    fixedPointRatio G Ω x = (Nat.card (MulAction.fixedBy Ω x) : ℝ) / (Nat.card Ω : ℝ) := by rfl

/-- The non-base probability `Q(G, c)` that a uniformly random `c`-tuple in `Ω` fails to be a
`G`-regular tuple. -/
noncomputable def nonBaseProb (c : ℕ) : ℝ :=
  (Nat.card {f : Fin c → Ω | ¬ IsRegularTuple G f} : ℝ) / (Nat.card (Fin c → Ω) : ℝ)

theorem nonBaseProb_def (c : ℕ) :
    nonBaseProb G Ω c =
      (Nat.card {f : Fin c → Ω | ¬ IsRegularTuple G f} : ℝ) / (Nat.card (Fin c → Ω) : ℝ) := by rfl
end

variable {G : Type*} {Ω : Type*} [Group G] [MulAction G Ω]

/-- Fixed point ratios are nonnegative. -/
theorem fixedPointRatio_nonneg (x : G) : 0 ≤ fixedPointRatio G Ω x :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Fixed point ratios are at most `1`. -/
theorem fixedPointRatio_le_one (x : G) : fixedPointRatio G Ω x ≤ 1 := by
  rw [fixedPointRatio_def]
  by_cases hfin : Finite Ω
  · exact div_le_one_of_le₀
      (Nat.cast_le.mpr (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective))
      (Nat.cast_nonneg _)
  · have : Infinite Ω := not_finite_iff_infinite.mp hfin
    rw [@Nat.card_eq_zero_of_infinite Ω this]; simp

@[simp]
theorem fixedPointRatio_one [Finite Ω] [Nonempty Ω] : fixedPointRatio G Ω 1 = 1 := by
  have hfix : MulAction.fixedBy Ω (1 : G) = Set.univ := by ext y; simp [MulAction.mem_fixedBy]
  have hpos : (Nat.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [fixedPointRatio_def, hfix, Nat.card_congr (Equiv.Set.univ Ω), div_self hpos]

/-- Fixed point ratios are invariant under conjugation. -/
theorem fixedPointRatio_conj (g x : G) :
    fixedPointRatio G Ω (g * x * g⁻¹) = fixedPointRatio G Ω x := by
  have e : MulAction.fixedBy Ω x ≃ MulAction.fixedBy Ω (g * x * g⁻¹) :=
    { toFun := fun y ↦ ⟨g • y.val, by
        change (g * x * g⁻¹) • (g • y.val) = g • y.val
        rw [mul_smul, mul_smul, inv_smul_smul, show x • y.val = y.val from y.property]⟩
      invFun := fun y ↦ ⟨g⁻¹ • y.val, by
        change x • (g⁻¹ • y.val) = g⁻¹ • y.val
        have hy : (g * x * g⁻¹) • y.val = y.val := y.property
        calc x • (g⁻¹ • y.val) = g⁻¹ • ((g * x * g⁻¹) • y.val) := by
              rw [mul_smul, mul_smul, inv_smul_smul]
          _ = g⁻¹ • y.val := by rw [hy]⟩
      left_inv := fun y ↦ Subtype.ext (inv_smul_smul g y.val)
      right_inv := fun y ↦ Subtype.ext (smul_inv_smul g y.val) }
  rw [fixedPointRatio_def, fixedPointRatio_def, Nat.card_congr e]

/-- Conjugate elements have the same fixed point ratio. -/
theorem fixedPointRatio_of_isConj {x y : G} (h : IsConj x y) :
    fixedPointRatio G Ω x = fixedPointRatio G Ω y := by
  obtain ⟨g, rfl⟩ := isConj_iff.mp h
  exact (fixedPointRatio_conj g x).symm

/-- Equivariant bijections preserve `fixedPointRatio`. -/
theorem fixedPointRatio_congr {G₁ G₂ Ω₁ Ω₂ : Type*} [Group G₁] [Group G₂]
    [MulAction G₁ Ω₁] [MulAction G₂ Ω₂] (eG : G₁ ≃* G₂) (eΩ : Ω₁ ≃ Ω₂)
    (heq : ∀ (g : G₁) (x : Ω₁), eΩ (g • x) = eG g • eΩ x) (x : G₁) :
    fixedPointRatio G₁ Ω₁ x = fixedPointRatio G₂ Ω₂ (eG x) := by
  have eFix : MulAction.fixedBy Ω₁ x ≃ MulAction.fixedBy Ω₂ (eG x) :=
    { toFun := fun y ↦ ⟨eΩ y.val, by
        change eG x • eΩ y.val = eΩ y.val; rw [← heq, show x • y.val = y.val from y.property]⟩
      invFun := fun y ↦ ⟨eΩ.symm y.val, eΩ.injective (by
        change eΩ (x • eΩ.symm y.val) = eΩ (eΩ.symm y.val)
        rw [heq, eΩ.apply_symm_apply]; exact y.property)⟩
      left_inv := fun y ↦ Subtype.ext (eΩ.symm_apply_apply y.val)
      right_inv := fun y ↦ Subtype.ext (eΩ.apply_symm_apply y.val) }
  rw [fixedPointRatio_def, fixedPointRatio_def, Nat.card_congr eFix, Nat.card_congr eΩ]

private lemma natCard_conjClass_mul_centralizer (x : G) :
    Nat.card (ConjClasses.mk x).carrier * Nat.card (Subgroup.centralizer {x}) = Nat.card G := by
  have eStab : MulAction.stabilizer (ConjAct G) x ≃ Subgroup.centralizer {x} :=
    { toFun := fun g ↦ ⟨ConjAct.ofConjAct g.val, Subgroup.mem_centralizer_iff.mpr fun a ha ↦ by
        rw [Set.mem_singleton_iff.mp ha]
        have hg : ConjAct.ofConjAct g.val * x * (ConjAct.ofConjAct g.val)⁻¹ = x := g.property
        calc x * ConjAct.ofConjAct g.val
            = ConjAct.ofConjAct g.val * x *
                (ConjAct.ofConjAct g.val)⁻¹ * ConjAct.ofConjAct g.val := by
              rw [hg]
          _ = ConjAct.ofConjAct g.val * x := by group⟩
      invFun := fun g ↦ ⟨ConjAct.toConjAct g.val, by
        change g.val * x * g.val⁻¹ = x
        rw [← Subgroup.mem_centralizer_iff.mp g.property x rfl]; group⟩
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl }
  calc Nat.card (ConjClasses.mk x).carrier * Nat.card (Subgroup.centralizer {x})
      = Nat.card (MulAction.orbit (ConjAct G) x) *
          Nat.card (MulAction.stabilizer (ConjAct G) x) := by
        rw [ConjAct.orbit_eq_carrier_conjClasses, Nat.card_congr eStab]
    _ = Nat.card (ConjAct G ⧸ MulAction.stabilizer (ConjAct G) x) *
          Nat.card (MulAction.stabilizer (ConjAct G) x) := by
        rw [Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (ConjAct G) x)]
    _ = Nat.card G := by
        rw [← Subgroup.index_eq_card, mul_comm, Subgroup.card_mul_index,
          Nat.card_congr ConjAct.ofConjAct.toEquiv]

/-- Integer form of the transitive fixed-point formula:
`|C_Ω(x)| * |x^G| = |Ω| * |x^G ∩ G_ω|`. -/
theorem natCard_fixedBy_mul_conjClass [Finite G] [MulAction.IsPretransitive G Ω]
    (ω : Ω) (x : G) :
    Nat.card (MulAction.fixedBy Ω x) * Nat.card (ConjClasses.mk x).carrier =
      Nat.card Ω *
        Nat.card (((ConjClasses.mk x).carrier ∩ (MulAction.stabilizer G ω : Set G) : Set G)) := by
  classical
  let H : Subgroup G := MulAction.stabilizer G ω
  let S : Set G := (ConjClasses.mk x).carrier ∩ (H : Set G)
  let T : Set G := {g : G | g⁻¹ * x * g ∈ H}
  let sec : MulAction.fixedBy Ω x → G := fun y ↦ (MulAction.exists_smul_eq G ω y.val).choose
  have hsec : ∀ y : MulAction.fixedBy Ω x, sec y • ω = y.val :=
    fun y ↦ (MulAction.exists_smul_eq G ω y.val).choose_spec
  have eT1 : T ≃ MulAction.fixedBy Ω x × H :=
    { toFun := fun g ↦
        have hfix : g.val • ω ∈ MulAction.fixedBy Ω x := by
          change x • (g.val • ω) = g.val • ω
          calc x • (g.val • ω) = g.val • ((g.val⁻¹ * x * g.val) • ω) := by
                rw [mul_smul, mul_smul, smul_inv_smul]
            _ = g.val • ω := by rw [show (g.val⁻¹ * x * g.val) • ω = ω from g.property]
        let y : MulAction.fixedBy Ω x := ⟨g.val • ω, hfix⟩
        ⟨y, ⟨(sec y)⁻¹ * g.val, by
          change ((sec y)⁻¹ * g.val) • ω = ω; rw [mul_smul, inv_smul_eq_iff, hsec y]⟩⟩
      invFun := fun ⟨y, h⟩ ↦ ⟨sec y * h.val, by
        change ((sec y * h.val)⁻¹ * x * (sec y * h.val)) • ω = ω
        have hh : h.val • ω = ω := h.property
        have hhi : h.val⁻¹ • ω = ω := H.inv_mem h.property
        rw [mul_smul, mul_smul, mul_smul, hh, hsec y, show x • y.val = y.val from y.property,
          mul_inv_rev, mul_smul, ← hsec y, inv_smul_smul, hhi]⟩
      left_inv := fun g ↦ Subtype.ext (by simp)
      right_inv := fun ⟨y, h⟩ ↦ by
        have h1 : (sec y * h.val) • ω = y.val := by
            rw [mul_smul, show h.val • ω = ω from h.property, hsec y]
        refine Prod.ext (Subtype.ext h1) (Subtype.ext ?_)
        dsimp only
        rw [show (⟨(sec y * h.val) • ω, _⟩ : MulAction.fixedBy Ω x) = y from Subtype.ext h1]
        simp }
  let pick : S → G := fun y ↦
    (isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp
      (ConjClasses.mem_carrier_iff_mk_eq.mp y.property.1)).symm).choose⁻¹
  have hpick : ∀ y : S, (pick y)⁻¹ * x * pick y = y.val := fun y ↦ by
    simpa [pick] using (isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp
      (ConjClasses.mem_carrier_iff_mk_eq.mp y.property.1)).symm).choose_spec
  have eT2 : T ≃ S × Subgroup.centralizer {x} :=
    { toFun := fun g ↦
        have hmem : g.val⁻¹ * x * g.val ∈ S :=
          ⟨by rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj]
              exact isConj_iff.mpr ⟨g.val, by group⟩, g.property⟩
        let y : S := ⟨g.val⁻¹ * x * g.val, hmem⟩
        ⟨y, ⟨g.val * (pick y)⁻¹, Subgroup.mem_centralizer_iff.mpr fun a ha ↦ by
          rw [Set.mem_singleton_iff.mp ha]
          have hEq : (pick y)⁻¹ * x * pick y = g.val⁻¹ * x * g.val := hpick y
          calc x * (g.val * (pick y)⁻¹) = g.val * (g.val⁻¹ * x * g.val) * (pick y)⁻¹ := by group
            _ = g.val * ((pick y)⁻¹ * x * pick y) * (pick y)⁻¹ := by rw [← hEq]
            _ = g.val * (pick y)⁻¹ * x := by group⟩⟩
      invFun := fun ⟨y, c⟩ ↦ ⟨c.val * pick y, by
        have hc : x * c.val = c.val * x :=
          Subgroup.mem_centralizer_iff.mp c.property x (Set.mem_singleton x)
        have hcalc : (c.val * pick y)⁻¹ * x * (c.val * pick y) = y.val := by
          calc (c.val * pick y)⁻¹ * x * (c.val * pick y)
              = (pick y)⁻¹ * (c.val⁻¹ * (x * c.val)) * pick y := by group
            _ = (pick y)⁻¹ * x * pick y := by rw [hc]; group
            _ = y.val := hpick y
        change (c.val * pick y)⁻¹ * x * (c.val * pick y) ∈ H
        rw [hcalc]; exact y.property.2⟩
      left_inv := fun g ↦ Subtype.ext (by simp)
      right_inv := fun ⟨y, c⟩ ↦ by
        have hc : x * c.val = c.val * x :=
          Subgroup.mem_centralizer_iff.mp c.property x (Set.mem_singleton x)
        have hcalc : (c.val * pick y)⁻¹ * x * (c.val * pick y) = y.val := by
          calc (c.val * pick y)⁻¹ * x * (c.val * pick y)
              = (pick y)⁻¹ * (c.val⁻¹ * (x * c.val)) * pick y := by group
            _ = (pick y)⁻¹ * x * pick y := by rw [hc]; group
            _ = y.val := hpick y
        refine Prod.ext (Subtype.ext hcalc) (Subtype.ext ?_)
        change c.val * pick y * (pick ⟨(c.val * pick y)⁻¹ * x * (c.val * pick y), _⟩)⁻¹ = c.val
        rw [congrArg pick
          (Subtype.ext hcalc : (⟨(c.val * pick y)⁻¹ * x *
              (c.val * pick y), hcalc.symm ▸ y.property⟩ : S) = y)]
        group }
  have hT : Nat.card (MulAction.fixedBy Ω x) * Nat.card H =
      Nat.card S * Nat.card (Subgroup.centralizer {x}) := by
    rw [← Nat.card_prod, ← Nat.card_congr eT1, Nat.card_congr eT2, Nat.card_prod]
  have hΩH : Nat.card Ω * Nat.card H = Nat.card G := by
    let eUniv : Ω ≃ MulAction.orbit G ω :=
      { toFun := fun y ↦ ⟨y, (MulAction.orbit_eq_univ G ω).symm ▸ Set.mem_univ y⟩
        invFun := Subtype.val, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr (eUniv.trans (MulAction.orbitEquivQuotientStabilizer G ω)),
      ← Subgroup.index_eq_card, mul_comm, Subgroup.card_mul_index]
  have hmul : (Nat.card (MulAction.fixedBy Ω x) * Nat.card (ConjClasses.mk x).carrier) *
      Nat.card H = (Nat.card Ω * Nat.card S) * Nat.card H := by
    calc (Nat.card (MulAction.fixedBy Ω x) * Nat.card (ConjClasses.mk x).carrier) * Nat.card H
        = (Nat.card (MulAction.fixedBy Ω x) * Nat.card H) * Nat.card (ConjClasses.mk x).carrier :=
          by ring
      _ = Nat.card S *
            (Nat.card (ConjClasses.mk x).carrier * Nat.card (Subgroup.centralizer {x})) := by
          rw [hT]; ring
      _ = Nat.card S * Nat.card G := by rw [natCard_conjClass_mul_centralizer]
      _ = (Nat.card Ω * Nat.card S) * Nat.card H := by rw [← hΩH]; ring
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos hmul

/-- Transitive fixed-point ratio formula: if a finite group `G` acts transitively on `Ω` and
`ω : Ω`, then `fpr(x) = |x^G ∩ G_ω| / |x^G|`. -/
theorem fixedPointRatio_eq_conj_inter_div_conj [Finite G] [MulAction.IsPretransitive G Ω]
    (ω : Ω) (x : G) :
    fixedPointRatio G Ω x =
      (Nat.card (((ConjClasses.mk x).carrier ∩ (MulAction.stabilizer G ω : Set G) : Set G)) : ℝ) /
        (Nat.card (ConjClasses.mk x).carrier : ℝ) := by
  have : Finite Ω := Finite.of_surjective (fun g : G ↦ g • ω) (MulAction.exists_smul_eq G ω)
  have : Nonempty Ω := ⟨ω⟩
  have : Nonempty (ConjClasses.mk x).carrier := ⟨⟨x, ConjClasses.mem_carrier_mk⟩⟩
  have hΩpos : (Nat.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hCpos : (Nat.card (ConjClasses.mk x).carrier : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [fixedPointRatio_def, div_eq_div_iff hΩpos hCpos]
  exact_mod_cast (natCard_fixedBy_mul_conjClass ω x).trans (mul_comm _ _)

end FixedPointRatio

section ProbabilisticBase

variable {G : Type*} {Ω : Type*} [Group G] [MulAction G Ω]

/-- The non-base probability `Q(G, c)` is nonnegative. -/
theorem nonBaseProb_nonneg (c : ℕ) : 0 ≤ nonBaseProb G Ω c :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- The non-base probability `Q(G, c)` is at most `1`. -/
theorem nonBaseProb_le_one (c : ℕ) : nonBaseProb G Ω c ≤ 1 := by
  rw [nonBaseProb_def]
  by_cases hfin : Finite (Fin c → Ω)
  · exact div_le_one_of_le₀
      (Nat.cast_le.mpr (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective))
      (Nat.cast_nonneg _)
  · have : Infinite (Fin c → Ω) := not_finite_iff_infinite.mp hfin
    rw [@Nat.card_eq_zero_of_infinite (Fin c → Ω) this]; simp

/-- For finite nonempty `Ω`, `nonBaseProb G Ω c < 1` iff there exists a `G`-regular `c`-tuple. -/
theorem nonBaseProb_lt_one_iff [Finite Ω] [Nonempty Ω] (c : ℕ) :
    nonBaseProb G Ω c < 1 ↔ ∃ f : Fin c → Ω, IsRegularTuple G f := by
  classical
  have : Fintype Ω := Fintype.ofFinite Ω
  have hpos : (0 : ℝ) < Nat.card (Fin c → Ω) := Nat.cast_pos.mpr Nat.card_pos
  rw [nonBaseProb_def, div_lt_one hpos, Nat.cast_lt]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, Set.mem_ofPred_eq]
  constructor
  · intro hlt; by_contra hno; push Not at hno
    have hfilt : Finset.filter (fun f : Fin c → Ω ↦ ¬ IsRegularTuple G f) Finset.univ =
        Finset.univ := Finset.filter_eq_self.mpr fun f _ ↦ hno f
    rw [hfilt, Finset.card_univ] at hlt
    exact lt_irrefl _ hlt
  · rintro ⟨f, hf⟩
    have hss : Finset.filter (fun g : Fin c → Ω ↦ ¬ IsRegularTuple G g) Finset.univ ⊂
        Finset.univ := by
      rw [Finset.ssubset_univ_iff]
      intro heq
      have hmem : f ∈ Finset.filter (fun g : Fin c → Ω ↦ ¬ IsRegularTuple G g) Finset.univ := by
        rw [heq]; exact Finset.mem_univ f
      exact (Finset.mem_filter.mp hmem).2 hf
    simpa [Finset.card_univ] using Finset.card_lt_card hss

/-- For a faithful action on finite nonempty `Ω`, `baseSize G Ω ≤ c ↔ nonBaseProb G Ω c < 1`. -/
theorem baseSize_le_iff_nonBaseProb_lt_one [Finite Ω] [Nonempty Ω] [FaithfulSMul G Ω] (c : ℕ) :
    baseSize G Ω ≤ c ↔ nonBaseProb G Ω c < 1 :=
  (baseSize_le_iff c).trans (nonBaseProb_lt_one_iff c).symm

/-- Prime-order union bound for `Q(G, c)`:
`nonBaseProb G Ω c ≤ ∑ᶠ x ∈ Group.primeOrderSet G, fixedPointRatio G Ω x ^ c`. -/
theorem nonBaseProb_le_sum_primeOrder_fixedPointRatio_pow [Finite G] [Finite Ω] (c : ℕ) :
    nonBaseProb G Ω c ≤ ∑ᶠ x ∈ Group.primeOrderSet G, fixedPointRatio G Ω x ^ c := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have : Fintype Ω := Fintype.ofFinite Ω
  have hPfin := Set.toFinite (Group.primeOrderSet G)
  let P : Finset G := hPfin.toFinset
  rw [finsum_mem_eq_finite_toFinset_sum _ hPfin]
  by_cases hΩ : Nonempty Ω
  · have hpos : (0 : ℝ) < (Nat.card Ω : ℝ) ^ c := pow_pos (Nat.cast_pos.mpr Nat.card_pos) c
    have hcard_fun : (Nat.card (Fin c → Ω) : ℝ) = (Nat.card Ω : ℝ) ^ c := by
      rw [Nat.card_fun, Nat.card_fin, Nat.cast_pow]
    have hsub : Finset.filter (fun f : Fin c → Ω ↦ ¬ IsRegularTuple G f) Finset.univ ⊆
        P.biUnion fun x ↦ Finset.filter (fun f : Fin c → Ω ↦ ∀ i, f i ∈ MulAction.fixedBy Ω x)
          Finset.univ := by
      intro f hf
      rw [Finset.mem_filter, isRegularTuple_iff_forall_smul_eq] at hf
      push Not at hf
      obtain ⟨g, hgfix, hgne⟩ := hf.2
      obtain ⟨x, hxP, ⟨n, rfl⟩⟩ := Group.exists_mem_primeOrderSet_zpowers_of_ne_one hgne
      refine Finset.mem_biUnion.mpr ⟨g ^ n, hPfin.mem_toFinset.mpr hxP,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ ?_⟩⟩
      change (g ^ n) • f i = f i
      exact (MulAction.stabilizer G (f i)).zpow_mem (hgfix i) n
    have hcard_le : (Finset.filter (fun f : Fin c → Ω ↦ ¬ IsRegularTuple G f) Finset.univ).card ≤
        ∑ x ∈ P, (Nat.card (MulAction.fixedBy Ω x)) ^ c := by
      calc (Finset.filter (fun f : Fin c → Ω ↦ ¬ IsRegularTuple G f) Finset.univ).card
          ≤ (P.biUnion fun x ↦ Finset.filter
              (fun f : Fin c → Ω ↦ ∀ i, f i ∈ MulAction.fixedBy Ω x) Finset.univ).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ x ∈ P, (Finset.filter (fun f : Fin c → Ω ↦ ∀ i, f i ∈ MulAction.fixedBy Ω x)
              Finset.univ).card := Finset.card_biUnion_le
        _ = ∑ x ∈ P, (Nat.card (MulAction.fixedBy Ω x)) ^ c := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            have e : {f : Fin c → Ω // ∀ i, f i ∈ MulAction.fixedBy Ω x} ≃
                (Fin c → MulAction.fixedBy Ω x) :=
              { toFun := fun f i ↦ ⟨f.val i, f.property i⟩
                invFun := fun g ↦ ⟨fun i ↦ (g i).val, fun i ↦ (g i).property⟩
                left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ rfl }
            rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr e,
              Nat.card_fun, Nat.card_fin]
    have hreal : (Nat.card {f : Fin c → Ω | ¬ IsRegularTuple G f} : ℝ) ≤
        ∑ x ∈ P, (Nat.card (MulAction.fixedBy Ω x) : ℝ) ^ c := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact_mod_cast hcard_le
    rw [nonBaseProb_def, hcard_fun, div_le_iff₀ hpos]
    calc (Nat.card {f : Fin c → Ω | ¬ IsRegularTuple G f} : ℝ)
        ≤ ∑ x ∈ P, (Nat.card (MulAction.fixedBy Ω x) : ℝ) ^ c := hreal
      _ = (∑ x ∈ P, fixedPointRatio G Ω x ^ c) * (Nat.card Ω : ℝ) ^ c := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun x _ ↦ by
            rw [fixedPointRatio_def, div_pow, div_mul_cancel₀ _ hpos.ne']
  · have : IsEmpty Ω := not_nonempty_iff.mp hΩ
    cases c with
    | zero =>
      by_cases hsub : Subsingleton G
      · have h0 : {f : Fin 0 → Ω | ¬ IsRegularTuple G f} = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun f hf ↦ hf <|
            (isRegularTuple_iff_forall_smul_eq G f).mpr fun g _ ↦ Subsingleton.elim g 1
        have hzero : nonBaseProb G Ω 0 = 0 := by
          rw [nonBaseProb_def, h0]
          simp
        rw [hzero]
        exact Finset.sum_nonneg fun x _ ↦ pow_nonneg (fixedPointRatio_nonneg (G := G) (Ω := Ω) x) _
      · obtain ⟨g, hg⟩ : ∃ g : G, g ≠ 1 := by
          by_contra hall; push Not at hall
          exact hsub ⟨fun a b ↦ (hall a).trans (hall b).symm⟩
        obtain ⟨x, hxP, -⟩ := Group.exists_mem_primeOrderSet_zpowers_of_ne_one hg
        have h1 : (1 : ℝ) ≤ ∑ y ∈ P, fixedPointRatio G Ω y ^ 0 := by
          simp only [pow_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast Finset.card_pos.mpr ⟨x, hPfin.mem_toFinset.mpr hxP⟩
        exact (nonBaseProb_le_one 0).trans h1
    | succ k =>
      have : IsEmpty (Fin (k + 1) → Ω) := ⟨fun f ↦ IsEmpty.false (f 0)⟩
      have hzero : nonBaseProb G Ω (k + 1) = 0 := by
        rw [nonBaseProb_def]; simp
      rw [hzero]
      exact Finset.sum_nonneg fun x _ ↦ pow_nonneg (fixedPointRatio_nonneg (G := G) (Ω := Ω) x) _

/-- Grouping the prime-order fixed-point sum by conjugacy classes. -/
theorem sum_primeOrder_fixedPointRatio_pow_eq_sum_conjClasses [Finite G] (c : ℕ) :
    ∑ᶠ x ∈ Group.primeOrderSet G, fixedPointRatio G Ω x ^ c =
      ∑ᶠ C ∈ Group.primeOrderConjClasses G,
        (Nat.card C.carrier : ℝ) * fixedPointRatio G Ω (Quotient.out C) ^ c := by
  classical
  have hPfin := Set.toFinite (Group.primeOrderSet G)
  have hCfin := Set.toFinite (Group.primeOrderConjClasses G)
  rw [finsum_mem_eq_finite_toFinset_sum _ hPfin, finsum_mem_eq_finite_toFinset_sum _ hCfin]
  rw [← Finset.sum_fiberwise_of_maps_to (g := ConjClasses.mk) (t := hCfin.toFinset)
    (fun x hx ↦ hCfin.mem_toFinset.mpr (Group.mk_mem_primeOrderConjClasses.mpr
      (hPfin.mem_toFinset.mp hx)))]
  refine Finset.sum_congr rfl fun C hC ↦ ?_
  have hC' : C ∈ Group.primeOrderConjClasses G := hCfin.mem_toFinset.mp hC
  have hcarFin := Set.toFinite C.carrier
  have hfib : Finset.filter (fun x ↦ ConjClasses.mk x = C) hPfin.toFinset = hcarFin.toFinset := by
    ext x
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, ConjClasses.mem_carrier_iff_mk_eq]
    refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
    rw [← Group.mk_mem_primeOrderConjClasses, h]; exact hC'
  rw [hfib]
  have hconst : ∀ x ∈ hcarFin.toFinset,
      fixedPointRatio G Ω x ^ c = fixedPointRatio G Ω (Quotient.out C) ^ c := fun x hx ↦ by
    have hmk : ConjClasses.mk x = C :=
      ConjClasses.mem_carrier_iff_mk_eq.mp (hcarFin.mem_toFinset.mp hx)
    rw [fixedPointRatio_of_isConj
      (ConjClasses.mk_eq_mk_iff_isConj.mp (hmk.trans (Quotient.out_eq C).symm))]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
    ← Set.ncard_eq_toFinset_card C.carrier hcarFin, ← Nat.card_coe_set_eq]

/-- If `fpr(x) ≤ |x^G|^{-ξ}` for every prime-order element `x ∈ 𝒫(G)`, then
`Q(G, c) ≤ η_G(c ξ - 1)`. -/
theorem nonBaseProb_le_primeOrderZeta_of_fixedPointRatio_le_conj_rpow [Finite G] [Finite Ω]
    {c : ℕ} {ξ : ℝ}
    (h_fpr : ∀ x ∈ Group.primeOrderSet G,
      fixedPointRatio G Ω x ≤ (Nat.card (ConjClasses.mk x).carrier : ℝ) ^ (-ξ)) :
    nonBaseProb G Ω c ≤ Group.primeOrderZeta G ((c : ℝ) * ξ - 1) := by
  have hCfin := Set.toFinite (Group.primeOrderConjClasses G)
  calc nonBaseProb G Ω c
      ≤ ∑ᶠ x ∈ Group.primeOrderSet G, fixedPointRatio G Ω x ^ c :=
        nonBaseProb_le_sum_primeOrder_fixedPointRatio_pow c
    _ = ∑ᶠ C ∈ Group.primeOrderConjClasses G,
          (Nat.card C.carrier : ℝ) * fixedPointRatio G Ω (Quotient.out C) ^ c :=
        sum_primeOrder_fixedPointRatio_pow_eq_sum_conjClasses c
    _ ≤ Group.primeOrderZeta G ((c : ℝ) * ξ - 1) := by
        rw [Group.primeOrderZeta_def, finsum_mem_eq_finite_toFinset_sum _ hCfin,
          finsum_mem_eq_finite_toFinset_sum _ hCfin]
        refine Finset.sum_le_sum fun C hC ↦ ?_
        have hC' : C ∈ Group.primeOrderConjClasses G := hCfin.mem_toFinset.mp hC
        have hout_mk : ConjClasses.mk (Quotient.out C) = C := Quotient.out_eq C
        have houtP : Quotient.out C ∈ Group.primeOrderSet G := by
          rwa [← Group.mk_mem_primeOrderConjClasses, hout_mk]
        have hle : fixedPointRatio G Ω (Quotient.out C) ≤ (Nat.card C.carrier : ℝ) ^ (-ξ) := by
          simpa [hout_mk] using h_fpr (Quotient.out C) houtP
        have ha_pos : (0 : ℝ) < Nat.card C.carrier := by
          have : Nonempty C.carrier := ⟨⟨Quotient.out C, by
            rw [ConjClasses.mem_carrier_iff_mk_eq, hout_mk]⟩⟩
          exact Nat.cast_pos.mpr Nat.card_pos
        have hpow : fixedPointRatio G Ω (Quotient.out C) ^ c ≤
            ((Nat.card C.carrier : ℝ) ^ (-ξ)) ^ c :=
          pow_le_pow_left₀ (fixedPointRatio_nonneg _) hle c
        calc (Nat.card C.carrier : ℝ) * fixedPointRatio G Ω (Quotient.out C) ^ c
            ≤ (Nat.card C.carrier : ℝ) * ((Nat.card C.carrier : ℝ) ^ (-ξ)) ^ c :=
              mul_le_mul_of_nonneg_left hpow ha_pos.le
          _ = (Nat.card C.carrier : ℝ) ^ (1 : ℝ) *
                (Nat.card C.carrier : ℝ) ^ ((-ξ) * (c : ℝ)) := by
              rw [Real.rpow_one, ← Real.rpow_natCast ((Nat.card C.carrier : ℝ) ^ (-ξ)) c,
                ← Real.rpow_mul ha_pos.le]
          _ = (Nat.card C.carrier : ℝ) ^ (-((c : ℝ) * ξ - 1)) := by
              rw [← Real.rpow_add ha_pos]; congr 1; ring

/-- Probabilistic base-size criterion: if `fpr(x) ≤ |x^G|^{-ξ}` for every prime-order element `x`
and `η_G(c ξ - 1) < 1`, then `baseSize G Ω ≤ c`. -/
theorem baseSize_le_of_fixedPointRatio_le_conj_rpow [Finite G] [Finite Ω] [Nonempty Ω]
    [FaithfulSMul G Ω] {c : ℕ} {ξ : ℝ}
    (h_fpr : ∀ x ∈ Group.primeOrderSet G,
      fixedPointRatio G Ω x ≤ (Nat.card (ConjClasses.mk x).carrier : ℝ) ^ (-ξ))
    (hzeta : Group.primeOrderZeta G ((c : ℝ) * ξ - 1) < 1) :
    baseSize G Ω ≤ c :=
  (baseSize_le_iff_nonBaseProb_lt_one c).mpr
    ((nonBaseProb_le_primeOrderZeta_of_fixedPointRatio_le_conj_rpow h_fpr).trans_lt hzeta)

/-- Threshold `T_G` corollary: if `G` has a non-central prime-order element, `η_G(T) ≤ 1`,
`T < c ξ - 1`, and `fpr(x) ≤ |x^G|^{-ξ}` for all prime-order `x`, then `baseSize G Ω ≤ c`. -/
theorem baseSize_le_of_fixedPointRatio_le_conj_rpow_of_lt [Finite G] [Finite Ω] [Nonempty Ω]
    [FaithfulSMul G Ω] {c : ℕ} {ξ T : ℝ}
    (hnc : ∃ x ∈ Group.primeOrderSet G, x ∉ Subgroup.center G)
    (h_fpr : ∀ x ∈ Group.primeOrderSet G,
      fixedPointRatio G Ω x ≤ (Nat.card (ConjClasses.mk x).carrier : ℝ) ^ (-ξ))
    (hT : Group.primeOrderZeta G T ≤ 1) (hlt : T < (c : ℝ) * ξ - 1) :
    baseSize G Ω ≤ c :=
  baseSize_le_of_fixedPointRatio_le_conj_rpow h_fpr
    ((Group.primeOrderZeta_strictAnti hnc hlt).trans_le hT)

end ProbabilisticBase
end MulAction

namespace Subgroup
section CosetAndCenter
variable {G : Type*} [Group G]

/-- The fixed point ratio of `QuotientGroup.mk x : G ⧸ H.normalCore` on `G ⧸ H` equals the
fixed point ratio of `x : G` on `G ⧸ H`. -/
theorem fixedPointRatio_quotientNormalCore_mk (H : Subgroup G) (x : G) :
    MulAction.fixedPointRatio (G ⧸ H.normalCore) (G ⧸ H) (QuotientGroup.mk x) =
      MulAction.fixedPointRatio G (G ⧸ H) x := by
  have hfix : MulAction.fixedBy (G ⧸ H) (QuotientGroup.mk (s := H.normalCore) x) =
      MulAction.fixedBy (G ⧸ H) x := by ext y; simp [MulAction.mem_fixedBy]
  rw [MulAction.fixedPointRatio_def, MulAction.fixedPointRatio_def, hfix]

/-- For a finite group `G` and subgroup `H`, the fixed point ratio of `x : G` acting on `G ⧸ H`
equals `|x^G ∩ H| / |x^G|`. -/
theorem fixedPointRatio_quotient_eq [Finite G] (H : Subgroup G) (x : G) :
    MulAction.fixedPointRatio G (G ⧸ H) x =
      (Nat.card (((ConjClasses.mk x).carrier ∩ (H : Set G) : Set G)) : ℝ) /
        (Nat.card (ConjClasses.mk x).carrier : ℝ) := by
  have hstab : MulAction.stabilizer G (QuotientGroup.mk (s := H) (1 : G)) = H := by
    ext g
    change QuotientGroup.mk (s := H) (g * 1) = QuotientGroup.mk (s := H) 1 ↔ g ∈ H
    rw [mul_one, QuotientGroup.eq]
    simp
  simpa [hstab] using MulAction.fixedPointRatio_eq_conj_inter_div_conj
    (G := G) (Ω := G ⧸ H) (QuotientGroup.mk (s := H) (1 : G)) x

/-- Projective quotient centralizer inequality:
`|C_G(x)| ≤ |C_{G / Z(G)}(\bar{x})| * |Z(G)|`. -/
theorem natCard_centralizer_le_quotient_center_mul_center [Finite G] (x : G) :
    Nat.card (Subgroup.centralizer {x}) ≤
      Nat.card (Subgroup.centralizer {QuotientGroup.mk (s := Subgroup.center G) x}) *
        Nat.card (Subgroup.center G) := by
  let π := QuotientGroup.mk' (Subgroup.center G)
  let φ : Subgroup.centralizer {x} →* Subgroup.centralizer {π x} :=
    { toFun := fun g ↦ ⟨π g.val, Subgroup.mem_centralizer_iff.mpr fun a ha ↦ by
        rw [Set.mem_singleton_iff.mp ha, ← map_mul, ← map_mul,
          Subgroup.mem_centralizer_iff.mp g.property x rfl]⟩
      map_one' := Subtype.ext (map_one π), map_mul' :=
          fun a b ↦ Subtype.ext (map_mul π a.val b.val) }
  have eKer : φ.ker ≃ Subgroup.center G :=
    { toFun := fun g ↦ ⟨g.val.val, (QuotientGroup.eq_one_iff g.val.val).mp
        (congrArg Subtype.val g.property)⟩
      invFun := fun z ↦ ⟨⟨z.val, Subgroup.mem_centralizer_iff.mpr fun _ _ ↦
        Subgroup.mem_center_iff.mp z.property _⟩, Subtype.ext
            ((QuotientGroup.eq_one_iff z.val).mpr z.property)⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl), right_inv := fun _ ↦ Subtype.ext rfl }
  have hcard : Nat.card (Subgroup.centralizer {x}) = Nat.card φ.range * Nat.card φ.ker := by
    rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv,
      ← Subgroup.index_eq_card, mul_comm, Subgroup.card_mul_index]
  rw [hcard, Nat.card_congr eKer]
  exact Nat.mul_le_mul_right _
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)

/-- Projective quotient conjugacy-class inequality:
`|\bar{x}^{G / Z(G)}| ≤ |x^G|`. -/
theorem natCard_conjClass_quotient_center_le [Finite G] (x : G) :
    Nat.card (ConjClasses.mk (QuotientGroup.mk (s := Subgroup.center G) x)).carrier ≤
      Nat.card (ConjClasses.mk x).carrier := by
  let f : (ConjClasses.mk x).carrier →
      (ConjClasses.mk (QuotientGroup.mk (s := Subgroup.center G) x)).carrier := fun y ↦
    ⟨QuotientGroup.mk y.val, by
      rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj]
      exact (QuotientGroup.mk' (Subgroup.center G)).map_isConj
        (ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mem_carrier_iff_mk_eq.mp y.property))⟩
  have hsurj : Function.Surjective f := fun ⟨q, hq⟩ ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj] at hq
    obtain ⟨c, hc⟩ := isConj_iff.mp hq.symm
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective c
    have hconj : a * x * a⁻¹ ∈ (ConjClasses.mk x).carrier := by
      rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj]
      exact (isConj_iff.mpr ⟨a, rfl⟩).symm
    refine ⟨⟨a * x * a⁻¹, hconj⟩, Subtype.ext ?_⟩
    simpa [f] using hc
  exact Nat.card_le_card_of_surjective f hsurj

end CosetAndCenter
end Subgroup

section Witnesses

private theorem perm_fin_three_fixedPointRatio_witness :
    Equiv.swap (0 : Fin 3) 1 ∈ Group.primeOrderSet (Equiv.Perm (Fin 3)) ∧
      (1 : Equiv.Perm (Fin 3)) ∉ Group.primeOrderSet (Equiv.Perm (Fin 3)) ∧
      MulAction.fixedPointRatio (Equiv.Perm (Fin 3)) (Fin 3) (Equiv.swap 0 1) = 1 / 3 ∧
      MulAction.fixedPointRatio (Equiv.Perm (Fin 3)) (Fin 3)
        (Equiv.swap 0 1 * Equiv.swap 1 2) = 0 := by
  have hord2 : orderOf (Equiv.swap (0 : Fin 3) 1) = 2 := by
    rw [orderOf_eq_iff (by norm_num)]
    exact ⟨by decide, fun m hm hpos ↦ by
      have hm1 : m = 1 := by omega
      subst hm1; decide⟩
  have hfix2 : Nat.card (MulAction.fixedBy (Fin 3) (Equiv.swap (0 : Fin 3) 1)) = 1 := by
    rw [Nat.card_eq_fintype_card]; decide
  have hfix3 : Nat.card (MulAction.fixedBy (Fin 3)
      (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2)) = 0 := by
    rw [Nat.card_eq_fintype_card]; decide
  refine ⟨by rw [Group.mem_primeOrderSet, hord2]; exact Nat.prime_two,
    Group.one_notMem_primeOrderSet,
    by rw [MulAction.fixedPointRatio_def, hfix2, Nat.card_fin]; norm_num,
    by rw [MulAction.fixedPointRatio_def, hfix3, Nat.card_fin]; norm_num⟩

private theorem zmod_two_primeOrderZeta_witness :
    (∀ t : ℝ, Group.primeOrderZeta (Multiplicative (ZMod 2)) t = 1) ∧
      ¬ StrictAnti (Group.primeOrderZeta (Multiplicative (ZMod 2))) := by
  have hconst : ∀ t : ℝ, Group.primeOrderZeta (Multiplicative (ZMod 2)) t = 1 := fun t ↦ by
    let x : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
    have hord : orderOf x = 2 := by
      rw [orderOf_eq_iff (by norm_num)]
      exact ⟨by decide, fun m hm hpos ↦ by
        have hm1 : m = 1 := by omega
        subst hm1; decide⟩
    have hxP : x ∈ Group.primeOrderSet (Multiplicative (ZMod 2)) := by
      rw [Group.mem_primeOrderSet, hord]; exact Nat.prime_two
    have hset : Group.primeOrderConjClasses (Multiplicative (ZMod 2)) = {ConjClasses.mk x} := by
      ext C; obtain ⟨y, rfl⟩ := ConjClasses.exists_rep C
      simp only [Group.mk_mem_primeOrderConjClasses, Set.mem_singleton_iff,
        ConjClasses.mk_eq_mk_iff_isConj, isConj_iff_eq]
      have hy2 : y = 1 ∨ y = x := by
        rcases eq_or_ne (Multiplicative.toAdd y) (0 : ZMod 2) with h0 | h1
        · exact Or.inl (Multiplicative.toAdd.injective h0)
        · exact Or.inr (Multiplicative.toAdd.injective
            ((by decide : ∀ z : ZMod 2, z ≠ 0 → z = 1) _ h1))
      rcases hy2 with rfl | rfl
      · exact ⟨fun h ↦ absurd h Group.one_notMem_primeOrderSet, fun h ↦ absurd h.symm (by decide)⟩
      · simp [hxP]
    have hcard : Nat.card (ConjClasses.mk x).carrier = 1 := by
      have hsing : (ConjClasses.mk x).carrier = {x} := by
        ext y; simp [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj,
          isConj_iff_eq]
      rw [hsing]; exact Nat.card_unique
    rw [Group.primeOrderZeta_def, hset, finsum_mem_singleton, hcard]; simp
  refine ⟨hconst, fun hstrict ↦ ?_⟩
  have := hstrict (show (0 : ℝ) < 1 by norm_num)
  rw [hconst 1, hconst 0] at this
  exact lt_irrefl _ this

end Witnesses

end PaperLib
