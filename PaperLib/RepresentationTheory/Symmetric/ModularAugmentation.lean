module

public import PaperLib.GroupTheory.GroupExtension.StemExtension
public import PaperLib.RepresentationTheory.Rep.ScottFixedSubspace
public import TauCeti.RepresentationTheory.Augmentation.Basic
public import TauCeti.RepresentationTheory.Irreducible

import Mathlib.GroupTheory.Perm.ViaEmbedding
import TauCeti.RepresentationTheory.Simple.Basic
import TauCeti.RepresentationTheory.Symmetric.Standard

/-!
# Modular Augmentation Representations and Fixed-Point Obstructions

This module develops two pillars of finite-group representation theory over arbitrary fields for
symmetric groups $S_n$, alternating groups $A_n$, and central double covers $2.A_n$:

1. **Elementary abelian fixed-point obstructions**: Over any field $F$ with $(p : F) \ne 0$, every
   nontrivial representation of $C_p \times C_p$ admits a non-identity element with a nonzero fixed
   vector (`Representation.exists_ne_one_fixed_of_elemAbelian_sq`). Embedding $C_p \times C_p$ into
   $A_n$ ($2p \le n$) and every central double cover $\pi : E \twoheadrightarrow A_n$
   ($\lvert \ker \pi \rvert = 2$, $n \ge 8$) gives fixed-point obstructions for $A_n$, $S_n$, and
   $2.A_n$.
2. **Modular augmentation representations $W$ and $W / U$**: For finite $X$ and a group $G$ acting
   on $X$, $U \le W$ iff $(\lvert X \rvert : F) = 0$. When $G = A_n$ ($n \ge 4$) and
   $(n : F) \ne 0$, $W$ is irreducible; when $(n : F) = 0$ and $n \ge 5$ (or $n = 4$,
   $F = \mathbb{F}_2$, or $S_n$ with $n \ge 3$), $U$ is the unique proper nonzero subrepresentation
   of $W$, so $W / U$ is irreducible of dimension $n - 2$.
3. **Fixed-point-free prime-order elements**: Permutations of prime order $p$ on a $p$-element set
   act fixed-point-freely on $W$ when $(p : F) \ne 0$, and on a $(p + 1)$-element set act
   fixed-point-freely on $W / U$ when $(p + 1 : F) = 0$.

## Main declarations

* `Representation.exists_ne_one_fixed_of_elemAbelian_sq`,
  `Representation.exists_orderOf_eq_prime_fixed_of_injective_elemAbelian_sq`,
  `alternatingGroup.exists_injective_elemAbelian_sq`,
  `alternatingGroup.exists_orderOf_eq_prime_fixed_of_two_mul_le`,
  `Equiv.Perm.exists_orderOf_eq_prime_fixed_of_two_mul_le`,
  `MonoidHom.IsCentralExtension.exists_injective_elemAbelian_sq_alternatingGroup`,
  `MonoidHom.IsCentralExtension.exists_orderOf_eq_prime_fixed_alternatingGroup`.
* `Subrepresentation.quotientOrderIso`, `Subrepresentation.isIrreducible_quotient_iff_isCoatom`,
  `MonoidHom.orderOf_map_eq_prime_of_coprime_natCard_ker`, `Representation.fixedSubspace_comp`.
* In `Representation`: `invariantLine_le_augmentationSubrepresentation_iff`,
  `invariantLineInAugmentation`, `augmentationQuotient`, `finrank_augmentationQuotient`,
  `isAtom_augmentationSubrepresentation_alternatingGroup`,
  `isIrreducible_augmentationSubrepresentation_alternatingGroup`,
  `eq_bot_or_eq_invariantLine_or_eq_top_of_le_augmentationSubrepresentation_alternating`,
  `isIrreducible_augmentationQuotient_alternatingGroup`,
  `isIrreducible_augmentationQuotient_perm`,
  `isIrreducible_augmentationQuotient_alternatingGroup_fin_four_zmodTwo`,
  `isIrreducible_augmentationQuotient_alternatingGroup_zmod_of_prime_dvd_succ`.
* `Equiv.Perm.augmentationSubrepresentation_fixedSubspace_eq_bot_of_orderOf_eq_prime`,
  `alternatingGroup.augmentationSubrepresentation_fixedSubspace_eq_bot_of_orderOf_eq_prime`,
  `Equiv.Perm.augmentationQuotient_fixedSubspace_eq_bot_of_orderOf_eq_prime`,
  `alternatingGroup.augmentationQuotient_fixedSubspace_eq_bot_of_orderOf_eq_prime`,
  `alternatingGroup.exists_simple_fdRep_complex_fixedSubspace_eq_bot_of_prime`.
* Concrete witnesses on $A_5/\mathbb{F}_2$, $A_5/\mathbb{F}_5$, $A_4/\mathbb{F}_2$,
  $A_6/\mathbb{F}_3$.
-/

public section

open scoped MonoidAlgebra

/-! ## 1. Elementary Abelian Fixed-Point Obstructions -/

namespace Representation

section ElementaryAbelian

/-- For any prime $p$ and any field $F$ with $(p : F) \ne 0$, every nontrivial $F$-representation
of the elementary abelian group $C_p \times C_p$ admits a non-identity element with a nonzero fixed
vector. -/
theorem exists_ne_one_fixed_of_elemAbelian_sq {p : ℕ} [Fact p.Prime]
    {F V : Type*} [Field F] (hp : (p : F) ≠ 0) [AddCommGroup V] [Module F V] [Nontrivial V]
    (ρ : Representation F (Multiplicative (ZMod p) × Multiplicative (ZMod p)) V) :
    ∃ g : Multiplicative (ZMod p) × Multiplicative (ZMod p),
      g ≠ 1 ∧ ∃ v : V, v ≠ 0 ∧ ρ g v = v := by
  classical
  have h1ne0 : (1 : ZMod p) ≠ 0 := one_ne_zero
  by_contra! hno
  have hfix_zero : ∀ g, g ≠ 1 → ∀ w : V, ρ g w = w → w = 0 := fun g hg w hw ↦
    by_contra fun hw0 ↦ hno g hg w hw0 hw
  obtain ⟨v, hv0⟩ := exists_ne (0 : V)
  let s : ZMod p → V := fun m ↦
    ∑ t : ZMod p, ρ (Multiplicative.ofAdd t, Multiplicative.ofAdd (m * t)) v
  let sInf : V := ∑ t : ZMod p, ρ (1, Multiplicative.ofAdd t) v
  let sAll : V := ∑ g : Multiplicative (ZMod p) × Multiplicative (ZMod p), ρ g v
  have hline_zero {a b : ZMod p} (hne : (Multiplicative.ofAdd a, Multiplicative.ofAdd b) ≠ 1) :
      ∑ t : ZMod p, ρ (Multiplicative.ofAdd (a * t), Multiplicative.ofAdd (b * t)) v = 0 := by
    refine hfix_zero _ hne _ ?_
    simp only [map_sum]
    have hstep (c t : ZMod p) :
        Multiplicative.ofAdd c * Multiplicative.ofAdd (c * t) =
          Multiplicative.ofAdd (c * (1 + t)) := by
      rw [mul_add, mul_one]; exact (ofAdd_add c (c * t)).symm
    exact (Finset.sum_congr rfl fun t _ ↦ by
        rw [← mul_apply_eq_comp, ← map_mul]
        exact congrArg (fun g ↦ ρ g v) (Prod.ext (hstep a t) (hstep b t))).trans
      (Equiv.sum_comp (Equiv.addLeft (1 : ZMod p))
        (fun t : ZMod p ↦ ρ (Multiplicative.ofAdd (a * t), Multiplicative.ofAdd (b * t)) v))
  have hs_zero (m : ZMod p) : s m = 0 := by
    simpa [s] using hline_zero (a := 1) (b := m)
      (fun h ↦ h1ne0 (Multiplicative.ofAdd.injective (congrArg Prod.fst h)))
  have hsInf_zero : sInf = 0 := by
    simpa [sInf] using hline_zero (a := 0) (b := 1)
      (fun h ↦ h1ne0 (Multiplicative.ofAdd.injective (congrArg Prod.snd h)))
  have hsAll_zero : sAll = 0 := by
    refine hfix_zero (Multiplicative.ofAdd 1, 1)
      (fun h ↦ h1ne0 (Multiplicative.ofAdd.injective (congrArg Prod.fst h))) _ ?_
    simp only [sAll, map_sum]
    exact (Finset.sum_congr rfl fun g _ ↦ by rw [← mul_apply_eq_comp, ← map_mul]; rfl).trans
      (Equiv.sum_comp (Equiv.mulLeft (Multiplicative.ofAdd 1, 1)) (fun g ↦ ρ g v))
  have hs_split (m : ZMod p) :
      s m = v + ∑ t ∈ Finset.univ.erase (0 : ZMod p),
        ρ (Multiplicative.ofAdd t, Multiplicative.ofAdd (m * t)) v := by
    have h0 := Finset.add_sum_erase Finset.univ
      (fun t : ZMod p ↦ ρ (Multiplicative.ofAdd t, Multiplicative.ofAdd (m * t)) v)
      (Finset.mem_univ (0 : ZMod p))
    rw [mul_zero, ofAdd_zero, show ρ (1, 1) v = v by change ρ 1 v = v; simp] at h0
    exact h0.symm
  have hsum_s : ∑ m : ZMod p, s m =
      p • v + ∑ t ∈ Finset.univ.erase (0 : ZMod p),
        ∑ b : ZMod p, ρ (Multiplicative.ofAdd t, Multiplicative.ofAdd b) v := by
    simp_rw [hs_split, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card]
    congr 1; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t ht ↦
      Equiv.sum_comp (Equiv.mulRight₀ t (Finset.ne_of_mem_erase ht))
        (fun b : ZMod p ↦ ρ (Multiplicative.ofAdd t, Multiplicative.ofAdd b) v)
  have hsAll_eq : sAll =
      sInf + ∑ t ∈ Finset.univ.erase (0 : ZMod p),
        ∑ b : ZMod p, ρ (Multiplicative.ofAdd t, Multiplicative.ofAdd b) v := by
    let e :=
      _root_.Equiv.prodCongr (Multiplicative.ofAdd : ZMod p ≃ _)
        (Multiplicative.ofAdd : ZMod p ≃ _)
    have hreidx : sAll =
        ∑ a : ZMod p, ∑ b : ZMod p, ρ (Multiplicative.ofAdd a, Multiplicative.ofAdd b) v := by
      rw [show sAll = ∑ x : ZMod p × ZMod p, ρ (e x) v from
        (Equiv.sum_comp e (fun g ↦ ρ g v)).symm, Fintype.sum_prod_type]; rfl
    rw [hreidx, ← Finset.add_sum_erase Finset.univ
      (fun a : ZMod p ↦ ∑ b : ZMod p, ρ (Multiplicative.ofAdd a, Multiplicative.ofAdd b) v)
      (Finset.mem_univ (0 : ZMod p))]; rfl
  have hpv : (p : F) • v = 0 := by
    have hsum0 : (∑ m : ZMod p, s m) + sInf = 0 := by simp [hs_zero, hsInf_zero]
    rwa [hsum_s, add_assoc, add_comm (∑ t ∈ Finset.univ.erase (0 : ZMod p), _), ← hsAll_eq,
      hsAll_zero, add_zero, ← Nat.cast_smul_eq_nsmul F] at hsum0
  exact (smul_eq_zero.mp hpv).elim hp hv0

/-- Pullback of the $C_p \times C_p$ fixed-point obstruction: if a group $G$ admits an injective
homomorphism from $C_p \times C_p$ ($p$ prime), then every nontrivial representation of $G$ over a
field $F$ with $(p : F) \ne 0$ has an element of exact order $p$ fixing a nonzero vector. -/
theorem exists_orderOf_eq_prime_fixed_of_injective_elemAbelian_sq
    {p : ℕ} (hp_prime : p.Prime) {F G V : Type*} [Field F] (hp : (p : F) ≠ 0)
    [Group G] [AddCommGroup V] [Module F V] [Nontrivial V]
    (ρ : Representation F G V)
    (φ : Multiplicative (ZMod p) × Multiplicative (ZMod p) →* G)
    (hφ : Function.Injective φ) :
    ∃ g : G, orderOf g = p ∧ ∃ v : V, v ≠ 0 ∧ ρ g v = v := by
  have : Fact p.Prime := ⟨hp_prime⟩
  obtain ⟨x, hx1, v, hv0, hfix⟩ := exists_ne_one_fixed_of_elemAbelian_sq hp (ρ.comp φ)
  refine ⟨φ x, ?_, v, hv0, hfix⟩
  have hzmod_pow (u : Multiplicative (ZMod p)) : u ^ p = 1 := by
    change Multiplicative.ofAdd (p • Multiplicative.toAdd u) = 1
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul, ofAdd_zero]
  have hxp : x ^ p = 1 := Prod.ext (hzmod_pow x.1) (hzmod_pow x.2)
  exact (hp_prime.eq_one_or_self_of_dvd _ (by
    rw [orderOf_dvd_iff_pow_eq_one, ← map_pow, hxp, map_one])).resolve_left
    (mt orderOf_eq_one_iff.mp fun h ↦ hx1 (hφ (h.trans (map_one φ).symm)))

/-- Restriction of a representation along a homomorphism pulls back fixed-point subspaces. -/
@[simp]
theorem fixedSubspace_comp {R G H V : Type*} [Ring R] [Monoid G] [Monoid H]
    [AddCommGroup V] [Module R V] (ρ : Representation R G V) (f : H →* G) (h : H) :
    Representation.fixedSubspace (ρ.comp f) h = ρ.fixedSubspace (f h) := by
  ext v; simp [mem_fixedSubspace_iff]

end ElementaryAbelian

end Representation

/-! ## 2. Fixed-Point Obstructions in $A_n$, $S_n$, and Central Double Covers $2.A_n$ -/

section AlternatingAndCentralCover

namespace MonoidHom

/-- If $\pi : E \to G$ is a group homomorphism whose kernel has finite cardinality coprime to a
prime $p$, then $\pi$ preserves elements of order $p$. -/
theorem orderOf_map_eq_prime_of_coprime_natCard_ker
    {E G : Type*} [Group E] [Group G] (π : E →* G) {g : E} {p : ℕ}
    (hp : p.Prime) (hg : orderOf g = p) (hcop : Nat.Coprime p (Nat.card π.ker)) :
    orderOf (π g) = p := by
  have hne1 : π g ≠ 1 := fun h1 ↦ by
    have : Finite π.ker := Nat.finite_of_card_ne_zero fun h0 ↦
      hp.ne_one (by rwa [h0, Nat.coprime_zero_right] at hcop)
    have hdvd : orderOf (⟨g, h1⟩ : π.ker) ∣ Nat.card π.ker := orderOf_dvd_natCard _
    rw [(Subgroup.orderOf_coe ⟨g, h1⟩).symm, hg] at hdvd
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hcop dvd_rfl hdvd)
  exact (hp.eq_one_or_self_of_dvd _ (hg ▸ orderOf_map_dvd π g)).resolve_left
    (mt orderOf_eq_one_iff.mp hne1)

end MonoidHom

private noncomputable def embedAlternating {m n : ℕ} (h : m ≤ n) :
    alternatingGroup (Fin m) →* alternatingGroup (Fin n) where
  toFun g :=
    ⟨Equiv.Perm.viaEmbeddingHom (Fin.castLEEmb h) g.val, by
      classical
      rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.viaEmbeddingHom_apply,
        Equiv.Perm.viaEmbedding, Equiv.Perm.sign_extendDomain]
      exact Equiv.Perm.mem_alternatingGroup.mp g.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ x.val y.val)

private lemma embedAlternating_injective {m n : ℕ} (h : m ≤ n) :
    Function.Injective (embedAlternating h) := fun _ _ hxy ↦
  Subtype.ext (Equiv.Perm.viaEmbeddingHom_injective (Fin.castLEEmb h) (congrArg Subtype.val hxy))

private def zmodMulHomOfCommute {E : Type*} [Group E] {p : ℕ} (hp : p ≠ 0)
    {x y : E} (hcomm : Commute x y) (hx : x ^ p = 1) (hy : y ^ p = 1) :
    Multiplicative (ZMod p) × Multiplicative (ZMod p) →* E :=
  let _ : NeZero p := ⟨hp⟩
  let hadd (u : E) (hu : u ^ p = 1) (a b : ZMod p) : u ^ (a + b).val = u ^ a.val * u ^ b.val := by
    rw [← pow_add, ZMod.val_add]
    conv_lhs => rw [← pow_mod_orderOf]
    conv_rhs => rw [← pow_mod_orderOf]
    congr 1; exact Nat.mod_mod_of_dvd _ (orderOf_dvd_of_pow_eq_one hu)
  { toFun w := x ^ (Multiplicative.toAdd w.1).val * y ^ (Multiplicative.toAdd w.2).val
    map_one' := by simp [ZMod.val_zero]
    map_mul' w₁ w₂ := by
      change x ^ (Multiplicative.toAdd w₁.1 + Multiplicative.toAdd w₂.1).val *
          y ^ (Multiplicative.toAdd w₁.2 + Multiplicative.toAdd w₂.2).val = _
      rw [hadd x hx, hadd y hy, mul_assoc, ← mul_assoc (x ^ (Multiplicative.toAdd w₂.1).val),
        ((hcomm.pow_left _).pow_right _).eq, mul_assoc, mul_assoc] }

private lemma zmodMulHomOfCommute_apply {E : Type*} [Group E] {p : ℕ} (hp : p ≠ 0)
    {x y : E} (hcomm : Commute x y) (hx : x ^ p = 1) (hy : y ^ p = 1)
    (w : Multiplicative (ZMod p) × Multiplicative (ZMod p)) :
    zmodMulHomOfCommute hp hcomm hx hy w =
      x ^ (Multiplicative.toAdd w.1).val * y ^ (Multiplicative.toAdd w.2).val := rfl

private lemma elemAbelian_two_hom_of_commute {E : Type*} [Group E] {x y : E}
    (hcomm : Commute x y) (hx2 : x ^ 2 = 1) (hy2 : y ^ 2 = 1)
    (hx1 : x ≠ 1) (hy1 : y ≠ 1) (hxy1 : x * y ≠ 1) :
    ∃ φ : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) →* E, Function.Injective φ := by
  let φ := zmodMulHomOfCommute (by decide) hcomm hx2 hy2
  refine ⟨φ, (injective_iff_map_eq_one φ).mpr fun ⟨a, b⟩ hab ↦ ?_⟩
  have hval : x ^ (Multiplicative.toAdd a).val * y ^ (Multiplicative.toAdd b).val = 1 :=
    (zmodMulHomOfCommute_apply (by decide) hcomm hx2 hy2 (a, b)).symm.trans hab
  have ha01 (c : ZMod 2) : c = 0 ∨ c = 1 := by revert c; decide
  rcases ha01 (Multiplicative.toAdd a) with ha | ha <;>
    rcases ha01 (Multiplicative.toAdd b) with hb | hb
  · exact Prod.ext (Multiplicative.toAdd.injective ha) (Multiplicative.toAdd.injective hb)
  · exfalso; exact hy1 (by simpa [ha, hb, ZMod.val_zero, ZMod.val_one] using hval)
  · exfalso; exact hx1 (by simpa [ha, hb, ZMod.val_zero, ZMod.val_one] using hval)
  · exfalso; exact hxy1 (by simpa [ha, hb, ZMod.val_one] using hval)

namespace alternatingGroup

/-- For every prime $p$ and $n \ge 2p$, the alternating group $A_n$ contains an isomorphic copy of
the elementary abelian group $C_p \times C_p$. -/
theorem exists_injective_elemAbelian_sq {n p : ℕ}
    (hp_prime : p.Prime) (h2p : 2 * p ≤ n) :
    ∃ φ : Multiplicative (ZMod p) × Multiplicative (ZMod p) →* alternatingGroup (Fin n),
      Function.Injective φ := by
  rcases eq_or_ne p 2 with rfl | hp2
  · let a₄ : alternatingGroup (Fin 4) :=
      ⟨Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
    let b₄ : alternatingGroup (Fin 4) :=
      ⟨Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
    have hne4 : ∀ g : alternatingGroup (Fin 4), g.val ≠ 1 → g ≠ 1 :=
      fun _ hg h ↦ hg (congrArg Subtype.val h)
    obtain ⟨φ₄, hφ₄⟩ := elemAbelian_two_hom_of_commute (Subtype.ext (by decide) : Commute a₄ b₄)
      (Subtype.ext (by decide)) (Subtype.ext (by decide))
      (hne4 a₄ (by decide)) (hne4 b₄ (by decide)) (hne4 (a₄ * b₄) (by decide))
    exact ⟨(embedAlternating (by omega : 4 ≤ n)).comp φ₄,
      (embedAlternating_injective (by omega : 4 ≤ n)).comp hφ₄⟩
  · have : NeZero p := ⟨hp_prime.ne_zero⟩
    have hp_odd : Odd p := hp_prime.odd_of_ne_two hp2
    let e₁ : ZMod p ↪ Fin n := ⟨fun a ↦ ⟨a.val, by have := ZMod.val_lt a; omega⟩, fun a b h ↦ by
      rw [← ZMod.natCast_zmod_val a, show a.val = b.val from congrArg Fin.val h,
        ZMod.natCast_zmod_val]⟩
    let e₂ : ZMod p ↪ Fin n := ⟨fun a ↦ ⟨p + a.val, by have := ZMod.val_lt a; omega⟩, fun a b h ↦ by
      have hv : a.val = b.val := by have := congrArg Fin.val h; dsimp at this; omega
      rw [← ZMod.natCast_zmod_val a, hv, ZMod.natCast_zmod_val]⟩
    have hdisj_range (a b : ZMod p) : e₁ a ≠ e₂ b := fun h ↦ by
      have := ZMod.val_lt a; have : a.val = p + b.val := congrArg Fin.val h; omega
    let shift : Multiplicative (ZMod p) →* Equiv.Perm (ZMod p) :=
      { toFun z := Equiv.addRight (Multiplicative.toAdd z)
        map_one' := by ext x; simp
        map_mul' z₁ z₂ := by ext x; simp [add_assoc, add_comm (Multiplicative.toAdd z₁)] }
    let s₁ := (Equiv.Perm.viaEmbeddingHom e₁).comp shift
    let s₂ := (Equiv.Perm.viaEmbeddingHom e₂).comp shift
    have hmem_alt (f : Multiplicative (ZMod p) →* Equiv.Perm (Fin n))
        (z : Multiplicative (ZMod p)) : f z ∈ alternatingGroup (Fin n) := by
      rw [Equiv.Perm.mem_alternatingGroup]
      have hzp : z ^ p = 1 := by
        change Multiplicative.ofAdd (p • Multiplicative.toAdd z) = 1
        rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul, ofAdd_zero]
      have hs : (Equiv.Perm.sign (f z)) ^ p = 1 := by
        rw [← map_pow, ← map_pow, hzp, map_one, map_one]
      rcases Int.units_eq_one_or (Equiv.Perm.sign (f z)) with h1 | hm1
      · exact h1
      · rw [hm1, hp_odd.neg_one_pow] at hs; exact absurd hs (by decide)
    have hdisj (z₁ z₂ : Multiplicative (ZMod p)) : Equiv.Perm.Disjoint (s₁ z₁) (s₂ z₂) := fun x ↦ by
      by_cases hx : x ∈ Set.range e₁
      · right; rcases hx with ⟨a, rfl⟩
        exact Equiv.Perm.viaEmbedding_apply_of_notMem _ e₂ _ fun ⟨b, hb⟩ ↦ hdisj_range a b hb.symm
      · left; exact Equiv.Perm.viaEmbedding_apply_of_notMem _ e₁ x hx
    let φ : Multiplicative (ZMod p) × Multiplicative (ZMod p) →* alternatingGroup (Fin n) :=
      { toFun z := ⟨s₁ z.1 * s₂ z.2, Subgroup.mul_mem _ (hmem_alt s₁ z.1) (hmem_alt s₂ z.2)⟩
        map_one' := Subtype.ext (by simp)
        map_mul' z₁ z₂ := Subtype.ext <| by
          change s₁ (z₁.1 * z₂.1) * s₂ (z₁.2 * z₂.2) = (s₁ z₁.1 * s₂ z₁.2) * (s₁ z₂.1 * s₂ z₂.2)
          rw [map_mul, map_mul, mul_assoc, ← mul_assoc (s₁ z₂.1), (hdisj z₂.1 z₁.2).commute.eq,
            mul_assoc, mul_assoc] }
    refine ⟨φ, (injective_iff_map_eq_one φ).mpr fun ⟨z₁, z₂⟩ hz ↦ ?_⟩
    have h1 : Equiv.Perm.viaEmbedding (shift z₁) e₁ (Equiv.Perm.viaEmbedding (shift z₂) e₂ (e₁ 0)) =
        e₁ 0 := congrArg (fun g : alternatingGroup (Fin n) ↦ g.val (e₁ 0)) hz
    have h2 : Equiv.Perm.viaEmbedding (shift z₁) e₁ (Equiv.Perm.viaEmbedding (shift z₂) e₂ (e₂ 0)) =
        e₂ 0 := congrArg (fun g : alternatingGroup (Fin n) ↦ g.val (e₂ 0)) hz
    rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ e₂ _ (fun ⟨b, hb⟩ ↦ hdisj_range 0 b hb.symm),
      Equiv.Perm.viaEmbedding_apply] at h1
    rw [Equiv.Perm.viaEmbedding_apply,
      Equiv.Perm.viaEmbedding_apply_of_notMem _ e₁ _ (fun ⟨a, ha⟩ ↦ hdisj_range a _ ha)] at h2
    exact Prod.ext (Multiplicative.toAdd.injective (by simpa [shift] using e₁.injective h1))
      (Multiplicative.toAdd.injective (by simpa [shift] using e₂.injective h2))

/-- For every prime $p$ with $2p \le n$ and every field $F$ with $(p : F) \ne 0$, every nontrivial
$F$-representation of $A_n$ admits an element of order $p$ fixing a nonzero vector. -/
theorem exists_orderOf_eq_prime_fixed_of_two_mul_le {n p : ℕ}
    (hp_prime : p.Prime) (h2p : 2 * p ≤ n) {F V : Type*} [Field F] (hp : (p : F) ≠ 0)
    [AddCommGroup V] [Module F V] [Nontrivial V]
    (ρ : Representation F (alternatingGroup (Fin n)) V) :
    ∃ g : alternatingGroup (Fin n), orderOf g = p ∧ ∃ v : V, v ≠ 0 ∧ ρ g v = v := by
  obtain ⟨φ, hφ⟩ := exists_injective_elemAbelian_sq hp_prime h2p
  exact Representation.exists_orderOf_eq_prime_fixed_of_injective_elemAbelian_sq hp_prime hp ρ φ hφ

end alternatingGroup

namespace Equiv.Perm

/-- For every prime $p$ with $2p \le n$ and every field $F$ with $(p : F) \ne 0$, every nontrivial
$F$-representation of $S_n$ admits an element of order $p$ fixing a nonzero vector. -/
theorem exists_orderOf_eq_prime_fixed_of_two_mul_le {n p : ℕ}
    (hp_prime : p.Prime) (h2p : 2 * p ≤ n) {F V : Type*} [Field F] (hp : (p : F) ≠ 0)
    [AddCommGroup V] [Module F V] [Nontrivial V]
    (ρ : Representation F (Equiv.Perm (Fin n)) V) :
    ∃ g : Equiv.Perm (Fin n), orderOf g = p ∧ ∃ v : V, v ≠ 0 ∧ ρ g v = v := by
  obtain ⟨g, hg, v, hv0, hfix⟩ :=
    alternatingGroup.exists_orderOf_eq_prime_fixed_of_two_mul_le hp_prime h2p hp
      (ρ.comp (alternatingGroup (Fin n)).subtype)
  exact ⟨g.val, (Subgroup.orderOf_coe g).trans hg, v, hv0, hfix⟩

end Equiv.Perm

private lemma commutator_pow_left_of_commutator_mem_center {E : Type*} [Group E] {x y : E}
    (hc : x * y * x⁻¹ * y⁻¹ ∈ Subgroup.center E) (k : ℕ) :
    x ^ k * y = (x * y * x⁻¹ * y⁻¹) ^ k * y * x ^ k := by
  set c := x * y * x⁻¹ * y⁻¹
  have hxy : x * y = c * y * x := by simp [c, mul_assoc]
  have hcz : ∀ u : E, c * u = u * c := fun u ↦ (Subgroup.mem_center_iff.mp hc u).symm
  induction k with
  | zero => simp
  | succ k ih =>
    calc x ^ (k + 1) * y = x ^ k * (x * y) := by rw [pow_succ, mul_assoc]
      _ = x ^ k * c * y * x := by rw [hxy]; group
      _ = c * (x ^ k * y) * x := by rw [← hcz (x ^ k)]; group
      _ = c ^ (k + 1) * y * x ^ (k + 1) := by rw [ih, pow_succ', pow_succ]; group

private lemma ker_card_two_dichotomy {E G : Type*} [Group E] [Group G] {π : E →* G}
    (hker : Nat.card π.ker = 2) :
    ∃ z : E, z ∈ π.ker ∧ z ≠ 1 ∧ z ^ 2 = 1 ∧ ∀ u ∈ π.ker, u = 1 ∨ u = z := by
  have : Finite π.ker := Nat.finite_of_card_ne_zero (by omega)
  have : Nontrivial π.ker := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨⟨z, hz⟩, hz1⟩ := exists_ne (1 : π.ker)
  have hpow : ∀ u ∈ π.ker, u ^ 2 = 1 := fun u hu ↦ by
    have hd : orderOf (⟨u, hu⟩ : π.ker) ∣ 2 := hker ▸ orderOf_dvd_natCard (⟨u, hu⟩ : π.ker)
    exact congrArg Subtype.val (orderOf_dvd_iff_pow_eq_one.mp hd)
  refine ⟨z, hz, fun h ↦ hz1 (Subtype.ext h), hpow z hz, fun u hu ↦ ?_⟩
  classical
  have := Fintype.ofFinite π.ker
  have hsub : ({1, ⟨z, hz⟩} : Finset π.ker) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_pair hz1.symm, ← Nat.card_eq_fintype_card, hker])
  have hmem : (⟨u, hu⟩ : π.ker) ∈ ({1, ⟨z, hz⟩} : Finset π.ker) := hsub ▸ Finset.mem_univ _
  simpa only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, OneMemClass.coe_one]
    using hmem

private lemma exists_elemAbelian_sq_of_sq_eq_one_ne_ker {E G : Type*} [Group E] [Group G]
    {π : E →* G} (hπ : π.IsCentralExtension) {z w : E}
    (hz : z ∈ π.ker) (hz1 : z ≠ 1) (hz2 : z ^ 2 = 1)
    (hw2 : w ^ 2 = 1) (hwπ : π w ≠ 1) :
    ∃ φ : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) →* E, Function.Injective φ :=
  elemAbelian_two_hom_of_commute (Subgroup.mem_center_iff.mp (hπ.ker_le_center hz) w)
    hw2 hz2 (fun h ↦ hwπ (by rw [h, map_one])) hz1 fun h ↦ hwπ <| by
      have hmap := congrArg π h
      rwa [map_mul, MonoidHom.mem_ker.mp hz, mul_one, map_one] at hmap

private lemma central_double_cover_two_sq {n : ℕ} (hn8 : 8 ≤ n)
    {E : Type*} [Group E] {π : E →* alternatingGroup (Fin n)}
    (hπ : π.IsCentralExtension) (hker : Nat.card π.ker = 2) :
    ∃ φ : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) →* E, Function.Injective φ := by
  obtain ⟨z, hz, hz1, hz2, hker_eq⟩ := ker_card_two_dichotomy hker
  have hz_cen : ∀ u : E, u * z = z * u := Subgroup.mem_center_iff.mp (hπ.ker_le_center hz)
  let a₈ : alternatingGroup (Fin 8) :=
    ⟨Equiv.swap (0 : Fin 8) 1 * Equiv.swap 2 3, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
  let b₈ : alternatingGroup (Fin 8) :=
    ⟨Equiv.swap (0 : Fin 8) 2 * Equiv.swap 1 3, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
  let c₈ : alternatingGroup (Fin 8) :=
    ⟨Equiv.swap (4 : Fin 8) 5 * Equiv.swap 6 7, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
  let ι := embedAlternating hn8
  have ne1_of : ∀ g : alternatingGroup (Fin 8), g.val ≠ 1 → ι g ≠ 1 := fun g hg h ↦
    hg (congrArg Subtype.val (embedAlternating_injective hn8 (h.trans (map_one ι).symm)))
  obtain ⟨xa, hxa⟩ := hπ.surjective (ι a₈)
  obtain ⟨xb, hxb⟩ := hπ.surjective (ι b₈)
  obtain ⟨xc, hxc⟩ := hπ.surjective (ι c₈)
  have hsq_done {x : E} {g : alternatingGroup (Fin 8)} (hx : π x = ι g) (hg1 : g.val ≠ 1)
      (hx2 : x ^ 2 = 1) :=
    exists_elemAbelian_sq_of_sq_eq_one_ne_ker hπ hz hz1 hz2 hx2 (hx.symm ▸ ne1_of g hg1)
  have hsq_ker {x : E} {g : alternatingGroup (Fin 8)} (hx : π x = ι g) (hg2 : g ^ 2 = 1) :
      x ^ 2 ∈ π.ker := by rw [MonoidHom.mem_ker, map_pow, hx, ← map_pow, hg2, map_one]
  rcases hker_eq _ (hsq_ker hxa (Subtype.ext (by decide))) with h | hxa2
  · exact hsq_done hxa (by decide) h
  rcases hker_eq _ (hsq_ker hxb (Subtype.ext (by decide))) with h | hxb2
  · exact hsq_done hxb (by decide) h
  rcases hker_eq _ (hsq_ker hxc (Subtype.ext (by decide))) with h | hxc2
  · exact hsq_done hxc (by decide) h
  have hstep {u v : E} (hu2 : u ^ 2 = z) (hv2 : v ^ 2 = z) (hcomm : v * u = u * v)
      (huv : π (u * v) ≠ 1) :=
    exists_elemAbelian_sq_of_sq_eq_one_ne_ker hπ hz hz1 hz2
      (by calc (u * v) ^ 2 = u * (v * u) * v := by rw [sq]; group
            _ = u ^ 2 * v ^ 2 := by rw [hcomm, sq, sq]; group
            _ = 1 := by rw [hu2, hv2, ← sq, hz2]) huv
  have hcomm_ker {u v : E} {g h : alternatingGroup (Fin 8)} (hu : π u = ι g) (hv : π v = ι h)
      (hgh : g * h = h * g) : v * u * (u * v)⁻¹ ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_mul, hv, hu, ← map_mul, ← map_mul, hgh,
      map_mul, mul_inv_cancel]
  rcases hker_eq _ (hcomm_ker hxa hxb (Subtype.ext (by decide))) with hcab | hcab
  · exact hstep hxa2 hxb2 (mul_inv_eq_one.mp hcab)
      (by rw [map_mul, hxa, hxb, ← map_mul]; exact ne1_of (a₈ * b₈) (by decide))
  rcases hker_eq _ (hcomm_ker hxa hxc (Subtype.ext (by decide))) with hcac | hcac
  · exact hstep hxa2 hxc2 (mul_inv_eq_one.mp hcac)
      (by rw [map_mul, hxa, hxc, ← map_mul]; exact ne1_of (a₈ * c₈) (by decide))
  rcases hker_eq _ (hcomm_ker hxb hxc (Subtype.ext (by decide))) with hcbc | hcbc
  · exact hstep hxb2 hxc2 (mul_inv_eq_one.mp hcbc)
      (by rw [map_mul, hxb, hxc, ← map_mul]; exact ne1_of (b₈ * c₈) (by decide))
  have hba : xb * xa = z * xa * xb := by simpa [mul_assoc] using eq_mul_of_mul_inv_eq hcab
  have hca : xc * xa = z * xa * xc := by simpa [mul_assoc] using eq_mul_of_mul_inv_eq hcac
  have hcb : xc * xb = z * xb * xc := by simpa [mul_assoc] using eq_mul_of_mul_inv_eq hcbc
  have hw2 : (xa * xb * xc) ^ 2 = 1 := by
    have hz2' : z * z = 1 := by rwa [← sq]
    calc (xa * xb * xc) ^ 2
        = xa * xb * (xc * xa) * xb * xc := by rw [sq]; group
      _ = (xa * xb * z) * xa * xc * xb * xc := by rw [hca]; group
      _ = z * xa * (xb * xa) * (xc * xb) * xc := by rw [hz_cen (xa * xb)]; group
      _ = z * (xa * z) * xa * xb * z * xb * xc * xc := by rw [hba, hcb]; group
      _ = z * z * ((xa * xa * xb) * z) * xb * xc * xc := by rw [hz_cen xa]; group
      _ = z * z * z * (xa ^ 2 * xb ^ 2 * xc ^ 2) := by rw [hz_cen (xa * xa * xb), sq, sq, sq]; group
      _ = (z * z) * (z * z) * (z * z) := by rw [hxa2, hxb2, hxc2]; group
      _ = 1 := by rw [hz2', one_mul, one_mul]
  exact exists_elemAbelian_sq_of_sq_eq_one_ne_ker hπ hz hz1 hz2 hw2
    (by rw [map_mul, map_mul, hxa, hxb, hxc, ← map_mul, ← map_mul]
        exact ne1_of (a₈ * b₈ * c₈) (by decide))

private lemma central_double_cover_odd_sq {n p : ℕ} (hp_prime : p.Prime) (hp2 : p ≠ 2)
    (h2p : 2 * p ≤ n) {E : Type*} [Group E] {π : E →* alternatingGroup (Fin n)}
    (hπ : π.IsCentralExtension) (hker : Nat.card π.ker = 2) :
    ∃ φ : Multiplicative (ZMod p) × Multiplicative (ZMod p) →* E, Function.Injective φ := by
  have : Fact p.Prime := ⟨hp_prime⟩
  obtain ⟨z, hz, hz1, hz2, hker_eq⟩ := ker_card_two_dichotomy hker
  obtain ⟨φ₀, hφ₀⟩ := alternatingGroup.exists_injective_elemAbelian_sq hp_prime h2p
  let g₁ := φ₀ (Multiplicative.ofAdd 1, 1); let g₂ := φ₀ (1, Multiplicative.ofAdd 1)
  have hzmod1 : (Multiplicative.ofAdd (1 : ZMod p)) ^ p = 1 := by
    change Multiplicative.ofAdd (p • (1 : ZMod p)) = 1
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul, ofAdd_zero]
  have hg₁p : g₁ ^ p = 1 := by
    rw [← map_pow, show (Multiplicative.ofAdd (1 : ZMod p), (1 : Multiplicative (ZMod p))) ^ p = 1
      from Prod.ext hzmod1 (one_pow p), map_one]
  have hg₂p : g₂ ^ p = 1 := by
    rw [← map_pow, show ((1 : Multiplicative (ZMod p)), Multiplicative.ofAdd (1 : ZMod p)) ^ p = 1
      from Prod.ext (one_pow p) hzmod1, map_one]
  obtain ⟨x, hx⟩ := hπ.surjective g₁; obtain ⟨y, hy⟩ := hπ.surjective g₂
  have hxp_ker : x ^ p ∈ π.ker := by rw [MonoidHom.mem_ker, map_pow, hx, hg₁p]
  have hyp_ker : y ^ p ∈ π.ker := by rw [MonoidHom.mem_ker, map_pow, hy, hg₂p]
  have hc_ker : x * y * x⁻¹ * y⁻¹ ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, hx, hy,
      show g₁ * g₂ = g₂ * g₁ by rw [← map_mul, ← map_mul, mul_comm]]; group
  have hcomm_xy : Commute x y := by
    have hc_eq : x * y * x⁻¹ * y⁻¹ = 1 := by
      rcases hker_eq _ hc_ker with h1 | hcz
      · exact h1
      · exfalso
        have hcp : (x * y * x⁻¹ * y⁻¹) ^ p = 1 := by
          have h1 := commutator_pow_left_of_commutator_mem_center (hπ.ker_le_center hc_ker) p
          rw [(Subgroup.mem_center_iff.mp (hπ.ker_le_center hxp_ker) y).symm] at h1
          exact (mul_right_cancel (by rw [one_mul, ← mul_assoc]; exact h1)).symm
        rw [hcz] at hcp; obtain ⟨k, rfl⟩ := hp_prime.odd_of_ne_two hp2
        rw [pow_succ, pow_mul, hz2, one_pow, one_mul] at hcp; exact hz1 hcp
    exact eq_mul_of_mul_inv_eq (by simpa using eq_mul_of_mul_inv_eq hc_eq)
  have hx'p : (x ^ 2) ^ p = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; rcases hker_eq _ hxp_ker with h | h <;> simp [h, hz2]
  have hy'p : (y ^ 2) ^ p = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; rcases hker_eq _ hyp_ker with h | h <;> simp [h, hz2]
  let φ := zmodMulHomOfCommute hp_prime.ne_zero ((hcomm_xy.pow_left 2).pow_right 2) hx'p hy'p
  refine ⟨φ, (injective_iff_map_eq_one φ).mpr fun ⟨w₁, w₂⟩ hw ↦ ?_⟩
  have hpow_ofAdd (a : ZMod p) :
      (Multiplicative.ofAdd (1 : ZMod p)) ^ (2 * a.val) =
        Multiplicative.ofAdd ((2 : ZMod p) * a) := by
    change Multiplicative.ofAdd ((2 * a.val) • (1 : ZMod p)) = _
    rw [nsmul_eq_mul, mul_one, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]
  have hφ0_eq : π (φ (w₁, w₂)) =
      φ₀ (Multiplicative.ofAdd ((2 : ZMod p) * Multiplicative.toAdd w₁),
        Multiplicative.ofAdd ((2 : ZMod p) * Multiplicative.toAdd w₂)) := by
    have h1 : π (φ (w₁, w₂)) =
        g₁ ^ (2 * (Multiplicative.toAdd w₁).val) * g₂ ^ (2 * (Multiplicative.toAdd w₂).val) := by
      change π ((x ^ 2) ^ (Multiplicative.toAdd w₁).val *
        (y ^ 2) ^ (Multiplicative.toAdd w₂).val) = _
      simp only [map_mul, map_pow, hx, hy, ← pow_mul]
    rw [h1, ← map_pow, ← map_pow, ← map_mul]
    congr 1; refine Prod.ext ?_ ?_
    · change (Multiplicative.ofAdd (1 : ZMod p)) ^ (2 * (Multiplicative.toAdd w₁).val) *
        (1 : Multiplicative (ZMod p)) ^ _ = _
      rw [one_pow, mul_one, hpow_ofAdd]
    · change (1 : Multiplicative (ZMod p)) ^ _ *
        (Multiplicative.ofAdd (1 : ZMod p)) ^ (2 * (Multiplicative.toAdd w₂).val) = _
      rw [one_pow, one_mul, hpow_ofAdd]
  have hpair := hφ₀ (((hφ0_eq.symm.trans ((congrArg π hw).trans (map_one π))).trans
    (map_one φ₀).symm))
  have h2ne0 : (2 : ZMod p) ≠ 0 := fun h0 ↦ hp2 <|
    Nat.le_antisymm (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h0))
      hp_prime.two_le
  have hkill {u : Multiplicative (ZMod p)}
      (hu : Multiplicative.ofAdd ((2 : ZMod p) * Multiplicative.toAdd u) = 1) : u = 1 :=
    Multiplicative.toAdd.injective
      ((mul_eq_zero.mp (Multiplicative.ofAdd.injective hu)).resolve_left h2ne0)
  exact Prod.ext (hkill (congrArg Prod.fst hpair)) (hkill (congrArg Prod.snd hpair))

namespace MonoidHom.IsCentralExtension

/-- Every central double cover $\pi : E \twoheadrightarrow A_n$ ($\lvert \ker \pi \rvert = 2$)
contains an isomorphic copy of $C_p \times C_p$ whenever $p$ is prime, $2p \le n$, and either $p$ is
odd or $n \ge 8$. -/
theorem exists_injective_elemAbelian_sq_alternatingGroup
    {n p : ℕ} (hp_prime : p.Prime) (h2p : 2 * p ≤ n) (hn : p ≠ 2 ∨ 8 ≤ n)
    {E : Type*} [Group E] {π : E →* alternatingGroup (Fin n)}
    (hπ : π.IsCentralExtension) (hker : Nat.card π.ker = 2) :
    ∃ φ : Multiplicative (ZMod p) × Multiplicative (ZMod p) →* E, Function.Injective φ := by
  rcases eq_or_ne p 2 with rfl | hp2
  · exact central_double_cover_two_sq (hn.resolve_left (by decide)) hπ hker
  · exact central_double_cover_odd_sq hp_prime hp2 h2p hπ hker

/-- For $n \ge 8$, every prime $p$ with $2p \le n$, every central double cover
$\pi : E \twoheadrightarrow A_n$ with $\lvert \ker \pi \rvert = 2$, and every field $F$ with
$(p : F) \ne 0$, every nontrivial $F$-representation of $E$ admits an element of order $p$ fixing a
nonzero vector. -/
theorem exists_orderOf_eq_prime_fixed_alternatingGroup
    {n p : ℕ} (hn : 8 ≤ n) (hp_prime : p.Prime) (h2p : 2 * p ≤ n)
    {E F V : Type*} [Group E] [Field F] (hp : (p : F) ≠ 0)
    [AddCommGroup V] [Module F V] [Nontrivial V]
    {π : E →* alternatingGroup (Fin n)} (hπ : π.IsCentralExtension) (hker : Nat.card π.ker = 2)
    (ρ : Representation F E V) :
    ∃ g : E, orderOf g = p ∧ ∃ v : V, v ≠ 0 ∧ ρ g v = v := by
  obtain ⟨φ, hφ⟩ :=
    hπ.exists_injective_elemAbelian_sq_alternatingGroup hp_prime h2p (Or.inr hn) hker
  exact Representation.exists_orderOf_eq_prime_fixed_of_injective_elemAbelian_sq hp_prime hp ρ φ hφ

end MonoidHom.IsCentralExtension

end AlternatingAndCentralCover

/-! ## 3. Quotient Subrepresentation Correspondence and Modular Augmentation Quotients -/

namespace Subrepresentation

section QuotientLattice

variable {A G W : Type*} [Ring A] [Monoid G] [AddCommGroup W] [Module A W]
  {ρ : Representation A G W}

/-- Order isomorphism identifying subrepresentations of the quotient representation `S.quotient`
with subrepresentations of `ρ` lying above `S`. -/
def quotientOrderIso (S : Subrepresentation ρ) :
    Subrepresentation S.quotient ≃o Set.Ici S where
  toFun T :=
    ⟨{ toSubmodule := T.toSubmodule.comap S.toSubmodule.mkQ
       apply_mem_toSubmodule g v hv := T.apply_mem_toSubmodule g hv },
     fun v hv ↦ by
       change Submodule.Quotient.mk v ∈ T.toSubmodule
       rw [(Submodule.Quotient.mk_eq_zero S.toSubmodule).mpr hv]; exact T.toSubmodule.zero_mem⟩
  invFun R :=
    { toSubmodule := R.val.toSubmodule.map S.toSubmodule.mkQ
      apply_mem_toSubmodule g _ hq := by
        obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hq
        exact Submodule.mem_map.mpr ⟨ρ g v, R.val.apply_mem_toSubmodule g hv, rfl⟩ }
  left_inv T := toSubmodule_injective
    (Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective S.toSubmodule) _)
  right_inv R := Subtype.ext <| toSubmodule_injective <| by
    change (R.val.toSubmodule.map S.toSubmodule.mkQ).comap S.toSubmodule.mkQ = R.val.toSubmodule
    rw [Submodule.comap_map_eq, Submodule.ker_mkQ, sup_eq_left.mpr R.property]
  map_rel_iff' :=
    ⟨fun h q hq ↦ by obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective S.toSubmodule q; exact h hq,
      fun h _ hv ↦ h hv⟩

/-- A quotient representation `S.quotient` over a field is irreducible if and only if `S` is a
coatom in the lattice of subrepresentations of `ρ`. -/
theorem isIrreducible_quotient_iff_isCoatom {F : Type*} [Field F] [Module F W]
    {ρ : Representation F G W} (S : Subrepresentation ρ) :
    S.quotient.IsIrreducible ↔ IsCoatom S := by
  rw [Representation.IsIrreducible, (quotientOrderIso S).isSimpleOrder_iff]
  refine ⟨fun h ↦ ⟨fun htop ↦ ?_, fun R hSR ↦ ?_⟩, fun h ↦ ?_⟩
  · obtain ⟨⟨A, hA⟩, ⟨B, hB⟩, hAB⟩ := h.exists_pair_ne
    exact hAB (Subtype.ext
      ((le_top.antisymm (htop ▸ hA)).trans (le_top.antisymm (htop ▸ hB)).symm))
  · rcases eq_bot_or_eq_top (⟨R, hSR.le⟩ : Set.Ici S) with hbot | htop
    · exact absurd (congrArg Subtype.val hbot) hSR.ne'
    · exact congrArg Subtype.val htop
  · have : Nontrivial (Set.Ici S) :=
      ⟨⟨⟨S, Set.mem_Ici.mpr le_rfl⟩, ⟨⊤, Set.mem_Ici.mpr le_top⟩,
        fun heq ↦ h.1 (congrArg Subtype.val heq)⟩⟩
    exact ⟨fun ⟨R, hSR⟩ ↦ (eq_or_lt_of_le (Set.mem_Ici.mp hSR)).imp
      (fun h' ↦ Subtype.ext h'.symm) (fun hlt ↦ Subtype.ext (h.2 R hlt))⟩

end QuotientLattice

end Subrepresentation

namespace Representation

open TauCeti _root_.MonoidAlgebra

section AugmentationQuotientDef

variable (k : Type*) [Ring k] (G X : Type*) [Group G] [MulAction G X] [Fintype X]

/-- The invariant line lies inside the augmentation subrepresentation if and only if
$(\lvert X \rvert : k) = 0$. -/
@[simp]
theorem invariantLine_le_augmentationSubrepresentation_iff :
    invariantLine k G X ≤ augmentationSubrepresentation k G X ↔ (Fintype.card X : k) = 0 := by
  rw [← Subrepresentation.toSubmodule_le_toSubmodule, toSubmodule_invariantLine,
    toSubmodule_augmentationSubrepresentation, Submodule.span_singleton_le_iff_mem,
    LinearMap.mem_ker, sumCoords_basis_permutationSum]

/-- When $(\lvert X \rvert : k) = 0$, the invariant line viewed as a subrepresentation of the
augmentation subrepresentation $W$. -/
noncomputable def invariantLineInAugmentation (hcard : (Fintype.card X : k) = 0) :
    Subrepresentation (augmentationSubrepresentation k G X).toRepresentation where
  toSubmodule := Submodule.span k
    {⟨permutationSum k X, (invariantLine_le_augmentationSubrepresentation_iff k G X).mpr hcard
        (mem_invariantLine_iff.mpr ⟨1, one_smul _ _⟩)⟩}
  apply_mem_toSubmodule g _ hv := by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    refine Submodule.mem_span_singleton.mpr ⟨c, Subtype.ext ?_⟩
    simp only [map_smul, Subrepresentation.toRepresentation_apply, LinearMap.coe_restrict_apply,
      SetLike.val_smul, ofMulAction_permutationSum]

/-- Definitional expansion of the underlying submodule of
`Representation.invariantLineInAugmentation`. -/
theorem toSubmodule_invariantLineInAugmentation (hcard : (Fintype.card X : k) = 0) :
    (invariantLineInAugmentation k G X hcard).toSubmodule = Submodule.span k
      {⟨permutationSum k X, (invariantLine_le_augmentationSubrepresentation_iff k G X).mpr hcard
          (mem_invariantLine_iff.mpr ⟨1, one_smul _ _⟩)⟩} := (rfl)

variable {k G X}

/-- Membership in `Representation.invariantLineInAugmentation` coincides with membership of the
ambient vector in `TauCeti.invariantLine`. -/
@[simp]
theorem mem_invariantLineInAugmentation_iff (hcard : (Fintype.card X : k) = 0)
    {v : (augmentationSubrepresentation k G X).toSubmodule} :
    v ∈ invariantLineInAugmentation k G X hcard ↔
      (v : MonoidAlgebra k X) ∈ invariantLine k G X := by
  change v ∈ Submodule.span k _ ↔ _
  rw [Submodule.mem_span_singleton, mem_invariantLine_iff]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, congrArg Subtype.val hc⟩, fun ⟨c, hc⟩ ↦ ⟨c, Subtype.ext hc⟩⟩

/-- For nonempty `X` over a ring with the strong rank condition, `invariantLineInAugmentation` has
rank `1`. -/
@[simp]
theorem finrank_invariantLineInAugmentation [Nonempty X] [StrongRankCondition k]
    (hcard : (Fintype.card X : k) = 0) :
    Module.finrank k (invariantLineInAugmentation k G X hcard).toSubmodule = 1 := by
  have hle := (invariantLine_le_augmentationSubrepresentation_iff k G X).mpr hcard
  let e : (invariantLineInAugmentation k G X hcard).toSubmodule ≃ₗ[k]
      (invariantLine k G X).toSubmodule :=
    { toFun v := ⟨v.val.val, (mem_invariantLineInAugmentation_iff hcard).mp v.property⟩
      invFun v := ⟨⟨v.val, hle v.property⟩,
          (mem_invariantLineInAugmentation_iff hcard).mpr v.property⟩
      map_add' _ _ := rfl, map_smul' _ _ := rfl, left_inv _ := rfl, right_inv _ := rfl }
  rw [e.finrank_eq, finrank_invariantLine]

variable (k G X)

/-- The **modular augmentation quotient representation** $W / U$, defined when
$(\lvert X \rvert : k) = 0$ so that the invariant line $U$ lies inside the augmentation
subrepresentation $W$. -/
noncomputable def augmentationQuotient (hcard : (Fintype.card X : k) = 0) :
    Representation k G
      ((augmentationSubrepresentation k G X).toSubmodule ⧸
        (invariantLineInAugmentation k G X hcard).toSubmodule) :=
  (invariantLineInAugmentation k G X hcard).quotient

/-- Definitional expansion of `Representation.augmentationQuotient`. -/
theorem augmentationQuotient_def (hcard : (Fintype.card X : k) = 0) :
    augmentationQuotient k G X hcard = (invariantLineInAugmentation k G X hcard).quotient := (rfl)

/-- Action of `Representation.augmentationQuotient` on a quotient coset. -/
@[simp]
theorem augmentationQuotient_apply_mk (hcard : (Fintype.card X : k) = 0) (g : G)
    (v : (augmentationSubrepresentation k G X).toSubmodule) :
    augmentationQuotient k G X hcard g (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk ((augmentationSubrepresentation k G X).toRepresentation g v) := (rfl)

/-- Over a field $F$ with $(\lvert X \rvert : F) = 0$ and nonempty finite $X$, the modular
augmentation quotient $W / U$ has dimension $\lvert X \rvert - 2$. -/
@[simp]
theorem finrank_augmentationQuotient {F : Type*} [Field F] [Nonempty X]
    (hcard : (Fintype.card X : F) = 0) :
    Module.finrank F
        ((augmentationSubrepresentation F G X).toSubmodule ⧸
          (invariantLineInAugmentation F G X hcard).toSubmodule) =
      Fintype.card X - 2 := by
  have hsum := Submodule.finrank_quotient_add_finrank
    (invariantLineInAugmentation F G X hcard).toSubmodule
  rw [finrank_invariantLineInAugmentation hcard, finrank_augmentationSubrepresentation] at hsum
  have := Fintype.card_pos (α := X); omega

end AugmentationQuotientDef

/-! ## 4. Irreducibility of $W$ and $W / U$ for $A_n$ and $S_n$ -/

section ModularIrreducibility

private def threeCycleAlt {α : Type*} [Fintype α] [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hbc : b ≠ c) : alternatingGroup α :=
  ⟨Equiv.swap a b * Equiv.swap b c, by
    rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap hab,
      Equiv.Perm.sign_swap hbc]; decide⟩

private lemma sub_ofMulAction_threeCycle {F α : Type*} [Ring F] [Fintype α] [DecidableEq α]
    {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (v : MonoidAlgebra F α) (z : α) :
    (v - Representation.ofMulAction F (alternatingGroup α) α (threeCycleAlt hab hbc) v).coeff z =
      if z = a then v.coeff a - v.coeff c
      else if z = b then v.coeff b - v.coeff a
      else if z = c then v.coeff c - v.coeff b
      else 0 := by
  have hσinv : (threeCycleAlt hab hbc)⁻¹.val = Equiv.swap b c * Equiv.swap a b := by
    change (Equiv.swap a b * Equiv.swap b c)⁻¹ = _
    rw [mul_inv_rev, Equiv.swap_inv, Equiv.swap_inv]
  have hcoeff : (Representation.ofMulAction F (alternatingGroup α) α
      (threeCycleAlt hab hbc) v).coeff z = v.coeff ((threeCycleAlt hab hbc)⁻¹.val z) := by
    rw [Representation.coeff_ofMulAction]; rfl
  rw [MonoidAlgebra.coeff_sub, sub_apply, hcoeff, hσinv]
  by_cases hza : z = a
  · subst hza; simp [Equiv.Perm.coe_mul]
  · by_cases hzb : z = b
    · subst hzb; simp [hza, Equiv.Perm.coe_mul, Equiv.swap_apply_of_ne_of_ne hab hac]
    · by_cases hzc : z = c
      · subst hzc
        simp [hza, hzb, Equiv.Perm.coe_mul, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
      · simp [hza, hzb, hzc, Equiv.Perm.coe_mul, Equiv.swap_apply_of_ne_of_ne hza hzb,
          Equiv.swap_apply_of_ne_of_ne hzb hzc]

private lemma single_sub_single_mem_of_three_distinct {F α : Type*} [Field F] [Fintype α]
    [DecidableEq α] {τ : Subrepresentation (Representation.ofMulAction F (alternatingGroup α) α)}
    {v : MonoidAlgebra F α} (hv : v ∈ τ.toSubmodule)
    {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hne : v.coeff a ≠ v.coeff b) (heq : v.coeff b = v.coeff c) :
    (single a 1 - single b 1 : MonoidAlgebra F α) ∈ τ.toSubmodule := by
  have hsub := Submodule.sub_mem _ hv (τ.apply_mem_toSubmodule (threeCycleAlt hab hbc) hv)
  have heq_vec : v - Representation.ofMulAction F (alternatingGroup α) α
      (threeCycleAlt hab hbc) v =
      (v.coeff a - v.coeff b) • (single a 1 - single b 1 : MonoidAlgebra F α) := by
    ext z
    rw [sub_ofMulAction_threeCycle hab hac hbc v z, MonoidAlgebra.coeff_smul_apply,
      MonoidAlgebra.coeff_sub, sub_apply, MonoidAlgebra.coeff_single,
      MonoidAlgebra.coeff_single]
    by_cases hza : z = a
    · subst hza; simp [hab, heq]
    · by_cases hzb : z = b
      · subst hzb; simp [hab.symm, smul_eq_mul]
      · by_cases hzc : z = c
        · subst hzc; simp [hac.symm, hbc.symm, heq]
        · simp [hza, hzb, hzc]
  rw [heq_vec] at hsub
  have hsmul := τ.toSubmodule.smul_mem (v.coeff a - v.coeff b)⁻¹ hsub
  rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at hsmul

private lemma augmentationSubrepresentation_le_of_single_sub_single_mem {F α : Type*} [Ring F]
    [Fintype α] [DecidableEq α]
    {τ : Subrepresentation (Representation.ofMulAction F (alternatingGroup α) α)}
    {a b : α} (hab : a ≠ b) (hmem : (single a 1 - single b 1 : MonoidAlgebra F α) ∈ τ.toSubmodule) :
    augmentationSubrepresentation F (alternatingGroup α) α ≤ τ := by
  have hall : ∀ z : α, (single z 1 - single a 1 : MonoidAlgebra F α) ∈ τ.toSubmodule := fun z ↦ by
    rcases eq_or_ne z a with rfl | hza
    · simp
    · rcases eq_or_ne z b with rfl | hzb
      · simpa using τ.toSubmodule.neg_mem hmem
      · let σ := threeCycleAlt hab hzb.symm
        have hσa : σ • a = b := by
          change (Equiv.swap a b * Equiv.swap b z) a = b
          rw [Equiv.Perm.coe_mul, Function.comp_apply,
            Equiv.swap_apply_of_ne_of_ne hab hza.symm, Equiv.swap_apply_left]
        have hσb : σ • b = z := by
          change (Equiv.swap a b * Equiv.swap b z) b = z
          rw [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne hza hzb]
        have hact := τ.apply_mem_toSubmodule σ hmem
        rw [map_sub, Representation.ofMulAction_single, Representation.ofMulAction_single,
          hσa, hσb] at hact
        have hadd := τ.toSubmodule.add_mem hmem hact
        rw [show (single a 1 - single b 1 : MonoidAlgebra F α) +
            (single b 1 - single z 1) = single a 1 - single z 1 by abel] at hadd
        simpa using τ.toSubmodule.neg_mem hadd
  intro w hw
  have hw' : w ∈ LinearMap.ker (MonoidAlgebra.basis α F).sumCoords :=
    mem_augmentationSubrepresentation_iff.mp hw
  rw [(MonoidAlgebra.basis α F).ker_sumCoords_eq_span a] at hw'
  exact Submodule.span_le.mpr (by rintro _ ⟨z, rfl⟩; exact hall z) hw'

private lemma exists_distinct_four_of_card_le {α : Type*} [Fintype α] (h4 : 4 ≤ Fintype.card α) :
    ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  refine ⟨e ⟨0, by omega⟩, e ⟨1, by omega⟩, e ⟨2, by omega⟩, e ⟨3, by omega⟩, ?_⟩
  simp [Fin.ext_iff]

private lemma augmentationSubrepresentation_le_of_not_mem_invariantLine_alternatingGroup
    {F α : Type*} [Field F] [Fintype α] [DecidableEq α]
    (hcard : 5 ≤ Fintype.card α ∨ (4 ≤ Fintype.card α ∧ (2 : F) ≠ 0))
    {τ : Subrepresentation (Representation.ofMulAction F (alternatingGroup α) α)}
    {v : MonoidAlgebra F α} (hv : v ∈ τ.toSubmodule)
    (hnot : v ∉ invariantLine F (alternatingGroup α) α) :
    augmentationSubrepresentation F (alternatingGroup α) α ≤ τ := by
  have hne_pair : ∃ a b : α, v.coeff a ≠ v.coeff b := by
    by_contra! hall
    have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
    let x₀ := Classical.arbitrary α
    exact hnot (mem_invariantLine_iff.mpr ⟨v.coeff x₀, by ext y; simp [hall x₀ y]⟩)
  by_cases hrep : ∃ a b c : α, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ v.coeff a ≠ v.coeff b ∧ v.coeff b = v.coeff c
  · obtain ⟨a, b, c, hab, hac, hbc, hne, heq⟩ := hrep
    exact augmentationSubrepresentation_le_of_single_sub_single_mem hab
      (single_sub_single_mem_of_three_distinct hv hab hac hbc hne heq)
  · have hinj : ∀ x y : α, x ≠ y → v.coeff x ≠ v.coeff y := fun x y hxy hcoeff ↦ by
      obtain ⟨a, b, hab_c⟩ := hne_pair
      by_cases hax : v.coeff a = v.coeff x
      · have hbx : v.coeff b ≠ v.coeff x := hax ▸ hab_c.symm
        exact hrep ⟨b, x, y, fun h ↦ hbx (by rw [h]), fun h ↦ hbx (by rw [h, hcoeff]), hxy,
          hbx, hcoeff⟩
      · exact hrep ⟨a, x, y, fun h ↦ hax (by rw [h]), fun h ↦ hax (by rw [h, hcoeff]), hxy,
          hax, hcoeff⟩
    obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd⟩ :=
      exists_distinct_four_of_card_le (by omega : 4 ≤ Fintype.card α)
    set u := v - Representation.ofMulAction F (alternatingGroup α) α (threeCycleAlt hab hbc) v
    have hu : u ∈ τ.toSubmodule := Submodule.sub_mem _ hv (τ.apply_mem_toSubmodule _ hv)
    have hucoeff : ∀ z : α, u.coeff z =
        if z = a then v.coeff a - v.coeff c
        else if z = b then v.coeff b - v.coeff a
        else if z = c then v.coeff c - v.coeff b
        else 0 := sub_ofMulAction_threeCycle hab hac hbc v
    have hua : u.coeff a = v.coeff a - v.coeff c := by simp [hucoeff]
    have hub : u.coeff b = v.coeff b - v.coeff a := by simp [hucoeff, hab.symm]
    have huc : u.coeff c = v.coeff c - v.coeff b := by simp [hucoeff, hac.symm, hbc.symm]
    have hud : u.coeff d = 0 := by simp [hucoeff, had.symm, hbd.symm, hcd.symm]
    rcases hcard with hcard5 | ⟨_, h2ne0⟩
    · obtain ⟨e, -, heabcd⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {a, b, c, d})
        (t := Finset.univ) (by
          have hle : ({a, b, c, d} : Finset α).card ≤ 4 :=
            (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
              ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)))
          rw [Finset.card_univ]; omega)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at heabcd
      have hue : u.coeff e = 0 := by simp [hucoeff, heabcd.1, heabcd.2.1, heabcd.2.2.1]
      exact augmentationSubrepresentation_le_of_single_sub_single_mem had
        (single_sub_single_mem_of_three_distinct hu had (Ne.symm heabcd.1) (Ne.symm heabcd.2.2.2)
          (by rw [hua, hud]; exact sub_ne_zero.mpr (hinj a c hac)) (hud.trans hue.symm))
    · let δ : alternatingGroup α :=
        ⟨Equiv.swap a b * Equiv.swap c d, by
          rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap hab,
            Equiv.Perm.sign_swap hcd]; decide⟩
      have hδinv : δ⁻¹.val = Equiv.swap c d * Equiv.swap a b := by
        change (Equiv.swap a b * Equiv.swap c d)⁻¹ = _
        rw [mul_inv_rev, Equiv.swap_inv, Equiv.swap_inv]
      set u' := u + Representation.ofMulAction F (alternatingGroup α) α δ u
      have hu' : u' ∈ τ.toSubmodule := Submodule.add_mem _ hu (τ.apply_mem_toSubmodule δ hu)
      have hu'_coeff (z : α) : u'.coeff z = u.coeff z + u.coeff (δ⁻¹.val z) := by
        rw [MonoidAlgebra.coeff_add, add_apply, Representation.coeff_ofMulAction]; rfl
      have hu'a : u'.coeff a = -u.coeff c := by
        rw [hu'_coeff, hδinv, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne hbc hbd, hua, hub, huc]; ring
      have hu'b : u'.coeff b = -u.coeff c := by
        rw [hu'_coeff, hδinv, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne hac had, hua, hub, huc]; ring
      have hu'c : u'.coeff c = u.coeff c := by
        rw [hu'_coeff, hδinv, Equiv.Perm.coe_mul, Function.comp_apply,
          Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm, Equiv.swap_apply_left, hud, add_zero]
      have hne_ca : u'.coeff c ≠ u'.coeff a := fun h ↦ by
        rw [hu'c, hu'a] at h
        have h2 : (2 : F) * u.coeff c = 0 := by linear_combination h
        exact (mul_eq_zero.mp h2).elim h2ne0 (huc ▸ sub_ne_zero.mpr (hinj c b hbc.symm))
      exact augmentationSubrepresentation_le_of_single_sub_single_mem hac.symm
        (single_sub_single_mem_of_three_distinct hu' hac.symm hbc.symm hab hne_ca
          (hu'a.trans hu'b.symm))

/-- For any finite type $\alpha$ with $\lvert \alpha \rvert \ge 4$ and any field $F$ with
$(\lvert \alpha \rvert : F) \ne 0$, the augmentation subrepresentation of $A_\alpha$ is an atom of
the lattice of subrepresentations of $F[\alpha]$. -/
theorem isAtom_augmentationSubrepresentation_alternatingGroup {F α : Type*} [Field F] [Fintype α]
    [DecidableEq α] (h4 : 4 ≤ Fintype.card α) (hchar : (Fintype.card α : F) ≠ 0) :
    IsAtom (augmentationSubrepresentation F (alternatingGroup α) α) := by
  have hcard_cond : 5 ≤ Fintype.card α ∨ (4 ≤ Fintype.card α ∧ (2 : F) ≠ 0) := by
    by_cases h5 : 5 ≤ Fintype.card α
    · exact Or.inl h5
    · refine Or.inr ⟨h4, fun h2 ↦ hchar ?_⟩
      rw [show Fintype.card α = 4 by omega]
      calc ((4 : ℕ) : F) = 2 * 2 := by norm_num
        _ = 0 := by rw [h2, mul_zero]
  obtain ⟨x₀, y₀, hx₀y₀⟩ := Fintype.exists_pair_of_one_lt_card (α := α) (by omega)
  refine ⟨fun hbot ↦ ?_, fun τ hτ ↦ ?_⟩
  · have hmem : (single x₀ 1 - single y₀ 1 : MonoidAlgebra F α) ∈
        augmentationSubrepresentation F (alternatingGroup α) α :=
      single_sub_single_mem_augmentationSubrepresentation x₀ y₀
    rw [hbot] at hmem
    exact sub_ne_zero.mpr ((MonoidAlgebra.single_left_injective one_ne_zero).ne hx₀y₀)
      ((Submodule.mem_bot F).mp hmem)
  · by_contra hτbot
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (fun hc ↦ hτbot (Subrepresentation.toSubmodule_injective hc))
    have hnotU : v ∉ invariantLine F (alternatingGroup α) α := fun hvU ↦ by
      obtain ⟨c, rfl⟩ := mem_invariantLine_iff.mp hvU
      have hsum := mem_augmentationSubrepresentation_iff.mp (hτ.le hv)
      rw [map_smul, sumCoords_basis_permutationSum, smul_eq_mul] at hsum
      exact hv0 (by rw [(mul_eq_zero.mp hsum).resolve_right hchar, zero_smul])
    exact hτ.ne (le_antisymm hτ.le
      (augmentationSubrepresentation_le_of_not_mem_invariantLine_alternatingGroup
        hcard_cond hv hnotU))

/-- For $\lvert \alpha \rvert \ge 4$ and any field $F$ with $(\lvert \alpha \rvert : F) \ne 0$, the
augmentation subrepresentation $W$ of the alternating group $A_\alpha$ is irreducible (of dimension
$\lvert \alpha \rvert - 1$). -/
theorem isIrreducible_augmentationSubrepresentation_alternatingGroup {F α : Type*} [Field F]
    [Fintype α] [DecidableEq α] (h4 : 4 ≤ Fintype.card α) (hchar : (Fintype.card α : F) ≠ 0) :
    (augmentationSubrepresentation F (alternatingGroup α) α).toRepresentation.IsIrreducible :=
  Representation.isIrreducible_toRepresentation_of_isAtom
    (isAtom_augmentationSubrepresentation_alternatingGroup h4 hchar)

/-- For $\lvert \alpha \rvert \ge 5$ and any field $F$, every $A_\alpha$-subrepresentation
contained in the augmentation subrepresentation $W$ is $\bot$, the invariant line $U$, or $W$. -/
theorem eq_bot_or_eq_invariantLine_or_eq_top_of_le_augmentationSubrepresentation_alternating
    {F α : Type*} [Field F] [Fintype α] [DecidableEq α] (h5 : 5 ≤ Fintype.card α)
    {τ : Subrepresentation (Representation.ofMulAction F (alternatingGroup α) α)}
    (hτ : τ ≤ augmentationSubrepresentation F (alternatingGroup α) α) :
    τ = ⊥ ∨ τ = invariantLine F (alternatingGroup α) α ∨
      τ = augmentationSubrepresentation F (alternatingGroup α) α := by
  by_cases hleU : τ ≤ invariantLine F (alternatingGroup α) α
  · have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
    have hatom : IsAtom (invariantLine F (alternatingGroup α) α).toSubmodule :=
      Submodule.isAtom_iff_finrank_eq_one.mpr (finrank_invariantLine F (alternatingGroup α) α)
    rcases eq_or_lt_of_le (Subrepresentation.toSubmodule_le_toSubmodule.mpr hleU) with h | h
    · exact Or.inr (Or.inl (Subrepresentation.toSubmodule_injective h))
    · exact Or.inl (Subrepresentation.toSubmodule_injective
        ((hatom.2 _ h).trans Subrepresentation.toSubmodule_bot.symm))
  · obtain ⟨v, hvτ, hvU⟩ := not_le_iff_exists_mem_notMem.mp hleU
    exact Or.inr (Or.inr (le_antisymm hτ
      (augmentationSubrepresentation_le_of_not_mem_invariantLine_alternatingGroup
        (Or.inl h5) hvτ hvU)))

private lemma invariantLineInAugmentation_ne_top {F G α : Type*} [Field F] [Group G] [MulAction G α]
    [Fintype α] (h3 : 3 ≤ Fintype.card α) (hchar : (Fintype.card α : F) = 0) :
    invariantLineInAugmentation F G α hchar ≠ ⊤ := fun htop ↦ by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have hdim := congrArg (fun S : Subrepresentation _ ↦ Module.finrank F S.toSubmodule) htop
  rw [finrank_invariantLineInAugmentation hchar, Subrepresentation.toSubmodule_top,
    finrank_top, finrank_augmentationSubrepresentation] at hdim
  omega

private noncomputable def mapSubtypeSubrep {F G α : Type*} [Ring F] [Group G] [MulAction G α]
    (R : Subrepresentation (augmentationSubrepresentation F G α).toRepresentation) :
    Subrepresentation (Representation.ofMulAction F G α) where
  toSubmodule := R.toSubmodule.map (augmentationSubrepresentation F G α).toSubmodule.subtype
  apply_mem_toSubmodule g _ hv := by
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hv
    exact Submodule.mem_map.mpr
      ⟨(augmentationSubrepresentation F G α).toRepresentation g w, R.apply_mem_toSubmodule g hw,
        rfl⟩

/-- For $\lvert \alpha \rvert \ge 5$ and any field $F$ with $(\lvert \alpha \rvert : F) = 0$, the
modular augmentation quotient $W / U$ of $A_\alpha$ is irreducible (of dimension
$\lvert \alpha \rvert - 2$). -/
theorem isIrreducible_augmentationQuotient_alternatingGroup {F α : Type*} [Field F] [Fintype α]
    [DecidableEq α] (h5 : 5 ≤ Fintype.card α) (hchar : (Fintype.card α : F) = 0) :
    (augmentationQuotient F (alternatingGroup α) α hchar).IsIrreducible := by
  rw [augmentationQuotient_def, Subrepresentation.isIrreducible_quotient_iff_isCoatom]
  refine ⟨invariantLineInAugmentation_ne_top (by omega) hchar, fun R hR ↦ ?_⟩
  let R_amb := mapSubtypeSubrep R
  have hR_le_W : R_amb ≤ augmentationSubrepresentation F (alternatingGroup α) α := by
    rintro _ ⟨w, -, rfl⟩; exact w.property
  have hnotU : ¬ R_amb ≤ invariantLine F (alternatingGroup α) α := fun hleU ↦
    hR.not_ge fun w hw ↦ (mem_invariantLineInAugmentation_iff hchar).mpr
      (hleU (Submodule.mem_map.mpr ⟨w, hw, rfl⟩))
  rcases eq_bot_or_eq_invariantLine_or_eq_top_of_le_augmentationSubrepresentation_alternating
      h5 hR_le_W with hbot | hU | hW
  · exact absurd (hbot ▸ bot_le) hnotU
  · exact absurd (hU ▸ le_rfl) hnotU
  · refine Subrepresentation.toSubmodule_injective (eq_top_iff.mpr fun w _ ↦ ?_)
    obtain ⟨w', hw', hval⟩ :=
        Submodule.mem_map.mp (hW.symm ▸ w.property : (w : MonoidAlgebra F α) ∈ R_amb)
    exact Subtype.ext hval ▸ hw'

/-- For $\lvert \alpha \rvert \ge 3$ and any field $F$ with $(\lvert \alpha \rvert : F) = 0$, the
modular augmentation quotient $W / U$ of the symmetric group $S_\alpha$ is irreducible (of dimension
$\lvert \alpha \rvert - 2$). -/
theorem isIrreducible_augmentationQuotient_perm {F α : Type*} [Field F] [Fintype α]
    (h3 : 3 ≤ Fintype.card α) (hchar : (Fintype.card α : F) = 0) :
    (augmentationQuotient F (Equiv.Perm α) α hchar).IsIrreducible := by
  classical
  rw [augmentationQuotient_def, Subrepresentation.isIrreducible_quotient_iff_isCoatom]
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  refine ⟨invariantLineInAugmentation_ne_top h3 hchar, fun R hR ↦ ?_⟩
  let R_amb := mapSubtypeSubrep R
  obtain ⟨w, hwR, hwU⟩ := not_le_iff_exists_mem_notMem.mp hR.not_ge
  obtain ⟨x, y, hxy_coeff⟩ :
      ∃ x y : α, (w : MonoidAlgebra F α).coeff x ≠ (w : MonoidAlgebra F α).coeff y := by
    by_contra! hall
    let x₀ := Classical.arbitrary α
    exact hwU ((mem_invariantLineInAugmentation_iff hchar).mpr
      (mem_invariantLine_iff.mpr ⟨(w : MonoidAlgebra F α).coeff x₀, by ext y; simp [hall x₀ y]⟩))
  have hxy : x ≠ y := fun h ↦ hxy_coeff (by rw [h])
  have hw_amb : (w : MonoidAlgebra F α) ∈ R_amb.toSubmodule := Submodule.mem_map.mpr ⟨w, hwR, rfl⟩
  have hsub := Submodule.sub_mem _ hw_amb (R_amb.apply_mem_toSubmodule (Equiv.swap x y) hw_amb)
  rw [sub_ofMulAction_swap] at hsub
  have hdiff : (single x 1 - single y 1 : MonoidAlgebra F α) ∈ R_amb.toSubmodule := by
    have hsmul := R_amb.toSubmodule.smul_mem
      ((w : MonoidAlgebra F α).coeff x - (w : MonoidAlgebra F α).coeff y)⁻¹ hsub
    rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hxy_coeff), one_smul] at hsmul
  have hall : ∀ z : α, (single z 1 - single x 1 : MonoidAlgebra F α) ∈ R_amb.toSubmodule := by
    intro z; rcases eq_or_ne z x with rfl | hzx
    · simp
    · have hm := R_amb.apply_mem_toSubmodule (Equiv.swap y z) hdiff
      rw [map_sub, Representation.ofMulAction_single, Representation.ofMulAction_single,
        Equiv.Perm.smul_def, Equiv.swap_apply_of_ne_of_ne hxy hzx.symm, Equiv.Perm.smul_def,
        Equiv.swap_apply_left] at hm
      simpa using R_amb.toSubmodule.neg_mem hm
  refine Subrepresentation.toSubmodule_injective (eq_top_iff.mpr fun u _ ↦ ?_)
  have hu' : (u : MonoidAlgebra F α) ∈ LinearMap.ker (MonoidAlgebra.basis α F).sumCoords :=
    mem_augmentationSubrepresentation_iff.mp u.property
  rw [(MonoidAlgebra.basis α F).ker_sumCoords_eq_span x] at hu'
  obtain ⟨u', hu', hval⟩ := Submodule.mem_map.mp
    (Submodule.span_le.mpr (by rintro _ ⟨z, rfl⟩; exact hall z) hu')
  exact Subtype.ext hval ▸ hu'

end ModularIrreducibility

end Representation

/-! ## 5. Fixed-Point-Freeness of Prime-Order Elements on $W$ and $W / U$ -/

section PrimeOrderFixedPointFree

private lemma cycleOf_card_eq_prime_of_orderOf_eq_prime {α : Type*} [Fintype α] [DecidableEq α]
    {p : ℕ} (hp : p.Prime) {g : Equiv.Perm α} (hg : orderOf g = p) :
    ∃ x₀ : α, (g.cycleOf x₀).IsCycle ∧ (g.cycleOf x₀).supportFinset.card = p := by
  have hg1 : g ≠ 1 := fun h ↦ hp.ne_one (by rw [← hg, h, orderOf_one])
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : α, g x₀ ≠ x₀ := by by_contra! h; exact hg1 (Equiv.ext h)
  have hcyc : (g.cycleOf x₀).IsCycle := Equiv.Perm.isCycle_cycleOf g hx₀
  have hpow : (g.cycleOf x₀) ^ p = 1 := by
    ext y; by_cases hy : g.SameCycle x₀ y
    · rw [hy.cycleOf_eq, Equiv.Perm.cycleOf_pow_apply_self, ← hg, pow_orderOf_eq_one]
    · have hfix : (g.cycleOf x₀) y = y := Equiv.Perm.cycleOf_apply_of_not_sameCycle hy
      have hfixk : ∀ k : ℕ, ((g.cycleOf x₀) ^ k) y = y := fun k ↦ by
        induction k with
        | zero => rfl
        | succ k ih => rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply, ih, hfix]
      rw [hfixk p]; rfl
  have hord : orderOf (g.cycleOf x₀) = p :=
    (hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hpow)).resolve_left
      (mt orderOf_eq_one_iff.mp hcyc.ne_one)
  exact ⟨x₀, hcyc, by rw [← hcyc.orderOf, hord]⟩

private lemma coeff_eq_on_support_cycleOf_of_ofMulAction_fixed {F α : Type*} [Ring F]
    [Fintype α] [DecidableEq α] {g : Equiv.Perm α} {v : MonoidAlgebra F α}
    (hv : Representation.ofMulAction F (Equiv.Perm α) α g v = v) (x₀ : α)
    {y : α} (hy : y ∈ (g.cycleOf x₀).supportFinset) : v.coeff y = v.coeff x₀ := by
  have hpow : ∀ k : ℕ, Representation.ofMulAction F (Equiv.Perm α) α (g ^ k) v = v := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', map_mul, mul_apply_eq_comp, ih, hv]
  have hx₀ : x₀ ∈ (g.cycleOf x₀).supportFinset := by
    by_contra hx
    have hfix : g.cycleOf x₀ x₀ = x₀ := Equiv.Perm.notMem_supportFinset_iff.mp hx
    rw [Equiv.Perm.cycleOf_apply_self] at hfix
    rw [(Equiv.Perm.cycleOf_eq_one_iff g).mpr hfix, Equiv.Perm.supportFinset_one] at hy
    exact Finset.notMem_empty y hy
  obtain ⟨k, -, hk⟩ := (g.isCycleOn_supportFinset_cycleOf x₀).exists_pow_eq hx₀ hy
  have hc := congrArg (fun w : MonoidAlgebra F α ↦ w.coeff y) (hpow k)
  rw [Representation.coeff_ofMulAction,
    show (g ^ k)⁻¹ • y = x₀ by
      rw [Equiv.Perm.smul_def, ← hk]; exact Equiv.symm_apply_apply _ _] at hc
  exact hc.symm

namespace Equiv.Perm

/-- Over any field $F$ with $(p : F) \ne 0$, every permutation $g \in S_\alpha$ of prime order $p$
on a $p$-element set $\alpha$ acts fixed-point-freely on the augmentation subrepresentation $W$. -/
theorem augmentationSubrepresentation_fixedSubspace_eq_bot_of_orderOf_eq_prime
    {F α : Type*} [Field F] [Fintype α] {p : ℕ} (hp : p.Prime)
    (hcard : Fintype.card α = p) (hpF : (p : F) ≠ 0)
    {g : Equiv.Perm α} (hg : orderOf g = p) :
    (TauCeti.augmentationSubrepresentation F (Equiv.Perm α) α).toRepresentation.fixedSubspace g =
      ⊥ := by
  classical
  refine (Submodule.eq_bot_iff _).mpr fun v hv ↦ Subtype.ext ?_
  rw [Representation.mem_fixedSubspace_iff] at hv
  have hv' : Representation.ofMulAction F (Equiv.Perm α) α g v.val = v.val :=
      congrArg Subtype.val hv
  obtain ⟨x₀, -, hsupp_card⟩ := cycleOf_card_eq_prime_of_orderOf_eq_prime hp hg
  have hsupp_univ : (g.cycleOf x₀).supportFinset = Finset.univ :=
    Finset.eq_univ_of_card _ (hsupp_card.trans hcard.symm)
  have hvec : (v : MonoidAlgebra F α) =
      (v : MonoidAlgebra F α).coeff x₀ • TauCeti.permutationSum F α := by
    ext y
    simp [coeff_eq_on_support_cycleOf_of_ofMulAction_fixed hv' x₀
      (hsupp_univ.symm ▸ Finset.mem_univ y)]
  have hsum := TauCeti.mem_augmentationSubrepresentation_iff.mp v.property
  rw [hvec, map_smul, TauCeti.sumCoords_basis_permutationSum, hcard, smul_eq_mul] at hsum
  rw [hvec, (mul_eq_zero.mp hsum).resolve_right hpF, zero_smul]; rfl

/-- Over any field $F$ with $(p + 1 : F) = 0$, every permutation $g \in S_\alpha$ of prime order $p$
on a $(p + 1)$-element set $\alpha$ acts fixed-point-freely on the modular augmentation quotient
$W / U$. -/
theorem augmentationQuotient_fixedSubspace_eq_bot_of_orderOf_eq_prime
    {F α : Type*} [Field F] [Fintype α] {p : ℕ} (hp : p.Prime)
    (hcard : Fintype.card α = p + 1) (hchar : (Fintype.card α : F) = 0)
    {g : Equiv.Perm α} (hg : orderOf g = p) :
    (Representation.augmentationQuotient F (Equiv.Perm α) α hchar).fixedSubspace g = ⊥ := by
  classical
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have hp_neg1 : (p : F) = -1 :=
    eq_neg_of_add_eq_zero_left (by simpa [hcard, Nat.cast_add, Nat.cast_one] using hchar)
  have hpF : (p : F) ≠ 0 := by rw [hp_neg1]; exact neg_ne_zero.mpr one_ne_zero
  refine (Submodule.eq_bot_iff _).mpr fun q hq ↦ ?_
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [Representation.mem_fixedSubspace_iff, Representation.augmentationQuotient_apply_mk,
    Submodule.Quotient.eq] at hq
  obtain ⟨t, ht⟩ := TauCeti.mem_invariantLine_iff.mp
    ((Representation.mem_invariantLineInAugmentation_iff hchar).mp hq)
  have hstep : Representation.ofMulAction F (Equiv.Perm α) α g v.val =
      v.val + t • TauCeti.permutationSum F α := eq_add_of_sub_eq' ht.symm
  have hiter : ∀ k : ℕ, Representation.ofMulAction F (Equiv.Perm α) α (g ^ k) v.val =
      v.val + ((k : F) * t) • TauCeti.permutationSum F α := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', map_mul, mul_apply_eq_comp, ih, map_add, map_smul,
        TauCeti.ofMulAction_permutationSum, hstep, add_assoc, ← add_smul]
      congr 2; push_cast; ring
  have hp_iter := hiter p
  rw [← hg, pow_orderOf_eq_one, map_one, one_apply_eq_self] at hp_iter
  have ht0 : t = 0 := by
    have hpt : ((p : F) * t) • TauCeti.permutationSum F α = 0 := by
      have h := eq_sub_of_add_eq' (show v.val + ((p : F) * t) • TauCeti.permutationSum F α =
          v.val by
        rw [← hg]; exact hp_iter.symm)
      rwa [sub_self] at h
    exact (mul_eq_zero.mp
      ((smul_eq_zero.mp hpt).resolve_right TauCeti.permutationSum_ne_zero)).resolve_left hpF
  have hgv : Representation.ofMulAction F (Equiv.Perm α) α g v.val = v.val := by
    rw [hstep, ht0, zero_smul, add_zero]
  obtain ⟨x₀, -, hsupp_card⟩ := cycleOf_card_eq_prime_of_orderOf_eq_prime hp hg
  obtain ⟨x₁, hx₁_eq⟩ :=
      Finset.card_eq_one.mp (show (Finset.univ \ (g.cycleOf x₀).supportFinset).card = 1
    by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard, hsupp_card]
       omega)
  have hx₁_not : x₁ ∉ (g.cycleOf x₀).supportFinset := (Finset.mem_sdiff.mp (by rw [hx₁_eq]; simp)).2
  have hpart : ∀ y : α, y ≠ x₁ → y ∈ (g.cycleOf x₀).supportFinset := fun y hy ↦ by
    by_contra hnot
    exact hy (Finset.mem_singleton.mp (hx₁_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hnot⟩))
  have hsupp_eq : (g.cycleOf x₀).supportFinset = Finset.univ.erase x₁ := by
    ext y; simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun hy heq ↦ hx₁_not (heq ▸ hy), hpart y⟩
  have hsum : ∑ y : α, (v : MonoidAlgebra F α).coeff y = 0 := by
    have h := TauCeti.mem_augmentationSubrepresentation_iff.mp v.property
    rw [Module.Basis.coe_sumCoords] at h; dsimp only at h
    rwa [MonoidAlgebra.basis_repr, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at h
  have hsplit := Finset.add_sum_erase Finset.univ (fun y : α ↦ (v : MonoidAlgebra F α).coeff y)
    (Finset.mem_univ x₁)
  rw [← hsupp_eq, Finset.sum_congr rfl fun _ hy ↦
      coeff_eq_on_support_cycleOf_of_ofMulAction_fixed hgv x₀ hy,
    Finset.sum_const, hsupp_card, nsmul_eq_mul, hsum, hp_neg1] at hsplit
  have hx₁_coeff : (v : MonoidAlgebra F α).coeff x₁ = (v : MonoidAlgebra F α).coeff x₀ := by
    linear_combination hsplit
  refine (Submodule.Quotient.mk_eq_zero _).mpr
    ((Representation.mem_invariantLineInAugmentation_iff hchar).mpr
      (TauCeti.mem_invariantLine_iff.mpr ⟨(v : MonoidAlgebra F α).coeff x₀, ?_⟩))
  ext y; by_cases hy : y = x₁
  · subst hy; simp [hx₁_coeff]
  · simp [coeff_eq_on_support_cycleOf_of_ofMulAction_fixed hgv x₀ (hpart y hy)]

end Equiv.Perm

namespace alternatingGroup

/-- Over any field $F$ with $(p : F) \ne 0$, every element $g \in A_\alpha$ of prime order $p$ on a
$p$-element set $\alpha$ acts fixed-point-freely on the augmentation subrepresentation $W$. -/
theorem augmentationSubrepresentation_fixedSubspace_eq_bot_of_orderOf_eq_prime
    {F α : Type*} [Field F] [Fintype α] [DecidableEq α] {p : ℕ} (hp : p.Prime)
    (hcard : Fintype.card α = p) (hpF : (p : F) ≠ 0)
    {g : alternatingGroup α} (hg : orderOf g = p) :
    (TauCeti.augmentationSubrepresentation F (alternatingGroup α) α).toRepresentation.fixedSubspace
        g = ⊥ := by
  have hbot := Equiv.Perm.augmentationSubrepresentation_fixedSubspace_eq_bot_of_orderOf_eq_prime
    hp hcard hpF ((Subgroup.orderOf_coe g).trans hg)
  refine (Submodule.eq_bot_iff _).mpr fun v hv ↦ Subtype.ext ?_
  rw [Representation.mem_fixedSubspace_iff] at hv
  let v' : (TauCeti.augmentationSubrepresentation F (Equiv.Perm α) α).toSubmodule :=
    ⟨v.val, TauCeti.mem_augmentationSubrepresentation_iff.mpr
      (TauCeti.mem_augmentationSubrepresentation_iff.mp v.property)⟩
  have hv' : v' ∈ (TauCeti.augmentationSubrepresentation F (Equiv.Perm α)
      α).toRepresentation.fixedSubspace g.val := by
    rw [Representation.mem_fixedSubspace_iff]
    exact Subtype.ext (show Representation.ofMulAction F (Equiv.Perm α) α g.val v.val = v.val from
      congrArg Subtype.val hv)
  rw [hbot, Submodule.mem_bot] at hv'
  exact show (v : MonoidAlgebra F α) = 0 from congrArg Subtype.val hv'

/-- Over any field $F$ with $(p + 1 : F) = 0$, every element $g \in A_\alpha$ of prime order $p$ on
a $(p + 1)$-element set $\alpha$ acts fixed-point-freely on the modular augmentation quotient
$W / U$. -/
theorem augmentationQuotient_fixedSubspace_eq_bot_of_orderOf_eq_prime
    {F α : Type*} [Field F] [Fintype α] [DecidableEq α] {p : ℕ} (hp : p.Prime)
    (hcard : Fintype.card α = p + 1) (hchar : (Fintype.card α : F) = 0)
    {g : alternatingGroup α} (hg : orderOf g = p) :
    (Representation.augmentationQuotient F (alternatingGroup α) α hchar).fixedSubspace g = ⊥ := by
  have hbot := Equiv.Perm.augmentationQuotient_fixedSubspace_eq_bot_of_orderOf_eq_prime
    hp hcard hchar ((Subgroup.orderOf_coe g).trans hg)
  refine (Submodule.eq_bot_iff _).mpr fun q hq ↦ ?_
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [Representation.mem_fixedSubspace_iff, Representation.augmentationQuotient_apply_mk,
    Submodule.Quotient.eq] at hq
  have hq' := (Representation.mem_invariantLineInAugmentation_iff hchar).mp hq
  let v' : (TauCeti.augmentationSubrepresentation F (Equiv.Perm α) α).toSubmodule :=
    ⟨v.val, TauCeti.mem_augmentationSubrepresentation_iff.mpr
      (TauCeti.mem_augmentationSubrepresentation_iff.mp v.property)⟩
  have hv' : Submodule.Quotient.mk v' ∈
      (Representation.augmentationQuotient F (Equiv.Perm α) α hchar).fixedSubspace g.val := by
    rw [Representation.mem_fixedSubspace_iff, Representation.augmentationQuotient_apply_mk,
      Submodule.Quotient.eq]
    exact (Representation.mem_invariantLineInAugmentation_iff hchar).mpr
      (TauCeti.mem_invariantLine_iff.mpr (TauCeti.mem_invariantLine_iff.mp hq'))
  rw [hbot, Submodule.mem_bot, Submodule.Quotient.mk_eq_zero] at hv'
  have hmem := (Representation.mem_invariantLineInAugmentation_iff hchar).mp hv'
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    ((Representation.mem_invariantLineInAugmentation_iff hchar).mpr
      (TauCeti.mem_invariantLine_iff.mpr (TauCeti.mem_invariantLine_iff.mp hmem)))

/-- For every prime $p \ge 5$, there exists a simple finite-dimensional complex representation of
$A_p$ of dimension $p - 1$ on which every element of order $p$ acts without nonzero fixed points. -/
theorem exists_simple_fdRep_complex_fixedSubspace_eq_bot_of_prime
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∃ V : FDRep ℂ (alternatingGroup (Fin p)),
      CategoryTheory.Simple V ∧
      Module.finrank ℂ V = p - 1 ∧
      ∀ g : alternatingGroup (Fin p), orderOf g = p →
        Representation.fixedSubspace V.ρ g = ⊥ := by
  let W := TauCeti.augmentationSubrepresentation ℂ (alternatingGroup (Fin p)) (Fin p)
  have hcard : Fintype.card (Fin p) = p := Fintype.card_fin p
  refine ⟨FDRep.of W.toRepresentation,
    (FDRep.simple_iff_isIrreducible (FDRep.of W.toRepresentation)).mpr
      (Representation.isIrreducible_augmentationSubrepresentation_alternatingGroup (α := Fin p)
        (by omega) (by rw [hcard]; exact Nat.cast_ne_zero.mpr hp.ne_zero)),
    by change Module.finrank ℂ W.toSubmodule = p - 1
       rw [TauCeti.finrank_augmentationSubrepresentation, hcard],
    fun _ hg ↦
      augmentationSubrepresentation_fixedSubspace_eq_bot_of_orderOf_eq_prime
        hp hcard (Nat.cast_ne_zero.mpr hp.ne_zero) hg⟩

end alternatingGroup

end PrimeOrderFixedPointFree

namespace Representation
open TauCeti

/-- For $A_4$ over $\mathbb{F}_2$, the $2$-dimensional modular augmentation quotient $W / U$ is
irreducible. -/
theorem isIrreducible_augmentationQuotient_alternatingGroup_fin_four_zmodTwo :
    (augmentationQuotient (ZMod 2) (alternatingGroup (Fin 4)) (Fin 4)
      (by decide)).IsIrreducible := by
  let hchar : (Fintype.card (Fin 4) : ZMod 2) = 0 := by decide
  let ρ := augmentationQuotient (ZMod 2) (alternatingGroup (Fin 4)) (Fin 4) hchar
  let Q := (augmentationSubrepresentation (ZMod 2) (alternatingGroup (Fin 4))
    (Fin 4)).toSubmodule ⧸ (invariantLineInAugmentation (ZMod 2)
      (alternatingGroup (Fin 4)) (Fin 4) hchar).toSubmodule
  have hdim : Module.finrank (ZMod 2) Q = 2 := by rw [finrank_augmentationQuotient]; decide
  have : Nontrivial Q := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank (ZMod 2) Q)
  refine ⟨fun T ↦ ?_⟩
  by_cases hT0 : T = ⊥
  · exact Or.inl hT0
  by_cases hT1 : T = ⊤
  · exact Or.inr hT1
  exfalso
  obtain ⟨v, hvT, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun h ↦ hT0 (Subrepresentation.toSubmodule_injective h))
  have hT_pos : 0 < Module.finrank (ZMod 2) T.toSubmodule :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v, hvT⟩, fun h ↦ hv0 (congrArg Subtype.val h)⟩
  have hT_lt : Module.finrank (ZMod 2) T.toSubmodule < Module.finrank (ZMod 2) Q :=
    Submodule.finrank_lt (fun h ↦ hT1 (Subrepresentation.toSubmodule_injective h))
  have hspan : Submodule.span (ZMod 2) {v} = T.toSubmodule :=
    Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hvT)
      (by rw [finrank_span_singleton hv0]; omega)
  let g : alternatingGroup (Fin 4) :=
    ⟨Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 2, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
  have hg3 : orderOf g = 3 := by
    rw [← Subgroup.orderOf_coe]
    exact (Nat.prime_three.eq_one_or_self_of_dvd _
      (orderOf_dvd_of_pow_eq_one (by decide : g.val ^ 3 = 1))).resolve_left
      (mt orderOf_eq_one_iff.mp (by decide))
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan ▸ T.apply_mem_toSubmodule g hvT)
  have hc1 : c = 1 := by
    fin_cases c
    · exfalso
      have hv_eq := congrArg (ρ g⁻¹) (show ρ g v = 0 by rw [← hc]; exact zero_smul (ZMod 2) v)
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self,
        map_zero] at hv_eq
      exact hv0 hv_eq
    · rfl
  have hfix : v ∈ ρ.fixedSubspace g := by
    rw [mem_fixedSubspace_iff, ← hc, hc1, one_smul]
  rw [alternatingGroup.augmentationQuotient_fixedSubspace_eq_bot_of_orderOf_eq_prime
    Nat.prime_three (by decide : Fintype.card (Fin 4) = 3 + 1) hchar hg3] at hfix
  exact hv0 hfix

/-- For every odd prime $p$ and every prime $q \mid (p + 1)$, the modular augmentation quotient
$W / U$ of $A_{p+1}$ over $\mathbb{F}_q$ is irreducible of dimension $p - 1$. -/
theorem isIrreducible_augmentationQuotient_alternatingGroup_zmod_of_prime_dvd_succ
    {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) [Fact q.Prime] (hdvd : q ∣ p + 1)
    (hchar : (Fintype.card (Fin (p + 1)) : ZMod q) = 0 := by
      rw [Fintype.card_fin]; exact (ZMod.natCast_eq_zero_iff (p + 1) q).mpr hdvd) :
    (augmentationQuotient (ZMod q) (alternatingGroup (Fin (p + 1))) (Fin (p + 1))
      hchar).IsIrreducible := by
  have hq : q.Prime := Fact.out
  by_cases hp3 : p = 3
  · subst hp3
    have hq2 : q = 2 := by
      have := Nat.le_of_dvd (by decide) hdvd; have := hq.two_le
      interval_cases q
      · rfl
      · exfalso; norm_num at hdvd
      · exfalso; exact absurd hq (by decide)
    subst hq2; exact isIrreducible_augmentationQuotient_alternatingGroup_fin_four_zmodTwo
  · exact isIrreducible_augmentationQuotient_alternatingGroup
      (by rw [Fintype.card_fin]; have := hp.two_le; omega) hchar

/-! ## 6. Concrete Nontrivial Witnesses -/

section Witnesses

/-- Negative witness on $A_5$ over $\mathbb{F}_5$: when $(5 : \mathbb{F}_5) = 0$, the augmentation
subrepresentation $W$ is not irreducible because it contains the $1$-dimensional invariant line. -/
theorem not_isIrreducible_augmentationSubrepresentation_alternatingGroup_fin_five_zmodFive :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    ¬ (augmentationSubrepresentation (ZMod 5) (alternatingGroup (Fin 5))
        (Fin 5)).toRepresentation.IsIrreducible := by
  intro _ hirr
  have hchar : (Fintype.card (Fin 5) : ZMod 5) = 0 := by rw [Fintype.card_fin, ZMod.natCast_self]
  rcases hirr.eq_bot_or_eq_top
      (invariantLineInAugmentation (ZMod 5) (alternatingGroup (Fin 5)) (Fin 5) hchar) with h | h <;>
    (have hdim := congrArg (fun S : Subrepresentation _ ↦ Module.finrank (ZMod 5) S.toSubmodule) h;
     simp [finrank_invariantLineInAugmentation, finrank_augmentationSubrepresentation] at hdim)

/-- Concrete witness on $A_5$ over $\mathbb{F}_5$: the modular augmentation quotient $W / U$ is
irreducible of dimension $3$. -/
theorem isIrreducible_augmentationQuotient_alternatingGroup_fin_five_zmodFive :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    (augmentationQuotient (ZMod 5) (alternatingGroup (Fin 5)) (Fin 5)
      (by rw [Fintype.card_fin, ZMod.natCast_self])).IsIrreducible ∧
      Module.finrank (ZMod 5)
        ((augmentationSubrepresentation (ZMod 5) (alternatingGroup (Fin 5)) (Fin 5)).toSubmodule ⧸
          (invariantLineInAugmentation (ZMod 5) (alternatingGroup (Fin 5)) (Fin 5)
            (by rw [Fintype.card_fin, ZMod.natCast_self])).toSubmodule) = 3 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact ⟨isIrreducible_augmentationQuotient_alternatingGroup (α := Fin 5) (by decide)
      (by rw [Fintype.card_fin, ZMod.natCast_self]), by rw [finrank_augmentationQuotient]; decide⟩

/-- Concrete witness on $A_5$ over $\mathbb{F}_2$: the $4$-dimensional augmentation
subrepresentation $W$ is irreducible and every element of order $5$ acts fixed-point-freely. -/
theorem isIrreducible_augmentationSubrepresentation_alternatingGroup_fin_five_zmodTwo :
    (augmentationSubrepresentation (ZMod 2) (alternatingGroup (Fin 5))
        (Fin 5)).toRepresentation.IsIrreducible ∧
      Module.finrank (ZMod 2)
        (augmentationSubrepresentation (ZMod 2) (alternatingGroup (Fin 5)) (Fin 5)).toSubmodule =
          4 ∧
      ∀ g : alternatingGroup (Fin 5), orderOf g = 5 →
        (augmentationSubrepresentation (ZMod 2) (alternatingGroup (Fin 5))
          (Fin 5)).toRepresentation.fixedSubspace g = ⊥ :=
  ⟨isIrreducible_augmentationSubrepresentation_alternatingGroup (α := Fin 5) (by decide)
      (by decide), by rw [finrank_augmentationSubrepresentation]; decide,
    fun _ hg ↦
      alternatingGroup.augmentationSubrepresentation_fixedSubspace_eq_bot_of_orderOf_eq_prime
        (by decide) (Fintype.card_fin 5) (by decide) hg⟩

/-- Concrete witness on $A_4$ over $\mathbb{F}_2$: the modular augmentation quotient $W / U$ is
irreducible of dimension $2$ and every element of order $3$ acts fixed-point-freely. -/
theorem isIrreducible_augmentationQuotient_alternatingGroup_fin_four_zmodTwo_witness :
    (augmentationQuotient (ZMod 2) (alternatingGroup (Fin 4)) (Fin 4) (by decide)).IsIrreducible ∧
      Module.finrank (ZMod 2)
        ((augmentationSubrepresentation (ZMod 2) (alternatingGroup (Fin 4)) (Fin 4)).toSubmodule ⧸
          (invariantLineInAugmentation (ZMod 2) (alternatingGroup (Fin 4)) (Fin 4)
            (by decide)).toSubmodule) = 2 ∧
      ∀ g : alternatingGroup (Fin 4), orderOf g = 3 →
        (augmentationQuotient (ZMod 2) (alternatingGroup (Fin 4)) (Fin 4)
          (by decide)).fixedSubspace g = ⊥ :=
  ⟨isIrreducible_augmentationQuotient_alternatingGroup_fin_four_zmodTwo,
    by rw [finrank_augmentationQuotient]; decide,
    fun _ hg ↦ alternatingGroup.augmentationQuotient_fixedSubspace_eq_bot_of_orderOf_eq_prime
      Nat.prime_three (by decide) (by decide) hg⟩

/-- Concrete witness on $A_6$ over $\mathbb{F}_3$: the modular augmentation quotient $W / U$ is
irreducible of dimension $4$ and every element of order $5$ acts fixed-point-freely. -/
theorem isIrreducible_augmentationQuotient_alternatingGroup_fin_six_zmodThree :
    (augmentationQuotient (ZMod 3) (alternatingGroup (Fin 6)) (Fin 6) (by decide)).IsIrreducible ∧
      Module.finrank (ZMod 3)
        ((augmentationSubrepresentation (ZMod 3) (alternatingGroup (Fin 6)) (Fin 6)).toSubmodule ⧸
          (invariantLineInAugmentation (ZMod 3) (alternatingGroup (Fin 6)) (Fin 6)
            (by decide)).toSubmodule) = 4 ∧
      ∀ g : alternatingGroup (Fin 6), orderOf g = 5 →
        (augmentationQuotient (ZMod 3) (alternatingGroup (Fin 6)) (Fin 6)
          (by decide)).fixedSubspace g = ⊥ :=
  ⟨isIrreducible_augmentationQuotient_alternatingGroup (α := Fin 6) (by decide) (by decide),
    by rw [finrank_augmentationQuotient]; decide,
    fun _ hg ↦ alternatingGroup.augmentationQuotient_fixedSubspace_eq_bot_of_orderOf_eq_prime
      (by decide) (by decide) (by decide) hg⟩

end Witnesses

end Representation
