module

public import PaperLib.FieldTheory.Finite.IrreducibleCount
public import PaperLib.FieldTheory.Finite.NormalBasis
public import PaperLib.FieldTheory.Finite.FrobeniusOrder.Totient
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Nat.Squarefree
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import TauCeti.RingTheory.Polynomial.Factors

/-!
# Cyclotomic Factorization, Quadratic Primitive Normal Elements, and Divisor Bounds

This module develops three foundational ingredients for primitive normal basis theory over finite
fields:

1. **Quadratic primitive normal elements (`PaperLib.FiniteField`)**: in any quadratic finite field
   extension `E / F` (`[E : F] = 2`), every primitive root of `E` is automatically a normal
   element over `F`.
2. **Cyclotomic factorization of $X^n - 1$ (`PaperLib.Polynomial`)**: defining the finite set
   `PaperLib.Polynomial.monicIrredFactors`, invariance under characteristic-$p$ power exponents
   $n' p^a \mapsto n'$, the order-partition degree and cardinality theorem for irreducible factors
   of $X^{n'} - 1$ with `polyOrder` equal to `d ∣ n'`, and a computable list
   `PaperLib.Polynomial.polyFactorDegrees` matching
   `(PaperLib.Polynomial.monicIrredFactors (X ^ n - 1 : F[X])).val.map Polynomial.natDegree`.
3. **Fifth-power rational divisor bounds (`PaperLib.Nat`, `PaperLib.Polynomial`)**: upper bounds on
   the fifth power of the number of squarefree divisors of a positive integer and of a divisor of
   $X^n - 1$, together with the uniform numerical bound `polyDivisorBoundFive q ≤ 262144` for all
   `2 ≤ q`.

## Main declarations

* `PaperLib.FiniteField.exists_isPrimitiveRoot_and_isNormalElement_of_finrank_eq_two`: existence of
  a primitive normal element in every degree-`2` extension of finite fields.
* `PaperLib.Polynomial.monicIrredFactors`, `PaperLib.Polynomial.mem_monicIrredFactors`: finite set
  of monic irreducible factors of a polynomial over a field.
* `PaperLib.Polynomial.monicIrredFactors_X_pow_mul_char_pow`: characteristic-`p` power invariance
  of monic irreducible factors of `X ^ n - 1`.
* `PaperLib.Polynomial.natCard_monicIrredFactors_polyOrder_eq`: degree and count of monic
  irreducible factors of `X ^ n' - 1` of given multiplicative order `d ∣ n'`.
* `PaperLib.Polynomial.polyFactorDegrees`,
  `PaperLib.Polynomial.polyFactorDegrees_eq_map_natDegree`: computable degree multiset of
  irreducible factors of `X ^ n - 1` over a finite field.
* `PaperLib.Nat.sqfreeDivCount_pow_five_le`: fifth-power bound on integer squarefree divisor
  counts.
* `PaperLib.Polynomial.polyDivisorBoundFive`, `PaperLib.Polynomial.polySqfreeDivCount_pow_five_le`,
  `PaperLib.Polynomial.polyDivisorBoundFive_le`: fifth-power bound on polynomial squarefree divisor
  counts and the universal constant bound `262144`.

## References

* Shikhamoni Nath, Arpan Chandra Mazumder, Dhiren Kumar Basnet, *Primitive normal pairs with
  prescribed traces over finite fields*, arXiv:2405.19068 (2024) (source licensed under CC BY
  4.0).
-/

public section

/-! ### 1. Quadratic Primitive Normal Elements -/

namespace PaperLib.FiniteField

open _root_.FiniteField

universe u v

/-- In any degree-`2` extension `E / F` of finite fields, there exists an element `α : E` that is
simultaneously a primitive root of `E` (`IsPrimitiveRoot α (Nat.card E - 1)`) and a normal
element over `F` (`IsNormalElement F α`). -/
theorem exists_isPrimitiveRoot_and_isNormalElement_of_finrank_eq_two
    {F : Type u} {E : Type v} [Field F] [Fintype F] [Field E] [Finite E] [Algebra F E]
    (hdeg : Module.finrank F E = 2) :
    ∃ α : E, IsPrimitiveRoot α (Nat.card E - 1) ∧ IsNormalElement F α := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := Eˣ)
  let α : E := (u : E)
  have hα0 : α ≠ 0 := u.ne_zero
  have hord_u : orderOf u = Fintype.card Eˣ := by
    have htop : Subgroup.zpowers u = ⊤ := eq_top_iff.mpr fun x _ ↦ hu x
    rw [← Nat.card_eq_fintype_card, ← Nat.card_zpowers u, htop]
    exact Nat.card_congr (Subgroup.topEquiv (G := Eˣ)).toEquiv
  set q : ℕ := Fintype.card F
  have hcard_E : Nat.card E = q ^ 2 := by
    rw [Module.natCard_eq_pow_finrank (K := F) (V := E), hdeg, Nat.card_eq_fintype_card]
  have hq : 2 ≤ q := by
    change 2 ≤ Fintype.card F
    rw [← Nat.card_eq_fintype_card]
    exact Finite.one_lt_card
  have hord_α : orderOf α = Nat.card E - 1 := by
    rw [show α = (u : E) from rfl, orderOf_units, hord_u, Fintype.card_units,
      Nat.card_eq_fintype_card]
  have hprim : IsPrimitiveRoot α (Nat.card E - 1) := IsPrimitiveRoot.iff_orderOf.mpr hord_α
  refine ⟨α, hprim, ?_⟩
  by_contra hnot
  rw [isNormalElement_def, Fintype.linearIndependent_iff] at hnot
  push Not at hnot
  obtain ⟨g, hsum, i₀, hi₀⟩ := hnot
  let idx0 : Fin (Module.finrank F E) := ⟨0, hdeg ▸ by decide⟩
  let idx1 : Fin (Module.finrank F E) := ⟨1, hdeg ▸ by decide⟩
  have h01 : ∀ k : Fin (Module.finrank F E), k = idx0 ∨ k = idx1 := fun k ↦ by
    have hk : k.val < 2 := hdeg ▸ k.isLt
    rcases eq_or_ne k.val 0 with hk0 | hk0
    · exact Or.inl (Fin.ext hk0)
    · exact Or.inr (Fin.ext (show k.val = 1 from by omega))
  let c0 : F := g idx0
  let c1 : F := g idx1
  have hsum2 : c0 • α + c1 • α ^ q = 0 := by
    have hfin : (Finset.univ : Finset (Fin (Module.finrank F E))) = {idx0, idx1} := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact h01 j
    have hne01 : idx0 ≠ idx1 := fun h ↦ by
      have hval := congrArg Fin.val h
      simp [idx0, idx1] at hval
    have h0_orb : frobeniusOrbitTuple F E (Module.finrank F E) α idx0 = α := by
      simp [frobeniusOrbitTuple_apply, idx0]
    have h1_orb : frobeniusOrbitTuple F E (Module.finrank F E) α idx1 = α ^ q := by
      simp [frobeniusOrbitTuple_apply, idx1, q]
    rw [hfin, Finset.sum_pair hne01, h0_orb, h1_orb] at hsum
    exact hsum
  have hc1 : c1 ≠ 0 := by
    intro h0
    have h0' : c0 = 0 := by
      rw [h0, zero_smul, add_zero, smul_eq_zero] at hsum2
      exact hsum2.resolve_right hα0
    rcases h01 i₀ with hi | hi
    · exact hi₀ (hi ▸ h0')
    · exact hi₀ (hi ▸ h0)
  let c : F := -(c1⁻¹ * c0)
  have hαq : α ^ q = algebraMap F E c * α := by
    have h1 : c1 • α ^ q = -(c0 • α) := eq_neg_of_add_eq_zero_right hsum2
    have h2 : α ^ q = c • α := by
      calc
        α ^ q = c1⁻¹ • (c1 • α ^ q) := by
          rw [smul_smul, inv_mul_cancel₀ hc1, one_smul]
        _ = c1⁻¹ • (-(c0 • α)) := by rw [h1]
        _ = c • α := by rw [smul_neg, neg_smul, smul_smul]
    rw [h2, Algebra.smul_def]
  have hαq2 : α ^ (q ^ 2) = algebraMap F E (c ^ 2) * α := by
    calc
      α ^ (q ^ 2) = (α ^ q) ^ q := by rw [sq q, pow_mul]
      _ = (algebraMap F E c * α) ^ q := by rw [hαq]
      _ = (algebraMap F E c) ^ q * α ^ q := mul_pow _ _ _
      _ = algebraMap F E (c ^ q) * (algebraMap F E c * α) := by rw [← map_pow, hαq]
      _ = algebraMap F E c * (algebraMap F E c * α) := by rw [FiniteField.pow_card]
      _ = algebraMap F E (c ^ 2) * α := by rw [← mul_assoc, ← map_mul, sq]
  have hfix : α ^ (q ^ 2) = α := by
    rw [← hcard_E, Nat.card_eq_fintype_card]
    exact FiniteField.pow_card α
  have hc2 : c ^ 2 = 1 := by
    apply (algebraMap F E).injective
    apply mul_right_cancel₀ hα0
    rw [map_one, one_mul, ← hαq2, hfix]
  have hpow_q_sub : α ^ (q - 1) = algebraMap F E c := by
    apply mul_right_cancel₀ hα0
    rw [← pow_succ, Nat.sub_add_cancel (by omega), hαq]
  have hpow_eq_one : α ^ (2 * (q - 1)) = 1 := by
    rw [mul_comm, pow_mul, hpow_q_sub, ← map_pow, hc2, map_one]
  have hdvd : orderOf α ∣ 2 * (q - 1) :=
    orderOf_dvd_iff_pow_eq_one.mpr hpow_eq_one
  have hpos : 0 < 2 * (q - 1) := by omega
  have hle : orderOf α ≤ 2 * (q - 1) := Nat.le_of_dvd hpos hdvd
  rw [hord_α, hcard_E] at hle
  have hsub1 : 1 ≤ (q - 1) * (q - 1) := Nat.mul_pos (by omega) (by omega)
  have hsq_id : q ^ 2 = (q - 1) * (q - 1) + 2 * (q - 1) + 1 := by
    have h1 : q = (q - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
    conv_lhs => rw [h1, sq]
    ring
  rw [hsq_id] at hle
  omega

end PaperLib.FiniteField

/-! ### 2. Monic Irreducible Factors and Cyclotomic Degree Partition -/

namespace PaperLib.Polynomial

open _root_.Polynomial

section MonicIrredFactors

variable {F : Type*} [Field F]

/-- The finite set of monic irreducible divisors of a polynomial `f : F[X]` (`∅` when `f = 0`). -/
noncomputable def monicIrredFactors (f : F[X]) : Finset F[X] :=
  @Finset.filter F[X] Irreducible (Classical.decPred _) f.monicDivisors

/-- Definitional unfolding of `PaperLib.Polynomial.monicIrredFactors`. -/
theorem monicIrredFactors_def (f : F[X]) :
    monicIrredFactors f =
      @Finset.filter F[X] Irreducible (Classical.decPred _) f.monicDivisors := by
  rfl

/-- Membership characterization for `PaperLib.Polynomial.monicIrredFactors`. -/
@[simp]
theorem mem_monicIrredFactors {f h : F[X]} :
    h ∈ monicIrredFactors f ↔ f ≠ 0 ∧ h.Monic ∧ Irreducible h ∧ h ∣ f := by
  classical
  simp only [monicIrredFactors_def, Finset.mem_filter, mem_monicDivisors_iff]
  tauto

/-- The zero polynomial has no monic irreducible factors. -/
@[simp]
theorem monicIrredFactors_zero : monicIrredFactors (0 : F[X]) = ∅ := by
  ext h
  simp

/-- The unit polynomial `1` has no monic irreducible factors. -/
@[simp]
theorem monicIrredFactors_one : monicIrredFactors (1 : F[X]) = ∅ := by
  ext h
  simp only [mem_monicIrredFactors, Finset.notMem_empty, iff_false, not_and]
  intro _ _ hirr hdvd
  exact hirr.not_isUnit (isUnit_of_dvd_one hdvd)

/-- Every monic irreducible factor of `f` is a monic divisor of `f`. -/
theorem monicIrredFactors_subset_monicDivisors (f : F[X]) :
    monicIrredFactors f ⊆ f.monicDivisors := by
  classical
  exact Finset.filter_subset _ _

/-- Associated polynomials have identical monic irreducible factors. -/
theorem monicIrredFactors_of_associated {f g : F[X]} (h : Associated f g) :
    monicIrredFactors f = monicIrredFactors g := by
  ext p
  simp only [mem_monicIrredFactors, h.dvd_iff_dvd_right]
  exact and_congr_left fun _ ↦ not_congr h.eq_zero_iff

/-- Positive powers of a polynomial have the same monic irreducible factors as the base. -/
theorem monicIrredFactors_pow (f : F[X]) {a : ℕ} (ha : 1 ≤ a) :
    monicIrredFactors (f ^ a) = monicIrredFactors f := by
  rcases eq_or_ne f 0 with rfl | hf
  · rw [zero_pow (by omega)]
  ext h
  have hfa : f ^ a ≠ 0 := pow_ne_zero a hf
  simp only [mem_monicIrredFactors, hf, hfa, ne_eq, not_false_eq_true, true_and]
  constructor
  · rintro ⟨hmon, hirr, hdvd⟩
    exact ⟨hmon, hirr, hirr.prime.dvd_of_dvd_pow hdvd⟩
  · rintro ⟨hmon, hirr, hdvd⟩
    exact ⟨hmon, hirr, dvd_pow hdvd (by omega)⟩

/-- Any monic squarefree polynomial equals the product of its monic irreducible factors. -/
theorem prod_monicIrredFactors_eq_of_squarefree {f : F[X]} (hf : f.Monic)
    (hsq : Squarefree f) : ∏ h ∈ monicIrredFactors f, h = f := by
  classical
  have hfin := Factors.finite hf.ne_zero
  let _ : Fintype f.Factors := Fintype.ofFinite _
  have hassoc : Associated (∏ p : f.Factors, (p : F[X])) f := Factors.associated_prod hsq
  have hmonL : (∏ p : f.Factors, (p : F[X])).Monic :=
    monic_prod_of_monic _ _ fun p _ ↦ p.monic
  have hprod : ∏ p : f.Factors, (p : F[X]) = f :=
    eq_of_monic_of_associated hmonL hf hassoc
  trans ∏ p : f.Factors, (p : F[X])
  · symm
    refine Finset.prod_bij (fun (p : f.Factors) _ ↦ (p : F[X])) ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro p _
      exact mem_monicIrredFactors.mpr ⟨hf.ne_zero, p.monic, p.irreducible, p.dvd⟩
    · intro p₁ _ p₂ _ hp
      exact Subtype.ext hp
    · intro h hh
      obtain ⟨_, hmon, hirr, hdvd⟩ := mem_monicIrredFactors.mp hh
      exact ⟨⟨h, hirr, hmon, hdvd⟩, Finset.mem_univ _, rfl⟩
  · exact hprod

/-- The number of squarefree monic divisors of a nonzero polynomial `f : F[X]` equals
`2 ^ (monicIrredFactors f).card`. -/
theorem card_monicDivisors_filter_squarefree {f : F[X]} (hf : f ≠ 0) :
    (by classical exact (f.monicDivisors.filter Squarefree).card) =
      2 ^ (monicIrredFactors f).card := by
  classical
  rw [← Finset.card_powerset]
  symm
  refine Finset.card_bij (fun (S : Finset F[X]) _ ↦ S.val.prod) ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_powerset] at hS
    have hsm : ∀ h ∈ S.val, h.Monic := fun h hh ↦ (mem_monicIrredFactors.mp (hS hh)).2.1
    have hsi : ∀ h ∈ S.val, Irreducible h := fun h hh ↦ (mem_monicIrredFactors.mp (hS hh)).2.2.1
    have hms := monic_squarefree_normalizedFactors_prod hsm hsi S.nodup
    rw [Finset.mem_filter, mem_monicDivisors_of_ne_zero hf]
    refine ⟨⟨hms.1, ?_⟩, hms.2.1⟩
    have hfac : UniqueFactorizationMonoid.normalizedFactors S.val.prod ≤
        UniqueFactorizationMonoid.normalizedFactors f := by
      rw [hms.2.2]
      refine Multiset.le_iff_count.mpr fun p ↦ ?_
      by_cases hp : p ∈ S
      · have hp_nodup : S.val.count p = 1 := Multiset.count_eq_one_of_mem S.nodup hp
        have hp_dvd : p ∣ f := (mem_monicIrredFactors.mp (hS hp)).2.2.2
        have hp_mon : p.Monic := (mem_monicIrredFactors.mp (hS hp)).2.1
        have hp_irr : Irreducible p := (mem_monicIrredFactors.mp (hS hp)).2.2.1
        have hp_ms := monic_squarefree_normalizedFactors_prod
          (s := ({p} : Multiset F[X])) (by simp [hp_mon]) (by simp [hp_irr]) (by simp)
        simp only [Multiset.prod_singleton] at hp_ms
        have hp_le := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
          hp_mon.ne_zero hf).mp hp_dvd
        rw [hp_ms.2.2] at hp_le
        rw [hp_nodup]
        exact Multiset.singleton_le.mp hp_le |> Multiset.one_le_count_iff_mem.mpr
      · rw [Multiset.count_eq_zero.mpr hp]
        exact Nat.zero_le _
    exact (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
      hms.1.ne_zero hf).mpr hfac
  · intro S₁ hS₁ S₂ hS₂ hprod
    rw [Finset.mem_powerset] at hS₁ hS₂
    have hms₁ := monic_squarefree_normalizedFactors_prod
      (fun h hh ↦ (mem_monicIrredFactors.mp (hS₁ hh)).2.1)
      (fun h hh ↦ (mem_monicIrredFactors.mp (hS₁ hh)).2.2.1) S₁.nodup
    have hms₂ := monic_squarefree_normalizedFactors_prod
      (fun h hh ↦ (mem_monicIrredFactors.mp (hS₂ hh)).2.1)
      (fun h hh ↦ (mem_monicIrredFactors.mp (hS₂ hh)).2.2.1) S₂.nodup
    have hval : S₁.val = S₂.val := by
      rw [← hms₁.2.2, ← hms₂.2.2, hprod]
    exact Finset.val_inj.mp hval
  · intro d hd
    rw [Finset.mem_filter, mem_monicDivisors_of_ne_zero hf] at hd
    refine ⟨monicIrredFactors d, Finset.mem_powerset.mpr fun h hh ↦ ?_, ?_⟩
    · obtain ⟨_, hmon, hirr, hdd⟩ := mem_monicIrredFactors.mp hh
      exact mem_monicIrredFactors.mpr ⟨hf, hmon, hirr, hdd.trans hd.1.2⟩
    · have hprod_eq : (monicIrredFactors d).val.prod = ∏ h ∈ monicIrredFactors d, h := by
        rw [Finset.prod_eq_multiset_prod, Multiset.map_id']
      rw [hprod_eq]
      exact prod_monicIrredFactors_eq_of_squarefree hd.1.1 hd.2

end MonicIrredFactors

section CharPowAndOrderPartition

/-- Helper: in characteristic `p` (`[CharP F p] [Fact p.Prime]`), raising `X ^ n' - 1` to `p ^ a`
yields `X ^ (n' * p ^ a) - 1`. -/
theorem monicIrredFactors_X_pow_mul_prime_pow {F : Type*} [Field F] (p : ℕ) [CharP F p]
    [Fact p.Prime] (n' a : ℕ) :
    monicIrredFactors (X ^ (n' * p ^ a) - 1 : F[X]) =
      monicIrredFactors (X ^ n' - 1 : F[X]) := by
  have hp_pos : 1 ≤ p ^ a := Nat.one_le_pow a p (Fact.out : p.Prime).pos
  have hpow : (X ^ (n' * p ^ a) - 1 : F[X]) = (X ^ n' - 1 : F[X]) ^ (p ^ a) := by
    rw [sub_pow_char_pow (R := F[X]) (p := p) (n := a) (X ^ n') 1, one_pow, ← pow_mul]
  rw [hpow, monicIrredFactors_pow _ hp_pos]

/-- Raising `n'` by a power of `p = ringChar F` preserves the monic irreducible factors of
`X ^ n' - 1`. -/
theorem monicIrredFactors_X_pow_mul_char_pow {F : Type*} [Field F]
    (hp : (ringChar F).Prime) (n' a : ℕ) :
    monicIrredFactors (X ^ (n' * ringChar F ^ a) - 1 : F[X]) =
      monicIrredFactors (X ^ n' - 1 : F[X]) := by
  have _ : CharP F (ringChar F) := ringChar.charP F
  have _ : Fact (ringChar F).Prime := ⟨hp⟩
  exact monicIrredFactors_X_pow_mul_prime_pow (ringChar F) n' a

private lemma dvd_pow_sub_one_iff_orderOf_zmod_dvd {q d m : ℕ} (hq : 1 ≤ q) :
    d ∣ q ^ m - 1 ↔ orderOf (q : ZMod d) ∣ m := by
  rw [orderOf_dvd_iff_pow_eq_one, ← Nat.cast_pow]
  have h1 : 1 ≤ q ^ m := Nat.one_le_pow m q hq
  rw [← sub_eq_zero, ← Nat.cast_one (R := ZMod d), ← Nat.cast_sub h1, ZMod.natCast_eq_zero_iff]

private lemma orderOf_zmod_pos_of_not_ringChar_dvd {F : Type*} [Field F] [Finite F]
    {d : ℕ} (hd1 : 1 ≤ d) (hndvd : ¬ ringChar F ∣ d) :
    0 < orderOf (Nat.card F : ZMod d) := by
  have _ : Fintype F := Fintype.ofFinite F
  obtain ⟨p, _, k, hp, hcard⟩ := FiniteField.card' F
  have hp_rc : p = ringChar F :=
    (CharP.ringChar_of_prime_eq_zero hp (CharP.cast_eq_zero F p)).symm
  rw [← hp_rc] at hndvd
  have hq : Nat.card F = p ^ (k : ℕ) := by rw [Nat.card_eq_fintype_card, hcard]
  have hcop : (Nat.card F).Coprime d := by
    rw [hq]
    exact (hp.coprime_iff_not_dvd.mpr hndvd).pow_left (k : ℕ)
  have _ : NeZero d := ⟨by omega⟩
  let u : (ZMod d)ˣ := ZMod.unitOfCoprime (Nat.card F) hcop
  have hu : (u : ZMod d) = (Nat.card F : ZMod d) := ZMod.coe_unitOfCoprime _ hcop
  rw [← hu, orderOf_units]
  exact orderOf_pos u

private lemma polyOrder_of_dvd_X_pow_sub_one {F : Type*} [Field F] {n : ℕ} (hn : 1 ≤ n)
    {h : F[X]} (hdvd : h ∣ X ^ n - 1) :
    h ≠ 0 ∧ h.coeff 0 ≠ 0 := by
  have hXn0 : (X ^ n - 1 : F[X]) ≠ 0 := X_pow_sub_C_ne_zero hn 1
  refine ⟨ne_zero_of_dvd_ne_zero hXn0 hdvd, fun hc0 ↦ ?_⟩
  have h0 : h.eval 0 = 0 := by rw [← coeff_zero_eq_eval_zero, hc0]
  have h1 : (X ^ n - 1 : F[X]).eval 0 = 0 := eval_eq_zero_of_dvd_of_eval_eq_zero hdvd h0
  rw [eval_sub, eval_pow, eval_X, eval_one, zero_pow (by omega), zero_sub] at h1
  exact neg_ne_zero.mpr one_ne_zero h1

private lemma natDegree_eq_orderOf_of_polyOrder_eq {F : Type*} [Field F] [Finite F]
    {d : ℕ} (hd1 : 1 ≤ d) (hndvd : ¬ ringChar F ∣ d) {h : F[X]}
    (hirr : Irreducible h) (hord : polyOrder h = d) :
    h.natDegree = orderOf (Nat.card F : ZMod d) := by
  have _ : Fintype F := Fintype.ofFinite F
  have hh0 : h ≠ 0 := hirr.ne_zero
  have hhc0 : h.coeff 0 ≠ 0 := fun hc0 ↦ by
    have := polyOrder_of_coeff_zero_eq_zero hc0
    omega
  set q := Nat.card F
  have hq2 : 2 ≤ q := Finite.one_lt_card
  set m := h.natDegree
  set r := orderOf (q : ZMod d)
  have _hr_pos : 0 < r := orderOf_zmod_pos_of_not_ringChar_dvd hd1 hndvd
  have hq_pos : 0 < q := by omega
  have hqm_pos : 1 ≤ q ^ m := Nat.one_le_pow m q hq_pos
  have hqr_pos : 1 ≤ q ^ r := Nat.one_le_pow r q hq_pos
  have hcop_X : IsCoprime h X := by
    rcases hirr.isCoprime_or_dvd X with hc | hdvd_X
    · exact hc
    · exfalso
      have hXh : X ∣ h := (hirr.associated_of_dvd irreducible_X hdvd_X).symm.dvd
      have h0 : h.eval 0 = 0 := eval_eq_zero_of_dvd_of_eval_eq_zero hXh eval_X
      rw [← coeff_zero_eq_eval_zero] at h0
      exact hhc0 h0
  have hdvd_Xm : h ∣ X ^ (q ^ m - 1) - 1 := by
    have hbig : h ∣ X ^ q ^ m - X :=
      hirr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp dvd_rfl
    have hmul : (X ^ q ^ m - X : F[X]) = X * (X ^ (q ^ m - 1) - 1) := by
      rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel hqm_pos]
    rw [hmul] at hbig
    exact hcop_X.dvd_of_dvd_mul_left hbig
  have hd_dvd_qm : d ∣ q ^ m - 1 := by
    rw [← hord]
    exact (dvd_X_pow_sub_one_iff_polyOrder_dvd hh0 hhc0 _).mp hdvd_Xm
  have hr_dvd_m : r ∣ m :=
    (dvd_pow_sub_one_iff_orderOf_zmod_dvd hq_pos).mp hd_dvd_qm
  have hd_dvd_qr : d ∣ q ^ r - 1 :=
    (dvd_pow_sub_one_iff_orderOf_zmod_dvd hq_pos).mpr dvd_rfl
  have hdvd_Xr : h ∣ X ^ (q ^ r - 1) - 1 := by
    rw [dvd_X_pow_sub_one_iff_polyOrder_dvd hh0 hhc0, hord]
    exact hd_dvd_qr
  have hbig_r : h ∣ X ^ Nat.card F ^ r - X := by
    have hmul : (X ^ q ^ r - X : F[X]) = X * (X ^ (q ^ r - 1) - 1) := by
      rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel hqr_pos]
    change h ∣ X ^ q ^ r - X
    rw [hmul]
    exact dvd_mul_of_dvd_right hdvd_Xr X
  have hm_dvd_r : m ∣ r :=
    hirr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mpr hbig_r
  exact Nat.dvd_antisymm hm_dvd_r hr_dvd_m

/-- **Cyclotomic Order Partition of `X ^ n' - 1`**: for `1 ≤ n'`, `¬ ringChar F ∣ n'`, and
`d ∣ n'`, every monic irreducible factor `h` of `X ^ n' - 1` with `polyOrder h = d` has degree
`orderOf (Nat.card F : ZMod d)`, and the number of such factors times
`orderOf (Nat.card F : ZMod d)` equals `d.totient`. -/
theorem natCard_monicIrredFactors_polyOrder_eq
    {F : Type*} [Field F] [Finite F] {n' d : ℕ}
    (hn' : 1 ≤ n') (hcop : ¬ ringChar F ∣ n') (hd : d ∣ n') :
    let S := (monicIrredFactors (X ^ n' - 1 : F[X])).filter fun h ↦ polyOrder h = d
    (∀ h ∈ S, h.natDegree = orderOf (Nat.card F : ZMod d)) ∧
      S.card * orderOf (Nat.card F : ZMod d) = d.totient ∧
      0 < orderOf (Nat.card F : ZMod d) := by
  classical
  have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd hn'
  have hndvd_d : ¬ ringChar F ∣ d := fun h ↦ hcop (h.trans hd)
  have hr_pos : 0 < orderOf (Nat.card F : ZMod d) :=
    orderOf_zmod_pos_of_not_ringChar_dvd hd1 hndvd_d
  set S : Finset F[X] := (monicIrredFactors (X ^ n' - 1 : F[X])).filter fun h ↦ polyOrder h = d
  have hdeg_eq : ∀ h ∈ S, h.natDegree = orderOf (Nat.card F : ZMod d) := by
    intro h hh
    simp only [S, Finset.mem_filter, mem_monicIrredFactors] at hh
    exact natDegree_eq_orderOf_of_polyOrder_eq hd1 hndvd_d hh.1.2.2.1 hh.2
  refine ⟨hdeg_eq, ?_, hr_pos⟩
  have hn'_cast : (n' : F) ≠ 0 := fun h0 ↦ hcop ((ringChar.spec F n').mp h0)
  have hsep : (X ^ n' - 1 : F[X]).Separable := by
    simpa using separable_X_pow_sub_C (1 : F) hn'_cast one_ne_zero
  have hsq : Squarefree (X ^ n' - 1 : F[X]) := hsep.squarefree
  have hXn0 : (X ^ n' - 1 : F[X]) ≠ 0 := X_pow_sub_C_ne_zero hn' 1
  have hprod_cyc : (∏ k ∈ n'.divisors, cyclotomic k F) = X ^ n' - 1 :=
    prod_cyclotomic_eq_X_pow_sub_one hn' F
  have hcyc_dvd_pow : ∀ {e : ℕ}, 1 ≤ e → cyclotomic e F ∣ X ^ e - 1 := by
    intro e he
    rw [← prod_cyclotomic_eq_X_pow_sub_one he F]
    exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩)
  have hcop_cyc : ∀ {k₁ k₂ : ℕ}, k₁ ∈ n'.divisors → k₂ ∈ n'.divisors →
      ∀ {h : F[X]}, Irreducible h → h ∣ cyclotomic k₁ F → h ∣ cyclotomic k₂ F → k₁ = k₂ := by
    intro k₁ k₂ hk₁ hk₂ h hirr hd₁ hd₂
    by_contra hne
    have hsq_pair : Squarefree (cyclotomic k₁ F * cyclotomic k₂ F) := by
      have hdvd_pair : cyclotomic k₁ F * cyclotomic k₂ F ∣ X ^ n' - 1 := by
        rw [← hprod_cyc]
        have hsub : {k₁, k₂} ⊆ n'.divisors := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hprod2 : ∏ k ∈ ({k₁, k₂} : Finset ℕ), cyclotomic k F =
            cyclotomic k₁ F * cyclotomic k₂ F := by
          rw [Finset.prod_insert (by simp [hne]), Finset.prod_singleton]
        rw [← hprod2]
        exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
      exact hsq.squarefree_of_dvd hdvd_pair
    have hsq_h : h * h ∣ cyclotomic k₁ F * cyclotomic k₂ F := mul_dvd_mul hd₁ hd₂
    exact hirr.not_isUnit (hsq_pair h hsq_h)
  have hmem_S_iff : ∀ h : F[X], h ∈ S ↔ h.Monic ∧ Irreducible h ∧ h ∣ cyclotomic d F := by
    intro h
    simp only [S, Finset.mem_filter, mem_monicIrredFactors]
    constructor
    · rintro ⟨⟨_, hmon, hirr, hdvd⟩, hord⟩
      refine ⟨hmon, hirr, ?_⟩
      have hdvd_prod : h ∣ ∏ k ∈ n'.divisors, cyclotomic k F := by rwa [hprod_cyc]
      obtain ⟨e, he, hdvd_e⟩ := hirr.prime.exists_mem_finset_dvd hdvd_prod
      have he1 : 1 ≤ e := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors he) hn'
      have hhe : h ∣ X ^ e - 1 := hdvd_e.trans (hcyc_dvd_pow he1)
      have ⟨hh0, hhc0⟩ := polyOrder_of_dvd_X_pow_sub_one hn' hdvd
      have hd_dvd_e : d ∣ e := by
        rw [← hord]
        exact (dvd_X_pow_sub_one_iff_polyOrder_dvd hh0 hhc0 e).mp hhe
      have hhd : h ∣ ∏ k ∈ d.divisors, cyclotomic k F := by
        rw [prod_cyclotomic_eq_X_pow_sub_one hd1 F,
          dvd_X_pow_sub_one_iff_polyOrder_dvd hh0 hhc0 d, hord]
      obtain ⟨k, hk, hdvd_k⟩ := hirr.prime.exists_mem_finset_dvd hhd
      have hk_mem : k ∈ n'.divisors :=
        Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hk).trans hd, by omega⟩
      have hke : k = e := hcop_cyc hk_mem he hirr hdvd_k hdvd_e
      have he_dvd_d : e ∣ d := hke ▸ Nat.dvd_of_mem_divisors hk
      have hed : e = d := Nat.dvd_antisymm he_dvd_d hd_dvd_e
      rwa [← hed]
    · rintro ⟨hmon, hirr, hdvd_cyc⟩
      have hd_mem : d ∈ n'.divisors := Nat.mem_divisors.mpr ⟨hd, by omega⟩
      have hcyc_dvd : cyclotomic d F ∣ X ^ n' - 1 := by
        rw [← hprod_cyc]
        exact Finset.dvd_prod_of_mem _ hd_mem
      have hdvd : h ∣ X ^ n' - 1 := hdvd_cyc.trans hcyc_dvd
      have ⟨hh0, hhc0⟩ := polyOrder_of_dvd_X_pow_sub_one hn' hdvd
      refine ⟨⟨hXn0, hmon, hirr, hdvd⟩, ?_⟩
      have hdvd_d : h ∣ X ^ d - 1 := hdvd_cyc.trans (hcyc_dvd_pow hd1)
      have hord_dvd : polyOrder h ∣ d :=
        (dvd_X_pow_sub_one_iff_polyOrder_dvd hh0 hhc0 d).mp hdvd_d
      have hord_pos : 0 < polyOrder h := Nat.pos_of_dvd_of_pos hord_dvd hd1
      have hdvd_ord : h ∣ ∏ k ∈ (polyOrder h).divisors, cyclotomic k F := by
        rw [prod_cyclotomic_eq_X_pow_sub_one hord_pos F]
        exact dvd_X_pow_polyOrder_sub_one h
      obtain ⟨k, hk, hdvd_k⟩ := hirr.prime.exists_mem_finset_dvd hdvd_ord
      have hk_mem : k ∈ n'.divisors :=
        Nat.mem_divisors.mpr ⟨((Nat.dvd_of_mem_divisors hk).trans hord_dvd).trans hd, by omega⟩
      have hkd : k = d := hcop_cyc hk_mem hd_mem hirr hdvd_k hdvd_cyc
      have hd_dvd_ord : d ∣ polyOrder h := hkd ▸ Nat.dvd_of_mem_divisors hk
      exact Nat.dvd_antisymm hord_dvd hd_dvd_ord
  have hcyc_dvd_big : cyclotomic d F ∣ X ^ n' - 1 := by
    rw [← hprod_cyc]
    exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨hd, by omega⟩)
  have hcyc_sq : Squarefree (cyclotomic d F) := hsq.squarefree_of_dvd hcyc_dvd_big
  have hcyc_mon : (cyclotomic d F).Monic := cyclotomic.monic d F
  have hS_eq : S = monicIrredFactors (cyclotomic d F) := by
    ext h
    rw [hmem_S_iff, mem_monicIrredFactors]
    exact ⟨fun ⟨hm, hi, hd'⟩ ↦ ⟨hcyc_mon.ne_zero, hm, hi, hd'⟩,
      fun ⟨_, hm, hi, hd'⟩ ↦ ⟨hm, hi, hd'⟩⟩
  have hprod_S : ∏ h ∈ S, h = cyclotomic d F := by
    rw [hS_eq]
    exact prod_monicIrredFactors_eq_of_squarefree hcyc_mon hcyc_sq
  have hdeg_prod := congrArg Polynomial.natDegree hprod_S
  rw [natDegree_cyclotomic d F, natDegree_prod_of_monic _ _ fun h hh ↦ by
    rw [hS_eq, mem_monicIrredFactors] at hh; exact hh.2.1] at hdeg_prod
  rw [Finset.sum_congr rfl fun h hh ↦ hdeg_eq h hh, Finset.sum_const, smul_eq_mul] at hdeg_prod
  exact hdeg_prod

end CharPowAndOrderPartition

section PolyFactorDegrees

/-- Tail-recursive modular order loop for `PaperLib.Polynomial.zmodOrder`. -/
@[expose] def zmodOrderAux (q d fuel k acc : ℕ) : ℕ :=
  match fuel with
  | 0 => 0
  | fuel + 1 =>
    if acc % d = 1 % d then k
    else zmodOrderAux q d fuel (k + 1) ((acc * q) % d)

/-- Computable multiplicative order of `q` modulo `d` (returning `0` when `d = 0` or
`¬ q.Coprime d`). -/
@[expose] def zmodOrder (q d : ℕ) : ℕ :=
  if d = 0 then 0 else zmodOrderAux q d d 1 (q % d)

private lemma zmodOrderAux_eq_orderOf {q d : ℕ} (hd1 : 1 ≤ d) (hcop : q.Coprime d)
    (fuel k acc : ℕ) (hk : 1 ≤ k) (hacc : acc = q ^ k % d)
    (hmin : ∀ j : ℕ, 1 ≤ j → j < k → q ^ j % d ≠ 1 % d)
    (hbound : orderOf (q : ZMod d) < k + fuel) :
    zmodOrderAux q d fuel k acc = orderOf (q : ZMod d) := by
  have _ : NeZero d := ⟨by omega⟩
  have hord_pos : 0 < orderOf (q : ZMod d) := by
    let u : (ZMod d)ˣ := ZMod.unitOfCoprime q hcop
    rw [← ZMod.coe_unitOfCoprime q hcop, orderOf_units]
    exact orderOf_pos u
  have hmod_iff : ∀ m : ℕ, q ^ m % d = 1 % d ↔ (q : ZMod d) ^ m = 1 := by
    intro m
    rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod d)]
    exact (ZMod.natCast_eq_natCast_iff' (q ^ m) 1 d).symm
  induction fuel generalizing k acc with
  | zero =>
    exfalso
    have hlt : orderOf (q : ZMod d) < k := by omega
    have hpow : q ^ orderOf (q : ZMod d) % d = 1 % d :=
      (hmod_iff _).mpr (pow_orderOf_eq_one _)
    exact hmin _ hord_pos hlt hpow
  | succ fuel ih =>
    simp only [zmodOrderAux]
    have hacc_mod : acc % d = q ^ k % d := by rw [hacc, Nat.mod_mod]
    split_ifs with hhit
    · have hpow : (q : ZMod d) ^ k = 1 := (hmod_iff k).mp (hacc_mod ▸ hhit)
      have hdvd : orderOf (q : ZMod d) ∣ k := orderOf_dvd_iff_pow_eq_one.mpr hpow
      have hle : orderOf (q : ZMod d) ≤ k := Nat.le_of_dvd hk hdvd
      by_contra hne
      have hlt : orderOf (q : ZMod d) < k := lt_of_le_of_ne hle (Ne.symm hne)
      exact hmin _ hord_pos hlt ((hmod_iff _).mpr (pow_orderOf_eq_one _))
    · refine ih (k + 1) ((acc * q) % d) (by omega) ?_ ?_ (by omega)
      · rw [hacc, Nat.mod_mul_mod, pow_succ]
      · intro j hj1 hjk
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hjk) with hlt | rfl
        · exact hmin j hj1 hlt
        · exact hacc_mod ▸ hhit

/-- For `1 ≤ d` and `q.Coprime d`, `zmodOrder q d` equals `orderOf (q : ZMod d)`. -/
theorem zmodOrder_eq_orderOf {q d : ℕ} (hd1 : 1 ≤ d) (hcop : q.Coprime d) :
    zmodOrder q d = orderOf (q : ZMod d) := by
  have _ : NeZero d := ⟨by omega⟩
  have hord_le : orderOf (q : ZMod d) ≤ d := by
    let u : (ZMod d)ˣ := ZMod.unitOfCoprime q hcop
    have hu : (u : ZMod d) = (q : ZMod d) := ZMod.coe_unitOfCoprime q hcop
    have hdvd : orderOf u ∣ Fintype.card (ZMod d)ˣ := orderOf_dvd_card
    rw [← orderOf_units, hu, ZMod.card_units_eq_totient] at hdvd
    have hpos : 0 < d.totient := Nat.totient_pos.mpr hd1
    exact (Nat.le_of_dvd hpos hdvd).trans (Nat.totient_le d)
  rw [zmodOrder, ite_eq_right (by omega)]
  exact zmodOrderAux_eq_orderOf hd1 hcop d 1 (q % d) (le_refl 1) (by simp)
    (fun j hj1 hj2 ↦ by omega) (by omega)

/-- Fuel-bounded helper stripping all factors of `p` from `n`. -/
@[expose] def stripFactorAux (p n fuel : ℕ) : ℕ :=
  match fuel with
  | 0 => n
  | fuel + 1 => if p ≤ 1 then n else if p ∣ n then stripFactorAux p (n / p) fuel else n

/-- Computable `p`-free part of `n`, obtained by repeatedly dividing `n` by `p` while `p ∣ n`. -/
@[expose] def stripFactor (p n : ℕ) : ℕ :=
  stripFactorAux p n n

private lemma stripFactorAux_spec {p : ℕ} (hp : 2 ≤ p) (fuel n : ℕ)
    (hn : 1 ≤ n) (hle : n ≤ fuel) :
    1 ≤ stripFactorAux p n fuel ∧ ¬ p ∣ stripFactorAux p n fuel ∧
      ∃ a : ℕ, n = stripFactorAux p n fuel * p ^ a := by
  induction fuel generalizing n with
  | zero => omega
  | succ fuel ih =>
    simp only [stripFactorAux, ite_eq_right (by omega : ¬ p ≤ 1)]
    split_ifs with hdvd
    · have hnp_pos : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd hn hdvd) (by omega)
      have hnp_lt : n / p < n := Nat.div_lt_self hn (by omega)
      have hnp_le : n / p ≤ fuel := by omega
      obtain ⟨h1, hndvd, a, ha⟩ := ih (n / p) hnp_pos hnp_le
      refine ⟨h1, hndvd, a + 1, ?_⟩
      conv_lhs => rw [← Nat.div_mul_cancel hdvd, ha]
      rw [mul_assoc, pow_succ]
    · exact ⟨hn, hdvd, 0, by simp⟩

/-- For `2 ≤ p` and `1 ≤ n`, `stripFactor p n` is a positive `p`-free divisor `n'` with
`n = n' * p ^ a`. -/
theorem stripFactor_spec {p n : ℕ} (hp : 2 ≤ p) (hn : 1 ≤ n) :
    1 ≤ stripFactor p n ∧ ¬ p ∣ stripFactor p n ∧ ∃ a : ℕ, n = stripFactor p n * p ^ a :=
  stripFactorAux_spec hp n n hn (le_refl n)

/-- Computable list of degrees of monic irreducible factors of `X ^ n - 1` over `\mathbb{F}_q`,
obtained by stripping `p = q.minFac` powers from `n` to `n'` and repeating `zmodOrder q d`
`d.totient / zmodOrder q d` times for each divisor `d ∣ n'`. -/
@[expose] def polyFactorDegrees (q n : ℕ) : List ℕ :=
  let p := q.minFac
  let n' := stripFactor p n
  ((List.range n').map (· + 1) |>.filter (· ∣ n')).flatMap fun d ↦
    let r := zmodOrder q d
    List.replicate (d.totient / r) r

private lemma ofList_range_map_filter_dvd {n' : ℕ} (hn' : 1 ≤ n') :
    Multiset.ofList ((List.range n').map (· + 1) |>.filter (· ∣ n')) = n'.divisors.val := by
  have hnodup_list : ((List.range n').map (· + 1) |>.filter (· ∣ n')).Nodup :=
    (List.nodup_range.map (fun a b h ↦ by omega)).filter _
  have hfin : (⟨(List.range n').map (· + 1) |>.filter (· ∣ n'), hnodup_list⟩ : Finset ℕ) =
      n'.divisors := by
    ext d
    change d ∈ ((List.range n').map (· + 1) |>.filter (· ∣ n')) ↔ d ∈ n'.divisors
    simp only [List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨a, _ha, rfl⟩, hd⟩
      exact ⟨hd, by omega⟩
    · rintro ⟨hd, _⟩
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd hn'
      have hd_le : d ≤ n' := Nat.le_of_dvd hn' hd
      exact ⟨⟨d - 1, by omega, by omega⟩, hd⟩
  exact congrArg Finset.val hfin

/-- Over any finite field `F`, `Multiset.ofList (polyFactorDegrees (Nat.card F) n)` equals the
multiset of degrees of the monic irreducible factors of `X ^ n - 1` in `F[X]`. -/
theorem polyFactorDegrees_eq_map_natDegree
    {F : Type*} [Field F] [Finite F] {n : ℕ} (hn : 1 ≤ n) :
    Multiset.ofList (polyFactorDegrees (Nat.card F) n) =
      (monicIrredFactors (X ^ n - 1 : F[X])).val.map Polynomial.natDegree := by
  classical
  have _ : Fintype F := Fintype.ofFinite F
  obtain ⟨p, _, k, hp, hcard⟩ := FiniteField.card' F
  have hp_rc : p = ringChar F :=
    (CharP.ringChar_of_prime_eq_zero hp (CharP.cast_eq_zero F p)).symm
  have hq_eq : Nat.card F = p ^ (k : ℕ) := by rw [Nat.card_eq_fintype_card, hcard]
  have hminFac : (Nat.card F).minFac = p := by
    rw [hq_eq]
    have hpk1 : p ^ (k : ℕ) ≠ 1 := (Nat.one_lt_pow k.ne_zero hp.one_lt).ne'
    have hmf_prime : (p ^ (k : ℕ)).minFac.Prime := Nat.minFac_prime hpk1
    have hmf_dvd : (p ^ (k : ℕ)).minFac ∣ p ^ (k : ℕ) := Nat.minFac_dvd (p ^ (k : ℕ))
    exact ((Nat.dvd_prime hp).mp (hmf_prime.dvd_of_dvd_pow hmf_dvd)).resolve_left hmf_prime.ne_one
  set n' := stripFactor p n
  have hn'_spec := stripFactor_spec hp.two_le hn
  obtain ⟨hn'1, hndvd_p, a, ha⟩ := hn'_spec
  have hndvd_rc : ¬ ringChar F ∣ n' := hp_rc ▸ hndvd_p
  have hfactors_eq :
      monicIrredFactors (X ^ n - 1 : F[X]) = monicIrredFactors (X ^ n' - 1 : F[X]) := by
    have ha' : n = n' * ringChar F ^ a := hp_rc ▸ ha
    conv_lhs => rw [ha']
    exact monicIrredFactors_X_pow_mul_char_pow (hp_rc ▸ hp) n' a
  rw [hfactors_eq]
  set M : Finset F[X] := monicIrredFactors (X ^ n' - 1 : F[X])
  let fib : ℕ → Finset F[X] := fun d ↦ M.filter fun h ↦ polyOrder h = d
  have hdisj : (n'.divisors : Set ℕ).PairwiseDisjoint fib := by
    intro d₁ _ d₂ _ hne
    exact Finset.disjoint_left.mpr fun h h₁ h₂ ↦
      hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  have hpart : M = n'.divisors.disjiUnion fib hdisj := by
    ext h
    rw [Finset.mem_disjiUnion]
    constructor
    · intro hh
      have hh' := mem_monicIrredFactors.mp hh
      have ⟨hh0, hhc0⟩ := polyOrder_of_dvd_X_pow_sub_one hn'1 hh'.2.2.2
      have hord_dvd : polyOrder h ∣ n' :=
        (dvd_X_pow_sub_one_iff_polyOrder_dvd hh0 hhc0 n').mp hh'.2.2.2
      exact ⟨polyOrder h, Nat.mem_divisors.mpr ⟨hord_dvd, by omega⟩,
        Finset.mem_filter.mpr ⟨hh, rfl⟩⟩
    · rintro ⟨d, _, hd⟩
      exact (Finset.mem_filter.mp hd).1
  have hM_val : M.val = n'.divisors.val.bind (fun d ↦ (fib d).val) := by
    rw [hpart, Finset.disjiUnion_val]
  have hrhs : M.val.map Polynomial.natDegree =
      n'.divisors.val.bind (fun d ↦ ((fib d).val).map Polynomial.natDegree) := by
    rw [hM_val, Multiset.map_bind]
  rw [hrhs, polyFactorDegrees, hminFac]
  change Multiset.ofList (((List.range n').map (· + 1) |>.filter (· ∣ n')).flatMap fun d ↦
      List.replicate (d.totient / zmodOrder (Nat.card F) d) (zmodOrder (Nat.card F) d)) = _
  rw [← Multiset.coe_bind, ofList_range_map_filter_dvd hn'1]
  refine Multiset.bind_congr fun d hd ↦ ?_
  have hd_dvd : d ∣ n' := Nat.dvd_of_mem_divisors (Finset.mem_val.mp hd)
  have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd hn'1
  have hndvd_d : ¬ p ∣ d := fun h ↦ hndvd_p (h.trans hd_dvd)
  have hcop_qd : (Nat.card F).Coprime d := by
    rw [hq_eq]
    exact (hp.coprime_iff_not_dvd.mpr hndvd_d).pow_left (k : ℕ)
  have hzmod : zmodOrder (Nat.card F) d = orderOf (Nat.card F : ZMod d) :=
    zmodOrder_eq_orderOf hd1 hcop_qd
  obtain ⟨hdeg_d, hcard_mul, hr_pos⟩ :=
    natCard_monicIrredFactors_polyOrder_eq hn'1 hndvd_rc hd_dvd
  change (fib d).card * orderOf (Nat.card F : ZMod d) = d.totient at hcard_mul
  have hfib_card : (fib d).card = d.totient / orderOf (Nat.card F : ZMod d) :=
    Nat.eq_div_of_mul_eq_left hr_pos.ne' hcard_mul
  have hmap_rep : ((fib d).val).map Polynomial.natDegree =
      Multiset.replicate (fib d).card (orderOf (Nat.card F : ZMod d)) := by
    refine Multiset.eq_replicate.mpr ⟨by simp, fun r hr ↦ ?_⟩
    rw [Multiset.mem_map] at hr
    obtain ⟨h, hh, rfl⟩ := hr
    exact hdeg_d h (Finset.mem_val.mp hh)
  rw [hzmod, ← hfib_card, Multiset.coe_replicate, ← hmap_rep]

end PolyFactorDegrees

end PaperLib.Polynomial

/-! ### 3. Fifth-Power Rational Divisor Bounds -/

namespace PaperLib.Nat

private lemma one_le_prod_rat {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (h1 : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (h1 a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))

private lemma prod_le_prod_rat {ι : Type*} (s : Finset ι) (f g : ι → ℚ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have hale := hle a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
    have hsle := ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hle i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hale hsle hs0 (ha0.trans hale)

/-- For any positive integer `t`, the number of squarefree divisors of `t` equals
`2 ^ t.primeFactors.card`. -/
theorem card_divisors_filter_squarefree {t : ℕ} (ht : 1 ≤ t) :
    (t.divisors.filter Squarefree).card = 2 ^ t.primeFactors.card := by
  have ht0 : t ≠ 0 := by omega
  rw [← Finset.card_powerset]
  symm
  refine Finset.card_bij (fun S _ ↦ ∏ p ∈ S, p) ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_powerset] at hS
    have hprime : ∀ p ∈ S, p.Prime := fun p hp ↦ Nat.prime_of_mem_primeFactors (hS hp)
    have hdvd_t : ∏ p ∈ S, p ∣ t :=
      (Finset.prod_dvd_prod_of_subset _ _ _ hS).trans (Nat.prod_primeFactors_dvd t)
    have hsq : Squarefree (∏ p ∈ S, p) := by
      rw [← Nat.primeFactors_prod hprime]
      exact Nat.squarefree_prod_primeFactors (∏ p ∈ S, p)
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd_t, ht0⟩, hsq⟩
  · intro S₁ hS₁ S₂ hS₂ hprod
    rw [Finset.mem_powerset] at hS₁ hS₂
    have h1 := Nat.primeFactors_prod fun p hp ↦ Nat.prime_of_mem_primeFactors (hS₁ hp)
    have h2 := Nat.primeFactors_prod fun p hp ↦ Nat.prime_of_mem_primeFactors (hS₂ hp)
    rw [← h1, ← h2, hprod]
  · intro d hd
    rw [Finset.mem_filter, Nat.mem_divisors] at hd
    refine ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hd.1.1 ht0), ?_⟩
    exact Nat.prod_primeFactors_of_squarefree hd.2

/-- **Integer Fifth-Power Squarefree Divisor Bound**: for every `1 ≤ t`, the fifth power of the
number of squarefree divisors of `t` is bounded by
`(∏ p ∈ Nat.primesLE 32, (32 : ℚ) / p) * (t : ℚ)`. -/
theorem sqfreeDivCount_pow_five_le {t : ℕ} (ht : 1 ≤ t) :
    ((t.divisors.filter Squarefree).card : ℚ) ^ 5 ≤
      (∏ p ∈ Nat.primesLE 32, (32 : ℚ) / p) * (t : ℚ) := by
  rw [card_divisors_filter_squarefree ht]
  push_cast
  rw [← pow_mul, show (2 : ℚ) ^ (t.primeFactors.card * 5) = 32 ^ t.primeFactors.card by
    rw [mul_comm, pow_mul]; norm_num]
  have hprod32 : (32 : ℚ) ^ t.primeFactors.card =
      (∏ p ∈ t.primeFactors, (32 : ℚ) / p) * (∏ p ∈ t.primeFactors, (p : ℚ)) := by
    rw [← Finset.prod_mul_distrib]
    have hcongr : ∀ p ∈ t.primeFactors, (32 : ℚ) / p * p = 32 := fun p hp ↦ by
      have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
      field_simp [hp0]
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
  have hprod_le_t : (∏ p ∈ t.primeFactors, (p : ℚ)) ≤ (t : ℚ) := by
    have hle : ∏ p ∈ t.primeFactors, p ≤ t := Nat.le_of_dvd ht (Nat.prod_primeFactors_dvd t)
    have hcast : ((∏ p ∈ t.primeFactors, p : ℕ) : ℚ) ≤ (t : ℚ) := Nat.cast_le.mpr hle
    simpa only [Nat.cast_prod] using hcast
  have hsplit : ∏ p ∈ t.primeFactors, (32 : ℚ) / p =
      (∏ p ∈ t.primeFactors ∩ Nat.primesLE 32, (32 : ℚ) / p) *
        (∏ p ∈ t.primeFactors \ Nat.primesLE 32, (32 : ℚ) / p) := by
    rw [← Finset.prod_inter_mul_prod_sdiff t.primeFactors (Nat.primesLE 32)]
  have hsmall : ∏ p ∈ t.primeFactors ∩ Nat.primesLE 32, (32 : ℚ) / p ≤
      ∏ p ∈ Nat.primesLE 32, (32 : ℚ) / p := by
    have hsub : t.primeFactors ∩ Nat.primesLE 32 ⊆ Nat.primesLE 32 := Finset.inter_subset_right
    rw [← Finset.prod_sdiff hsub]
    have hge1 : 1 ≤ ∏ p ∈ Nat.primesLE 32 \ (t.primeFactors ∩ Nat.primesLE 32), (32 : ℚ) / p := by
      refine one_le_prod_rat _ _ fun p hp ↦ ?_
      have hp_mem : p ∈ Nat.primesLE 32 := (Finset.mem_sdiff.mp hp).1
      have hp_le : p ≤ 32 := Nat.le_of_mem_primesLE hp_mem
      have hp_pos : (0 : ℚ) < p := Nat.cast_pos.mpr (Nat.prime_of_mem_primesLE hp_mem).pos
      exact (one_le_div hp_pos).mpr (by exact_mod_cast hp_le)
    have hnonneg : 0 ≤ ∏ p ∈ t.primeFactors ∩ Nat.primesLE 32, (32 : ℚ) / p :=
      Finset.prod_nonneg fun _ _ ↦ div_nonneg (by norm_num) (Nat.cast_nonneg _)
    exact le_mul_of_one_le_left hnonneg hge1
  have hlarge : ∏ p ∈ t.primeFactors \ Nat.primesLE 32, (32 : ℚ) / p ≤ 1 := by
    refine Finset.prod_le_one₀ (fun _ _ ↦ div_nonneg (by norm_num) (Nat.cast_nonneg _))
      fun p hp ↦ ?_
    rw [Finset.mem_sdiff] at hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp.1
    have hp_gt : 32 < p := by
      by_contra hle
      exact hp.2 (Nat.mem_primesLE.mpr ⟨by omega, hp_prime⟩)
    have hp_pos : (0 : ℚ) < p := Nat.cast_pos.mpr hp_prime.pos
    exact (div_le_one hp_pos).mpr (by exact_mod_cast hp_gt.le)
  have hnonneg_small : 0 ≤ ∏ p ∈ t.primeFactors ∩ Nat.primesLE 32, (32 : ℚ) / p :=
    Finset.prod_nonneg fun _ _ ↦ div_nonneg (by norm_num) (Nat.cast_nonneg _)
  have hnonneg_all : 0 ≤ ∏ p ∈ t.primeFactors, (32 : ℚ) / p :=
    Finset.prod_nonneg fun _ _ ↦ div_nonneg (by norm_num) (Nat.cast_nonneg _)
  have hrat_le : ∏ p ∈ t.primeFactors, (32 : ℚ) / p ≤ ∏ p ∈ Nat.primesLE 32, (32 : ℚ) / p := by
    rw [hsplit]
    calc
      (∏ p ∈ t.primeFactors ∩ Nat.primesLE 32, (32 : ℚ) / p) *
          (∏ p ∈ t.primeFactors \ Nat.primesLE 32, (32 : ℚ) / p)
          ≤ (∏ p ∈ t.primeFactors ∩ Nat.primesLE 32, (32 : ℚ) / p) * 1 :=
            mul_le_mul_of_nonneg_left hlarge hnonneg_small
      _ = ∏ p ∈ t.primeFactors ∩ Nat.primesLE 32, (32 : ℚ) / p := mul_one _
      _ ≤ ∏ p ∈ Nat.primesLE 32, (32 : ℚ) / p := hsmall
  rw [hprod32]
  calc
    (∏ p ∈ t.primeFactors, (32 : ℚ) / p) * (∏ p ∈ t.primeFactors, (p : ℚ))
        ≤ (∏ p ∈ t.primeFactors, (32 : ℚ) / p) * (t : ℚ) :=
          mul_le_mul_of_nonneg_left hprod_le_t hnonneg_all
    _ ≤ (∏ p ∈ Nat.primesLE 32, (32 : ℚ) / p) * (t : ℚ) :=
          mul_le_mul_of_nonneg_right hrat_le (Nat.cast_nonneg t)

end PaperLib.Nat

namespace PaperLib.Polynomial

open _root_.Polynomial

/-- Over any finite field `F`, the number of monic irreducible quartic polynomials equals
`(Nat.card F ^ 4 - Nat.card F ^ 2) / 4`. -/
theorem monicIrreducibleCount_four (F : Type*) [Field F] [Finite F] :
    monicIrreducibleCount F 4 = (Nat.card F ^ 4 - Nat.card F ^ 2) / 4 := by
  have h4 := sum_divisors_mul_monicIrreducibleCount F (by decide : 0 < 4)
  have h2 := sum_divisors_mul_monicIrreducibleCount F (by decide : 0 < 2)
  have hd4 : (4 : ℕ).divisors = {1, 2, 4} := by decide
  have hd2 : (2 : ℕ).divisors = {1, 2} := by decide
  rw [hd4] at h4
  rw [hd2] at h2
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true] at h4 h2
  have h4mul : 4 * monicIrreducibleCount F 4 = Nat.card F ^ 4 - Nat.card F ^ 2 := by omega
  rw [← h4mul, Nat.mul_div_cancel_left _ (by decide : 0 < 4)]

/-- Explicit fifth-power rational divisor bound constant for a field size `q`:
`∏_{1 ≤ d ≤ 4, q^d < 32} (32 / q^d)^{N_q(d)}`. -/
@[expose] def polyDivisorBoundFive (q : ℕ) : ℚ :=
  (if q < 32 then ((32 : ℚ) / (q : ℚ)) ^ q else 1) *
  (if q ^ 2 < 32 then ((32 : ℚ) / (q : ℚ) ^ 2) ^ ((q ^ 2 - q) / 2) else 1) *
  (if q ^ 3 < 32 then ((32 : ℚ) / (q : ℚ) ^ 3) ^ ((q ^ 3 - q) / 3) else 1) *
  (if q ^ 4 < 32 then ((32 : ℚ) / (q : ℚ) ^ 4) ^ ((q ^ 4 - q ^ 2) / 4) else 1)

private lemma polySqfreeDivCount_pow_five_le_of_ne_zero {F : Type*} [Field F] [Finite F]
    {g : F[X]} (hg : g ≠ 0) :
    (by classical exact ((g.monicDivisors.filter Squarefree).card : ℚ) ^ 5) ≤
      polyDivisorBoundFive (Nat.card F) * (Nat.card F : ℚ) ^ g.natDegree := by
  classical
  set q := Nat.card F
  have hq2 : 2 ≤ q := Finite.one_lt_card
  have hq_pos : (0 : ℚ) < q := by exact_mod_cast (by omega : 0 < q)
  set P := monicIrredFactors g
  rw [card_monicDivisors_filter_squarefree hg]
  push_cast
  rw [← pow_mul, mul_comm P.card 5, pow_mul, show (2 : ℚ) ^ 5 = 32 by norm_num]
  have hprod_dvd : ∏ f ∈ P, f ∣ g := by
    have hP_cop : (P : Set F[X]).Pairwise IsCoprime := by
      intro f₁ hf₁ f₂ hf₂ hne
      have hi₁ := (mem_monicIrredFactors.mp hf₁).2.2.1
      have hm₁ := (mem_monicIrredFactors.mp hf₁).2.1
      have hm₂ := (mem_monicIrredFactors.mp hf₂).2.1
      rcases hi₁.isCoprime_or_dvd f₂ with hcop | hdvd
      · exact hcop
      · exfalso
        have hi₂ := (mem_monicIrredFactors.mp hf₂).2.2.1
        have hassoc : Associated f₁ f₂ := hi₁.associated_of_dvd hi₂ hdvd
        exact hne (eq_of_monic_of_associated hm₁ hm₂ hassoc)
    exact Finset.prod_dvd_of_coprime hP_cop fun f hf ↦ (mem_monicIrredFactors.mp hf).2.2.2
  have hdeg_sum : ∑ f ∈ P, f.natDegree ≤ g.natDegree := by
    have hdeg_le : (∏ f ∈ P, f).natDegree ≤ g.natDegree := natDegree_le_of_dvd hprod_dvd hg
    rwa [natDegree_prod_of_monic _ _ fun f hf ↦ (mem_monicIrredFactors.mp hf).2.1] at hdeg_le
  have hq_sum_le : (q : ℚ) ^ (∑ f ∈ P, f.natDegree) ≤ (q : ℚ) ^ g.natDegree :=
    pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ q)) hdeg_sum
  have hpow32 : (32 : ℚ) ^ P.card =
      (∏ f ∈ P, (32 : ℚ) / (q : ℚ) ^ f.natDegree) * (q : ℚ) ^ (∑ f ∈ P, f.natDegree) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    have hcongr : ∀ f ∈ P, (32 : ℚ) / (q : ℚ) ^ f.natDegree * (q : ℚ) ^ f.natDegree = 32 :=
      fun f _ ↦ by
        have hqf : (q : ℚ) ^ f.natDegree ≠ 0 := (pow_pos hq_pos _).ne'
        field_simp [hqf]
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
  let Psmall := P.filter fun f ↦ q ^ f.natDegree < 32
  let Plarge := P.filter fun f ↦ ¬ q ^ f.natDegree < 32
  have hsplit : ∏ f ∈ P, (32 : ℚ) / (q : ℚ) ^ f.natDegree =
      (∏ f ∈ Psmall, (32 : ℚ) / (q : ℚ) ^ f.natDegree) *
        (∏ f ∈ Plarge, (32 : ℚ) / (q : ℚ) ^ f.natDegree) := by
    simpa [Psmall, Plarge] using
      (Finset.prod_filter_mul_prod_filter_not P (fun f ↦ q ^ f.natDegree < 32)
        (fun f ↦ (32 : ℚ) / (q : ℚ) ^ f.natDegree)).symm
  have hlarge_le : ∏ f ∈ Plarge, (32 : ℚ) / (q : ℚ) ^ f.natDegree ≤ 1 := by
    refine Finset.prod_le_one₀
      (fun _ _ ↦ div_nonneg (by norm_num) (pow_nonneg hq_pos.le _)) fun f hf ↦ ?_
    simp only [Plarge, Finset.mem_filter] at hf
    have hge : 32 ≤ q ^ f.natDegree := by omega
    have hqf : (0 : ℚ) < (q : ℚ) ^ f.natDegree := pow_pos hq_pos _
    exact (div_le_one hqf).mpr (by exact_mod_cast hge)
  have hsmall_deg_le : ∀ f ∈ Psmall, f.natDegree ∈ Finset.Icc 1 4 := by
    intro f hf
    simp only [Psmall, Finset.mem_filter] at hf
    have hfP := mem_monicIrredFactors.mp (show f ∈ monicIrredFactors g from hf.1)
    have hd1 : 1 ≤ f.natDegree := hfP.2.2.1.natDegree_pos
    have _hq_lt : q ^ f.natDegree < 32 := hf.2
    have h2_pow : 2 ^ f.natDegree ≤ q ^ f.natDegree := Nat.pow_le_pow_left hq2 _
    have hd4 : f.natDegree ≤ 4 := by
      by_contra hgt
      have h32 : 32 ≤ 2 ^ f.natDegree := by
        calc
          32 = 2 ^ 5 := by norm_num
          _ ≤ 2 ^ f.natDegree := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    exact Finset.mem_Icc.mpr ⟨hd1, hd4⟩
  have hsmall_fiber : ∏ f ∈ Psmall, (32 : ℚ) / (q : ℚ) ^ f.natDegree =
      ∏ d ∈ Finset.Icc 1 4,
        ((32 : ℚ) / (q : ℚ) ^ d) ^ (Psmall.filter fun f ↦ f.natDegree = d).card := by
    rw [← Finset.prod_fiberwise_of_maps_to' (g := Polynomial.natDegree) hsmall_deg_le
      fun d ↦ (32 : ℚ) / (q : ℚ) ^ d]
    refine Finset.prod_congr rfl fun d _ ↦ ?_
    rw [Finset.prod_const]
  have hbound_d : ∀ d ∈ Finset.Icc 1 4,
      ((32 : ℚ) / (q : ℚ) ^ d) ^ (Psmall.filter fun f ↦ f.natDegree = d).card ≤
        if q ^ d < 32 then ((32 : ℚ) / (q : ℚ) ^ d) ^ monicIrreducibleCount F d else 1 := by
    intro d _
    split_ifs with hqd
    · have hsub : (Psmall.filter fun f ↦ f.natDegree = d) ⊆ monicIrreduciblesFinset F d := by
        intro f hf
        simp only [Psmall, Finset.mem_filter] at hf
        have hfP := mem_monicIrredFactors.mp (show f ∈ monicIrredFactors g from hf.1.1)
        exact mem_monicIrreduciblesFinset.mpr ⟨hfP.2.1, hfP.2.2.1, hf.2⟩
      have hcard_le : (Psmall.filter fun f ↦ f.natDegree = d).card ≤ monicIrreducibleCount F d := by
        rw [← card_monicIrreduciblesFinset]
        exact Finset.card_le_card hsub
      have hqd_le : (q : ℚ) ^ d ≤ 32 := by exact_mod_cast hqd.le
      have hbase_ge : 1 ≤ (32 : ℚ) / (q : ℚ) ^ d := (one_le_div (pow_pos hq_pos d)).mpr hqd_le
      exact pow_le_pow_right₀ hbase_ge hcard_le
    · have hempty : Psmall.filter (fun f ↦ f.natDegree = d) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro f hf
        simp only [Psmall, Finset.mem_filter] at hf
        exact hqd (hf.2 ▸ hf.1.2)
      rw [hempty, Finset.card_empty, pow_zero]
  have hIcc14 : (Finset.Icc 1 4 : Finset ℕ) = {1, 2, 3, 4} := by decide
  have hprod_bound : ∏ d ∈ Finset.Icc 1 4,
      (if q ^ d < 32 then ((32 : ℚ) / (q : ℚ) ^ d) ^ monicIrreducibleCount F d else 1) =
      polyDivisorBoundFive q := by
    rw [hIcc14]
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
      OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
    rw [monicIrreducibleCount_one F, monicIrreducibleCount_two F,
      monicIrreducibleCount_prime F Nat.prime_three, monicIrreducibleCount_four F,
      polyDivisorBoundFive]
    have hq_nat : Nat.card F = q := rfl
    simp only [hq_nat, pow_one]
    ring
  have hsmall_le_bound :
      ∏ f ∈ Psmall, (32 : ℚ) / (q : ℚ) ^ f.natDegree ≤ polyDivisorBoundFive q := by
    rw [hsmall_fiber, ← hprod_bound]
    refine PaperLib.Nat.prod_le_prod_rat (Finset.Icc 1 4) _ _ (fun _ _ ↦ pow_nonneg
      (div_nonneg (by norm_num) (pow_nonneg hq_pos.le _)) _) hbound_d
  have hnonneg_small : 0 ≤ ∏ f ∈ Psmall, (32 : ℚ) / (q : ℚ) ^ f.natDegree :=
    Finset.prod_nonneg fun _ _ ↦ div_nonneg (by norm_num) (pow_nonneg hq_pos.le _)
  have hnonneg_all : 0 ≤ ∏ f ∈ P, (32 : ℚ) / (q : ℚ) ^ f.natDegree :=
    Finset.prod_nonneg fun _ _ ↦ div_nonneg (by norm_num) (pow_nonneg hq_pos.le _)
  have hrat_le : ∏ f ∈ P, (32 : ℚ) / (q : ℚ) ^ f.natDegree ≤ polyDivisorBoundFive q := by
    rw [hsplit]
    calc
      (∏ f ∈ Psmall, (32 : ℚ) / (q : ℚ) ^ f.natDegree) *
          (∏ f ∈ Plarge, (32 : ℚ) / (q : ℚ) ^ f.natDegree)
          ≤ (∏ f ∈ Psmall, (32 : ℚ) / (q : ℚ) ^ f.natDegree) * 1 :=
            mul_le_mul_of_nonneg_left hlarge_le hnonneg_small
      _ = ∏ f ∈ Psmall, (32 : ℚ) / (q : ℚ) ^ f.natDegree := mul_one _
      _ ≤ polyDivisorBoundFive q := hsmall_le_bound
  rw [hpow32]
  calc
    (∏ f ∈ P, (32 : ℚ) / (q : ℚ) ^ f.natDegree) * (q : ℚ) ^ (∑ f ∈ P, f.natDegree)
        ≤ (∏ f ∈ P, (32 : ℚ) / (q : ℚ) ^ f.natDegree) * (q : ℚ) ^ g.natDegree :=
          mul_le_mul_of_nonneg_left hq_sum_le hnonneg_all
    _ ≤ polyDivisorBoundFive q * (q : ℚ) ^ g.natDegree :=
          mul_le_mul_of_nonneg_right hrat_le (pow_nonneg hq_pos.le _)

/-- **Polynomial Fifth-Power Squarefree Divisor Bound**: for any divisor `g ∣ X ^ n - 1` (`1 ≤ n`)
over a finite field `F`, the fifth power of the number of squarefree monic divisors of `g` is
bounded by `polyDivisorBoundFive (Nat.card F) * (Nat.card F : ℚ) ^ g.natDegree`. -/
theorem polySqfreeDivCount_pow_five_le {F : Type*} [Field F] [Finite F]
    {n : ℕ} (hn : 1 ≤ n) {g : F[X]} (hg : g ∣ X ^ n - 1) :
    (by classical exact ((g.monicDivisors.filter Squarefree).card : ℚ) ^ 5) ≤
      polyDivisorBoundFive (Nat.card F) * (Nat.card F : ℚ) ^ g.natDegree :=
  polySqfreeDivCount_pow_five_le_of_ne_zero
    (ne_zero_of_dvd_ne_zero (X_pow_sub_C_ne_zero hn 1) hg)

private lemma ite_pos_eq {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a :=
  ite_eq_left_iff.mpr fun hn ↦ absurd h hn

private lemma ite_neg_eq {α : Type*} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b :=
  ite_eq_right_iff.mpr fun hp ↦ absurd hp h

private lemma pow_div_block_le {q : ℕ} (lo m k rem : ℕ) (B R : ℚ)
    (hlo_pos : 1 ≤ lo) (hlo : lo ≤ q) (hq : q ≤ m * k + rem)
    (hB : (32 : ℚ) / (lo : ℚ) ≤ B) (hB1 : 1 ≤ B) (hBm : B ^ m ≤ R)
    (hpow : R ^ k * B ^ rem ≤ 262144) :
    ((32 : ℚ) / (q : ℚ)) ^ q ≤ 262144 := by
  have _hlo_pos' : (0 : ℚ) < lo := by exact_mod_cast hlo_pos
  have hdiv : (32 : ℚ) / (q : ℚ) ≤ (32 : ℚ) / (lo : ℚ) := by
    have hle : (lo : ℚ) ≤ q := by exact_mod_cast hlo
    gcongr
  have hbase : (32 : ℚ) / (q : ℚ) ≤ B := hdiv.trans hB
  have h0 : 0 ≤ (32 : ℚ) / (q : ℚ) := div_nonneg (by norm_num) (Nat.cast_nonneg q)
  have hB0 : 0 ≤ B := by linarith
  calc
    ((32 : ℚ) / (q : ℚ)) ^ q ≤ B ^ q := pow_le_pow_left₀ h0 hbase q
    _ ≤ B ^ (m * k + rem) := pow_le_pow_right₀ hB1 hq
    _ = (B ^ m) ^ k * B ^ rem := by rw [pow_add, pow_mul]
    _ ≤ R ^ k * B ^ rem :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pow_nonneg hB0 m) hBm k) (pow_nonneg hB0 rem)
    _ ≤ 262144 := hpow

private lemma polyDivisorBoundFive_eq_of_six_le {q : ℕ} (hq6 : 6 ≤ q) (hq32 : q < 32) :
    polyDivisorBoundFive q = ((32 : ℚ) / (q : ℚ)) ^ q := by
  have h2 : ¬ q ^ 2 < 32 := by nlinarith
  have h3 : ¬ q ^ 3 < 32 := by nlinarith
  have h4 : ¬ q ^ 4 < 32 := by nlinarith
  rw [polyDivisorBoundFive, ite_pos_eq hq32, ite_neg_eq h2, ite_neg_eq h3, ite_neg_eq h4,
    mul_one, mul_one, mul_one]

/-- For every `2 ≤ q`, `polyDivisorBoundFive q ≤ 262144` (sharp at `q = 2` and `q = 4`). -/
theorem polyDivisorBoundFive_le {q : ℕ} (hq : 2 ≤ q) :
    polyDivisorBoundFive q ≤ 262144 := by
  by_cases hq32 : q < 32
  · by_cases hq6 : q < 6
    · interval_cases q <;> norm_num [polyDivisorBoundFive]
    · rw [polyDivisorBoundFive_eq_of_six_le (by omega) hq32]
      rcases le_or_gt q 7 with h | h
      · exact pow_div_block_le 6 1 7 0 (16 / 3) (16 / 3) (by omega) (by omega) (by omega)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rcases le_or_gt q 9 with h | h
      · exact pow_div_block_le 8 1 9 0 4 4 (by omega) (by omega) (by omega)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rcases eq_or_ne q 10 with rfl | _
      · norm_num
      rcases eq_or_ne q 11 with rfl | _
      · norm_num
      rcases eq_or_ne q 12 with rfl | _
      · norm_num
      rcases eq_or_ne q 13 with rfl | _
      · norm_num
      rcases le_or_gt q 15 with h | h
      · exact pow_div_block_le 14 3 5 0 (16 / 7) 12 (by omega) (by omega) (by omega)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rcases le_or_gt q 18 with h | h
      · exact pow_div_block_le 16 1 18 0 2 2 (by omega) (by omega) (by omega)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rcases le_or_gt q 21 with h | h
      · exact pow_div_block_le 19 4 5 1 (7 / 4) 10 (by omega) (by omega) (by omega)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      rcases le_or_gt q 23 with h | h
      · exact pow_div_block_le 22 4 6 0 (3 / 2) 6 (by omega) (by omega) (by omega)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      exact pow_div_block_le 24 4 8 0 (4 / 3) 4 (by omega) (by omega) (by omega)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have h2 : ¬ q ^ 2 < 32 := fun h ↦ hq32 (lt_of_le_of_lt (Nat.le_self_pow (by decide) q) h)
    have h3 : ¬ q ^ 3 < 32 := fun h ↦ hq32 (lt_of_le_of_lt (Nat.le_self_pow (by decide) q) h)
    have h4 : ¬ q ^ 4 < 32 := fun h ↦ hq32 (lt_of_le_of_lt (Nat.le_self_pow (by decide) q) h)
    rw [polyDivisorBoundFive, ite_neg_eq hq32, ite_neg_eq h2, ite_neg_eq h3, ite_neg_eq h4]
    norm_num

/-! ### 4. Concrete Witnesses -/

/-- Witness: over `\mathbb{F}_2`, `X ^ 15 - 1` has irreducible factors of degrees `1, 2, 4, 4, 4`.
-/
theorem polyFactorDegrees_two_fifteen :
    polyFactorDegrees 2 15 = [1, 2, 4, 4, 4] := by
  decide

/-- Witness: over `\mathbb{F}_2`, `X ^ 6 - 1 = (X ^ 3 - 1) ^ 2` has monic irreducible factors of
degrees `1, 2`. -/
theorem polyFactorDegrees_two_six :
    polyFactorDegrees 2 6 = [1, 2] := by
  decide

/-- Sharpness witness: `polyDivisorBoundFive 2 = 262144`. -/
theorem polyDivisorBoundFive_two : polyDivisorBoundFive 2 = 262144 := by
  norm_num [polyDivisorBoundFive]

/-- Sharpness witness: `polyDivisorBoundFive 4 = 262144`. -/
theorem polyDivisorBoundFive_four : polyDivisorBoundFive 4 = 262144 := by
  norm_num [polyDivisorBoundFive]

/-- Large-field regime witness: `polyDivisorBoundFive 32 = 1`. -/
theorem polyDivisorBoundFive_thirtyTwo : polyDivisorBoundFive 32 = 1 := by
  norm_num [polyDivisorBoundFive]

end PaperLib.Polynomial
