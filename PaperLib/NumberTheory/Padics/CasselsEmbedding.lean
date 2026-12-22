/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers

import Mathlib.Algebra.MonoidAlgebra.Cardinal
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Finsupp.Encodable
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import TauCeti.NumberTheory.Padics.Cardinality

/-!
# Cassels' $p$-adic Embedding Theorem

Every finitely generated field extension $L / \mathbb{Q}$ of characteristic zero embeds into
$\mathbb{Q}_p$ for infinitely many primes $p$, sending any prescribed finite subset
$T \subseteq L$ into $\mathbb{Z}_p$ and any prescribed finite subset $U \subseteq L \setminus \{0\}$
into $\mathbb{Z}_p^\times$ (Cassels 1976; Lech 1953).

We give a self-contained, elementary proof under standard Lean axioms built from four ingredients:
1. **Schur's theorem** (`Padic.exists_prime_gt_and_dvd_eval`): every nonconstant integer polynomial
   admits arbitrarily large prime divisors among its integer values.
2. **Uncountability of $\mathbb{Z}_p$** (`Padic.uncountable_padicInt`) via the continuum
   cardinality of $\mathbb{Q}_p$ (`TauCeti.Padic.cardinalMk_eq_continuum`), yielding algebraically
   independent lifts in prescribed congruence classes modulo $p\mathbb{Z}_p$.
3. **Transcendence basis, primitive element, and uniform denominator clearing** over
   $\mathbb{Z}[X_1, \dots, X_r]$.
4. **Integer specialization and Hensel's lemma** (`hensels_lemma`) to lift a simple root modulo $p$
   into $\mathbb{Z}_p$ and assemble the field embedding $L \hookrightarrow \mathbb{Q}_p$.

## Main declarations

* `Padic.exists_prime_gt_and_dvd_eval`: Schur's theorem on arbitrarily large prime divisors of
  values of nonconstant integer polynomials.
* `Padic.uncountable_padicInt`: uncountability of the ring of $p$-adic integers $\mathbb{Z}_p$.
* `Padic.exists_prime_gt_and_fieldHom_padic`: Cassels' $p$-adic embedding theorem for finitely
  generated subfields of any field of characteristic zero, controlling integral elements $T$ and
  nonzero units $U$.
* `Padic.exists_prime_gt_and_ringHom_padicInt`: ring-level corollary embedding any finitely
  generated $\mathbb{Z}$-subalgebra of a characteristic-zero field injectively into $\mathbb{Z}_p$
  while sending a prescribed finite set of nonzero elements into $\mathbb{Z}_p^\times$.
* `Padic.exists_prime_gt_three_and_fieldHom_padic_witness`, `Padic.isEmpty_ringHom_zmod_padic`,
  `Padic.not_exists_prime_dvd_eval_one`: positive witness and sharpness counterexamples for
  characteristic zero and nonconstancy.

## References

* Shintaro Murakami, Yohei Tachiya, *Linear independence of certain numbers in the base-$b$
  number system*, arXiv:2205.15601 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Polynomial

namespace Padic

/-! ### 1. Schur's theorem on prime divisors of polynomial values -/

/-- **Schur's theorem on prime divisors of polynomial values.** For every nonconstant integer
polynomial `f : ℤ[X]` (`0 < f.natDegree`) and every `B : ℕ`, there exist a prime `p > B` and an
integer `x : ℤ` such that `(p : ℤ) ∣ f.eval x`. -/
theorem exists_prime_gt_and_dvd_eval (f : ℤ[X]) (hf : 0 < f.natDegree) (B : ℕ) :
    ∃ p : ℕ, p.Prime ∧ B < p ∧ ∃ x : ℤ, (p : ℤ) ∣ f.eval x := by
  by_cases hc : f.eval 0 = 0
  · obtain ⟨p, hBp, hp⟩ := Nat.exists_infinite_primes (B + 1)
    exact ⟨p, hp, Nat.lt_of_succ_le hBp, 0, by simp [hc]⟩
  · set c : ℤ := f.eval 0
    set m : ℤ := (B.factorial : ℤ)
    have hcm_ne : c * m ≠ 0 := mul_ne_zero hc (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero B))
    let g : ℤ[X] := f.comp (Polynomial.C (c * m) * Polynomial.X)
    have hg_deg : g.natDegree = f.natDegree := by
      rw [Polynomial.natDegree_comp, Polynomial.natDegree_C_mul hcm_ne, Polynomial.natDegree_X,
        mul_one]
    have hfin : (⋃ v ∈ (Finset.Icc (-|c|) |c| : Finset ℤ),
        {k : ℤ | (g - Polynomial.C v).IsRoot k}).Finite := by
      refine Set.Finite.biUnion (Finset.finite_toSet _) fun v _ ↦ Polynomial.finite_setOfPred_isRoot
        fun h0 ↦ ?_
      have hdeg := Polynomial.natDegree_sub_C (p := g) (a := v)
      rw [h0, Polynomial.natDegree_zero] at hdeg; omega
    obtain ⟨k, hk⟩ := (Set.infinite_univ.sdiff hfin).nonempty
    have hk_out : |c| < |f.eval (c * m * k)| := by
      rw [show f.eval (c * m * k) = g.eval k by simp [g, Polynomial.eval_comp]]
      by_contra hle; push Not at hle
      exact hk.2 (Set.mem_biUnion (Finset.mem_Icc.mpr (abs_le.mp hle)) (by simp [IsRoot]))
    obtain ⟨r, hr⟩ : c * m * k ∣ f.eval (c * m * k) - c := by
      simpa [c] using Polynomial.sub_dvd_eval_sub (c * m * k) 0 f
    set q : ℤ := 1 + m * k * r
    have hfac : f.eval (c * m * k) = c * q := by
      linear_combination eq_add_of_sub_eq' hr
    have hq_gt : 1 < q.natAbs := by
      have h1 : c.natAbs < (f.eval (c * m * k)).natAbs := by zify; exact hk_out
      rw [hfac, Int.natAbs_mul] at h1
      nlinarith [Int.natAbs_pos.mpr hc]
    set p : ℕ := q.natAbs.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hp_dvd_q : (p : ℤ) ∣ q := Int.natCast_dvd.mpr (Nat.minFac_dvd q.natAbs)
    have hBp : B < p := by
      by_contra hle; push Not at hle
      have hp_dvd_m : (p : ℤ) ∣ m := Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial hp.pos hle)
      have hp_dvd_one : (p : ℤ) ∣ 1 := by
        simpa [q] using dvd_sub hp_dvd_q
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp_dvd_m k) r)
      exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hp_dvd_one)
    exact ⟨p, hp, hBp, c * m * k, by rw [hfac]; exact dvd_mul_of_dvd_right hp_dvd_q c⟩

/-! ### 2. Uncountability of `ℤ_[p]` and transcendental lifts modulo `p` -/

/-- The ring of $p$-adic integers `ℤ_[p]` is uncountable for every prime `p`. -/
theorem uncountable_padicInt {p : ℕ} [hp : Fact p.Prime] : Uncountable ℤ_[p] := by
  rw [uncountable_iff_not_countable]
  intro _
  have : IsFractionRing ℤ_[p] ℚ_[p] := PadicInt.isFractionRing
  have hq : Countable ℚ_[p] :=
    Function.Surjective.countable
      (f := fun xy : ℤ_[p] × ℤ_[p] ↦ (xy.1 : ℚ_[p]) / (xy.2 : ℚ_[p])) fun x ↦ by
        obtain ⟨a, b, _, hx⟩ := IsFractionRing.div_surjective (A := ℤ_[p]) x
        exact ⟨(a, b), hx⟩
  have hle : Cardinal.mk ℚ_[p] ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  rw [TauCeti.Padic.cardinalMk_eq_continuum p] at hle
  exact Cardinal.aleph0_lt_continuum.not_ge hle

private lemma exists_algIndep_padicInt_mod_p (p : ℕ) [hp : Fact p.Prime] :
    ∀ {r : ℕ} (a : Fin r → ℤ), ∃ τ : Fin r → ℤ_[p],
      AlgebraicIndependent ℚ (fun i ↦ (τ i : ℚ_[p])) ∧
      ∀ i, ∃ w : ℤ_[p], τ i = (a i : ℤ_[p]) + (p : ℤ_[p]) * w
  | 0, _ => ⟨Fin.elim0, algebraicIndependent_empty_type, fun i ↦ i.elim0⟩
  | r + 1, a => by
      obtain ⟨τ₀, hτ₀_ind, hτ₀_mod⟩ :=
        exists_algIndep_padicInt_mod_p p (fun i : Fin r ↦ a i.castSucc)
      let τ₀_Q : Fin r → ℚ_[p] := fun i ↦ (τ₀ i : ℚ_[p])
      let A₀ : Subalgebra ℚ ℚ_[p] := Algebra.adjoin ℚ (Set.range τ₀_Q)
      have hA₀_mem : ∀ x : ℚ_[p], x ∈ A₀ ↔
          x ∈ Set.range (MvPolynomial.aeval τ₀_Q : MvPolynomial (Fin r) ℚ →ₐ[ℚ] ℚ_[p]) := fun x ↦ by
        change x ∈ Algebra.adjoin ℚ (Set.range τ₀_Q) ↔ _
        rw [Algebra.adjoin_range_eq_range_aeval]; rfl
      have : Countable A₀ := Function.Surjective.countable
        (f := fun P : MvPolynomial (Fin r) ℚ ↦ (⟨MvPolynomial.aeval τ₀_Q P,
          (hA₀_mem _).mpr ⟨P, rfl⟩⟩ : A₀))
        fun ⟨x, hx⟩ ↦ by obtain ⟨P, rfl⟩ := (hA₀_mem x).mp hx; exact ⟨P, rfl⟩
      have : Countable (Polynomial A₀) := Function.injective_id.countable
      have halg_count : ({x : ℚ_[p] | IsAlgebraic A₀ x}).Countable := by
        refine (Set.countable_iUnion fun P : {P : Polynomial A₀ // P ≠ 0} ↦
          (finite_setOfPred_isRoot (p := P.val.map (algebraMap A₀ ℚ_[p])) fun h0 ↦
            P.property (map_injective (algebraMap A₀ ℚ_[p]) Subtype.val_injective
              (by simpa using h0))).countable).mono fun x ⟨P, hP_ne, hPx⟩ ↦ Set.mem_iUnion.mpr
                ⟨⟨P, hP_ne⟩, by simpa [IsRoot, aeval_def, eval_map] using hPx⟩
      let shift : ℤ_[p] → ℚ_[p] := fun w ↦
        (((a (Fin.last r) : ℤ_[p]) + (p : ℤ_[p]) * w : ℤ_[p]) : ℚ_[p])
      have hshift_inj : Function.Injective shift := fun w₁ w₂ h ↦
        mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero) (add_left_cancel (Subtype.ext h))
      have hunc_range : ¬ (Set.range shift).Countable := fun hc ↦ by
        have : Countable (Set.range shift) := hc.to_subtype
        exact not_countable_iff.mpr (uncountable_padicInt (p := p))
          (Function.Injective.countable (f := Set.rangeFactorization shift) fun w₁ w₂ h ↦
            hshift_inj (congrArg (Subtype.val : Set.range shift → ℚ_[p]) h))
      obtain ⟨_, ⟨w, rfl⟩, htrans⟩ :=
        Set.not_subset.mp (fun h ↦ hunc_range (halg_count.mono h))
      let lastVal : ℤ_[p] := (a (Fin.last r) : ℤ_[p]) + (p : ℤ_[p]) * w
      let τ : Fin (r + 1) → ℤ_[p] := Fin.snoc τ₀ lastVal
      have hopt : AlgebraicIndependent ℚ (fun o : Option (Fin r) ↦ o.elim (shift w) τ₀_Q) :=
        (hτ₀_ind.option_iff_transcendental (shift w)).mpr htrans
      let e : Fin (r + 1) ≃ Option (Fin r) :=
        { toFun := Fin.lastCases none some, invFun := Option.elim' (Fin.last r) Fin.castSucc
          left_inv := fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp) i
          right_inv := fun o ↦ by cases o <;> simp }
      have hcomp : (fun i : Fin (r + 1) ↦ (τ i : ℚ_[p])) =
          (fun o : Option (Fin r) ↦ o.elim (shift w) τ₀_Q) ∘ e := funext fun i ↦
        Fin.lastCases (by simp [e, τ, shift, lastVal]) (fun j ↦ by simp [e, τ, τ₀_Q]) i
      exact ⟨τ, hcomp ▸ hopt.comp e e.injective,
        fun i ↦ Fin.lastCases ⟨w, by simp [τ, lastVal]⟩ (fun j ↦ by simpa [τ] using hτ₀_mod j) i⟩

/-! ### 3. Transcendence basis, denominator clearing, and integer specialization -/

private lemma exists_maximal_algIndep_subset {K : Type*} [Field K] [CharZero K] (S : Finset K) :
    ∃ I : Finset K, I ⊆ S ∧ AlgebraicIndependent ℚ (fun x : I ↦ (x : K)) ∧
      ∀ s ∈ S, IsAlgebraic (IntermediateField.adjoin ℚ (I : Set K)) s := by
  classical
  let cands : Finset (Finset K) :=
    S.powerset.filter fun I ↦ AlgebraicIndependent ℚ (fun x : I ↦ (x : K))
  have hne : cands.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset S, ?_⟩⟩
    have : IsEmpty (∅ : Finset K) := ⟨fun x ↦ Finset.notMem_empty x.val x.property⟩
    exact algebraicIndependent_empty_type
  obtain ⟨I, hI_mem, hI_max⟩ := Finset.exists_max_image cands Finset.card hne
  obtain ⟨hIS, hI_ind⟩ := Finset.mem_filter.mp hI_mem
  rw [Finset.mem_powerset] at hIS
  refine ⟨I, hIS, hI_ind, fun s hs ↦ ?_⟩
  by_cases hsI : s ∈ I
  · exact isAlgebraic_algebraMap (⟨s, IntermediateField.subset_adjoin _ _ hsI⟩ :
      IntermediateField.adjoin ℚ (I : Set K))
  · by_contra hnotalg
    let valI : I → K := fun x ↦ (x : K)
    have htrans_adjoin : Transcendental (Algebra.adjoin ℚ (Set.range valI)) s :=
      fun ⟨P, hP_ne, hPs⟩ ↦ hnotalg <| by
        have hsub : Algebra.adjoin ℚ (Set.range valI) ≤
            (IntermediateField.adjoin ℚ (I : Set K)).toSubalgebra :=
          Algebra.adjoin_le_iff.mpr
            (by rintro _ ⟨y, rfl⟩; exact IntermediateField.subset_adjoin _ _ y.property)
        let j : Algebra.adjoin ℚ (Set.range valI) →+* IntermediateField.adjoin ℚ (I : Set K) :=
          { toFun := fun x ↦ ⟨x.val, hsub x.property⟩, map_one' := rfl, map_mul' := fun _ _ ↦ rfl
            map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
        have hj_inj : Function.Injective j := fun x y h ↦
          Subtype.ext (congrArg (Subtype.val : IntermediateField.adjoin ℚ (I : Set K) → K) h)
        refine ⟨P.map j, fun h0 ↦ hP_ne (Polynomial.map_injective j hj_inj (by simpa using h0)), ?_⟩
        have hcomp : (algebraMap (IntermediateField.adjoin ℚ (I : Set K)) K).comp j =
            algebraMap (Algebra.adjoin ℚ (Set.range valI)) K := rfl
        simpa [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp] using hPs
    have hopt : AlgebraicIndependent ℚ (fun o : Option I ↦ o.elim s valI) :=
      (hI_ind.option_iff_transcendental s).mpr htrans_adjoin
    let e : (insert s I : Finset K) ≃ Option I :=
      { toFun := fun x ↦ if hx : x.val = s then none
          else some ⟨x.val, (Finset.mem_insert.mp x.property).resolve_left hx⟩
        invFun := Option.elim' ⟨s, Finset.mem_insert_self s I⟩
          (fun y ↦ ⟨y.val, Finset.mem_insert_of_mem y.property⟩)
        left_inv := fun x ↦ by by_cases hx : x.val = s <;> ext <;> simp [hx]
        right_inv := fun o ↦ by
          cases o with
          | none => simp
          | some y => simp [show y.val ≠ s from fun h ↦ hsI (h ▸ y.property)] }
    have hcomp : (fun x : (insert s I : Finset K) ↦ (x : K)) =
        (fun o : Option I ↦ o.elim s valI) ∘ e :=
      funext fun x ↦ by by_cases hx : x.val = s <;> simp [e, hx, valI]
    have hle := hI_max (insert s I) (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset hs hIS), hcomp ▸ hopt.comp e e.injective⟩)
    rw [Finset.card_insert_of_notMem hsI] at hle; omega

private lemma exists_common_denom_poly {r : ℕ} {K₀ : Type*} [Field K₀]
    (ι : MvPolynomial (Fin r) ℤ →+* K₀)
    (hrepr : ∀ z : K₀, ∃ P Q : MvPolynomial (Fin r) ℤ, Q ≠ 0 ∧ ι Q * z = ι P)
    (ps : Finset (Polynomial K₀)) :
    ∃ Q : MvPolynomial (Fin r) ℤ, Q ≠ 0 ∧
      ∀ p ∈ ps, ∃ P : Polynomial (MvPolynomial (Fin r) ℤ),
        P.map ι = Polynomial.C (ι Q) * p := by
  classical
  have hsingle : ∀ p : Polynomial K₀, ∃ (Qp : MvPolynomial (Fin r) ℤ)
      (Pp : Polynomial (MvPolynomial (Fin r) ℤ)), Qp ≠ 0 ∧ Pp.map ι = Polynomial.C (ι Qp) * p := by
    intro p
    choose P Q hQ hPQ using fun k : ℕ ↦ hrepr (p.coeff k)
    let Qp : MvPolynomial (Fin r) ℤ := ∏ k ∈ p.support, Q k
    have hQp_ne : Qp ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ hQ k
    let Pp : Polynomial (MvPolynomial (Fin r) ℤ) :=
      ∑ k ∈ p.support, Polynomial.monomial k ((∏ j ∈ p.support.erase k, Q j) * P k)
    refine ⟨Qp, Pp, hQp_ne, ?_⟩
    ext n
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
    simp only [Pp, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply]
    by_cases hn : n ∈ p.support
    · rw [Finset.sum_eq_single n]
      · simp only [↓reduceIte, map_mul]
        rw [← hPQ n, ← mul_assoc, ← map_mul, Finset.prod_erase_mul _ _ hn]
      · intro b _ hbn; exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hbn
      · intro h; exact absurd hn h
    · rw [Finset.sum_eq_zero]
      · rw [map_zero, Polynomial.notMem_support_iff.mp hn, mul_zero]
      · intro b hb; exact ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hb) hn
  choose Qp Pp hQp_ne hPp using hsingle
  let Q : MvPolynomial (Fin r) ℤ := ∏ p ∈ ps, Qp p
  refine ⟨Q, Finset.prod_ne_zero_iff.mpr fun p _ ↦ hQp_ne p, fun p hp ↦ ?_⟩
  refine ⟨Polynomial.C (∏ q ∈ ps.erase p, Qp q) * Pp p, ?_⟩
  rw [Polynomial.map_mul, Polynomial.map_C, hPp p, ← mul_assoc, ← Polynomial.C_mul, ← map_mul,
    Finset.prod_erase_mul _ _ hp]

private lemma exists_eval_ne_zero {r : ℕ} {Q : MvPolynomial (Fin r) ℤ} (hQ : Q ≠ 0) :
    ∃ a : Fin r → ℤ, MvPolynomial.eval a Q ≠ 0 := by
  by_contra hall
  push Not at hall
  exact hQ (MvPolynomial.funext fun a ↦ by simpa using hall a)

/-! ### 4. Algebraic setup and $p$-adic lifting helpers for Cassels' theorem -/

private lemma exists_fraction_repr_adjoin {K : Type*} [Field K] [CharZero K] (I : Finset K)
    (hI_ind : AlgebraicIndependent ℚ (fun x : I ↦ (x : K))) :
    ∃ (r : ℕ) (ιK₀ : MvPolynomial (Fin r) ℤ →+* IntermediateField.adjoin ℚ (I : Set K))
      (equivK₀ : FractionRing (MvPolynomial (Fin r) ℤ) ≃+*
        IntermediateField.adjoin ℚ (I : Set K)),
      Function.Injective ιK₀ ∧
      (∀ G : MvPolynomial (Fin r) ℤ,
        equivK₀ (algebraMap (MvPolynomial (Fin r) ℤ) _ G) = ιK₀ G) ∧
      ∀ z : IntermediateField.adjoin ℚ (I : Set K),
        ∃ P Q : MvPolynomial (Fin r) ℤ, Q ≠ 0 ∧ ιK₀ Q * z = ιK₀ P := by
  classical
  set K₀ : IntermediateField ℚ K := IntermediateField.adjoin ℚ (I : Set K)
  let r : ℕ := I.card
  let eI : Fin r ≃ I := I.equivFin.symm
  let t : Fin r → K := fun i ↦ (eI i).val
  have ht_ind : AlgebraicIndependent ℚ t := hI_ind.comp eI eI.injective
  let ιK₀ : MvPolynomial (Fin r) ℤ →+* K₀ :=
    MvPolynomial.eval₂Hom (Int.castRingHom K₀)
      (fun i ↦ ⟨t i, IntermediateField.subset_adjoin _ _ (eI i).property⟩)
  have hιK₀_inj : Function.Injective ιK₀ := fun P₁ P₂ h ↦ by
    have hcomp : (algebraMap K₀ K).comp ιK₀ =
        (MvPolynomial.aeval t).toRingHom.comp (MvPolynomial.map (Int.castRingHom ℚ)) := by
      apply MvPolynomial.ringHom_ext <;> intro x <;> simp [ιK₀]
    have hcoe : ∀ G, (ιK₀ G : K) = MvPolynomial.aeval t (MvPolynomial.map (Int.castRingHom ℚ) G) :=
      fun G ↦ congrArg (fun φ : MvPolynomial (Fin r) ℤ →+* K ↦ φ G) hcomp
    exact MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
      ((algebraicIndependent_iff_injective_aeval.mp ht_ind) (by rw [← hcoe, ← hcoe, h]))
  let liftK₀ : FractionRing (MvPolynomial (Fin r) ℤ) →+* K₀ := IsFractionRing.lift hιK₀_inj
  have hliftK₀_surj : Function.Surjective liftK₀ := by
    have hrange : ((algebraMap K₀ K).comp liftK₀).fieldRange = K₀.toSubfield := by
      have hcomp_eq : ((algebraMap K₀ K).comp liftK₀).comp
          (algebraMap (MvPolynomial (Fin r) ℤ) (FractionRing (MvPolynomial (Fin r) ℤ))) =
          (algebraMap K₀ K).comp ιK₀ := RingHom.ext fun x ↦ by
        change algebraMap K₀ K (IsFractionRing.lift hιK₀_inj (algebraMap _ _ x)) = _
        rw [IsFractionRing.lift_algebraMap]; rfl
      rw [IsFractionRing.ringHom_fieldRange_eq_of_comp_eq hcomp_eq]
      refine le_antisymm (Subfield.closure_le.mpr (by rintro _ ⟨G, rfl⟩; exact (ιK₀ G).property)) ?_
      rw [IntermediateField.adjoin_toSubfield]
      refine Subfield.closure_le.mpr (Set.union_subset ?_
        (fun x hx ↦ Subfield.subset_closure ⟨MvPolynomial.X (eI.symm ⟨x, hx⟩), by simp [ιK₀, t]⟩))
      rintro _ ⟨q, rfl⟩
      have hq_eq : (algebraMap ℚ K q) = (q.num : K) / (q.den : K) := by
        simpa using congrArg (algebraMap ℚ K) (Rat.num_div_den q).symm
      rw [hq_eq]
      exact div_mem (Subfield.subset_closure ⟨MvPolynomial.C q.num, by simp [ιK₀]⟩)
        (Subfield.subset_closure ⟨MvPolynomial.C (q.den : ℤ), by simp [ιK₀]⟩)
    intro z
    obtain ⟨u, hu⟩ : (z : K) ∈ ((algebraMap K₀ K).comp liftK₀).fieldRange := hrange ▸ z.property
    exact ⟨u, Subtype.ext hu⟩
  refine ⟨r, ιK₀, RingEquiv.ofBijective liftK₀ ⟨liftK₀.injective, hliftK₀_surj⟩,
    hιK₀_inj, fun G ↦ IsFractionRing.lift_algebraMap hιK₀_inj G, fun z ↦ ?_⟩
  obtain ⟨u, rfl⟩ := hliftK₀_surj z
  obtain ⟨P, Q, hQ_mem, hdiv⟩ := IsFractionRing.div_surjective (MvPolynomial (Fin r) ℤ) u
  refine ⟨P, Q, nonZeroDivisors.ne_zero hQ_mem, ?_⟩
  have h1 := congrArg liftK₀ (show algebraMap (MvPolynomial (Fin r) ℤ) _ Q * u = algebraMap _ _ P by
    rw [← hdiv, mul_div_cancel₀ _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hQ_mem)])
  rwa [map_mul, IsFractionRing.lift_algebraMap hιK₀_inj P,
    IsFractionRing.lift_algebraMap hιK₀_inj Q] at h1

private lemma build_padic_fieldHom_of_hensel_lift {K : Type*} [Field K] [CharZero K]
    {S U : Finset K} (hUS : U ⊆ S) (hU : ∀ u ∈ U, u ≠ 0)
    {K₀ : IntermediateField ℚ K} {L' : IntermediateField K₀ K} (hSL' : (S : Set K) ⊆ (L' : Set K))
    {α : L'} (hα_prim : IntermediateField.adjoin K₀ ({α} : Set L') = ⊤) (hα_int : IsIntegral K₀ α)
    {r : ℕ} {ιK₀ : MvPolynomial (Fin r) ℤ →+* K₀}
    {equivK₀ : FractionRing (MvPolynomial (Fin r) ℤ) ≃+* K₀}
    (hequivK₀ : ∀ G : MvPolynomial (Fin r) ℤ,
      equivK₀ (algebraMap (MvPolynomial (Fin r) ℤ) _ G) = ιK₀ G)
    {Q : MvPolynomial (Fin r) ℤ} {F : Polynomial (MvPolynomial (Fin r) ℤ)}
    (hF : F.map ιK₀ = Polynomial.C (ιK₀ Q) * minpoly K₀ α)
    {PS : S → Polynomial (MvPolynomial (Fin r) ℤ)}
    (hPS : ∀ s : S, Polynomial.aeval α ((PS s).map ιK₀) =
      algebraMap K₀ L' (ιK₀ Q) * ⟨s.val, hSL' s.property⟩)
    {PU : U → Polynomial (MvPolynomial (Fin r) ℤ)}
    (hPU : ∀ u : U, Polynomial.aeval α ((PU u).map ιK₀) =
      algebraMap K₀ L' (ιK₀ Q) * ⟨u.val⁻¹, inv_mem (hSL' (hUS u.property))⟩)
    (p : ℕ) [Fact p.Prime] (τ : Fin r → ℤ_[p]) (β : ℤ_[p])
    (hτ_ind : AlgebraicIndependent ℚ (fun i ↦ (τ i : ℚ_[p])))
    (hβ_eval : (F.map (MvPolynomial.eval₂Hom (Int.castRingHom ℤ_[p]) τ)).eval β = 0)
    (hQ_norm_one : ‖((MvPolynomial.eval₂Hom (Int.castRingHom ℤ_[p]) τ Q : ℤ_[p]) : ℚ_[p])‖ = 1) :
    ∃ ψ : IntermediateField.adjoin ℚ (S : Set K) →+* ℚ_[p],
      (∀ s : S, ‖ψ ⟨s.val, IntermediateField.subset_adjoin _ _ s.property⟩‖ ≤ 1) ∧
      (∀ u : U, ‖ψ ⟨u.val, IntermediateField.subset_adjoin _ _ (hUS u.property)⟩‖ = 1) := by
  let evτ : MvPolynomial (Fin r) ℤ →+* ℤ_[p] := MvPolynomial.eval₂Hom (Int.castRingHom ℤ_[p]) τ
  let evτQ : MvPolynomial (Fin r) ℤ →+* ℚ_[p] := PadicInt.Coe.ringHom.comp evτ
  have hevτQ_inj : Function.Injective evτQ := fun P₁ P₂ h ↦ by
    have hcomp : evτQ = (MvPolynomial.aeval (fun i ↦ (τ i : ℚ_[p]))).toRingHom.comp
        (MvPolynomial.map (Int.castRingHom ℚ)) := by
      apply MvPolynomial.ringHom_ext <;> intro x <;> simp [evτQ, evτ]
    have h' : MvPolynomial.aeval (fun i ↦ (τ i : ℚ_[p])) (MvPolynomial.map (Int.castRingHom ℚ) P₁) =
        MvPolynomial.aeval (fun i ↦ (τ i : ℚ_[p])) (MvPolynomial.map (Int.castRingHom ℚ) P₂) := by
      have := h; rw [hcomp] at this; exact this
    exact MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
      ((algebraicIndependent_iff_injective_aeval.mp hτ_ind) h')
  let ψ₀ : K₀ →+* ℚ_[p] := (IsFractionRing.lift hevτQ_inj).comp equivK₀.symm.toRingHom
  have hψ₀_comp : ψ₀.comp ιK₀ = evτQ := RingHom.ext fun G ↦ by
    change IsFractionRing.lift hevτQ_inj (equivK₀.symm (ιK₀ G)) = evτQ G
    rw [equivK₀.symm_apply_eq.mpr (hequivK₀ G).symm, IsFractionRing.lift_algebraMap hevτQ_inj G]
  have heval₂_coe : ∀ R : Polynomial ℤ_[p],
      Polynomial.eval₂ PadicInt.Coe.ringHom (β : ℚ_[p]) R = PadicInt.Coe.ringHom (R.eval β) :=
    fun R ↦ by
      have h := (Polynomial.hom_eval₂ R (RingHom.id ℤ_[p]) PadicInt.Coe.ringHom β).symm
      rwa [RingHom.comp_id] at h
  have hnorm_Q : ‖ψ₀ (ιK₀ Q)‖ = 1 := by rw [← RingHom.comp_apply, hψ₀_comp]; exact hQ_norm_one
  set μ : Polynomial K₀ := minpoly K₀ α
  have hμ_root : Polynomial.eval₂ ψ₀ (β : ℚ_[p]) μ = 0 := by
    have hmul : ψ₀ (ιK₀ Q) * Polynomial.eval₂ ψ₀ (β : ℚ_[p]) μ = 0 := by
      have h1 : (F.map ιK₀).eval₂ ψ₀ (β : ℚ_[p]) =
          ψ₀ (ιK₀ Q) * Polynomial.eval₂ ψ₀ (β : ℚ_[p]) μ := by
        rw [hF, Polynomial.eval₂_mul, Polynomial.eval₂_C]
      rw [← h1, Polynomial.eval₂_map, hψ₀_comp, ← Polynomial.eval₂_map,
        heval₂_coe (F.map evτ), hβ_eval, map_zero]
    exact (mul_eq_zero.mp hmul).resolve_left fun h0 ↦ by
      have := hnorm_Q; rw [h0, norm_zero] at this; norm_num at this
  let eqL' : L' ≃ₐ[K₀] AdjoinRoot μ :=
    (IntermediateField.topEquiv.symm.trans (IntermediateField.equivOfEq hα_prim.symm)).trans
      (IntermediateField.adjoinRootEquivAdjoin K₀ hα_int).symm
  let liftμ : AdjoinRoot μ →+* ℚ_[p] := AdjoinRoot.lift ψ₀ (β : ℚ_[p]) hμ_root
  let ψ' : L' →+* ℚ_[p] := liftμ.comp eqL'.toRingHom
  have hψ'_algebraMap : ∀ z : K₀, ψ' (algebraMap K₀ L' z) = ψ₀ z := fun z ↦ by
    have h1 : eqL' (algebraMap K₀ L' z) = algebraMap K₀ (AdjoinRoot μ) z := eqL'.commutes z
    change liftμ (eqL' (algebraMap K₀ L' z)) = ψ₀ z
    rw [h1]; exact AdjoinRoot.lift_of hμ_root
  have hψ'_α : ψ' α = (β : ℚ_[p]) := by
    have h1 : (IntermediateField.topEquiv.symm.trans
        (IntermediateField.equivOfEq hα_prim.symm)) α = IntermediateField.AdjoinSimple.gen K₀ α :=
      Subtype.ext rfl
    have hgen : eqL' α = AdjoinRoot.root μ := by
      simp only [eqL', AlgEquiv.trans_apply, h1]
      exact IntermediateField.adjoinRootEquivAdjoin_symm_apply_gen K₀ hα_int
    change liftμ (eqL' α) = (β : ℚ_[p])
    rw [hgen]; exact AdjoinRoot.lift_root hμ_root
  have hψ'_le_one : ∀ (x : L') (P : Polynomial (MvPolynomial (Fin r) ℤ)),
      Polynomial.aeval α (P.map ιK₀) = algebraMap K₀ L' (ιK₀ Q) * x → ‖ψ' x‖ ≤ 1 := by
    intro x P hPx
    have hval : ψ' (Polynomial.aeval α (P.map ιK₀)) =
        PadicInt.Coe.ringHom ((P.map evτ).eval β) := by
      have hcomp1 : ψ'.comp (algebraMap K₀ L') = ψ₀ := RingHom.ext hψ'_algebraMap
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂, ← RingHom.comp_assoc,
        hcomp1, hψ₀_comp, hψ'_α, ← Polynomial.eval₂_map, heval₂_coe (P.map evτ)]
    have hmul' := congrArg ψ' hPx.symm
    rw [map_mul, hψ'_algebraMap, hval] at hmul'
    have hnorm_mul : ‖ψ₀ (ιK₀ Q)‖ * ‖ψ' x‖ ≤ 1 := by
      rw [← norm_mul, hmul']; exact PadicInt.norm_le_one _
    rwa [hnorm_Q, one_mul] at hnorm_mul
  set L : IntermediateField ℚ K := IntermediateField.adjoin ℚ (S : Set K)
  have hL_le_L' : L.toSubfield ≤ L'.toSubfield := by
    rw [show L = IntermediateField.adjoin ℚ (S : Set K) from rfl,
      IntermediateField.adjoin_toSubfield]
    exact Subfield.closure_le.mpr (Set.union_subset
      (by rintro _ ⟨q, rfl⟩; exact (algebraMap K₀ L' (algebraMap ℚ K₀ q)).property) hSL')
  let ψ : L →+* ℚ_[p] := ψ'.comp
    { toFun := fun x ↦ ⟨x.val, hL_le_L' x.property⟩
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hψ_eq : ∀ (x : K) (hxL : x ∈ L) (hxL' : x ∈ L'), ψ ⟨x, hxL⟩ = ψ' ⟨x, hxL'⟩ :=
    fun _ _ _ ↦ rfl
  refine ⟨ψ, fun s ↦ ?_, fun u ↦ ?_⟩
  · rw [hψ_eq s.val _ (hSL' s.property)]; exact hψ'_le_one _ (PS s) (hPS s)
  · rw [hψ_eq u.val _ (hSL' (hUS u.property))]
    let uL' : L' := ⟨u.val, hSL' (hUS u.property)⟩
    let uinvL' : L' := ⟨u.val⁻¹, inv_mem uL'.property⟩
    have hle1 : ‖ψ' uL'‖ ≤ 1 := hψ'_le_one uL' (PS ⟨u.val, hUS u.property⟩)
      (hPS ⟨u.val, hUS u.property⟩)
    have hle_inv : ‖ψ' uinvL'‖ ≤ 1 := hψ'_le_one uinvL' (PU u) (hPU u)
    have hprod_one : ‖ψ' uL'‖ * ‖ψ' uinvL'‖ = 1 := by
      rw [← norm_mul, ← map_mul,
        show uL' * uinvL' = 1 by ext; exact mul_inv_cancel₀ (hU u.val u.property),
        map_one, norm_one]
    refine le_antisymm hle1 ?_
    by_contra hlt
    push Not at hlt
    have hpos : 0 < ‖ψ' uinvL'‖ :=
      (lt_or_eq_of_le (norm_nonneg (ψ' uinvL'))).resolve_right fun h ↦
        zero_ne_one (by rw [← h, mul_zero] at hprod_one; exact hprod_one)
    exact (lt_of_lt_of_le (mul_lt_mul_of_pos_right hlt hpos) (by rwa [one_mul])).ne hprod_one

private lemma exists_cassels_algebraic_data {K : Type*} [Field K] [CharZero K]
    (S : Finset K) (U : Finset K) (hUS : U ⊆ S) (hU : ∀ u ∈ U, u ≠ 0) :
    ∃ (r : ℕ) (Q : MvPolynomial (Fin r) ℤ) (F A B_poly : Polynomial (MvPolynomial (Fin r) ℤ)),
      Q ≠ 0 ∧ 0 < F.natDegree ∧ F.leadingCoeff = Q ∧
      A * F + B_poly * F.derivative = Polynomial.C (Q ^ 2) ∧
      ∀ (p : ℕ) [Fact p.Prime] (τ : Fin r → ℤ_[p]) (β : ℤ_[p]),
        AlgebraicIndependent ℚ (fun i ↦ (τ i : ℚ_[p])) →
        (F.map (MvPolynomial.eval₂Hom (Int.castRingHom ℤ_[p]) τ)).eval β = 0 →
        ‖((MvPolynomial.eval₂Hom (Int.castRingHom ℤ_[p]) τ Q : ℤ_[p]) : ℚ_[p])‖ = 1 →
        ∃ ψ : IntermediateField.adjoin ℚ (S : Set K) →+* ℚ_[p],
          (∀ s : S, ‖ψ ⟨s.val, IntermediateField.subset_adjoin _ _ s.property⟩‖ ≤ 1) ∧
          (∀ u : U, ‖ψ ⟨u.val, IntermediateField.subset_adjoin _ _ (hUS u.property)⟩‖ = 1) := by
  classical
  obtain ⟨I, _, hI_ind, hS_alg⟩ := exists_maximal_algIndep_subset S
  set K₀ : IntermediateField ℚ K := IntermediateField.adjoin ℚ (I : Set K)
  set L' : IntermediateField K₀ K := IntermediateField.adjoin K₀ (S : Set K)
  have hS_int : ∀ s ∈ (S : Set K), IsIntegral K₀ s := fun s hs ↦ (hS_alg s hs).isIntegral
  have : Finite (S : Set K) := Set.Finite.to_subtype (Finset.finite_toSet S)
  have : FiniteDimensional K₀ L' := IntermediateField.finiteDimensional_adjoin hS_int
  have : Algebra.IsAlgebraic K₀ L' := Algebra.IsAlgebraic.of_finite K₀ L'
  obtain ⟨α, hα_prim⟩ := Field.exists_primitive_element K₀ L'
  have hα_int : IsIntegral K₀ α := Algebra.IsIntegral.isIntegral α
  set μ : Polynomial K₀ := minpoly K₀ α
  have hμ_monic : μ.Monic := minpoly.monic hα_int
  have hμ_deg : 0 < μ.natDegree := minpoly.natDegree_pos hα_int
  obtain ⟨A', B', hAB'⟩ : IsCoprime μ μ.derivative := (minpoly.irreducible hα_int).separable
  have hreprL' : ∀ x : L', ∃ g : Polynomial K₀, Polynomial.aeval α g = x := fun x ↦ by
    have hx_mem : x ∈ IntermediateField.adjoin K₀ ({α} : Set L') :=
      hα_prim.symm ▸ IntermediateField.mem_top
    rwa [← IntermediateField.mem_toSubalgebra,
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hα_int.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hx_mem
  choose gS hgS using fun s : S ↦ hreprL' ⟨s.val, IntermediateField.subset_adjoin _ _ s.property⟩
  choose gUinv hgUinv using fun u : U ↦
    hreprL' ⟨u.val⁻¹, inv_mem (IntermediateField.subset_adjoin _ _ (hUS u.property))⟩
  obtain ⟨r, ιK₀, equivK₀, hιK₀_inj, hequivK₀, hreprK₀⟩ := exists_fraction_repr_adjoin I hI_ind
  let ps : Finset (Polynomial K₀) :=
    {μ, A', B'} ∪ Finset.univ.image gS ∪ Finset.univ.image gUinv
  obtain ⟨Q, hQ_ne, hps⟩ := exists_common_denom_poly ιK₀ hreprK₀ ps
  obtain ⟨F, hF⟩ := hps μ (by simp [ps])
  obtain ⟨A, hA⟩ := hps A' (by simp [ps])
  obtain ⟨B_poly, hB_poly⟩ := hps B' (by simp [ps])
  choose PS hPS using fun s : S ↦ hps (gS s) (by simp [ps])
  choose PU hPU using fun u : U ↦ hps (gUinv u) (by simp [ps])
  have hιQ_ne : ιK₀ Q ≠ 0 := fun h0 ↦ hQ_ne (hιK₀_inj (by simpa using h0))
  have hF_deg : 0 < F.natDegree := by
    have h1 : (F.map ιK₀).natDegree = F.natDegree :=
      Polynomial.natDegree_map_eq_of_injective hιK₀_inj F
    rwa [← h1, hF, Polynomial.natDegree_C_mul hιQ_ne]
  have hF_lc : F.leadingCoeff = Q := hιK₀_inj (by
    have h1 : ιK₀ F.leadingCoeff = (F.map ιK₀).leadingCoeff := by
      rw [Polynomial.leadingCoeff, Polynomial.leadingCoeff, ← Polynomial.coeff_map,
        Polynomial.natDegree_map_eq_of_injective hιK₀_inj F]
    rw [h1, hF, hμ_monic.leadingCoeff_C_mul])
  have hbezout : A * F + B_poly * F.derivative = Polynomial.C (Q ^ 2) := by
    apply Polynomial.map_injective ιK₀ hιK₀_inj
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, ← Polynomial.derivative_map,
      hA, hF, hB_poly, Polynomial.derivative_C_mul, Polynomial.map_C, map_pow]
    calc
      Polynomial.C (ιK₀ Q) * A' * (Polynomial.C (ιK₀ Q) * μ) +
          Polynomial.C (ιK₀ Q) * B' * (Polynomial.C (ιK₀ Q) * μ.derivative)
        = Polynomial.C (ιK₀ Q) ^ 2 * (A' * μ + B' * μ.derivative) := by ring
      _ = Polynomial.C (ιK₀ Q ^ 2) := by rw [hAB', mul_one, map_pow]
  refine ⟨r, Q, F, A, B_poly, hQ_ne, hF_deg, hF_lc, hbezout,
    fun p hp τ β hτ_ind hβ_eval hQ_norm_one ↦
      build_padic_fieldHom_of_hensel_lift hUS hU (IntermediateField.subset_adjoin K₀ (S : Set K))
        hα_prim hα_int hequivK₀ hF
        (fun s ↦ by rw [hPS s, map_mul, Polynomial.aeval_C, hgS s])
        (fun u ↦ by rw [hPU u, map_mul, Polynomial.aeval_C, hgUinv u])
        p τ β hτ_ind hβ_eval hQ_norm_one⟩

/-! ### 5. Cassels' $p$-adic embedding theorem and ring-level corollary -/

/-- **Cassels' $p$-adic embedding theorem.** Let `K` be a field of characteristic zero, let
`T U : Finset K` with every `u ∈ U` nonzero, and let `B : ℕ`. Then there exist a prime `p > B`
and a field homomorphism `ψ : IntermediateField.adjoin ℚ ((T ∪ U : Finset K) : Set K) →+* ℚ_[p]`
(necessarily injective) mapping every element of `T` into the closed unit disc (`‖ψ t‖ ≤ 1`) and
every element of `U` onto the unit sphere (`‖ψ u‖ = 1`). -/
theorem exists_prime_gt_and_fieldHom_padic {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    (T U : Finset K) (hU : ∀ u ∈ U, u ≠ 0) (B : ℕ) :
    ∃ (p : ℕ) (_ : Fact p.Prime), B < p ∧
      ∃ ψ : IntermediateField.adjoin ℚ ((T ∪ U : Finset K) : Set K) →+* ℚ_[p],
        (∀ t (ht : t ∈ T),
          ‖ψ ⟨t, IntermediateField.subset_adjoin _ _
            (Finset.mem_coe.mpr (Finset.mem_union_left U ht))⟩‖ ≤ 1) ∧
        (∀ u (hu : u ∈ U),
          ‖ψ ⟨u, IntermediateField.subset_adjoin _ _
            (Finset.mem_coe.mpr (Finset.mem_union_right T hu))⟩‖ = 1) := by
  set S : Finset K := T ∪ U
  obtain ⟨r, Q, F, A, B_poly, hQ_ne, hF_deg, hF_lc, hbezout, hbuild⟩ :=
    exists_cassels_algebraic_data S U Finset.subset_union_right hU
  obtain ⟨a, ha⟩ := exists_eval_ne_zero hQ_ne
  let f₀ : ℤ[X] := F.map (MvPolynomial.eval a)
  have hf₀_deg : 0 < f₀.natDegree := by
    rw [Polynomial.natDegree_map_eq_iff.mpr (Or.inl (hF_lc ▸ ha))]; exact hF_deg
  obtain ⟨p, hp, hBp, y₀, hy₀⟩ :=
    exists_prime_gt_and_dvd_eval f₀ hf₀_deg (max B (MvPolynomial.eval a Q).natAbs)
  have : Fact p.Prime := ⟨hp⟩
  have hp_not_dvd_Q : ¬ (p : ℤ) ∣ MvPolynomial.eval a Q := fun hdvd ↦
    not_lt_of_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr ha) (Int.natCast_dvd.mp hdvd))
      (lt_of_le_of_lt (le_max_right _ _) hBp)
  have hp_not_dvd_deriv : ¬ (p : ℤ) ∣ f₀.derivative.eval y₀ := fun hdvd ↦ by
    have hbez_eval : (A.map (MvPolynomial.eval a)).eval y₀ * f₀.eval y₀ +
        (B_poly.map (MvPolynomial.eval a)).eval y₀ * f₀.derivative.eval y₀ =
        (MvPolynomial.eval a Q) ^ 2 := by
      simpa [f₀, Polynomial.derivative_map] using
        congrArg (fun P ↦ (P.map (MvPolynomial.eval a)).eval y₀) hbezout
    have hdvd_sq : (p : ℤ) ∣ (MvPolynomial.eval a Q) ^ 2 :=
      hbez_eval ▸ dvd_add (dvd_mul_of_dvd_right hy₀ _) (dvd_mul_of_dvd_right hdvd _)
    exact hp_not_dvd_Q ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hdvd_sq)
  obtain ⟨τ, hτ_ind, hτ_mod⟩ := exists_algIndep_padicInt_mod_p p a
  let evτ : MvPolynomial (Fin r) ℤ →+* ℤ_[p] := MvPolynomial.eval₂Hom (Int.castRingHom ℤ_[p]) τ
  let π : ℤ_[p] →+* ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])} := Ideal.Quotient.mk _
  have hcomp_mod : π.comp evτ = π.comp ((Int.castRingHom ℤ_[p]).comp (MvPolynomial.eval a)) := by
    apply MvPolynomial.ringHom_ext
    · intro n; simp [evτ]
    · intro i
      obtain ⟨w, hw⟩ := hτ_mod i
      simp only [RingHom.comp_apply, evτ, MvPolynomial.eval₂Hom_X', MvPolynomial.eval_X,
        eq_intCast, π, Ideal.Quotient.eq, hw, add_sub_cancel_left]
      exact Ideal.mem_span_singleton.mpr ⟨w, rfl⟩
  have hevτ_mod : ∀ G : MvPolynomial (Fin r) ℤ,
      (p : ℤ_[p]) ∣ evτ G - (MvPolynomial.eval a G : ℤ_[p]) := fun G ↦
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp
      (congrArg (fun φ : MvPolynomial (Fin r) ℤ →+* _ ↦ φ G) hcomp_mod))
  let F_τ : Polynomial ℤ_[p] := F.map evτ
  have hpoly_mod : ∀ P : Polynomial (MvPolynomial (Fin r) ℤ),
      (p : ℤ_[p]) ∣ (P.map evτ).eval (y₀ : ℤ_[p]) -
        (((P.map (MvPolynomial.eval a)).eval y₀ : ℤ) : ℤ_[p]) := fun P ↦ by
    have h2 := congrArg (fun R ↦ R.eval (π (y₀ : ℤ_[p])))
      (show (P.map evτ).map π =
          (P.map (MvPolynomial.eval a)).map (π.comp (Int.castRingHom ℤ_[p])) by
        rw [Polynomial.map_map, Polynomial.map_map, hcomp_mod, RingHom.comp_assoc])
    have h3 : (((P.map (MvPolynomial.eval a)).map (π.comp (Int.castRingHom ℤ_[p]))).eval
        (π (y₀ : ℤ_[p]))) = π ((((P.map (MvPolynomial.eval a)).eval y₀ : ℤ) : ℤ_[p])) := by
      simp [Polynomial.eval_map]
    have h4 : ((P.map evτ).map π).eval (π (y₀ : ℤ_[p])) = π ((P.map evτ).eval (y₀ : ℤ_[p])) := by
      simp [Polynomial.eval_map]
    rw [h4, h3] at h2
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h2)
  have haeval_eq : ∀ (R : Polynomial ℤ_[p]) (z : ℤ_[p]), R.aeval z = R.eval z := fun R z ↦ by
    rw [← Polynomial.eval_map_algebraMap]; congr 1; exact Polynomial.map_id
  have hnorm_one_of_not_dvd : ∀ (z : ℤ_[p]) (z₀ : ℤ),
      (p : ℤ_[p]) ∣ z - (z₀ : ℤ_[p]) → ¬ (p : ℤ) ∣ z₀ → ‖z‖ = 1 := fun z z₀ hmod hndvd ↦ by
    refine le_antisymm (PadicInt.norm_le_one z) ?_
    by_contra hlt; push Not at hlt
    have h2 : (p : ℤ_[p]) ∣ (z₀ : ℤ_[p]) :=
      (show (z₀ : ℤ_[p]) = z - (z - (z₀ : ℤ_[p])) by ring) ▸
        dvd_sub ((PadicInt.norm_lt_one_iff_dvd z).mp hlt) hmod
    exact hndvd ((PadicInt.norm_int_lt_one_iff_dvd z₀).mp ((PadicInt.norm_lt_one_iff_dvd _).mpr h2))
  have hFτ_eval_lt : ‖F_τ.aeval (y₀ : ℤ_[p])‖ < 1 := by
    rw [haeval_eq, PadicInt.norm_lt_one_iff_dvd]
    obtain ⟨k, hk⟩ := hy₀
    exact (show F_τ.eval (y₀ : ℤ_[p]) =
        (F_τ.eval (y₀ : ℤ_[p]) - ((f₀.eval y₀ : ℤ) : ℤ_[p])) +
          ((f₀.eval y₀ : ℤ) : ℤ_[p]) by ring) ▸
      dvd_add (hpoly_mod F) ⟨(k : ℤ_[p]), by exact_mod_cast hk⟩
  have hFτ_deriv_one : ‖F_τ.derivative.aeval (y₀ : ℤ_[p])‖ = 1 := by
    rw [haeval_eq]
    exact hnorm_one_of_not_dvd _ (f₀.derivative.eval y₀)
      (by simpa [F_τ, f₀, Polynomial.derivative_map] using hpoly_mod F.derivative) hp_not_dvd_deriv
  obtain ⟨β, hβ_root, _, _, _⟩ :=
    hensels_lemma (p := p) (F := F_τ) (a := (y₀ : ℤ_[p])) (by rwa [hFτ_deriv_one, one_pow])
  obtain ⟨ψ, hψS, hψU⟩ := hbuild p τ β hτ_ind (haeval_eq F_τ β ▸ hβ_root)
    (hnorm_one_of_not_dvd (evτ Q) (MvPolynomial.eval a Q) (hevτ_mod Q) hp_not_dvd_Q)
  exact ⟨p, inferInstance, lt_of_le_of_lt (le_max_left _ _) hBp, ψ,
    fun t ht ↦ hψS ⟨t, Finset.mem_union_left U ht⟩, fun u hu ↦ hψU ⟨u, hu⟩⟩

/-- **Ring-level Cassels $p$-adic embedding theorem.** Let `K` be a field of characteristic zero,
`T U : Finset K` with every `u ∈ U` nonzero and lying in `Algebra.adjoin ℤ (T : Set K)`, and
`B : ℕ`. Then there exist a prime `p > B` and an injective ring homomorphism
`φ : Algebra.adjoin ℤ (T : Set K) →+* ℤ_[p]` mapping every element of `U` to a unit in `ℤ_[p]`. -/
theorem exists_prime_gt_and_ringHom_padicInt {K : Type*} [Field K] [CharZero K]
    (T U : Finset K) (hU : ∀ u ∈ U, u ≠ 0)
    (hUT : ∀ u ∈ U, u ∈ Algebra.adjoin ℤ (T : Set K)) (B : ℕ) :
    ∃ (p : ℕ) (_ : Fact p.Prime), B < p ∧
      ∃ φ : Algebra.adjoin ℤ (T : Set K) →+* ℤ_[p],
        Function.Injective φ ∧ ∀ u (hu : u ∈ U), IsUnit (φ ⟨u, hUT u hu⟩) := by
  classical
  obtain ⟨p, hp, hBp, ψ, hψT, hψU⟩ := exists_prime_gt_and_fieldHom_padic T U hU B
  let L : IntermediateField ℚ K := IntermediateField.adjoin ℚ ((T ∪ U : Finset K) : Set K)
  have hsub : ∀ x ∈ Algebra.adjoin ℤ (T : Set K), x ∈ L := fun x hx ↦
    Algebra.adjoin_induction
      (fun t ht ↦ IntermediateField.subset_adjoin _ _
        (Finset.mem_coe.mpr (Finset.mem_union_left U ht)))
      (fun n ↦ by simp) (fun _ _ _ _ ↦ add_mem) (fun _ _ _ _ ↦ mul_mem) hx
  let incl : Algebra.adjoin ℤ (T : Set K) →+* L :=
    { toFun := fun x ↦ ⟨x.val, hsub x.val x.property⟩
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  let ψsub : Algebra.adjoin ℤ (T : Set K) →+* ℚ_[p] := ψ.comp incl
  have hψsub_eq : ∀ (x : K) (hxA : x ∈ Algebra.adjoin ℤ (T : Set K)) (hxL : x ∈ L),
      ψsub ⟨x, hxA⟩ = ψ ⟨x, hxL⟩ := fun _ _ _ ↦ rfl
  have hnorm : ∀ x : Algebra.adjoin ℤ (T : Set K), ‖ψsub x‖ ≤ 1 := fun ⟨x, hx⟩ ↦
    Algebra.adjoin_induction (p := fun x hx ↦ ‖ψsub ⟨x, hx⟩‖ ≤ 1)
      (fun t ht ↦ by
        rw [hψsub_eq t _
          (IntermediateField.subset_adjoin _ _ (Finset.mem_coe.mpr (Finset.mem_union_left U ht)))]
        exact hψT t ht)
      (fun n ↦ by
        rw [show (⟨algebraMap ℤ K n, Subalgebra.algebraMap_mem _ n⟩ :
            Algebra.adjoin ℤ (T : Set K)) = n by ext; simp, map_intCast]
        exact Padic.norm_int_le_one n)
      (fun x y hx hy hxn hyn ↦ by
        rw [show ψsub ⟨x + y, add_mem hx hy⟩ = ψsub ⟨x, hx⟩ + ψsub ⟨y, hy⟩ from
          map_add ψsub ⟨x, hx⟩ ⟨y, hy⟩]
        exact (Padic.nonarchimedean _ _).trans (max_le hxn hyn))
      (fun x y hx hy hxn hyn ↦ by
        rw [show ψsub ⟨x * y, mul_mem hx hy⟩ = ψsub ⟨x, hx⟩ * ψsub ⟨y, hy⟩ from
          map_mul ψsub ⟨x, hx⟩ ⟨y, hy⟩, norm_mul]
        nlinarith [norm_nonneg (ψsub ⟨x, hx⟩), norm_nonneg (ψsub ⟨y, hy⟩)])
      hx
  let φ : Algebra.adjoin ℤ (T : Set K) →+* ℤ_[p] :=
    { toFun := fun x ↦ ⟨ψsub x, hnorm x⟩
      map_one' := Subtype.ext (map_one ψsub), map_mul' := fun x y ↦ Subtype.ext (map_mul ψsub x y)
      map_zero' := Subtype.ext (map_zero ψsub)
      map_add' := fun x y ↦ Subtype.ext (map_add ψsub x y) }
  refine ⟨p, hp, hBp, φ, fun x y h ↦ Subtype.ext (congrArg (Subtype.val : L → K)
    (ψ.injective (congrArg Subtype.val h))), fun u hu ↦ ?_⟩
  rw [PadicInt.isUnit_iff]
  change ‖ψsub ⟨u, hUT u hu⟩‖ = 1
  rw [hψsub_eq u (hUT u hu)
    (IntermediateField.subset_adjoin _ _ (Finset.mem_coe.mpr (Finset.mem_union_right T hu)))]
  exact hψU u hu

/-! ### 6. Positive witnesses and sharpness counterexamples -/

/-- Concrete positive witness for Cassels' embedding theorem over `ℚ`: for `T = {1 / 2, 3}` and
`U = {2, 3}` with `B = 3`, there exist a prime `p > 3` and a field homomorphism into `ℚ_[p]`
mapping `1 / 2` into `ℤ_[p]` and both `2` and `3` into `ℤ_[p]ˣ` (`‖·‖ = 1`). -/
theorem exists_prime_gt_three_and_fieldHom_padic_witness :
    ∃ (p : ℕ) (_ : Fact p.Prime), 3 < p ∧
      ∃ ψ : IntermediateField.adjoin ℚ
          ((({(1 / 2 : ℚ), 3} ∪ {(2 : ℚ), 3} : Finset ℚ) : Set ℚ)) →+* ℚ_[p],
        ‖ψ ⟨1 / 2, IntermediateField.subset_adjoin _ _
          (Finset.mem_coe.mpr (Finset.mem_union_left _ (by simp)))⟩‖ ≤ 1 ∧
        ‖ψ ⟨2, IntermediateField.subset_adjoin _ _
          (Finset.mem_coe.mpr (Finset.mem_union_right _ (by simp)))⟩‖ = 1 ∧
        ‖ψ ⟨3, IntermediateField.subset_adjoin _ _
          (Finset.mem_coe.mpr (Finset.mem_union_right _ (by simp)))⟩‖ = 1 := by
  have hU : ∀ u ∈ ({(2 : ℚ), 3} : Finset ℚ), u ≠ 0 := by
    intro u hu; rcases Finset.mem_insert.mp hu with rfl | h
    · norm_num
    · rw [Finset.mem_singleton.mp h]; norm_num
  obtain ⟨p, hp, hBp, ψ, hψT, hψU⟩ :=
    exists_prime_gt_and_fieldHom_padic ({(1 / 2 : ℚ), 3} : Finset ℚ) ({(2 : ℚ), 3} : Finset ℚ) hU 3
  exact ⟨p, hp, hBp, ψ, hψT (1 / 2) (by simp), hψU 2 (by simp), hψU 3 (by simp)⟩

/-- Sharpness of the characteristic-zero hypothesis in Cassels' embedding theorem: for every
positive modulus `q` (`[NeZero q]`) and every prime `p`, there is no ring homomorphism
`ZMod q →+* ℚ_[p]`. In particular, `ZMod 2 →+* ℚ_[p]` is empty for every prime `p`. -/
theorem isEmpty_ringHom_zmod_padic (q p : ℕ) [NeZero q] [Fact p.Prime] :
    IsEmpty (ZMod q →+* ℚ_[p]) :=
  ⟨fun φ ↦ Nat.cast_ne_zero.mpr (NeZero.ne q) <| by
    have h1 : φ (q : ZMod q) = (q : ℚ_[p]) := map_natCast φ q
    rwa [ZMod.natCast_self, map_zero, eq_comm] at h1⟩

/-- Sharpness of the nonconstancy hypothesis in Schur's theorem: the constant polynomial `1 : ℤ[X]`
has no prime divisor at any integer evaluation. -/
theorem not_exists_prime_dvd_eval_one :
    ¬ ∃ p : ℕ, p.Prime ∧ ∃ x : ℤ, (p : ℤ) ∣ (1 : ℤ[X]).eval x := by
  rintro ⟨p, hp, x, hdvd⟩
  exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using hdvd))

end Padic
