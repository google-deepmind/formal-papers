module

public import Mathlib.Data.PNat.Defs
public import PaperLib.RingTheory.WittVector.LambdaRing.BigWittVector

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem

/-!
# Big Witt Rings, Ghost Homomorphisms, and Frobenius

This module equips `PaperLib.BigWittVector A` ($W(A) = 1 + t A[[t]]$) with its universal
commutative ring structure, functorial ring homomorphisms, ghost ring homomorphisms, and Frobenius
endomorphisms over an arbitrary commutative ring $A$ in standard Lean axioms:

1. **Universal symmetric-polynomial multiplication and `CommRing` structure**: using the
   elementary symmetric polynomial isomorphism `MvPolynomial.esymmAlgEquiv` over iterated symmetric
   subrings $\Lambda_N(\Lambda_N(\mathbb{Z}))$, `PaperLib.BigWittVector.mul` defines Witt
   multiplication $P * Q$ satisfying $b_n(P * Q) = b_n(P) b_n(Q)$ for all $n \in \mathbb{N}$
   without dividing by integers. Universal specialization from `MvPolynomial` rings yields
   `PaperLib.BigWittVector.instCommRing` with multiplicative unit `1 = [1]` (`teichmuller 1`),
   together with the functorial ring homomorphism `PaperLib.BigWittVector.map`
   ($W(f) : W(A) \to+* W(B)$) and Teichmüller multiplicativity
   `PaperLib.BigWittVector.teichmullerMonoidHom` ($[a] * [b] = [a b]$).
2. **Ghost ring homomorphisms and rational isomorphism**: for each $n \ge 1$,
   `PaperLib.BigWittVector.ghostRingHom n hn : W(A) →+* A` bundles the $n$-th ghost component
   (alongside `PaperLib.BigWittVector.coeffOneRingHom : W(A) →+* A`), assembling into
   `PaperLib.BigWittVector.ghostMap A : W(A) →+* (ℕ+ → A)` with injectivity
   `PaperLib.BigWittVector.ghostMap_injective` over $\mathbb{N}$-torsion-free rings and explicit
   inverse isomorphism `PaperLib.BigWittVector.ghostRatEquiv` over commutative
   $\mathbb{Q}$-algebras.
3. **Frobenius endomorphisms and Frobenius–Verschiebung identities**: for each $d \ge 1$,
   universal root-power descent defines the Frobenius ring endomorphism
   `PaperLib.BigWittVector.frobenius d hd : W(A) →+* W(A)` satisfying $b_m(F_d(P)) = b_{m d}(P)$,
   naturality $W(f) \circ F_d = F_d \circ W(f)$, $F_d([a]) = [a^d]$, $F_1 = \mathrm{id}$,
   $F_d \circ F_e = F_{d e}$, and the projection laws $F_d(V_d(P)) = d \cdot P$ and
   $V_d(F_d(P) * Q) = P * V_d(Q)$ (`PaperLib.BigWittVector.frobenius_verschiebung`,
   `PaperLib.BigWittVector.verschiebung_frobenius_mul`).

## Main declarations

- `PaperLib.BigWittVector.instOne`, `PaperLib.BigWittVector.one_def`,
  `PaperLib.BigWittVector.teichmuller_one`, `PaperLib.BigWittVector.coeff_one`,
  `PaperLib.BigWittVector.ghostComponent_one_right`
- `PaperLib.BigWittVector.mul`, `PaperLib.BigWittVector.instMul`,
  `PaperLib.BigWittVector.ghostComponent_mul`, `PaperLib.BigWittVector.instCommRing`,
  `PaperLib.BigWittVector.coeff_one_mul`, `PaperLib.BigWittVector.coeffOneRingHom`
- `PaperLib.BigWittVector.map`, `PaperLib.BigWittVector.series_map`,
  `PaperLib.BigWittVector.coeff_map`, `PaperLib.BigWittVector.map_id`,
  `PaperLib.BigWittVector.map_comp`, `PaperLib.BigWittVector.map_map`,
  `PaperLib.BigWittVector.map_injective`, `PaperLib.BigWittVector.map_teichmuller`,
  `PaperLib.BigWittVector.ghostComponent_map`, `PaperLib.BigWittVector.map_verschiebung`
- `PaperLib.BigWittVector.teichmuller_mul`, `PaperLib.BigWittVector.teichmullerMonoidHom`,
  `PaperLib.BigWittVector.teichmuller_pow`
- `PaperLib.BigWittVector.ghostRingHom`, `PaperLib.BigWittVector.ghostMap`,
  `PaperLib.BigWittVector.ghostMap_apply`, `PaperLib.BigWittVector.ghostMap_injective`,
  `PaperLib.BigWittVector.ghostRatEquiv`, `PaperLib.BigWittVector.ghostRatEquiv_symm_apply`
- `PaperLib.BigWittVector.frobenius`, `PaperLib.BigWittVector.map_frobenius`,
  `PaperLib.BigWittVector.ghostComponent_frobenius`,
  `PaperLib.BigWittVector.ghostComponent_frobenius_mul_comm`,
  `PaperLib.BigWittVector.frobenius_teichmuller`, `PaperLib.BigWittVector.frobenius_one`,
  `PaperLib.BigWittVector.frobenius_comp`, `PaperLib.BigWittVector.frobenius_frobenius`,
  `PaperLib.BigWittVector.frobenius_verschiebung`,
  `PaperLib.BigWittVector.verschiebung_frobenius_mul`

## References

- A. W. M. Dress and C. Siebeneicher, *The Burnside ring of the infinite cyclic group and its
  relations to the necklace algebra, $\lambda$-rings, and the universal ring of Witt vectors*,
  Advances in Mathematics 78 (1989), no. 1, 1–41. DOI: `10.1016/0001-8708(89)90027-3`.
- N. Metropolis and G.-C. Rota, *Witt vectors and the algebra of necklaces*, Advances in
  Mathematics 50 (1983), no. 2, 95–125. DOI: `10.1016/0001-8708(83)90035-x`.
- D. Knutson, *$\lambda$-Rings and the Representation Theory of the Symmetric Group*, Lecture Notes
  in Mathematics 308, Springer-Verlag, 1973. DOI: `10.1007/bfb0069217`.
* Jonathan A. Huang, *A MacDonald formula for zeta functions of varieties over finite fields*,
  arXiv:1707.03479 (2017) (source licensed under CC0 1.0).
-/

public section

namespace PaperLib

namespace BigWittVector

section UniversalRing

private lemma noZeroSMulDivisors_nat_mvPolynomial (σ : Type*) :
    NoZeroSMulDivisors ℕ (MvPolynomial σ ℤ) where
  eq_zero_or_eq_zero_of_smul_eq_zero {c P} h := by
    by_cases hc : c = 0
    · exact Or.inl hc
    · refine Or.inr ?_
      rw [nsmul_eq_mul, ← MvPolynomial.C_eq_natCast, mul_eq_zero] at h
      exact h.resolve_left (MvPolynomial.C_eq_zero.not.mpr (Nat.cast_ne_zero.mpr hc))

attribute [local instance] noZeroSMulDivisors_nat_mvPolynomial

private lemma coeff_prod_one_sub_C_mul_X {ι R : Type*} [CommRing R] (s : Finset ι)
    (f : ι → R) (k : ℕ) :
    PowerSeries.coeff k (∏ i ∈ s, (1 - PowerSeries.C (f i) * PowerSeries.X)) =
      (-1 : R) ^ k * ∑ t ∈ s.powersetCard k, ∏ i ∈ t, f i := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    rcases k with _ | m
    · simp
    · rw [Finset.prod_empty, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m),
        Finset.powersetCard_eq_empty.mpr (by simp), Finset.sum_empty, mul_zero]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    rcases k with _ | m
    · rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_sub, map_one, map_mul,
        PowerSeries.constantCoeff_X, mul_zero, sub_zero, one_mul,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, ih 0]
      simp
    · set Q := ∏ i ∈ s, (1 - PowerSeries.C (f i) * PowerSeries.X)
      have hmul : (1 - PowerSeries.C (f a) * PowerSeries.X) * Q =
          Q - PowerSeries.X * (PowerSeries.C (f a) * Q) := by ring
      rw [hmul, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, ih (m + 1), ih m,
        Finset.powersetCard_succ_insert ha,
        Finset.sum_union (Finset.disjoint_left.mpr fun t ht1 ht2 ↦ by
          rcases Finset.mem_image.mp ht2 with ⟨u, _, rfl⟩
          exact ha ((Finset.mem_powersetCard.mp ht1).1 (Finset.mem_insert_self a u))),
        Finset.sum_image (fun u₁ hu₁ u₂ hu₂ heq ↦ by
          have ha1 : a ∉ u₁ := fun h ↦ ha ((Finset.mem_powersetCard.mp hu₁).1 h)
          have ha2 : a ∉ u₂ := fun h ↦ ha ((Finset.mem_powersetCard.mp hu₂).1 h)
          simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using
            congrArg (Finset.erase · a) heq)]
      have hprod :
          ∑ u ∈ s.powersetCard m, ∏ i ∈ insert a u, f i =
          f a * ∑ u ∈ s.powersetCard m, ∏ i ∈ u, f i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun u hu ↦
          Finset.prod_insert fun h ↦ ha ((Finset.mem_powersetCard.mp hu).1 h)
      rw [hprod, pow_succ]; ring

private abbrev SymSubring (N : ℕ) (R : Type*) [CommRing R] :=
  MvPolynomial.symmetricSubalgebra (Fin N) R

private noncomputable def evalSym {A R : Type*} [CommRing A] [CommRing R] (N : ℕ)
    (g : R →+* A) (P : BigWittVector A) : SymSubring N R →+* A :=
  (MvPolynomial.eval₂Hom g (fun i : Fin N ↦ (-1 : A) ^ (i.val + 1) * coeff (i.val + 1) (-P))).comp
    (MvPolynomial.esymmAlgEquiv (Fin N) R (Fintype.card_fin N)).symm.toAlgHom.toRingHom

private lemma evalSym_esymm {A R : Type*} [CommRing A] [CommRing R] (N : ℕ) (g : R →+* A)
    (P : BigWittVector A) {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    evalSym N g P ⟨MvPolynomial.esymm (Fin N) R k, MvPolynomial.esymm_isSymmetric (Fin N) R k⟩ =
      (-1 : A) ^ k * coeff k (-P) := by
  let i : Fin N := ⟨k - 1, by omega⟩
  have hi : i.val + 1 = k := by dsimp [i]; omega
  have heq : (⟨MvPolynomial.esymm (Fin N) R k, MvPolynomial.esymm_isSymmetric (Fin N) R k⟩ :
      SymSubring N R) =
      ⟨MvPolynomial.esymm (Fin N) R (i.val + 1),
        MvPolynomial.esymm_isSymmetric (Fin N) R (i.val + 1)⟩ := by ext; rw [hi]
  rw [heq, evalSym, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    AlgEquiv.coe_toAlgHom, MvPolynomial.esymmAlgEquiv_symm_apply, MvPolynomial.eval₂Hom_X', hi]

private lemma comp_evalSym {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
    (f : A →+* B) (N : ℕ) (g : R →+* A) (P : BigWittVector A) :
    f.comp (evalSym N g P) = evalSym N (f.comp g) (mapAddHom f P) := by
  refine RingHom.ext fun x ↦ ?_
  dsimp only [evalSym, RingHom.comp_apply]
  set q := (MvPolynomial.esymmAlgEquiv (Fin N) R (Fintype.card_fin N)).symm x
  have hhom : f.comp (MvPolynomial.eval₂Hom g
      (fun i : Fin N ↦ (-1 : A) ^ (i.val + 1) * coeff (i.val + 1) (-P))) =
    MvPolynomial.eval₂Hom (f.comp g)
      (fun i : Fin N ↦ (-1 : B) ^ (i.val + 1) * coeff (i.val + 1) (-mapAddHom f P)) := by
    refine MvPolynomial.ringHom_ext (fun r ↦ by simp) (fun i ↦ ?_)
    dsimp only [RingHom.comp_apply]
    rw [MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X', map_mul, map_pow, map_neg, map_one,
      ← coeff_mapAddHom f, ← map_neg]
  exact RingHom.congr_fun hhom q

private noncomputable def universalRootSum (N : ℕ) (R : Type*) [CommRing R] :
    BigWittVector (MvPolynomial (Fin N) R) :=
  ∑ i : Fin N, teichmuller (MvPolynomial.X i)

private lemma coeff_neg_universalRootSum (N : ℕ) (R : Type*) [CommRing R] (k : ℕ) :
    coeff k (-universalRootSum N R) = (-1 : MvPolynomial (Fin N) R) ^ k *
      MvPolynomial.esymm (Fin N) R k := by
  have hneg : (-universalRootSum N R).series =
      ∏ i : Fin N, (1 - PowerSeries.C (MvPolynomial.X i) * PowerSeries.X) := by
    rw [universalRootSum, ← Finset.sum_neg_distrib, series_sum]
    exact Finset.prod_congr rfl fun i _ ↦ series_neg_teichmuller (MvPolynomial.X i)
  rw [coeff_def, hneg, coeff_prod_one_sub_C_mul_X]; rfl

private noncomputable def liftSymBigWitt {N : ℕ} {R : Type*} [CommRing R]
    (Q : BigWittVector (MvPolynomial (Fin N) R))
    (hQ : ∀ σ : Equiv.Perm (Fin N), mapAddHom (MvPolynomial.rename σ).toRingHom Q = Q) :
    BigWittVector (SymSubring N R) where
  series := PowerSeries.mk fun n ↦ ⟨coeff n Q, fun σ ↦ by
    have hc := congrArg (coeff n) (hQ σ); rwa [coeff_mapAddHom] at hc⟩
  constantCoeff_series := by
    apply Subtype.ext
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
    exact coeff_zero Q

private lemma coeff_liftSymBigWitt {N : ℕ} {R : Type*} [CommRing R] (n : ℕ)
    (Q : BigWittVector (MvPolynomial (Fin N) R))
    (hQ : ∀ σ : Equiv.Perm (Fin N), mapAddHom (MvPolynomial.rename σ).toRingHom Q = Q) :
    (coeff n (liftSymBigWitt Q hQ)).val = coeff n Q := by
  rw [coeff_def, liftSymBigWitt, PowerSeries.coeff_mk]

private lemma mapAddHom_val_liftSymBigWitt {N : ℕ} {R : Type*} [CommRing R]
    (Q : BigWittVector (MvPolynomial (Fin N) R))
    (hQ : ∀ σ : Equiv.Perm (Fin N), mapAddHom (MvPolynomial.rename σ).toRingHom Q = Q) :
    mapAddHom (SymSubring N R).val.toRingHom (liftSymBigWitt Q hQ) = Q :=
  ext_coeff fun n ↦ by
    rw [coeff_mapAddHom]
    exact coeff_liftSymBigWitt n Q hQ

private lemma perm_fixed_universalRootSum (N : ℕ) (R : Type*) [CommRing R]
    (σ : Equiv.Perm (Fin N)) :
    mapAddHom (MvPolynomial.rename σ).toRingHom (universalRootSum N R) = universalRootSum N R := by
  rw [universalRootSum, map_sum]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, mapAddHom_teichmuller,
    MvPolynomial.rename_X]
  exact Equiv.sum_comp σ fun i ↦ teichmuller (MvPolynomial.X i)

private noncomputable def symUniversalRootSum (N : ℕ) (R : Type*) [CommRing R] :
    BigWittVector (SymSubring N R) :=
  liftSymBigWitt (universalRootSum N R) (perm_fixed_universalRootSum N R)

private lemma coeff_mapAddHom_evalSym_symUniversalRootSum {A R : Type*} [CommRing A] [CommRing R]
    (N : ℕ) (g : R →+* A) (P : BigWittVector A) :
    ∀ k ≤ N, coeff k (mapAddHom (evalSym N g P) (symUniversalRootSum N R)) = coeff k P := by
  suffices hneg : ∀ k ≤ N,
      coeff k (-(mapAddHom (evalSym N g P) (symUniversalRootSum N R))) = coeff k (-P) by
    intro k hk; simpa only [neg_neg] using coeff_neg_eq_of_coeff_eq_le hneg k hk
  intro k hk
  rcases k with _ | m
  · simp
  · rw [← map_neg, coeff_mapAddHom]
    have hval : (coeff (m + 1) (-symUniversalRootSum N R)).val =
        (-1 : MvPolynomial (Fin N) R) ^ (m + 1) * MvPolynomial.esymm (Fin N) R (m + 1) := by
      have hm := congrArg (coeff (m + 1) ∘ Neg.neg)
        (mapAddHom_val_liftSymBigWitt (universalRootSum N R) (perm_fixed_universalRootSum N R))
      dsimp only [Function.comp_apply] at hm
      rw [← map_neg, coeff_mapAddHom] at hm
      exact hm.trans (coeff_neg_universalRootSum N R (m + 1))
    have hsub : coeff (m + 1) (-symUniversalRootSum N R) =
        (-1 : SymSubring N R) ^ (m + 1) *
          ⟨MvPolynomial.esymm (Fin N) R (m + 1),
            MvPolynomial.esymm_isSymmetric (Fin N) R (m + 1)⟩ := Subtype.ext hval
    rw [hsub, map_mul, map_pow, map_neg, map_one, evalSym_esymm N g P (Nat.succ_pos m) hk,
      ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

private lemma ghostComponent_evalSym_symUniversalRootSum {A R : Type*} [CommRing A] [CommRing R]
    (N : ℕ) (g : R →+* A) (P : BigWittVector A) {r : ℕ} (hr : r ≤ N) :
    evalSym N g P (ghostComponent r (symUniversalRootSum N R)) = ghostComponent r P := by
  rw [← ghostComponent_mapAddHom]
  exact ghostComponent_eq_of_coeff_eq_le
    (coeff_mapAddHom_evalSym_symUniversalRootSum N g P) r hr

private noncomputable def univWitt : BigWittVector (MvPolynomial ℕ ℤ) where
  series := PowerSeries.mk fun n ↦ if n = 0 then 1 else MvPolynomial.X (n - 1)
  constantCoeff_series := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, ite_eq_left rfl]

private lemma coeff_univWitt_pos {n : ℕ} (hn : 1 ≤ n) :
    coeff n univWitt = MvPolynomial.X (n - 1) := by
  rw [coeff_def, univWitt, PowerSeries.coeff_mk, ite_eq_right (by omega)]

private noncomputable def evalUnivWitt {A : Type*} [CommRing A] (P : BigWittVector A) :
    MvPolynomial ℕ ℤ →+* A :=
  (MvPolynomial.aeval fun m : ℕ ↦ coeff (m + 1) P).toRingHom

private lemma mapAddHom_evalUnivWitt {A : Type*} [CommRing A] (P : BigWittVector A) :
    mapAddHom (evalUnivWitt P) univWitt = P :=
  ext_coeff_pos fun n hn ↦ by
    rw [coeff_mapAddHom, coeff_univWitt_pos hn, evalUnivWitt, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, MvPolynomial.aeval_X, Nat.sub_add_cancel hn]

private noncomputable def univWittLeft : BigWittVector (MvPolynomial (ℕ ⊕ ℕ) ℤ) :=
  mapAddHom (MvPolynomial.rename Sum.inl).toRingHom univWitt

private noncomputable def univWittRight : BigWittVector (MvPolynomial (ℕ ⊕ ℕ) ℤ) :=
  mapAddHom (MvPolynomial.rename Sum.inr).toRingHom univWitt

private noncomputable def evalUnivWittPair {A : Type*} [CommRing A] (P Q : BigWittVector A) :
    MvPolynomial (ℕ ⊕ ℕ) ℤ →+* A :=
  (MvPolynomial.aeval (Sum.elim (fun m ↦ coeff (m + 1) P) (fun m ↦ coeff (m + 1) Q))).toRingHom

private lemma mapAddHom_evalUnivWittPair_left {A : Type*} [CommRing A] (P Q : BigWittVector A) :
    mapAddHom (evalUnivWittPair P Q) univWittLeft = P :=
  ext_coeff_pos fun n hn ↦ by
    rw [univWittLeft, coeff_mapAddHom, coeff_mapAddHom, coeff_univWitt_pos hn]
    simp [evalUnivWittPair, Nat.sub_add_cancel hn]

private lemma mapAddHom_evalUnivWittPair_right {A : Type*} [CommRing A] (P Q : BigWittVector A) :
    mapAddHom (evalUnivWittPair P Q) univWittRight = Q :=
  ext_coeff_pos fun n hn ↦ by
    rw [univWittRight, coeff_mapAddHom, coeff_mapAddHom, coeff_univWitt_pos hn]
    simp [evalUnivWittPair, Nat.sub_add_cancel hn]

private noncomputable def universalMulRaw (N : ℕ) :
    BigWittVector (MvPolynomial (Fin N) (MvPolynomial (Fin N) ℤ)) :=
  ∑ i : Fin N, ∑ j : Fin N,
    teichmuller (MvPolynomial.X i * MvPolynomial.C (MvPolynomial.X j))

private lemma universalMulRaw_perm_outer (N : ℕ) (σ : Equiv.Perm (Fin N)) :
    mapAddHom (MvPolynomial.rename σ).toRingHom (universalMulRaw N) = universalMulRaw N := by
  rw [universalMulRaw, map_sum]
  refine Eq.trans ?_ (Equiv.sum_comp σ fun i ↦ ∑ j : Fin N,
    teichmuller (MvPolynomial.X i * MvPolynomial.C (MvPolynomial.X j)))
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp

private lemma universalMulRaw_perm_inner (N : ℕ) (τ : Equiv.Perm (Fin N)) :
    mapAddHom (MvPolynomial.map (MvPolynomial.rename τ).toRingHom) (universalMulRaw N) =
      universalMulRaw N := by
  let φ : MvPolynomial (Fin N) (MvPolynomial (Fin N) ℤ) →+*
      MvPolynomial (Fin N) (MvPolynomial (Fin N) ℤ) :=
    MvPolynomial.map (MvPolynomial.rename (R := ℤ) τ).toRingHom
  change mapAddHom φ (universalMulRaw N) = universalMulRaw N
  rw [universalMulRaw, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  have hinner : ∀ j : Fin N,
      mapAddHom φ (teichmuller (MvPolynomial.X i * MvPolynomial.C (MvPolynomial.X j))) =
        teichmuller (MvPolynomial.X i * MvPolynomial.C (MvPolynomial.X (τ j))) := fun j ↦ by
    simp [φ]
  simp_rw [hinner]
  exact Equiv.sum_comp τ fun j ↦
    teichmuller (MvPolynomial.X i * MvPolynomial.C (MvPolynomial.X j))

private noncomputable def liftInnerSym {N : ℕ}
    (p : MvPolynomial (Fin N) (MvPolynomial (Fin N) ℤ))
    (hp : ∀ τ : Equiv.Perm (Fin N), MvPolynomial.map (MvPolynomial.rename τ).toRingHom p = p) :
    MvPolynomial (Fin N) (SymSubring N ℤ) := by
  classical
  exact ∑ d ∈ p.support, MvPolynomial.monomial d ⟨p.coeff d, fun τ ↦ by
    have h := congrArg (fun q ↦ q.coeff d) (hp τ); rwa [MvPolynomial.coeff_map] at h⟩

private lemma map_val_liftInnerSym {N : ℕ}
    (p : MvPolynomial (Fin N) (MvPolynomial (Fin N) ℤ))
    (hp : ∀ τ : Equiv.Perm (Fin N), MvPolynomial.map (MvPolynomial.rename τ).toRingHom p = p) :
    MvPolynomial.map (SymSubring N ℤ).val.toRingHom (liftInnerSym p hp) = p := by
  classical
  rw [liftInnerSym, map_sum]
  conv_rhs => rw [p.as_sum]
  exact Finset.sum_congr rfl fun d _ ↦ MvPolynomial.map_monomial _ _ _

private noncomputable def universalMulInter (N : ℕ) :
    BigWittVector (MvPolynomial (Fin N) (SymSubring N ℤ)) where
  series := PowerSeries.mk fun n ↦
    liftInnerSym (coeff n (universalMulRaw N)) fun τ ↦ by
      have h := congrArg (coeff n) (universalMulRaw_perm_inner N τ)
      rwa [coeff_mapAddHom] at h
  constantCoeff_series := by
    apply MvPolynomial.map_injective (SymSubring N ℤ).val.toRingHom Subtype.val_injective
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk,
      map_val_liftInnerSym, map_one, coeff_zero]

private lemma mapAddHom_universalMulInter (N : ℕ) :
    mapAddHom (MvPolynomial.map (SymSubring N ℤ).val.toRingHom) (universalMulInter N) =
      universalMulRaw N :=
  ext_coeff fun n ↦ by
    rw [coeff_mapAddHom, coeff_def]
    change MvPolynomial.map _ (PowerSeries.coeff n (universalMulInter N).series) = _
    change MvPolynomial.map _ (PowerSeries.coeff n (PowerSeries.mk _)) = _
    rw [PowerSeries.coeff_mk, map_val_liftInnerSym]

private lemma universalMulInter_perm (N : ℕ) (σ : Equiv.Perm (Fin N)) :
    mapAddHom (MvPolynomial.rename σ).toRingHom (universalMulInter N) = universalMulInter N := by
  let ι : MvPolynomial (Fin N) (SymSubring N ℤ) →+*
      MvPolynomial (Fin N) (MvPolynomial (Fin N) ℤ) :=
    MvPolynomial.map (SymSubring N ℤ).val.toRingHom
  have hinj : Function.Injective ι := MvPolynomial.map_injective _ Subtype.val_injective
  refine ext_coeff fun n ↦ hinj ?_
  have hcomm : ι.comp (MvPolynomial.rename σ).toRingHom =
      (MvPolynomial.rename σ).toRingHom.comp ι := by ext <;> simp [ι]
  have h1 : ι (coeff n (mapAddHom (MvPolynomial.rename σ).toRingHom (universalMulInter N))) =
      coeff n (mapAddHom (MvPolynomial.rename σ).toRingHom
        (mapAddHom ι (universalMulInter N))) := by
    rw [coeff_mapAddHom, coeff_mapAddHom, coeff_mapAddHom, ← RingHom.comp_apply, hcomm,
      RingHom.comp_apply]
  rw [h1, mapAddHom_universalMulInter, universalMulRaw_perm_outer, ← mapAddHom_universalMulInter,
    coeff_mapAddHom]

private noncomputable def symUniversalMul (N : ℕ) :
    BigWittVector (SymSubring N (SymSubring N ℤ)) :=
  liftSymBigWitt (universalMulInter N) (universalMulInter_perm N)

private noncomputable def evalSymPair {A : Type*} [CommRing A] (N : ℕ) (P Q : BigWittVector A) :
    SymSubring N (SymSubring N ℤ) →+* A :=
  evalSym N (evalSym N (Int.castRingHom A) Q) P

private lemma comp_evalSymPair {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (N : ℕ)
    (P Q : BigWittVector A) :
    f.comp (evalSymPair N P Q) = evalSymPair N (mapAddHom f P) (mapAddHom f Q) := by
  rw [evalSymPair, comp_evalSym, comp_evalSym, evalSymPair]
  congr 2; ext n; simp

private lemma ghostComponent_evalSymPair_symUniversalMul {A : Type*} [CommRing A] (N : ℕ)
    (P Q : BigWittVector A) {r : ℕ} (hr1 : 1 ≤ r) (hrN : r ≤ N) :
    ghostComponent r (mapAddHom (evalSymPair N P Q) (symUniversalMul N)) =
      ghostComponent r P * ghostComponent r Q := by
  let ι₁ : SymSubring N (SymSubring N ℤ) →+* MvPolynomial (Fin N) (SymSubring N ℤ) :=
    (SymSubring N (SymSubring N ℤ)).val.toRingHom
  let ι₂ : MvPolynomial (Fin N) (SymSubring N ℤ) →+*
      MvPolynomial (Fin N) (MvPolynomial (Fin N) ℤ) :=
    MvPolynomial.map (SymSubring N ℤ).val.toRingHom
  have hinj : Function.Injective (ι₂.comp ι₁) :=
    (MvPolynomial.map_injective _ Subtype.val_injective).comp Subtype.val_injective
  have hraw : ghostComponent r (universalMulRaw N) =
      (∑ i : Fin N, MvPolynomial.X i ^ r) *
        MvPolynomial.C (∑ j : Fin N, MvPolynomial.X j ^ r) := by
    rw [universalMulRaw, ghostComponent_sum]
    simp_rw [ghostComponent_sum, ghostComponent_teichmuller _ hr1, mul_pow, ← map_pow,
      ← Finset.mul_sum, ← map_sum, Finset.sum_mul]
  have hX : ∑ i : Fin N, (MvPolynomial.X i :
      MvPolynomial (Fin N) (MvPolynomial (Fin N) ℤ)) ^ r =
      (ι₂.comp ι₁) (ghostComponent r (symUniversalRootSum N (SymSubring N ℤ))) := by
    rw [RingHom.comp_apply, ← ghostComponent_mapAddHom, symUniversalRootSum,
      mapAddHom_val_liftSymBigWitt, universalRootSum, ghostComponent_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ghostComponent_teichmuller _ hr1, map_pow]
    simp [ι₂]
  have hY : MvPolynomial.C (∑ j : Fin N, (MvPolynomial.X j : MvPolynomial (Fin N) ℤ) ^ r) =
      (ι₂.comp ι₁)
        (algebraMap (SymSubring N ℤ) (SymSubring N (SymSubring N ℤ))
          (ghostComponent r (symUniversalRootSum N ℤ))) := by
    have hYr : ∑ j : Fin N, (MvPolynomial.X j : MvPolynomial (Fin N) ℤ) ^ r =
        (SymSubring N ℤ).val (ghostComponent r (symUniversalRootSum N ℤ)) := by
      change _ = (SymSubring N ℤ).val.toRingHom _
      rw [← ghostComponent_mapAddHom, symUniversalRootSum, mapAddHom_val_liftSymBigWitt,
        universalRootSum, ghostComponent_sum]
      simp_rw [ghostComponent_teichmuller _ hr1]
    rw [hYr]
    simp [ι₁, ι₂]
  have hkey : ghostComponent r (symUniversalMul N) =
      ghostComponent r (symUniversalRootSum N (SymSubring N ℤ)) *
        algebraMap (SymSubring N ℤ) (SymSubring N (SymSubring N ℤ))
          (ghostComponent r (symUniversalRootSum N ℤ)) := by
    apply hinj
    rw [map_mul, ← hX, ← hY, ← hraw, RingHom.comp_apply,
      ← mapAddHom_universalMulInter, ghostComponent_mapAddHom]
    congr 1
    rw [← mapAddHom_val_liftSymBigWitt (universalMulInter N) (universalMulInter_perm N),
      ghostComponent_mapAddHom]
    rfl
  have halg : evalSym N (evalSym N (Int.castRingHom A) Q) P
      (algebraMap (SymSubring N ℤ) (SymSubring N (SymSubring N ℤ))
        (ghostComponent r (symUniversalRootSum N ℤ))) =
      evalSym N (Int.castRingHom A) Q (ghostComponent r (symUniversalRootSum N ℤ)) := by
    simp [evalSym]
  rw [ghostComponent_mapAddHom, hkey, map_mul, evalSymPair,
    ghostComponent_evalSym_symUniversalRootSum N _ P hrN, halg,
    ghostComponent_evalSym_symUniversalRootSum N _ Q hrN]

private lemma coeff_evalSymPair_symUniversalMul_eq {A : Type*} [CommRing A] {n N : ℕ}
    (hnN : n ≤ N) (P Q : BigWittVector A) :
    coeff n (mapAddHom (evalSymPair N P Q) (symUniversalMul N)) =
      coeff n (mapAddHom (evalSymPair n P Q) (symUniversalMul n)) := by
  have huniv :
      coeff n (mapAddHom (evalSymPair N univWittLeft univWittRight) (symUniversalMul N)) =
        coeff n (mapAddHom (evalSymPair n univWittLeft univWittRight) (symUniversalMul n)) := by
    refine coeff_eq_of_ghostComponent_eq_le (N := n) (fun r hr1 hrn ↦ ?_) n le_rfl
    rw [ghostComponent_evalSymPair_symUniversalMul N univWittLeft univWittRight hr1
        (hrn.trans hnN),
      ghostComponent_evalSymPair_symUniversalMul n univWittLeft univWittRight hr1 hrn]
  have h := congrArg (evalUnivWittPair P Q) huniv
  rwa [← coeff_mapAddHom, ← coeff_mapAddHom, mapAddHom_mapAddHom, mapAddHom_mapAddHom,
    comp_evalSymPair, comp_evalSymPair,
    mapAddHom_evalUnivWittPair_left, mapAddHom_evalUnivWittPair_right] at h

/-- Multiplicative unit $1 \in W(A)$ is the Teichmüller lift $[1] = (1 - t)^{-1}$. -/
noncomputable instance instOne {A : Type*} [CommRing A] : One (BigWittVector A) := ⟨teichmuller 1⟩

/-- Definitional identity `(1 : BigWittVector A) = teichmuller 1`. -/
theorem one_def {A : Type*} [CommRing A] : (1 : BigWittVector A) = teichmuller 1 := (rfl)

/-- Teichmüller lift of $1 \in A$ is $1 \in W(A)$. -/
@[simp, grind =]
theorem teichmuller_one {A : Type*} [CommRing A] : teichmuller (1 : A) = 1 := (rfl)

/-- Every power-series coefficient of $1 \in W(A)$ equals $1$. -/
@[simp, grind =]
theorem coeff_one {A : Type*} [CommRing A] (n : ℕ) : coeff n (1 : BigWittVector A) = 1 := by
  rw [one_def, coeff_teichmuller, one_pow]

/-- Positive-index ghost components of $1 \in W(A)$ equal $1$. -/
@[simp, grind =]
theorem ghostComponent_one_right {A : Type*} [CommRing A] {n : ℕ} (hn : 1 ≤ n) :
    ghostComponent n (1 : BigWittVector A) = 1 := by
  rw [one_def, ghostComponent_teichmuller 1 hn, one_pow]

/-- Witt multiplication on `BigWittVector A` via universal symmetric polynomials. -/
noncomputable def mul {A : Type*} [CommRing A] (P Q : BigWittVector A) :
    BigWittVector A where
  series := PowerSeries.mk fun n ↦
    coeff n (mapAddHom (evalSymPair n P Q) (symUniversalMul n))
  constantCoeff_series := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, coeff_zero]

/-- `Mul` instance on `BigWittVector A`. -/
noncomputable instance instMul {A : Type*} [CommRing A] : Mul (BigWittVector A) := ⟨mul⟩

private lemma coeff_mul_def {A : Type*} [CommRing A] (n : ℕ) (P Q : BigWittVector A) :
    coeff n (P * Q) = coeff n (mapAddHom (evalSymPair n P Q) (symUniversalMul n)) := by
  rw [coeff_def]
  change PowerSeries.coeff n (mul P Q).series = _
  rw [mul, PowerSeries.coeff_mk]

private lemma mapAddHom_mul {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (P Q : BigWittVector A) :
    mapAddHom f (P * Q) = mapAddHom f P * mapAddHom f Q := by
  refine ext_coeff fun n ↦ ?_
  rw [coeff_mapAddHom, coeff_mul_def, coeff_mul_def, ← coeff_mapAddHom, mapAddHom_mapAddHom,
    comp_evalSymPair]

/-- Ghost components are multiplicative: $b_n(P * Q) = b_n(P) b_n(Q)$ for every $n \in \mathbb{N}$.
-/
@[simp, grind =]
theorem ghostComponent_mul {A : Type*} [CommRing A] (n : ℕ) (P Q : BigWittVector A) :
    ghostComponent n (P * Q) = ghostComponent n P * ghostComponent n Q := by
  rcases n with _ | m
  · simp
  · have htrunc : ∀ k ≤ m + 1,
        coeff k (P * Q) =
          coeff k (mapAddHom (evalSymPair (m + 1) P Q) (symUniversalMul (m + 1))) := fun k hk ↦ by
      rw [coeff_mul_def, coeff_evalSymPair_symUniversalMul_eq hk]
    rw [ghostComponent_eq_of_coeff_eq_le htrunc (m + 1) le_rfl]
    exact ghostComponent_evalSymPair_symUniversalMul (m + 1) P Q (Nat.succ_pos m) le_rfl

private noncomputable def univWittTriple (i : Fin 3) :
    BigWittVector (MvPolynomial (Fin 3 × ℕ) ℤ) :=
  mapAddHom (MvPolynomial.rename fun m ↦ (i, m)).toRingHom univWitt

private noncomputable def evalUnivWittTriple {A : Type*} [CommRing A] (P Q R : BigWittVector A) :
    MvPolynomial (Fin 3 × ℕ) ℤ →+* A :=
  (MvPolynomial.aeval fun x : Fin 3 × ℕ ↦
    (![coeff (x.2 + 1) P, coeff (x.2 + 1) Q, coeff (x.2 + 1) R] : Fin 3 → A) x.1).toRingHom

private lemma mapAddHom_evalUnivWittTriple {A : Type*} [CommRing A] (P Q R : BigWittVector A) :
    mapAddHom (evalUnivWittTriple P Q R) (univWittTriple 0) = P ∧
    mapAddHom (evalUnivWittTriple P Q R) (univWittTriple 1) = Q ∧
    mapAddHom (evalUnivWittTriple P Q R) (univWittTriple 2) = R := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · refine ext_coeff_pos fun n hn ↦ ?_
    rw [univWittTriple, coeff_mapAddHom, coeff_mapAddHom, coeff_univWitt_pos hn]
    simp [evalUnivWittTriple, Nat.sub_add_cancel hn]

/-- Commutative ring structure on `BigWittVector A` over an arbitrary commutative ring $A$. -/
noncomputable instance instCommRing {A : Type*} [CommRing A] : CommRing (BigWittVector A) where
  __ := instAddCommGroup
  __ := instMul
  __ := instOne
  zero_mul P := by
    have hu : (0 : BigWittVector (MvPolynomial ℕ ℤ)) * univWitt = 0 :=
      ext_of_ghostComponent fun n _ ↦ by simp
    have h := congrArg (mapAddHom (evalUnivWitt P)) hu
    rwa [mapAddHom_mul, map_zero, mapAddHom_evalUnivWitt] at h
  mul_zero P := by
    have hu : univWitt * (0 : BigWittVector (MvPolynomial ℕ ℤ)) = 0 :=
      ext_of_ghostComponent fun n _ ↦ by simp
    have h := congrArg (mapAddHom (evalUnivWitt P)) hu
    rwa [mapAddHom_mul, map_zero, mapAddHom_evalUnivWitt] at h
  mul_comm P Q := by
    have hu : univWittLeft * univWittRight = univWittRight * univWittLeft :=
      ext_of_ghostComponent fun n _ ↦ by simp [mul_comm]
    have h := congrArg (mapAddHom (evalUnivWittPair P Q)) hu
    rwa [mapAddHom_mul, mapAddHom_mul, mapAddHom_evalUnivWittPair_left,
      mapAddHom_evalUnivWittPair_right] at h
  one_mul P := by
    have hu : (1 : BigWittVector (MvPolynomial ℕ ℤ)) * univWitt = univWitt :=
      ext_of_ghostComponent fun n hn ↦ by simp [hn]
    have h1 : mapAddHom (evalUnivWitt P) 1 = 1 := by
      rw [one_def, mapAddHom_teichmuller, map_one, teichmuller_one]
    have h := congrArg (mapAddHom (evalUnivWitt P)) hu
    rwa [mapAddHom_mul, h1, mapAddHom_evalUnivWitt] at h
  mul_one P := by
    have hu : univWitt * (1 : BigWittVector (MvPolynomial ℕ ℤ)) = univWitt :=
      ext_of_ghostComponent fun n hn ↦ by simp [hn]
    have h1 : mapAddHom (evalUnivWitt P) 1 = 1 := by
      rw [one_def, mapAddHom_teichmuller, map_one, teichmuller_one]
    have h := congrArg (mapAddHom (evalUnivWitt P)) hu
    rwa [mapAddHom_mul, h1, mapAddHom_evalUnivWitt] at h
  mul_assoc P Q R := by
    have hu : univWittTriple 0 * univWittTriple 1 * univWittTriple 2 =
        univWittTriple 0 * (univWittTriple 1 * univWittTriple 2) :=
      ext_of_ghostComponent fun n _ ↦ by simp [mul_assoc]
    obtain ⟨h1, h2, h3⟩ := mapAddHom_evalUnivWittTriple P Q R
    have h := congrArg (mapAddHom (evalUnivWittTriple P Q R)) hu
    rwa [mapAddHom_mul, mapAddHom_mul, mapAddHom_mul, mapAddHom_mul, h1, h2, h3] at h
  left_distrib P Q R := by
    have hu : univWittTriple 0 * (univWittTriple 1 + univWittTriple 2) =
        univWittTriple 0 * univWittTriple 1 + univWittTriple 0 * univWittTriple 2 :=
      ext_of_ghostComponent fun n _ ↦ by simp [mul_add]
    obtain ⟨h1, h2, h3⟩ := mapAddHom_evalUnivWittTriple P Q R
    have h := congrArg (mapAddHom (evalUnivWittTriple P Q R)) hu
    rwa [mapAddHom_mul, map_add, map_add, mapAddHom_mul, mapAddHom_mul, h1, h2, h3] at h
  right_distrib P Q R := by
    have hu : (univWittTriple 0 + univWittTriple 1) * univWittTriple 2 =
        univWittTriple 0 * univWittTriple 2 + univWittTriple 1 * univWittTriple 2 :=
      ext_of_ghostComponent fun n _ ↦ by simp [add_mul]
    obtain ⟨h1, h2, h3⟩ := mapAddHom_evalUnivWittTriple P Q R
    have h := congrArg (mapAddHom (evalUnivWittTriple P Q R)) hu
    rwa [mapAddHom_mul, map_add, map_add, mapAddHom_mul, mapAddHom_mul, h1, h2, h3] at h

section RingAPI

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]

/-- Functorial ring homomorphism `BigWittVector.map f : BigWittVector A →+* BigWittVector B`
acting coefficientwise via `PowerSeries.map f`. -/
noncomputable def map (f : A →+* B) : BigWittVector A →+* BigWittVector B where
  toFun P := mapAddHom f P
  map_one' := by rw [one_def, mapAddHom_teichmuller, map_one, teichmuller_one]
  map_mul' := mapAddHom_mul f
  map_zero' := (mapAddHom f).map_zero
  map_add' := (mapAddHom f).map_add

/-- Underlying power series of `BigWittVector.map f P` is `PowerSeries.map f P.series`. -/
@[simp, grind =]
theorem series_map (f : A →+* B) (P : BigWittVector A) :
    (map f P).series = PowerSeries.map f P.series :=
  series_mapAddHom f P

/-- Coefficient formula `(map f P).coeff n = f (P.coeff n)`. -/
@[simp, grind =]
theorem coeff_map (f : A →+* B) (n : ℕ) (P : BigWittVector A) :
    coeff n (map f P) = f (coeff n P) :=
  coeff_mapAddHom f n P

/-- Identity functoriality `map (RingHom.id A) = RingHom.id (BigWittVector A)`. -/
@[simp, grind =]
theorem map_id : map (RingHom.id A) = RingHom.id (BigWittVector A) :=
  RingHom.ext fun P ↦ ext_coeff fun n ↦ by simp

/-- Composition functoriality `map (g.comp f) = (map g).comp (map f)`. -/
theorem map_comp (g : B →+* C) (f : A →+* B) :
    map (g.comp f) = (map g).comp (map f) :=
  RingHom.ext fun P ↦ ext_coeff fun n ↦ by simp

/-- Pointwise composition `map g (map f P) = map (g.comp f) P`. -/
@[simp, grind =]
theorem map_map (g : B →+* C) (f : A →+* B) (P : BigWittVector A) :
    map g (map f P) = map (g.comp f) P := by
  rw [map_comp]; rfl

/-- Injectivity of `BigWittVector.map f` when `f` is injective. -/
theorem map_injective {f : A →+* B} (hf : Function.Injective f) :
    Function.Injective (map f) := fun P Q hPQ ↦
  ext_coeff fun n ↦ hf <| by simpa only [coeff_map] using congrArg (coeff n) hPQ

/-- Functoriality of Teichmüller lifts: `map f (teichmuller a) = teichmuller (f a)`. -/
@[simp, grind =]
theorem map_teichmuller (f : A →+* B) (a : A) :
    map f (teichmuller a) = teichmuller (f a) :=
  mapAddHom_teichmuller f a

/-- Functoriality of ghost components: `ghostComponent n (map f P) = f (ghostComponent n P)`. -/
@[simp, grind =]
theorem ghostComponent_map (f : A →+* B) (n : ℕ) (P : BigWittVector A) :
    ghostComponent n (map f P) = f (ghostComponent n P) :=
  ghostComponent_mapAddHom f n P

/-- Functoriality of Verschiebung: `map f (verschiebung d hd P) = verschiebung d hd (map f P)`. -/
@[simp, grind =]
theorem map_verschiebung (f : A →+* B) (d : ℕ) (hd : 1 ≤ d) (P : BigWittVector A) :
    map f (verschiebung d hd P) = verschiebung d hd (map f P) :=
  mapAddHom_verschiebung f d hd P

@[simp]
private lemma map_evalUnivWitt (P : BigWittVector A) :
    map (evalUnivWitt P) univWitt = P := mapAddHom_evalUnivWitt P

@[simp]
private lemma map_evalUnivWittPair_left (P Q : BigWittVector A) :
    map (evalUnivWittPair P Q) univWittLeft = P := mapAddHom_evalUnivWittPair_left P Q

@[simp]
private lemma map_evalUnivWittPair_right (P Q : BigWittVector A) :
    map (evalUnivWittPair P Q) univWittRight = Q := mapAddHom_evalUnivWittPair_right P Q

/-- Multiplicativity of Teichmüller lifts: `[a] * [b] = [a * b]`. -/
@[simp, grind =]
theorem teichmuller_mul (a b : A) : teichmuller a * teichmuller b = teichmuller (a * b) := by
  let R := MvPolynomial (Fin 2) ℤ
  have hu : teichmuller (MvPolynomial.X 0 : R) * teichmuller (MvPolynomial.X 1 : R) =
      teichmuller (MvPolynomial.X 0 * MvPolynomial.X 1 : R) :=
    ext_of_ghostComponent fun n hn ↦ by simp [hn, mul_pow]
  let ev : R →+* A := MvPolynomial.eval₂Hom (Int.castRingHom A) ![a, b]
  have h := congrArg (map ev) hu
  have hev0 : ev (MvPolynomial.X 0) = a := by
    change MvPolynomial.eval₂Hom (Int.castRingHom A) ![a, b] (MvPolynomial.X 0) = a
    rw [MvPolynomial.eval₂Hom_X']; rfl
  have hev1 : ev (MvPolynomial.X 1) = b := by
    change MvPolynomial.eval₂Hom (Int.castRingHom A) ![a, b] (MvPolynomial.X 1) = b
    rw [MvPolynomial.eval₂Hom_X']; rfl
  rwa [map_mul, map_teichmuller, map_teichmuller, map_teichmuller, map_mul, hev0, hev1] at h

variable (A) in
/-- Multiplicative monoid homomorphism `teichmullerMonoidHom A : A →* BigWittVector A`. -/
noncomputable def teichmullerMonoidHom : A →* BigWittVector A where
  toFun := teichmuller
  map_one' := teichmuller_one
  map_mul' a b := (teichmuller_mul a b).symm

/-- Evaluation of `teichmullerMonoidHom A` at `a`. -/
@[simp, grind =]
theorem teichmullerMonoidHom_apply (a : A) : teichmullerMonoidHom A a = teichmuller a := (rfl)

/-- Power law `teichmuller a ^ n = teichmuller (a ^ n)`. -/
@[simp, grind =]
theorem teichmuller_pow (a : A) (n : ℕ) : teichmuller a ^ n = teichmuller (a ^ n) :=
  ((teichmullerMonoidHom A).map_pow a n).symm

/-- For $n \ge 1$, the $n$-th ghost component is a ring homomorphism $W(A) \to+* A$. -/
noncomputable def ghostRingHom (n : ℕ) (hn : 1 ≤ n) : BigWittVector A →+* A where
  toFun := ghostComponent n
  map_one' := ghostComponent_one_right hn
  map_mul' := ghostComponent_mul n
  map_zero' := ghostComponent_zero_right n
  map_add' := ghostComponent_add n

/-- Evaluation of `BigWittVector.ghostRingHom n hn` at `P`. -/
@[simp, grind =]
theorem ghostRingHom_apply (n : ℕ) (hn : 1 ≤ n) (P : BigWittVector A) :
    ghostRingHom n hn P = ghostComponent n P := (rfl)

/-- Degree-one coefficient is multiplicative: $(P * Q)_1 = P_1 Q_1$. -/
@[simp, grind =]
theorem coeff_one_mul (P Q : BigWittVector A) : coeff 1 (P * Q) = coeff 1 P * coeff 1 Q := by
  rw [← ghostComponent_one, ← ghostComponent_one, ← ghostComponent_one, ghostComponent_mul]

variable (A) in
/-- First-coefficient projection bundled as a ring homomorphism `W(A) →+* A`. -/
noncomputable def coeffOneRingHom : BigWittVector A →+* A where
  toFun := coeff 1
  map_one' := coeff_one 1
  map_mul' := coeff_one_mul
  map_zero' := coeff_zero_right le_rfl
  map_add' := coeff_one_add

/-- Evaluation of `BigWittVector.coeffOneRingHom A` at `P`. -/
@[simp, grind =]
theorem coeffOneRingHom_apply (P : BigWittVector A) : coeffOneRingHom A P = coeff 1 P := (rfl)

variable (A) in
/-- Total ghost map `ghostMap A : BigWittVector A →+* (ℕ+ → A)` sending $P$ to
$n \mapsto b_n(P)$. -/
noncomputable def ghostMap : BigWittVector A →+* (ℕ+ → A) :=
  RingHom.pi fun n : ℕ+ ↦ ghostRingHom (n : ℕ) n.property

/-- Coordinate evaluation of `BigWittVector.ghostMap`. -/
@[simp, grind =]
theorem ghostMap_apply (P : BigWittVector A) (n : ℕ+) :
    ghostMap A P n = ghostComponent (n : ℕ) P := (rfl)

/-- Over a torsion-free ring (`NoZeroSMulDivisors ℕ A`), `ghostMap A` is injective. -/
theorem ghostMap_injective [NoZeroSMulDivisors ℕ A] : Function.Injective (ghostMap A) :=
  fun _ _ h ↦ ext_of_ghostComponent fun n hn ↦ congrFun h ⟨n, hn⟩

private noncomputable def ghostInvFun [Algebra ℚ A] (c : ℕ+ → A) : BigWittVector A :=
  let b : ℕ → A := fun k ↦ if hk : 1 ≤ k then c ⟨k, hk⟩ else 0
  { series := PowerSeries.mk fun n ↦ newtonCoeff n b
    constantCoeff_series := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, newtonCoeff_zero] }

private lemma coeff_ghostInvFun [Algebra ℚ A] (c : ℕ+ → A) (n : ℕ) :
    coeff n (ghostInvFun c) =
      newtonCoeff n (fun k ↦ if hk : 1 ≤ k then c ⟨k, hk⟩ else 0) := by
  rw [coeff_def, ghostInvFun, PowerSeries.coeff_mk]

private lemma ghostComponent_ghostInvFun [Algebra ℚ A] (c : ℕ+ → A) {n : ℕ} (hn : 1 ≤ n) :
    ghostComponent n (ghostInvFun c) = c ⟨n, hn⟩ := by
  let b : ℕ → A := fun k ↦ if hk : 1 ≤ k then c ⟨k, hk⟩ else 0
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hnewt := natCast_mul_coeff_eq_ghostComponent_add_sum hn (ghostInvFun c)
    rw [coeff_ghostInvFun, newtonCoeff_pos hn] at hnewt
    have hne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcast :
        (n : A) * ((n : ℚ)⁻¹ • (b n + ∑ k ∈ Finset.Ico 1 n, newtonCoeff k b * b (n - k))) =
          b n + ∑ k ∈ Finset.Ico 1 n, newtonCoeff k b * b (n - k) := by
      rw [show (n : A) = algebraMap ℚ A (n : ℚ) by simp, ← Algebra.smul_def, smul_smul,
        mul_inv_cancel₀ hne, one_smul]
    rw [hcast] at hnewt
    have hsum :
        ∑ k ∈ Finset.Ico 1 n, coeff k (ghostInvFun c) * ghostComponent (n - k) (ghostInvFun c) =
        ∑ k ∈ Finset.Ico 1 n, newtonCoeff k b * b (n - k) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_mem := Finset.mem_Ico.mp hk
      have hnk1 : 1 ≤ n - k := by omega
      have hnk_lt : n - k < n := by omega
      have hbnk : b (n - k) = c ⟨n - k, hnk1⟩ := by dsimp only [b]; split_ifs; rfl
      rw [coeff_ghostInvFun, ih (n - k) hnk_lt hnk1, hbnk]
    rw [hsum] at hnewt
    have hb : b n = c ⟨n, hn⟩ := by dsimp only [b]; split_ifs; rfl
    rw [← hb]
    exact add_right_cancel hnewt.symm

variable (A) in
/-- Over any commutative $\mathbb{Q}$-algebra $A$, the total ghost map
`BigWittVector.ghostMap A : W(A) →+* (ℕ+ → A)` is a ring isomorphism, with explicit inverse
reconstructed recursively via `BigWittVector.newtonCoeff`. -/
noncomputable def ghostRatEquiv [Algebra ℚ A] : BigWittVector A ≃+* (ℕ+ → A) :=
  let _ : NoZeroSMulDivisors ℕ A :=
    { eq_zero_or_eq_zero_of_smul_eq_zero := fun {k x} h ↦ by
        by_cases hk : k = 0
        · exact Or.inl hk
        · refine Or.inr ?_
          have h1 : (k : ℚ)⁻¹ • (k • x) = 0 := by rw [h, smul_zero]
          rwa [nsmul_eq_mul, show (k : A) = algebraMap ℚ A (k : ℚ) by simp, ← Algebra.smul_def,
            smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hk), one_smul] at h1 }
  RingEquiv.ofBijective (ghostMap A)
    ⟨ghostMap_injective, fun c ↦ ⟨ghostInvFun c, funext fun n ↦ by
      rw [ghostMap_apply]
      exact ghostComponent_ghostInvFun c n.property⟩⟩

/-- Forward evaluation of `ghostRatEquiv A` coincides with `ghostMap A`. -/
@[simp, grind =]
theorem ghostRatEquiv_apply [Algebra ℚ A] (P : BigWittVector A) :
    ghostRatEquiv A P = ghostMap A P := (rfl)

/-- Power-series coefficients of the inverse `(ghostRatEquiv A).symm c` are given by Newton's
recurrence `BigWittVector.newtonCoeff`. -/
theorem ghostRatEquiv_symm_coeff [Algebra ℚ A] (c : ℕ+ → A) (n : ℕ) :
    coeff n ((ghostRatEquiv A).symm c) =
      newtonCoeff n (fun k ↦ if hk : 1 ≤ k then c ⟨k, hk⟩ else 0) := by
  have hinj : Function.Injective (ghostRatEquiv A) := (ghostRatEquiv A).injective
  have heq : (ghostRatEquiv A).symm c = ghostInvFun c := hinj <| by
    rw [RingEquiv.apply_symm_apply]
    ext n
    rw [ghostRatEquiv_apply, ghostMap_apply]
    exact (ghostComponent_ghostInvFun c n.property).symm
  rw [heq, coeff_ghostInvFun]

/-- Positive-index ghost components of `(ghostRatEquiv A).symm c` recover `c`. -/
@[simp, grind =]
theorem ghostRatEquiv_symm_apply [Algebra ℚ A] (c : ℕ+ → A) (n : ℕ+) :
    ghostComponent (n : ℕ) ((ghostRatEquiv A).symm c) = c n := by
  have h := congrFun ((ghostRatEquiv A).apply_symm_apply c) n
  simpa only [ghostRatEquiv_apply, ghostMap_apply] using h

end RingAPI

section Frobenius

private noncomputable def universalFrobRaw (d N : ℕ) : BigWittVector (MvPolynomial (Fin N) ℤ) :=
  ∑ i : Fin N, teichmuller ((MvPolynomial.X i) ^ d)

private lemma perm_fixed_universalFrobRaw (d N : ℕ) (σ : Equiv.Perm (Fin N)) :
    mapAddHom (MvPolynomial.rename σ).toRingHom (universalFrobRaw d N) =
      universalFrobRaw d N := by
  rw [universalFrobRaw, map_sum]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, mapAddHom_teichmuller, map_pow,
    MvPolynomial.rename_X]
  exact Equiv.sum_comp σ fun i ↦ teichmuller ((MvPolynomial.X i) ^ d)

private noncomputable def symUniversalFrob (d N : ℕ) : BigWittVector (SymSubring N ℤ) :=
  liftSymBigWitt (universalFrobRaw d N) (perm_fixed_universalFrobRaw d N)

private lemma ghostComponent_evalSym_symUniversalFrob {A : Type*} [CommRing A] {d N : ℕ}
    (hd : 1 ≤ d) (P : BigWittVector A) {r : ℕ} (hr1 : 1 ≤ r) (hrd : r * d ≤ N) :
    ghostComponent r (mapAddHom (evalSym N (Int.castRingHom A) P) (symUniversalFrob d N)) =
      ghostComponent (r * d) P := by
  have hkey : ghostComponent r (symUniversalFrob d N) =
      ghostComponent (r * d) (symUniversalRootSum N ℤ) := by
    apply Subtype.val_injective
    change (SymSubring N ℤ).val.toRingHom _ = (SymSubring N ℤ).val.toRingHom _
    rw [← ghostComponent_mapAddHom, ← ghostComponent_mapAddHom, symUniversalFrob,
      symUniversalRootSum, mapAddHom_val_liftSymBigWitt, mapAddHom_val_liftSymBigWitt,
      universalFrobRaw, universalRootSum, ghostComponent_sum, ghostComponent_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ghostComponent_teichmuller _ hr1, ghostComponent_teichmuller _ (Nat.mul_pos hr1 hd),
      ← pow_mul, mul_comm d r]
  rw [ghostComponent_mapAddHom, hkey,
    ghostComponent_evalSym_symUniversalRootSum N (Int.castRingHom A) P hrd]

private lemma coeff_evalSym_symUniversalFrob_eq {A : Type*} [CommRing A] {d n N : ℕ}
    (hd : 1 ≤ d) (hnd : n * d ≤ N) (P : BigWittVector A) :
    coeff n (mapAddHom (evalSym N (Int.castRingHom A) P) (symUniversalFrob d N)) =
      coeff n (mapAddHom (evalSym (n * d) (Int.castRingHom A) P)
        (symUniversalFrob d (n * d))) := by
  have huniv :
      coeff n (mapAddHom (evalSym N (Int.castRingHom (MvPolynomial ℕ ℤ)) univWitt)
        (symUniversalFrob d N)) =
      coeff n (mapAddHom (evalSym (n * d) (Int.castRingHom (MvPolynomial ℕ ℤ)) univWitt)
        (symUniversalFrob d (n * d))) := by
    refine coeff_eq_of_ghostComponent_eq_le (N := n) (fun r hr1 hrn ↦ ?_) n le_rfl
    have hrd : r * d ≤ n * d := Nat.mul_le_mul_right d hrn
    rw [ghostComponent_evalSym_symUniversalFrob hd univWitt hr1 (hrd.trans hnd),
      ghostComponent_evalSym_symUniversalFrob hd univWitt hr1 hrd]
  have h := congrArg (evalUnivWitt P) huniv
  have hcomp : ∀ M : ℕ,
      (evalUnivWitt P).comp (evalSym M (Int.castRingHom (MvPolynomial ℕ ℤ)) univWitt) =
        evalSym M (Int.castRingHom A) P := fun M ↦ by
    rw [comp_evalSym, mapAddHom_evalUnivWitt]
    congr 1; ext k; simp
  rwa [← coeff_mapAddHom, ← coeff_mapAddHom, mapAddHom_mapAddHom, mapAddHom_mapAddHom,
    hcomp N, hcomp (n * d)] at h

private noncomputable def frobeniusFun {A : Type*} [CommRing A] (d : ℕ) (_hd : 1 ≤ d)
    (P : BigWittVector A) : BigWittVector A where
  series := PowerSeries.mk fun n ↦
    coeff n (mapAddHom (evalSym (n * d) (Int.castRingHom A) P) (symUniversalFrob d (n * d)))
  constantCoeff_series := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, coeff_zero]

private lemma coeff_frobeniusFun {A : Type*} [CommRing A] (d : ℕ) (hd : 1 ≤ d)
    (n : ℕ) (P : BigWittVector A) :
    coeff n (frobeniusFun d hd P) =
      coeff n (mapAddHom (evalSym (n * d) (Int.castRingHom A) P) (symUniversalFrob d (n * d))) := by
  rw [coeff_def, frobeniusFun, PowerSeries.coeff_mk]

private lemma map_frobeniusFun {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (d : ℕ) (hd : 1 ≤ d) (P : BigWittVector A) :
    map f (frobeniusFun d hd P) = frobeniusFun d hd (map f P) := by
  refine ext_coeff fun n ↦ ?_
  rw [coeff_map, coeff_frobeniusFun, coeff_frobeniusFun, ← coeff_mapAddHom, mapAddHom_mapAddHom,
    comp_evalSym]
  have hcast : f.comp (Int.castRingHom A) = Int.castRingHom B := by ext k; simp
  rw [hcast]; rfl

private lemma ghostComponent_frobeniusFun {A : Type*} [CommRing A] (d : ℕ) (hd : 1 ≤ d)
    (m : ℕ) (P : BigWittVector A) :
    ghostComponent m (frobeniusFun d hd P) = ghostComponent (m * d) P := by
  rcases m with _ | k
  · simp
  · have htrunc : ∀ n ≤ k + 1,
        coeff n (frobeniusFun d hd P) =
          coeff n (mapAddHom (evalSym ((k + 1) * d) (Int.castRingHom A) P)
            (symUniversalFrob d ((k + 1) * d))) := fun n hn ↦ by
      rw [coeff_frobeniusFun, coeff_evalSym_symUniversalFrob_eq hd (Nat.mul_le_mul_right d hn)]
    rw [ghostComponent_eq_of_coeff_eq_le htrunc (k + 1) le_rfl]
    exact ghostComponent_evalSym_symUniversalFrob hd P (Nat.succ_pos k) le_rfl

variable {A B : Type*} [CommRing A] [CommRing B]

/-- The $d$-th Big Witt Frobenius endomorphism $F_d : W(A) \to+* W(A)$ ($d \ge 1$). -/
noncomputable def frobenius (d : ℕ) (hd : 1 ≤ d) : BigWittVector A →+* BigWittVector A where
  toFun P := frobeniusFun d hd P
  map_one' := by
    have hu : frobeniusFun d hd (1 : BigWittVector ℤ) = 1 :=
      ext_of_ghostComponent fun m hm ↦ by
        rw [ghostComponent_frobeniusFun, ghostComponent_one_right (Nat.mul_pos hm hd),
          ghostComponent_one_right hm]
    have h := congrArg (map (Int.castRingHom A)) hu
    rwa [map_frobeniusFun, map_one] at h
  map_mul' P Q := by
    have hu : frobeniusFun d hd (univWittLeft * univWittRight) =
        frobeniusFun d hd univWittLeft * frobeniusFun d hd univWittRight :=
      ext_of_ghostComponent fun m _ ↦ by simp [ghostComponent_frobeniusFun]
    have h := congrArg (map (evalUnivWittPair P Q)) hu
    rwa [map_frobeniusFun, map_mul, map_mul, map_frobeniusFun, map_frobeniusFun,
      map_evalUnivWittPair_left, map_evalUnivWittPair_right] at h
  map_zero' := by
    have hu : frobeniusFun d hd (0 : BigWittVector ℤ) = 0 :=
      ext_of_ghostComponent fun m _ ↦ by simp [ghostComponent_frobeniusFun]
    have h := congrArg (map (Int.castRingHom A)) hu
    rwa [map_frobeniusFun, map_zero] at h
  map_add' P Q := by
    have hu : frobeniusFun d hd (univWittLeft + univWittRight) =
        frobeniusFun d hd univWittLeft + frobeniusFun d hd univWittRight :=
      ext_of_ghostComponent fun m _ ↦ by simp [ghostComponent_frobeniusFun]
    have h := congrArg (map (evalUnivWittPair P Q)) hu
    rwa [map_frobeniusFun, map_add, map_add, map_frobeniusFun, map_frobeniusFun,
      map_evalUnivWittPair_left, map_evalUnivWittPair_right] at h

/-- Functoriality of Frobenius: `map f (frobenius d hd P) = frobenius d hd (map f P)`. -/
@[simp, grind =]
theorem map_frobenius (f : A →+* B) (d : ℕ) (hd : 1 ≤ d) (P : BigWittVector A) :
    map f (frobenius d hd P) = frobenius d hd (map f P) :=
  map_frobeniusFun f d hd P

/-- Ghost coordinate law $b_m(F_d(P)) = b_{m d}(P)$ for all $m \in \mathbb{N}$ and $d \ge 1$. -/
@[simp, grind =]
theorem ghostComponent_frobenius (d : ℕ) (hd : 1 ≤ d) (m : ℕ) (P : BigWittVector A) :
    ghostComponent m (frobenius d hd P) = ghostComponent (m * d) P :=
  ghostComponent_frobeniusFun d hd m P

/-- Commuted-index ghost coordinate law $b_m(F_d(P)) = b_{d m}(P)$ for $d \ge 1$. -/
theorem ghostComponent_frobenius_mul_comm (d : ℕ) (hd : 1 ≤ d) (m : ℕ) (P : BigWittVector A) :
    ghostComponent m (frobenius d hd P) = ghostComponent (d * m) P := by
  rw [ghostComponent_frobenius, mul_comm]

/-- Action of Frobenius on Teichmüller elements: $F_d([a]) = [a^d]$. -/
@[simp, grind =]
theorem frobenius_teichmuller (d : ℕ) (hd : 1 ≤ d) (a : A) :
    frobenius d hd (teichmuller a) = teichmuller (a ^ d) := by
  let R := MvPolynomial Unit ℤ
  have hu : frobenius d hd (teichmuller (MvPolynomial.X () : R)) =
      teichmuller ((MvPolynomial.X () : R) ^ d) :=
    ext_of_ghostComponent fun m hm ↦ by
      rw [ghostComponent_frobenius, ghostComponent_teichmuller _ (Nat.mul_pos hm hd),
        ghostComponent_teichmuller _ hm, ← pow_mul, mul_comm]
  let ev : R →+* A := MvPolynomial.eval₂Hom (Int.castRingHom A) fun _ : Unit ↦ a
  have h := congrArg (map ev) hu
  have hev : ev (MvPolynomial.X ()) = a := by
    change MvPolynomial.eval₂Hom (Int.castRingHom A) (fun _ : Unit ↦ a) (MvPolynomial.X ()) = a
    rw [MvPolynomial.eval₂Hom_X']
  rwa [map_frobenius, map_teichmuller, map_teichmuller, map_pow, hev] at h

/-- First Frobenius endomorphism is the identity: `frobenius 1 le_rfl = RingHom.id _`. -/
@[simp, grind =]
theorem frobenius_one : frobenius (A := A) 1 le_rfl = RingHom.id (BigWittVector A) := by
  refine RingHom.ext fun P ↦ ?_
  have hu : frobenius 1 le_rfl univWitt = univWitt :=
    ext_of_ghostComponent fun m _ ↦ by simp
  have h := congrArg (map (evalUnivWitt P)) hu
  rwa [map_frobenius, map_evalUnivWitt] at h

/-- Composition of Frobenius endomorphisms multiplies indices:
`(frobenius d hd).comp (frobenius e he) = frobenius (d * e) _`. -/
theorem frobenius_comp (d : ℕ) (hd : 1 ≤ d) (e : ℕ) (he : 1 ≤ e) :
    (frobenius (A := A) d hd).comp (frobenius e he) = frobenius (d * e) (Nat.mul_pos hd he) := by
  refine RingHom.ext fun P ↦ ?_
  have hu : frobenius d hd (frobenius e he univWitt) =
      frobenius (d * e) (Nat.mul_pos hd he) univWitt :=
    ext_of_ghostComponent fun m _ ↦ by simp [mul_assoc]
  have h := congrArg (map (evalUnivWitt P)) hu
  rwa [map_frobenius, map_frobenius, map_frobenius, map_evalUnivWitt] at h

/-- Pointwise composition of Frobenius endomorphisms:
`frobenius d hd (frobenius e he P) = frobenius (d * e) _ P`. -/
@[simp, grind =]
theorem frobenius_frobenius (d : ℕ) (hd : 1 ≤ d) (e : ℕ) (he : 1 ≤ e) (P : BigWittVector A) :
    frobenius d hd (frobenius e he P) = frobenius (d * e) (Nat.mul_pos hd he) P :=
  RingHom.congr_fun (frobenius_comp d hd e he) P

/-- Frobenius–Verschiebung identity $F_d(V_d(P)) = d \cdot P$ for all $d \ge 1$ and $P \in W(A)$.
-/
@[simp, grind =]
theorem frobenius_verschiebung (d : ℕ) (hd : 1 ≤ d) (P : BigWittVector A) :
    frobenius d hd (verschiebung d hd P) = d • P := by
  have hu : frobenius d hd (verschiebung d hd univWitt) = d • univWitt :=
    ext_of_ghostComponent fun m _ ↦ by
      rw [ghostComponent_frobenius, ghostComponent_verschiebung,
        ite_eq_left (dvd_mul_left d m), Nat.mul_div_cancel m hd, ghostComponent_nsmul]
  have h := congrArg (map (evalUnivWitt P)) hu
  rwa [map_frobenius, map_verschiebung, map_nsmul, map_evalUnivWitt] at h

/-- Frobenius–Verschiebung projection formula $V_d(F_d(P) * Q) = P * V_d(Q)$ for all $d \ge 1$
and $P, Q \in W(A)$. -/
theorem verschiebung_frobenius_mul (d : ℕ) (hd : 1 ≤ d) (P Q : BigWittVector A) :
    verschiebung d hd (frobenius d hd P * Q) = P * verschiebung d hd Q := by
  have hu : verschiebung d hd (frobenius d hd univWittLeft * univWittRight) =
      univWittLeft * verschiebung d hd univWittRight := by
    refine ext_of_ghostComponent fun m _ ↦ ?_
    rw [ghostComponent_verschiebung, ghostComponent_mul, ghostComponent_frobenius,
      ghostComponent_mul, ghostComponent_verschiebung]
    split_ifs with hdm
    · rw [Nat.div_mul_cancel hdm, mul_smul_comm]
    · rw [mul_zero]
  have h := congrArg (map (evalUnivWittPair P Q)) hu
  simpa only [map_verschiebung, map_mul, map_frobenius, map_evalUnivWittPair_left,
    map_evalUnivWittPair_right] using h

end Frobenius

end UniversalRing

end BigWittVector

end PaperLib
