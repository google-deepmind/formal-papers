module

public import PaperLib.RingTheory.GradedResolution.MonomialDepth

import PaperLib.RingTheory.Depth.Exact
import PaperLib.RingTheory.Depth.Grade
import PaperLib.RingTheory.GradedResolution.HomogeneousDepth
import PaperLib.RingTheory.Groebner.InitialIdealDim
import PaperLib.RingTheory.MvPolynomial.MonomialIdeal
import PaperLib.RingTheory.StanleyDepth.IntervalPartition
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import TauCeti.RingTheory.Depth.Basic
import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# Depth Bounds for Squarefree Monomial Subquotients

Depth bounds for squarefree monomial subquotients $I / J$ ($J \le I$) over
$S = K[X_v : v \in V]$ for a field $K$ and finite variable type $V$:

- **Minimum-degree depth lower bound**
  (`MvPolynomial.depth_idealOfVars_subquotient_ge_of_squarefree_degree_ge`, Herzog--Vlădoiu--Zheng
  / Popescu): if every squarefree monomial in $I \setminus J$ has degree at least $d$, then
  $d \le \mathrm{depth}_{\mathfrak{m}}(I / J)$.
- **Maximal-squarefree depth upper bound**
  (`MvPolynomial.annihilator_mk_squarefreeMonomial_eq_coordVarIdeal`,
  `MvPolynomial.depth_idealOfVars_subquotient_le_of_maximal_squarefree`, Popescu--Zarojanu):
  if $u \in \mathcal{P}(I \setminus J)$ is inclusion-maximal in the sense that $x^u \cdot x_v \in J$
  for all $v \notin u$, then $\mathrm{Ann}_S(\overline{x^u}) = \mathfrak{p}_{u^c}$ is an associated
  prime and $\mathrm{depth}_{\mathfrak{m}}(I / J) \le |u|$.
- **Concrete witness** (`MvPolynomial.witness_subquotient_depth_finThree_rat`): explicit
  verification on `ℚ[X₀, X₁, X₂]` pinning down $\mathrm{depth}_{\mathfrak{m}}(I / J) = 1$.

## Main declarations

* `MvPolynomial.depth_idealOfVars_subquotient_ge_of_squarefree_degree_ge`
* `MvPolynomial.annihilator_mk_squarefreeMonomial_eq_coordVarIdeal`
* `MvPolynomial.depth_idealOfVars_subquotient_le_of_maximal_squarefree`
* `MvPolynomial.witness_subquotient_depth_finThree_rat`

## References

* Dorin Popescu, Andrei Zarojanu, *Depth of some special monomial ideals*, arXiv:1301.5171
  (2013) (source licensed under CC-PDDC).
-/

public section

open scoped BigOperators DirectSum Pointwise

universe u v

namespace MvPolynomial

/-! ### 1. Minimum-degree depth lower bound for squarefree monomial subquotients -/

section DegreeLowerBound

private noncomputable def evNeSub {R V : Type*} [CommRing R] (v : V) :
    MvPolynomial V R →+* MvPolynomial {u : V // u ≠ v} R :=
  (aeval fun u : V ↦ by classical exact if h : u = v then 0 else X ⟨u, h⟩).toRingHom

private lemma evNeSub_comp_rename {R V : Type*} [CommRing R] (v : V) :
    (evNeSub (R := R) v).comp (rename (Subtype.val : {u : V // u ≠ v} → V)).toRingHom =
      RingHom.id (MvPolynomial {u : V // u ≠ v} R) := by
  classical
  exact MvPolynomial.ringHom_ext (fun c ↦ by simp [evNeSub])
    fun ⟨u, hu⟩ ↦ by simp [evNeSub, hu]

private lemma evNeSub_X_self {R V : Type*} [CommRing R] (v : V) :
    evNeSub (R := R) v (X v) = 0 := by
  classical
  simp [evNeSub]

private lemma evNeSub_X_of_ne {R V : Type*} [CommRing R] {u v : V} (huv : u ≠ v) :
    evNeSub (R := R) v (X u) = X ⟨u, huv⟩ := by
  classical
  simp [evNeSub, huv]

private lemma ker_evNeSub {R V : Type*} [CommRing R] (v : V) :
    RingHom.ker (evNeSub (R := R) v) = Ideal.span {(X v : MvPolynomial V R)} := by
  classical
  let ιRing : MvPolynomial {u : V // u ≠ v} R →+* MvPolynomial V R :=
    (rename (Subtype.val : {u : V // u ≠ v} → V)).toRingHom
  have hsub : ∀ f : MvPolynomial V R,
      f - ιRing (evNeSub v f) ∈ Ideal.span {(X v : MvPolynomial V R)} := fun f ↦ by
    induction f using MvPolynomial.induction_on with
    | C c =>
      have hc : ιRing (evNeSub v (C c)) = C c := by simp [evNeSub, ιRing]
      rw [hc, sub_self]; exact Submodule.zero_mem _
    | add p q hp hq =>
      rw [map_add, map_add, add_sub_add_comm]; exact Submodule.add_mem _ hp hq
    | mul_X p u hp =>
      by_cases huv : u = v
      · rw [huv]
        have h0 : evNeSub v (p * X v) = 0 := by simp [evNeSub]
        rw [h0, map_zero, sub_zero]
        exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
      · have hx : ιRing (evNeSub v (p * X u)) = ιRing (evNeSub v p) * X u := by
          rw [map_mul, map_mul, show evNeSub v (X u) = X ⟨u, huv⟩ by simp [evNeSub, huv]]
          simp [ιRing]
        rw [hx, ← sub_mul]; exact Ideal.mul_mem_right _ _ hp
  refine le_antisymm (fun f hf ↦ ?_) (Ideal.span_le.mpr ?_)
  · rw [RingHom.mem_ker] at hf
    simpa [hf] using hsub f
  · rintro _ rfl; simp [evNeSub, RingHom.mem_ker]

private lemma mapDomain_comapDomain_ne {V : Type*} (v : V) {α : V →₀ ℕ} (hα : α v = 0) :
    (α.comapDomain (Subtype.val : {u : V // u ≠ v} → V)
      Subtype.val_injective.injOn).mapDomain Subtype.val = α := by
  classical
  ext u
  by_cases huv : u = v
  · rw [huv, hα, Finsupp.mapDomain_of_notMem_range]
    rintro ⟨⟨w, hw⟩, hwu⟩; exact hw hwu
  · rw [show u = (⟨u, huv⟩ : {w : V // w ≠ v}).val from rfl,
      Finsupp.mapDomain_apply_of_injective Subtype.val_injective, Finsupp.comapDomain_apply]

private lemma isMonomialIdeal_comap_rename_ne {R V : Type*} [CommSemiring R]
    {I : Ideal (MvPolynomial V R)} (hI : IsMonomialIdeal I) (v : V) :
    IsMonomialIdeal (I.comap (rename (Subtype.val : {u : V // u ≠ v} → V)).toRingHom) :=
  isMonomialIdeal_iff.mpr fun f' hf' m' hm' ↦ by
    rw [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_monomial]
    have hm_supp : m'.mapDomain Subtype.val ∈
        (rename (Subtype.val : {u : V // u ≠ v} → V) f').support := by
      rw [mem_support_iff, coeff_rename_mapDomain Subtype.val Subtype.val_injective]
      exact mem_support_iff.mp hm'
    exact hI.mem_iff.mp hf' _ hm_supp

private lemma isSquarefreeMonomialIdeal_of_forall_mem {R V : Type*} [CommSemiring R]
    {I : Ideal (MvPolynomial V R)} (hI : IsMonomialIdeal I)
    (hsq : ∀ α : V →₀ ℕ, monomial α (1 : R) ∈ I → squarefreeMonomial R α.support ∈ I) :
    IsSquarefreeMonomialIdeal I := by
  classical
  rw [isSquarefreeMonomialIdeal_iff]
  refine ⟨{w : Finset V | squarefreeMonomial R w ∈ I}, le_antisymm ?_ ?_⟩
  · conv_lhs => rw [hI.eq_span_monomial]
    rw [Ideal.span_le]
    rintro _ ⟨α, hα, rfl⟩
    dsimp only
    have hmem : squarefreeMonomial R α.support ∈ I := hsq α hα
    have hle : finsetExp α.support ≤ α := finsetExp_le_iff.mpr Set.Subset.rfl
    obtain ⟨δ, hδ⟩ := exists_add_of_le hle
    have hmul : monomial α (1 : R) =
        monomial δ (1 : R) * squarefreeMonomial R α.support := by
      rw [squarefreeMonomial_eq_monomial_finsetExp, monomial_mul_monomial, one_mul,
        add_comm, ← hδ]
    rw [hmul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨α.support, hmem, rfl⟩)
  · rw [Ideal.span_le]
    rintro _ ⟨w, hw, rfl⟩
    exact hw

private lemma isSquarefreeMonomialIdeal_comap_rename_ne {R V : Type*} [CommSemiring R]
    [Nontrivial R] {I : Ideal (MvPolynomial V R)} (hI : IsSquarefreeMonomialIdeal I) (v : V) :
    IsSquarefreeMonomialIdeal
      (I.comap (rename (Subtype.val : {u : V // u ≠ v} → V)).toRingHom) := by
  classical
  refine isSquarefreeMonomialIdeal_of_forall_mem
    (isMonomialIdeal_comap_rename_ne hI.isMonomialIdeal v) fun α hα ↦ ?_
  rw [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_monomial] at hα
  rw [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    squarefreeMonomial_eq_monomial_finsetExp, rename_monomial]
  have hsq := hI.monomial_one_mem_iff_squarefreeMonomial_mem.mp hα
  have hsupp : (α.mapDomain (Subtype.val : {u : V // u ≠ v} → V)).support =
      α.support.map ⟨Subtype.val, Subtype.val_injective⟩ := by
    ext u
    simp only [Finsupp.mem_support_iff, Finset.mem_map, Function.Embedding.coeFn_mk]
    by_cases hu : ∃ w : {x : V // x ≠ v}, w.val = u
    · obtain ⟨w, rfl⟩ := hu
      rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective]
      exact ⟨fun hw ↦ ⟨w, hw, rfl⟩, fun ⟨w', hw', hww⟩ ↦ Subtype.val_injective hww ▸ hw'⟩
    · have h0 : Finsupp.mapDomain (Subtype.val : {u : V // u ≠ v} → V) α u = 0 :=
        Finsupp.mapDomain_of_notMem_range α u (by rintro ⟨w, rfl⟩; exact hu ⟨w, rfl⟩)
      rw [h0]
      simp only [ne_eq, not_true_eq_false, false_iff, not_exists, not_and]
      exact fun w _ hwu ↦ hu ⟨w, hwu⟩
  rw [hsupp, squarefreeMonomial_eq_monomial_finsetExp] at hsq
  have hmap_exp : (finsetExp α.support).mapDomain (Subtype.val : {u : V // u ≠ v} → V) =
      finsetExp (α.support.map ⟨Subtype.val, Subtype.val_injective⟩) := by
    ext u
    by_cases hu : ∃ w : {x : V // x ≠ v}, w.val = u
    · obtain ⟨w, rfl⟩ := hu
      rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective,
        finsetExp_apply, finsetExp_apply]
      simp
    · have h0 :
          Finsupp.mapDomain (Subtype.val : {u : V // u ≠ v} → V) (finsetExp α.support) u = 0 :=
        Finsupp.mapDomain_of_notMem_range (finsetExp α.support) u
          (by rintro ⟨w, rfl⟩; exact hu ⟨w, rfl⟩)
      rw [h0]
      symm
      rw [finsetExp_apply, ite_eq_right]
      intro hmem
      obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hmem
      exact hu ⟨w, rfl⟩
  rw [← hmap_exp] at hsq
  exact hsq

private lemma isSquarefreeMonomialIdeal_colon_X {R V : Type*} [CommSemiring R] [Nontrivial R]
    {I : Ideal (MvPolynomial V R)} (hI : IsSquarefreeMonomialIdeal I) (v : V) :
    IsSquarefreeMonomialIdeal (I.colon {X v}) := by
  classical
  have hmon : IsMonomialIdeal (I.colon {X v}) := by
    rw [show (X v : MvPolynomial V R) = monomial (Finsupp.single v 1) 1 from rfl]
    exact hI.isMonomialIdeal.isMonomialIdeal_colon_singleton_monomial (Finsupp.single v 1)
  refine isSquarefreeMonomialIdeal_of_forall_mem hmon fun α hα ↦ ?_
  rw [Submodule.mem_colon_singleton, smul_eq_mul, X, monomial_mul_monomial, one_mul] at hα
  rw [Submodule.mem_colon_singleton, smul_eq_mul, X, squarefreeMonomial_eq_monomial_finsetExp,
    monomial_mul_monomial, one_mul]
  rw [hI.monomial_one_mem_iff_squarefreeMonomial_mem] at hα ⊢
  have hs : (Finsupp.single v 1 + α).support =
      (Finsupp.single v 1 + finsetExp α.support).support := by
    ext u
    simp only [Finsupp.mem_support_iff, add_apply, Finsupp.single_apply,
      finsetExp_apply]
    by_cases huv : u = v <;> by_cases hu : α u = 0 <;> simp [huv, hu]
  rw [add_comm (finsetExp α.support), ← hs, add_comm (Finsupp.single v 1) α]
  exact hα

private lemma eval_ne_mem_comap_monomial {R V : Type*} [CommRing R]
    {I : Ideal (MvPolynomial V R)} (hI : IsMonomialIdeal I) (v : V) :
    ∀ f ∈ I, evNeSub v f ∈ I.comap (rename (Subtype.val : {u : V // u ≠ v} → V)).toRingHom := by
  classical
  intro f hf
  rw [Ideal.mem_comap, f.as_sum, map_sum, map_sum]
  refine Ideal.sum_mem _ fun m hm ↦ ?_
  have hmI : monomial m (1 : R) ∈ I := hI.mem_iff.mp hf m hm
  by_cases hmv : m v = 0
  · let m' : {u : V // u ≠ v} →₀ ℕ :=
      m.comapDomain (Subtype.val : {u : V // u ≠ v} → V) Subtype.val_injective.injOn
    have hm_eq : rename (Subtype.val : {u : V // u ≠ v} → V) (monomial m' (f.coeff m)) =
        monomial m (f.coeff m) := by rw [rename_monomial, mapDomain_comapDomain_ne v hmv]
    have hev_m : evNeSub v (monomial m (f.coeff m)) = monomial m' (f.coeff m) := by
      have h1 : monomial m (f.coeff m) =
          C (f.coeff m) * rename (Subtype.val : {u : V // u ≠ v} → V) (monomial m' 1) := by
        rw [rename_monomial, mapDomain_comapDomain_ne v hmv, C_mul_monomial, mul_one]
      rw [h1, map_mul, show evNeSub v (C (f.coeff m)) = C (f.coeff m) by simp [evNeSub]]
      have hcomp := RingHom.congr_fun (evNeSub_comp_rename (R := R) v) (monomial m' 1)
      simp only [RingHom.comp_apply, RingHom.id_apply] at hcomp
      change C (f.coeff m) * evNeSub v
        ((rename (Subtype.val : {u : V // u ≠ v} → V)).toRingHom (monomial m' 1)) = _
      rw [hcomp, C_mul_monomial, mul_one]
    change (rename (Subtype.val : {u : V // u ≠ v} → V)) (evNeSub v (monomial m (f.coeff m))) ∈ I
    rw [hev_m, hm_eq, ← mul_one (f.coeff m), ← C_mul_monomial]
    exact Ideal.mul_mem_left _ _ hmI
  · have hmul : monomial m (f.coeff m) =
        monomial (m - Finsupp.single v 1) (f.coeff m) * X v := by
      rw [X, monomial_mul_monomial, mul_one, tsub_add_cancel_of_le]
      exact Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hmv)
    rw [hmul, map_mul, show evNeSub v (X v) = 0 by simp [evNeSub], mul_zero, map_zero]
    exact I.zero_mem

private lemma depth_map_ringHom_eq.{w} {A B M N : Type w} [CommRing A] [CommRing B]
    [IsNoetherianRing B] (f : A →+* B) (I : Ideal A) (J : Ideal B) (hIJ : I.map f = J)
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N] [Module.Finite B N]
    (φ : M ≃+ N) (hsmul : ∀ (a : A) (m : M), φ (a • m) = f a • φ m) :
    Ideal.depth I (ModuleCat.of A M) = Ideal.depth J (ModuleCat.of B N) := by
  let _ : Algebra A B := f.toAlgebra
  let _ : Module A N := Module.compHom N f
  let _ : IsScalarTower A B N := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let φL : M ≃ₗ[A] N := { φ with map_smul' := hsmul }
  subst hIJ
  exact (Ideal.depth_eq_of_linearEquiv I φL).trans (Ideal.depth_restrictScalars_eq_map I)

private lemma map_idealOfVars_evNeSub {K : Type u} {V : Type v} [CommRing K] (v : V) :
    (idealOfVars V K).map (evNeSub (R := K) v) = idealOfVars {u : V // u ≠ v} K := by
  change (Ideal.span (Set.range (X : V → MvPolynomial V K))).map (evNeSub (R := K) v) =
    Ideal.span (Set.range (X : {u : V // u ≠ v} → MvPolynomial {u : V // u ≠ v} K))
  rw [Ideal.map_span]
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    by_cases huv : u = v
    · rw [huv, evNeSub_X_self]; exact Ideal.zero_mem _
    · rw [evNeSub_X_of_ne huv]; exact Ideal.subset_span ⟨⟨u, huv⟩, rfl⟩
  · rintro _ ⟨⟨u, hu⟩, rfl⟩
    exact Ideal.subset_span ⟨X u, ⟨u, rfl⟩, evNeSub_X_of_ne hu⟩

private lemma rename_emb_squarefreeMonomial {R V : Type*} [CommSemiring R] (v : V)
    (B : Finset {u : V // u ≠ v}) :
    rename (Subtype.val : {u : V // u ≠ v} → V) (squarefreeMonomial R B) =
      squarefreeMonomial R (B.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  rw [squarefreeMonomial_def, squarefreeMonomial_def, map_prod, Finset.prod_map]
  simp

/-- **Minimum-degree depth lower bound for squarefree monomial subquotients**
(Herzog--Vlădoiu--Zheng / Popescu): over a field `K` and finite variable type `V`, if `J ≤ I` are
squarefree monomial ideals of `S = MvPolynomial V K` such that every squarefree monomial in
`I \ J` has degree at least `d`, then
`(d : ℕ∞) ≤ (idealOfVars V K).depth (ModuleCat.of S (I ⧸ J.comap I.subtype))`. -/
theorem depth_idealOfVars_subquotient_ge_of_squarefree_degree_ge {K : Type u} {V : Type v}
    [Field K] [Finite V] (d : ℕ) {I J : Ideal (MvPolynomial V K)}
    (hI : IsSquarefreeMonomialIdeal I) (hJ : IsSquarefreeMonomialIdeal J) (hJI : J ≤ I)
    (hd : ∀ w : Finset V, squarefreeMonomial K w ∈ I → squarefreeMonomial K w ∉ J → d ≤ w.card) :
    (d : ℕ∞) ≤ (idealOfVars V K).depth
      (ModuleCat.of (MvPolynomial V K)
        ((I : Submodule (MvPolynomial V K) (MvPolynomial V K)) ⧸
          Submodule.comap (I : Submodule (MvPolynomial V K) (MvPolynomial V K)).subtype
            (J : Submodule (MvPolynomial V K) (MvPolynomial V K)))) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  suffices key : ∀ (n : ℕ) (V : Type v) [Fintype V], Fintype.card V = n →
      ∀ (d : ℕ) {I J : Ideal (MvPolynomial V K)},
      IsSquarefreeMonomialIdeal I → IsSquarefreeMonomialIdeal J → J ≤ I →
      (∀ w : Finset V, squarefreeMonomial K w ∈ I → squarefreeMonomial K w ∉ J → d ≤ w.card) →
      (d : ℕ∞) ≤ (idealOfVars V K).depth
        (ModuleCat.of (MvPolynomial V K)
          ((I : Submodule (MvPolynomial V K) (MvPolynomial V K)) ⧸
            Submodule.comap (I : Submodule (MvPolynomial V K) (MvPolynomial V K)).subtype
              (J : Submodule (MvPolynomial V K) (MvPolynomial V K)))) from
    key (Fintype.card V) V rfl d hI hJ hJI hd
  intro n
  induction n with
  | zero =>
    intro V _ hcard d I J hI hJ hJI hd
    cases d with
    | zero => exact zero_le
    | succ d' =>
      have hIJ : I = J := by
        refine (hI.isMonomialIdeal.ext_iff hJ.isMonomialIdeal).mpr fun α ↦
          ⟨fun hαI ↦ ?_, fun hαJ ↦ hJI hαJ⟩
        rw [hI.monomial_one_mem_iff_squarefreeMonomial_mem] at hαI
        rw [hJ.monomial_one_mem_iff_squarefreeMonomial_mem]
        by_contra hnot
        have hle := hd α.support hαI hnot
        have hV : α.support.card ≤ Fintype.card V := α.support.card_le_univ
        omega
      subst hIJ
      have hcomap : Submodule.comap (I : Submodule (MvPolynomial V K) (MvPolynomial V K)).subtype
          (I : Submodule (MvPolynomial V K) (MvPolynomial V K)) = ⊤ := by
        ext ⟨x, hx⟩; simp
      have : Subsingleton ((I : Submodule (MvPolynomial V K) (MvPolynomial V K)) ⧸
          Submodule.comap (I : Submodule (MvPolynomial V K) (MvPolynomial V K)).subtype
            (I : Submodule (MvPolynomial V K) (MvPolynomial V K))) :=
        Submodule.Quotient.subsingleton_iff.mpr hcomap
      rw [Ideal.depth_eq_top_of_subsingleton]
      exact le_top
  | succ m ih =>
    intro V _ hcard d I J hI hJ hJI hd
    cases d with
    | zero => exact zero_le
    | succ d' =>
      obtain ⟨v⟩ := Fintype.card_pos_iff.mp (hcard ▸ Nat.succ_pos m : 0 < Fintype.card V)
      let S := MvPolynomial V K
      let V' := {u : V // u ≠ v}
      let S' := MvPolynomial V' K
      let 𝔪 := idealOfVars V K
      let 𝔪' := idealOfVars V' K
      let emb : V' ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
      let ι : S' →+* S := (rename (Subtype.val : V' → V)).toRingHom
      let Jsub : Submodule S I := Submodule.comap I.subtype (J : Submodule S S)
      let M := I ⧸ Jsub
      have hcard' : Fintype.card V' = m := by
        have h := Fintype.card_subtype_compl (fun u : V ↦ u = v)
        rw [show Fintype.card {u : V // u = v} = 1 from Fintype.card_unique,
          Fintype.card_congr (Equiv.refl V'), hcard] at h
        omega
      let I_inf_X : Ideal S := I ⊓ Ideal.span {X v}
      let U : Submodule S M := Submodule.map Jsub.mkQ (Submodule.comap I.subtype I_inf_X)
      let I_col : Ideal S := I.colon {X v}
      let J_col : Ideal S := J.colon {X v}
      have hcol_le : J_col ≤ I_col := fun x hx ↦ by
        rw [Submodule.mem_colon_singleton] at hx ⊢
        exact hJI hx
      have hI_col_sq : IsSquarefreeMonomialIdeal I_col := isSquarefreeMonomialIdeal_colon_X hI v
      have hJ_col_sq : IsSquarefreeMonomialIdeal J_col := isSquarefreeMonomialIdeal_colon_X hJ v
      let I_col' : Ideal S' := I_col.comap ι
      let J_col' : Ideal S' := J_col.comap ι
      have hcol'_le : J_col' ≤ I_col' := fun x hx ↦ hcol_le hx
      have hI_col'_sq : IsSquarefreeMonomialIdeal I_col' :=
        isSquarefreeMonomialIdeal_comap_rename_ne hI_col_sq v
      have hJ_col'_sq : IsSquarefreeMonomialIdeal J_col' :=
        isSquarefreeMonomialIdeal_comap_rename_ne hJ_col_sq v
      let Jcol_sub : Submodule S I_col := Submodule.comap I_col.subtype (J_col : Submodule S S)
      let M_col := I_col ⧸ Jcol_sub
      let Jcol'_sub : Submodule S' I_col' :=
        Submodule.comap I_col'.subtype (J_col' : Submodule S' S')
      let M_col' := I_col' ⧸ Jcol'_sub
      have hxv : ∀ a ∈ I_col, X v * a ∈ I := fun a ha ↦ by
        rw [mul_comm]; exact Submodule.mem_colon_singleton.mp ha
      let eU_hom : I_col →ₗ[S] U :=
        { toFun := fun x ↦ ⟨Jsub.mkQ ⟨X v * x.val, hxv x.val x.property⟩,
            ⟨⟨X v * x.val, hxv x.val x.property⟩,
              ⟨hxv x.val x.property, Ideal.mul_mem_right x.val _
                  (Ideal.mem_span_singleton_self _)⟩, rfl⟩⟩
          map_add' := fun x y ↦ Subtype.ext (by
            simp only [Submodule.mkQ_apply]
            congr 1; apply Subtype.ext; change X v * (x.val + y.val) =
                X v * x.val + X v * y.val; ring)
          map_smul' := fun r x ↦ Subtype.ext (by
            simp only [Submodule.mkQ_apply, RingHom.id_apply]
            congr 1; apply Subtype.ext; change X v * (r * x.val) = r * (X v * x.val); ring) }
      let eU : M_col ≃ₗ[S] U :=
        (Submodule.quotEquivOfEq Jcol_sub (LinearMap.ker eU_hom) (by
          ext ⟨x, hx⟩
          rw [Submodule.mem_comap, LinearMap.mem_ker, Subtype.ext_iff, ZeroMemClass.coe_zero]
          change x ∈ J_col ↔ Jsub.mkQ ⟨X v * x, _⟩ = 0
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          change x ∈ J.colon {X v} ↔ X v * x ∈ J
          rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm])).trans
            (eU_hom.quotKerEquivOfSurjective (by
              rintro ⟨z, ⟨⟨a, haI⟩, ⟨_, haX⟩, rfl⟩⟩
              obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton'.mp haX
              refine ⟨⟨x, Submodule.mem_colon_singleton.mpr haI⟩, Subtype.ext ?_⟩
              exact congrArg Jsub.mkQ (Subtype.ext (mul_comm (X v) x))))
      have hreg_Xv : IsSMulRegular M_col (X v : S) := by
        rw [isSMulRegular_iff_right_eq_zero_of_smul]
        intro y hy
        induction y using Submodule.Quotient.induction_on with | H x =>
        change Jcol_sub.mkQ ⟨X v * x.val, I_col.mul_mem_left _ x.property⟩ = 0 at hy
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hy
        change X v * x.val ∈ J_col at hy
        rw [Submodule.Quotient.mk_eq_zero]
        change x.val ∈ J_col
        rw [hJ_col_sq.isMonomialIdeal.mem_iff] at hy ⊢
        intro α hα
        have hmul_mem : monomial (Finsupp.single v 1 + α) (1 : K) ∈ J_col := by
          exact hy (Finsupp.single v 1 + α) (by
            rw [mem_support_iff]
            have hc : (X v * x.val).coeff (Finsupp.single v 1 + α) = x.val.coeff α := by
              rw [X, coeff_monomial_mul]; simp
            rw [hc]; exact mem_support_iff.mp hα)
        rw [hJ_col_sq.monomial_one_mem_iff_squarefreeMonomial_mem] at hmul_mem ⊢
        rw [Submodule.mem_colon_singleton, smul_eq_mul, X,
          squarefreeMonomial_eq_monomial_finsetExp, monomial_mul_monomial, one_mul,
          hJ.monomial_one_mem_iff_squarefreeMonomial_mem] at hmul_mem ⊢
        have hsupp_eq :
            (finsetExp (Finsupp.single v 1 + α).support + Finsupp.single v 1).support =
              (finsetExp α.support + Finsupp.single v 1).support := by
          ext u
          simp only [Finsupp.mem_support_iff, add_apply, Finsupp.single_apply,
            finsetExp_apply]
          by_cases huv : u = v <;> by_cases hu : α u = 0 <;> simp [huv, hu]
        rwa [← hsupp_eq]
      let φ_col : M_col →+ M_col' :=
        QuotientAddGroup.lift Jcol_sub.toAddSubgroup
          ((Jcol'_sub.mkQ.toAddMonoidHom).comp
            { toFun := fun x ↦ ⟨evNeSub v x.val,
                eval_ne_mem_comap_monomial hI_col_sq.isMonomialIdeal v x.val x.property⟩
              map_zero' := Subtype.ext (map_zero (evNeSub v))
              map_add' := fun x y ↦ Subtype.ext ((evNeSub v).map_add x.val y.val) })
          fun x hx ↦ by
            rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply]
            change Jcol'_sub.mkQ ⟨evNeSub v x.val, _⟩ = 0
            rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
            exact eval_ne_mem_comap_monomial hJ_col_sq.isMonomialIdeal v x.val hx
      have hker_col :
          AddMonoidHom.ker φ_col = ((X v : S) • (⊤ : Submodule S M_col)).toAddSubgroup := by
        ext z
        induction z using Submodule.Quotient.induction_on with | H x =>
        rw [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup,
          Submodule.mem_smul_pointwise_iff_exists]
        change Jcol'_sub.mkQ ⟨evNeSub v x.val, _⟩ = 0 ↔ _
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        change evNeSub v x.val ∈ J_col' ↔ _
        refine ⟨fun hmem ↦ ?_, ?_⟩
        · have hι_mem : ι (evNeSub v x.val) ∈ J_col := hmem
          have hsub_ker : x.val - ι (evNeSub v x.val) ∈ RingHom.ker (evNeSub (R := K) v) := by
            rw [RingHom.mem_ker, map_sub]
            have hcomp := RingHom.congr_fun (evNeSub_comp_rename (R := K) v) (evNeSub v x.val)
            simp only [RingHom.comp_apply, RingHom.id_apply] at hcomp
            change evNeSub v x.val - evNeSub v (ι (evNeSub v x.val)) = 0
            rw [hcomp, sub_self]
          rw [ker_evNeSub, Ideal.mem_span_singleton] at hsub_ker
          obtain ⟨r, hr⟩ := hsub_ker
          have hr_Icol : r ∈ I_col := by
            have hmem_sub : x.val - ι (evNeSub v x.val) ∈ I_col :=
              I_col.sub_mem x.property (hcol_le hι_mem)
            rw [hr] at hmem_sub
            rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm (X v) r] at hmem_sub
            rw [Submodule.mem_colon_singleton, smul_eq_mul]
            rw [hI.isMonomialIdeal.mem_iff] at hmem_sub ⊢
            intro α hα
            have hv_supp : v ∈ α.support := by
              by_contra hv0
              rw [Finsupp.mem_support_iff, not_not] at hv0
              have hc : (r * X v : MvPolynomial V K).coeff α = 0 := by
                rw [r.as_sum, Finset.sum_mul, coeff_sum, Finset.sum_eq_zero]
                intro β _
                rw [X, monomial_mul_monomial, coeff_monomial]
                split_ifs with hβ
                · exfalso
                  have hgv := congrArg (fun g : V →₀ ℕ ↦ g v) hβ
                  simp [hv0] at hgv
                · rfl
              exact mem_support_iff.mp hα hc
            have hsupp : α + Finsupp.single v 1 ∈ (r * X v * X v : MvPolynomial V K).support := by
              rw [mem_support_iff]
              have hc : (r * X v * X v : MvPolynomial V K).coeff (α + Finsupp.single v 1) =
                  (r * X v : MvPolynomial V K).coeff α := by
                rw [add_comm α, mul_comm (r * X v) (X v),
                  show (X v : S) = monomial (Finsupp.single v 1) 1 from rfl,
                  coeff_monomial_mul, one_mul]
              rw [hc]
              exact mem_support_iff.mp hα
            have hmul_mem := hmem_sub _ hsupp
            rw [hI.monomial_one_mem_iff_squarefreeMonomial_mem] at hmul_mem ⊢
            have hsupp_eq : (α + Finsupp.single v 1).support = α.support := by
              ext u
              simp only [Finsupp.mem_support_iff, add_apply, Finsupp.single_apply]
              by_cases huv : u = v
              · subst huv
                simp [Finsupp.mem_support_iff.mp hv_supp]
              · simp [huv]
            rwa [← hsupp_eq]
          refine ⟨Submodule.Quotient.mk ⟨r, hr_Icol⟩, trivial, ?_⟩
          change Jcol_sub.mkQ ⟨X v * r, I_col.mul_mem_left _ hr_Icol⟩ = Jcol_sub.mkQ x
          rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
          change X v * r - x.val ∈ J_col
          have heq : X v * r - x.val = - (ι (evNeSub v x.val)) := by
            rw [← hr]; ring
          rw [heq]; exact J_col.neg_mem hι_mem
        · rintro ⟨y, _, hy⟩
          induction y using Submodule.Quotient.induction_on with | H r =>
          change Jcol_sub.mkQ ⟨X v * r.val, _⟩ = Jcol_sub.mkQ x at hy
          rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at hy
          change X v * r.val - x.val ∈ J_col at hy
          have hev := eval_ne_mem_comap_monomial hJ_col_sq.isMonomialIdeal v _ hy
          rw [map_sub, map_mul, evNeSub_X_self, zero_mul, zero_sub, Ideal.mem_comap] at hev
          change ι (-evNeSub v x.val) ∈ J_col at hev
          rw [map_neg] at hev
          exact (Ideal.neg_mem_iff J_col).mp hev
      have hsurj_col : Function.Surjective φ_col := by
        intro y
        induction y using Submodule.Quotient.induction_on with | H b =>
        refine ⟨Submodule.Quotient.mk ⟨ι b.val, b.property⟩, ?_⟩
        change (Submodule.Quotient.mk ⟨evNeSub v (ι b.val), _⟩ : M_col') = Submodule.Quotient.mk b
        congr 1
        apply Subtype.ext
        exact RingHom.congr_fun (evNeSub_comp_rename (R := K) v) b.val
      let e_col : QuotSMulTop (X v : S) M_col ≃+ M_col' :=
        (QuotientAddGroup.quotientAddEquivOfEq hker_col.symm).trans
          (QuotientAddGroup.quotientKerEquivOfSurjective φ_col hsurj_col)
      have hdepth_U : ((d' + 1 : ℕ) : ℕ∞) ≤ 𝔪.depth (ModuleCat.of S U) := by
        rw [← Ideal.depth_eq_of_linearEquiv 𝔪 eU]
        have hXv_mem : (X v : S) ∈ 𝔪 := Ideal.subset_span (Set.mem_range_self v)
        rw [← 𝔪.depth_quotSMulTop_succ_eq_depth (ModuleCat.of S M_col) hXv_mem hreg_Xv]
        have h_col_eq : 𝔪.depth (ModuleCat.of S (QuotSMulTop (X v : S) M_col)) =
            𝔪'.depth (ModuleCat.of S' M_col') := by
          refine depth_map_ringHom_eq (evNeSub (R := K) v) 𝔪 𝔪' (map_idealOfVars_evNeSub v) e_col
            fun r z ↦ ?_
          induction z using Submodule.Quotient.induction_on with | H y =>
          induction y using Submodule.Quotient.induction_on with | H x =>
          change e_col (Submodule.Quotient.mk (Submodule.Quotient.mk ⟨r * x.val, _⟩)) =
            evNeSub v r • e_col (Submodule.Quotient.mk (Submodule.Quotient.mk x))
          change (Submodule.Quotient.mk ⟨evNeSub v (r * x.val), _⟩ : M_col') =
            Submodule.Quotient.mk ⟨evNeSub v r * evNeSub v x.val, _⟩
          congr 1
          exact Subtype.ext ((evNeSub v).map_mul r x.val)
        rw [h_col_eq, Nat.cast_succ]
        gcongr
        refine ih V' hcard' d' hI_col'_sq hJ_col'_sq hcol'_le fun B hBI hBJ ↦ ?_
        have hvB : v ∉ B.map emb := fun hmem ↦ by
          obtain ⟨⟨_, hu⟩, _, hwu⟩ := Finset.mem_map.mp hmem; exact hu hwu
        have hins_I : squarefreeMonomial K (insert v (B.map emb)) ∈ I := by
          rw [Ideal.mem_comap] at hBI
          dsimp only [ι] at hBI
          rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_emb_squarefreeMonomial] at hBI
          rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm] at hBI
          rwa [squarefreeMonomial_insert (R := K) hvB]
        have hins_J : squarefreeMonomial K (insert v (B.map emb)) ∉ J := fun hmem ↦ hBJ <| by
          rw [Ideal.mem_comap]
          dsimp only [ι]
          rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_emb_squarefreeMonomial,
            Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]
          rwa [← squarefreeMonomial_insert (R := K) hvB]
        have hle := hd _ hins_I hins_J
        rw [Finset.card_insert_of_notMem hvB, Finset.card_map] at hle
        omega
      let I₀ : Ideal S' := I.comap ι
      let J₀ : Ideal S' := J.comap ι
      have hIJ₀ : J₀ ≤ I₀ := fun x hx ↦ hJI hx
      have hI₀_sq : IsSquarefreeMonomialIdeal I₀ :=
        isSquarefreeMonomialIdeal_comap_rename_ne hI v
      have hJ₀_sq : IsSquarefreeMonomialIdeal J₀ :=
        isSquarefreeMonomialIdeal_comap_rename_ne hJ v
      let J₀_sub : Submodule S' I₀ := Submodule.comap I₀.subtype (J₀ : Submodule S' S')
      let M₀ := I₀ ⧸ J₀_sub
      let φ₀ : M →+ M₀ :=
        QuotientAddGroup.lift Jsub.toAddSubgroup
          ((J₀_sub.mkQ.toAddMonoidHom).comp
            { toFun := fun x ↦
                ⟨evNeSub v x.val, eval_ne_mem_comap_monomial hI.isMonomialIdeal v x.val x.property⟩
              map_zero' := Subtype.ext (map_zero (evNeSub v))
              map_add' := fun x y ↦ Subtype.ext ((evNeSub v).map_add x.val y.val) })
          fun x hx ↦ by
            rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply]
            change J₀_sub.mkQ ⟨evNeSub v x.val, _⟩ = 0
            rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
            exact eval_ne_mem_comap_monomial hJ.isMonomialIdeal v x.val hx
      have hker₀ : AddMonoidHom.ker φ₀ = U.toAddSubgroup := by
        ext z
        induction z using Submodule.Quotient.induction_on with | H x =>
        rw [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup]
        change J₀_sub.mkQ ⟨evNeSub v x.val, _⟩ = 0 ↔ _
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        change evNeSub v x.val ∈ J₀ ↔ _
        refine ⟨fun hmem ↦ ?_, ?_⟩
        · have hι_mem : ι (evNeSub v x.val) ∈ J := hmem
          have hsub_ker : x.val - ι (evNeSub v x.val) ∈ RingHom.ker (evNeSub (R := K) v) := by
            rw [RingHom.mem_ker, map_sub]
            have hcomp := RingHom.congr_fun (evNeSub_comp_rename (R := K) v) (evNeSub v x.val)
            simp only [RingHom.comp_apply, RingHom.id_apply] at hcomp
            change evNeSub v x.val - evNeSub v (ι (evNeSub v x.val)) = 0
            rw [hcomp, sub_self]
          rw [ker_evNeSub] at hsub_ker
          refine ⟨⟨x.val - ι (evNeSub v x.val), I.sub_mem x.property (hJI hι_mem)⟩,
            ⟨I.sub_mem x.property (hJI hι_mem), hsub_ker⟩, ?_⟩
          rw [Submodule.mkQ_apply, Submodule.Quotient.eq]
          change (x.val - ι (evNeSub v x.val)) - x.val ∈ J
          have heq : (x.val - ι (evNeSub v x.val)) - x.val = - ι (evNeSub v x.val) := by ring
          rw [heq]; exact J.neg_mem hι_mem
        · rintro ⟨⟨a, haI⟩, ⟨_, haX⟩, ha_eq⟩
          rw [Submodule.mkQ_apply, Submodule.Quotient.eq] at ha_eq
          change a - x.val ∈ J at ha_eq
          have hev := eval_ne_mem_comap_monomial hJ.isMonomialIdeal v _ ha_eq
          rw [map_sub, RingHom.mem_ker.mp (ker_evNeSub (R := K) v ▸ haX), zero_sub,
            Ideal.mem_comap, map_neg] at hev
          exact (Ideal.neg_mem_iff J).mp hev
      have hsurj₀ : Function.Surjective φ₀ := by
        intro y
        induction y using Submodule.Quotient.induction_on with | H b =>
        refine ⟨Submodule.Quotient.mk ⟨ι b.val, b.property⟩, ?_⟩
        change (Submodule.Quotient.mk ⟨evNeSub v (ι b.val), _⟩ : M₀) = Submodule.Quotient.mk b
        congr 1; apply Subtype.ext
        exact RingHom.congr_fun (evNeSub_comp_rename (R := K) v) b.val
      let e₀ : (M ⧸ U) ≃+ M₀ :=
        (QuotientAddGroup.quotientAddEquivOfEq hker₀.symm).trans
          (QuotientAddGroup.quotientKerEquivOfSurjective φ₀ hsurj₀)
      have hdepth_QU : ((d' + 1 : ℕ) : ℕ∞) ≤ 𝔪.depth (ModuleCat.of S (M ⧸ U)) := by
        have h_eq : 𝔪.depth (ModuleCat.of S (M ⧸ U)) = 𝔪'.depth (ModuleCat.of S' M₀) := by
          refine depth_map_ringHom_eq (evNeSub (R := K) v) 𝔪 𝔪' (map_idealOfVars_evNeSub v) e₀
            fun r z ↦ ?_
          induction z using Submodule.Quotient.induction_on with | H y =>
          induction y using Submodule.Quotient.induction_on with | H x =>
          change e₀ (Submodule.Quotient.mk (Submodule.Quotient.mk ⟨r * x.val, _⟩)) =
            evNeSub v r • e₀ (Submodule.Quotient.mk (Submodule.Quotient.mk x))
          change (Submodule.Quotient.mk ⟨evNeSub v (r * x.val), _⟩ : M₀) =
            Submodule.Quotient.mk ⟨evNeSub v r * evNeSub v x.val, _⟩
          congr 1; exact Subtype.ext ((evNeSub v).map_mul r x.val)
        rw [h_eq]
        refine ih V' hcard' (d' + 1) hI₀_sq hJ₀_sq hIJ₀ fun B hBI hBJ ↦ ?_
        rw [Ideal.mem_comap] at hBI hBJ
        dsimp only [ι] at hBI hBJ
        rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_emb_squarefreeMonomial] at hBI hBJ
        have hle := hd (B.map emb) hBI hBJ
        rwa [Finset.card_map] at hle
      exact (le_inf hdepth_U hdepth_QU).trans
        (Ideal.depth_min_fst_trd_le_snd_of_exact 𝔪 U.subtype U.mkQ (LinearMap.exact_subtype_mkQ U)
          Subtype.val_injective (Submodule.mkQ_surjective U))

end DegreeLowerBound

/-! ### 2. Maximal-squarefree depth upper bound (`[PZ, Lemma 1.5]`) -/

section MaximalSquarefreeUpperBound

/-- **Annihilator of an inclusion-maximal squarefree monomial in `I / (I ⊓ J)`**: over a field `K`,
if `I` is an ideal and `J` is a squarefree monomial ideal of `MvPolynomial V K` and `u : Finset V`
satisfies `x^u ∈ I \ J` with `x^(u ∪ {v}) ∈ J` for every `v ∉ u`, then the annihilator of
`overline{x^u} ∈ I / (I ⊓ J)` equals the monomial prime ideal `coordVarIdeal K {v : V | v ∉ u}`. -/
theorem annihilator_mk_squarefreeMonomial_eq_coordVarIdeal {K : Type u} {V : Type v} [Field K]
    [DecidableEq V] {I J : Ideal (MvPolynomial V K)} (hJ : IsSquarefreeMonomialIdeal J)
    {u : Finset V} (huI : squarefreeMonomial K u ∈ I) (huJ : squarefreeMonomial K u ∉ J)
    (hmax : ∀ v : V, v ∉ u → squarefreeMonomial K (insert v u) ∈ J) :
    let S := MvPolynomial V K
    let Jsub : Submodule S I := Submodule.comap I.subtype (J : Submodule S S)
    let y : I ⧸ Jsub := Submodule.Quotient.mk ⟨squarefreeMonomial K u, huI⟩
    LinearMap.ker (LinearMap.toSpanSingleton S (I ⧸ Jsub) y) =
      coordVarIdeal K {v : V | v ∉ u} := by
  classical
  intro S Jsub y
  refine le_antisymm ?_ ?_
  · intro f hf
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply] at hf
    have hmulJ : f * squarefreeMonomial K u ∈ J := by
      change Submodule.Quotient.mk ⟨f * squarefreeMonomial K u, I.mul_mem_left f huI⟩ =
        (0 : I ⧸ Jsub) at hf
      rwa [Submodule.Quotient.mk_eq_zero] at hf
    rw [f.as_sum, coordVarIdeal_def]
    refine Ideal.sum_mem _ fun α hα ↦ ?_
    have hc_ne : f.coeff α ≠ 0 := mem_support_iff.mp hα
    have hcoeff : (f * squarefreeMonomial K u).coeff (α + finsetExp u) = f.coeff α := by
      rw [squarefreeMonomial_eq_monomial_finsetExp, mul_comm, add_comm α, coeff_monomial_mul]; simp
    have hsupp : α + finsetExp u ∈ (f * squarefreeMonomial K u).support := by
      rw [mem_support_iff, hcoeff]; exact hc_ne
    have hmonJ := hJ.isMonomialIdeal.mem_iff.mp hmulJ _ hsupp
    rw [hJ.monomial_one_mem_iff_squarefreeMonomial_mem] at hmonJ
    have hex : ∃ w ∈ α.support, w ∉ u := by
      by_contra! hsub
      have hsupp_eq : (α + finsetExp u).support = u := by
        ext w
        simp only [Finsupp.mem_support_iff, add_apply, finsetExp_apply]
        by_cases hwu : w ∈ u
        · simp [hwu]
        · have hw0 : α w = 0 := by
            by_contra hne
            exact hwu (hsub w (Finsupp.mem_support_iff.mpr hne))
          simp [hwu, hw0]
      rw [hsupp_eq] at hmonJ
      exact huJ hmonJ
    obtain ⟨w, hwα, hwu⟩ := hex
    have hw_pos : 1 ≤ α w := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hwα)
    obtain ⟨δ, hδ⟩ := exists_add_of_le (Finsupp.single_le_iff.mpr hw_pos)
    have hfac : monomial α (f.coeff α) =
        C (f.coeff α) * monomial δ 1 * X w := by
      rw [X, C_mul_monomial, mul_one, monomial_mul_monomial, mul_one, add_comm δ, ← hδ]
    rw [hfac]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨w, hwu, rfl⟩)
  · rw [coordVarIdeal_def, Ideal.span_le]
    rintro _ ⟨w, hwu, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
    change Submodule.Quotient.mk ⟨X w * squarefreeMonomial K u, I.mul_mem_left _ huI⟩ =
      (0 : I ⧸ Jsub)
    rw [Submodule.Quotient.mk_eq_zero]
    change X w * squarefreeMonomial K u ∈ J
    rw [← squarefreeMonomial_insert (R := K) hwu]
    exact hmax w hwu

/-- **Maximal-squarefree depth upper bound (`[PZ, Lemma 1.5]`)**: if `u : Finset V` satisfies
`x^u ∈ I \ J` and `squarefreeMonomial K (insert v u) ∈ J` for every `v ∉ u`, then
`(idealOfVars V K).depth (ModuleCat.of S (I ⧸ J.comap I.subtype)) ≤ (u.card : ℕ∞)`. -/
theorem depth_idealOfVars_subquotient_le_of_maximal_squarefree {K : Type u} {V : Type v}
    [Field K] [Finite V] [DecidableEq V] {I J : Ideal (MvPolynomial V K)}
    (hJ : IsSquarefreeMonomialIdeal J) {u : Finset V}
    (huI : squarefreeMonomial K u ∈ I) (huJ : squarefreeMonomial K u ∉ J)
    (hmax : ∀ v : V, v ∉ u → squarefreeMonomial K (insert v u) ∈ J) :
    (idealOfVars V K).depth
        (ModuleCat.of (MvPolynomial V K)
          ((I : Submodule (MvPolynomial V K) (MvPolynomial V K)) ⧸
            Submodule.comap (I : Submodule (MvPolynomial V K) (MvPolynomial V K)).subtype
              (J : Submodule (MvPolynomial V K) (MvPolynomial V K)))) ≤
      (u.card : ℕ∞) := by
  classical
  let S := MvPolynomial V K
  let 𝔪 := idealOfVars V K
  let Jsub : Submodule S I := Submodule.comap I.subtype (J : Submodule S S)
  let M := I ⧸ Jsub
  let P : Ideal S := coordVarIdeal K {v : V | v ∉ u}
  let y : M := Submodule.Quotient.mk ⟨squarefreeMonomial K u, huI⟩
  have hP_prime : P.IsPrime := isPrime_coordVarIdeal K _
  have hann := annihilator_mk_squarefreeMonomial_eq_coordVarIdeal hJ huI huJ hmax
  have hP_ass : P ∈ associatedPrimes S M := by
    change IsAssociatedPrime P M
    rw [isAssociatedPrime_iff]
    refine ⟨hP_prime, y, ?_⟩
    ext f
    simp only [Submodule.mem_colon_singleton, Submodule.mem_bot]
    rw [show f • y = LinearMap.toSpanSingleton S M y f from rfl, ← LinearMap.mem_ker]
    exact (SetLike.ext_iff.mp hann f).symm
  have hP_le : P ≤ 𝔪 := (coordVarIdeal_mono K (Set.subset_univ _)).trans_eq (coordVarIdeal_univ K)
  let Rₘ := Localization.AtPrime 𝔪
  let Mₘ := LocalizedModule 𝔪.primeCompl M
  let Pₘ := P.map (algebraMap S Rₘ)
  have hP_under : Pₘ.comap (algebraMap S Rₘ) = P :=
    IsLocalization.under_map_of_isPrime_disjoint 𝔪.primeCompl Rₘ hP_prime
      (Set.disjoint_compl_left_iff_subset.mpr hP_le)
  have hPₘ_ass : IsAssociatedPrime Pₘ Mₘ := by
    open Module.associatedPrimes in
    exact mem_associatedPrimes_of_comap_mem_associatedPrimes_of_isLocalizedModule
      𝔪.primeCompl (LocalizedModule.mkLinearMap 𝔪.primeCompl M) Pₘ
      (hP_under ▸ hP_ass)
  have hdepth_le_loc : 𝔪.depth (ModuleCat.of S M) ≤ IsLocalRing.depth (ModuleCat.of Rₘ Mₘ) := by
    have : 𝔪.IsPrime := (isMaximal_idealOfVars V K).isPrime
    exact (Ideal.le_depth_iff_forall_prime 𝔪 (ModuleCat.of S M)).mp le_rfl 𝔪 le_rfl
  have hloc_le_dim : (IsLocalRing.depth (ModuleCat.of Rₘ Mₘ) : WithBot ℕ∞) ≤
      ringKrullDim (Rₘ ⧸ Pₘ) :=
    IsLocalRing.depth_le_ringKrullDim_quotient_of_isAssociatedPrime hPₘ_ass
  have hdim_le : ringKrullDim (Rₘ ⧸ Pₘ) ≤ ringKrullDim (S ⧸ P) := by
    change Order.krullDim (PrimeSpectrum (Rₘ ⧸ Pₘ)) ≤ Order.krullDim (PrimeSpectrum (S ⧸ P))
    let f₁ : PrimeSpectrum (Rₘ ⧸ Pₘ) → PrimeSpectrum Rₘ :=
      PrimeSpectrum.comap (Ideal.Quotient.mk Pₘ)
    let f₂ : PrimeSpectrum Rₘ → PrimeSpectrum S := PrimeSpectrum.comap (algebraMap S Rₘ)
    have hf₁ : StrictMono f₁ := RingHom.strictMono_comap_of_surjective Ideal.Quotient.mk_surjective
    have hf₂ : StrictMono f₂ := fun q₁ q₂ hlt ↦ by
      rw [← PrimeSpectrum.asIdeal_lt_asIdeal] at hlt ⊢
      change q₁.asIdeal.under S < q₂.asIdeal.under S
      exact lt_of_le_of_ne (Ideal.comap_mono hlt.le) fun heq ↦
        hlt.ne ((IsLocalization.orderEmbedding 𝔪.primeCompl Rₘ).inj' heq)
    have hP_le_f : ∀ q : PrimeSpectrum (Rₘ ⧸ Pₘ), P ≤ (f₂ (f₁ q)).asIdeal := fun q ↦ by
      rw [← hP_under]
      exact Ideal.comap_mono (by
        have h := Ideal.ker_le_comap (Ideal.Quotient.mk Pₘ) (K := q.asIdeal)
        rwa [Ideal.mk_ker] at h)
    let g : PrimeSpectrum (Rₘ ⧸ Pₘ) → PrimeSpectrum (S ⧸ P) := fun q ↦
      ⟨(f₂ (f₁ q)).asIdeal.map (Ideal.Quotient.mk P),
        Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by
          rw [Ideal.mk_ker]; exact hP_le_f q)⟩
    refine Order.krullDim_le_of_strictMono g fun q₁ q₂ hlt₀ ↦ ?_
    have hlt := hf₂ (hf₁ hlt₀)
    rw [← PrimeSpectrum.asIdeal_lt_asIdeal] at hlt ⊢
    refine lt_of_le_of_ne (Ideal.map_mono hlt.le) fun heq ↦ hlt.ne ?_
    change Ideal.map (Ideal.Quotient.mk P) (f₂ (f₁ q₁)).asIdeal =
      Ideal.map (Ideal.Quotient.mk P) (f₂ (f₁ q₂)).asIdeal at heq
    have h1 := Ideal.comap_map_of_surjective (Ideal.Quotient.mk P)
      Ideal.Quotient.mk_surjective (f₂ (f₁ q₁)).asIdeal
    have h2 := Ideal.comap_map_of_surjective (Ideal.Quotient.mk P)
      Ideal.Quotient.mk_surjective (f₂ (f₁ q₂)).asIdeal
    have hker : Ideal.comap (Ideal.Quotient.mk P) ⊥ = P := Ideal.mk_ker
    rw [hker, sup_of_le_left (hP_le_f q₁)] at h1
    rw [hker, sup_of_le_left (hP_le_f q₂)] at h2
    exact h1.symm.trans (by rw [heq]; exact h2)
  have hdim_P : ringKrullDim (S ⧸ P) = (u.card : WithBot ℕ∞) := by
    change ringKrullDim (MvPolynomial V K ⧸ coordVarIdeal K {v : V | v ∉ u}) = _
    rw [coordVarIdeal_def]
    exact MvPolynomial.ringKrullDim_quotient_span_X_compl (K := K) u
  exact WithBot.coe_le_coe.mp ((WithBot.coe_le_coe.mpr hdepth_le_loc).trans
    (hloc_le_dim.trans (hdim_le.trans (le_of_eq hdim_P))))

end MaximalSquarefreeUpperBound

/-! ### 3. Concrete `[Nontrivial]` subquotient depth witness on `ℚ[X₀, X₁, X₂]` -/

section ConcreteWitnesses

private lemma mem_ideal_X0_X1_iff (w : Finset (Fin 3)) :
    squarefreeMonomial ℚ w ∈
        Ideal.span ({X (0 : Fin 3), X (1 : Fin 3)} : Set (MvPolynomial (Fin 3) ℚ)) ↔
      (0 : Fin 3) ∈ w ∨ (1 : Fin 3) ∈ w := by
  have hI : Ideal.span ({X (0 : Fin 3), X (1 : Fin 3)} : Set (MvPolynomial (Fin 3) ℚ)) =
      Ideal.span ((fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : ℚ)) ''
        {Finsupp.single 0 1, Finsupp.single 1 1}) := by
    congr 1; ext p; simp [X]
  rw [hI, squarefreeMonomial_eq_monomial_finsetExp, mem_ideal_span_monomial_image]
  have hsupp : finsetExp w ∈ (monomial (finsetExp w) (1 : ℚ)).support := by
    rw [support_monomial, ite_eq_right one_ne_zero]; exact Finset.mem_singleton_self _
  refine ⟨fun h ↦ ?_, fun h m hm ↦ ?_⟩
  · obtain ⟨α, hα, hle⟩ := h (finsetExp w) hsupp
    rcases hα with rfl | rfl
    · left
      have h0 := hle 0
      rw [Finsupp.single_eq_same, finsetExp_apply] at h0
      by_contra hnot
      simp [hnot] at h0
    · right
      have h1 := hle 1
      rw [Finsupp.single_eq_same, finsetExp_apply] at h1
      by_contra hnot
      simp [hnot] at h1
  · rw [Finset.mem_singleton.mp (support_monomial_subset hm)]
    rcases h with h0 | h1
    · refine ⟨Finsupp.single 0 1, Set.mem_insert _ _, Finsupp.single_le_iff.mpr ?_⟩
      simp [finsetExp_apply, h0]
    · refine ⟨Finsupp.single 1 1, Set.mem_insert_of_mem _ rfl, Finsupp.single_le_iff.mpr ?_⟩
      simp [finsetExp_apply, h1]

private lemma mem_ideal_X01_X02_iff (w : Finset (Fin 3)) :
    squarefreeMonomial ℚ w ∈
        Ideal.span {squarefreeMonomial ℚ ({0, 1} : Finset (Fin 3)),
          squarefreeMonomial ℚ {0, 2}} ↔
      ({0, 1} : Finset (Fin 3)) ⊆ w ∨ ({0, 2} : Finset (Fin 3)) ⊆ w := by
  have hJ : Ideal.span {squarefreeMonomial ℚ ({0, 1} : Finset (Fin 3)),
        squarefreeMonomial ℚ {0, 2}} =
      Ideal.span ((fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : ℚ)) ''
        {finsetExp ({0, 1} : Finset (Fin 3)), finsetExp {0, 2}}) := by
    congr 1; ext p; simp [squarefreeMonomial_eq_monomial_finsetExp]
  rw [hJ, squarefreeMonomial_eq_monomial_finsetExp, mem_ideal_span_monomial_image]
  have hsupp : finsetExp w ∈ (monomial (finsetExp w) (1 : ℚ)).support := by
    rw [support_monomial, ite_eq_right one_ne_zero]; exact Finset.mem_singleton_self _
  refine ⟨fun h ↦ ?_, fun h m hm ↦ ?_⟩
  · obtain ⟨α, hα, hle⟩ := h (finsetExp w) hsupp
    rcases hα with rfl | rfl
    · left; have hs := finsetExp_le_iff.mp hle; rwa [support_finsetExp, Finset.coe_subset] at hs
    · right; have hs := finsetExp_le_iff.mp hle; rwa [support_finsetExp, Finset.coe_subset] at hs
  · rw [Finset.mem_singleton.mp (support_monomial_subset hm)]
    rcases h with h1 | h2
    · exact ⟨finsetExp ({0, 1} : Finset (Fin 3)), Set.mem_insert _ _,
        finsetExp_le_iff.mpr (by rwa [support_finsetExp, Finset.coe_subset])⟩
    · exact ⟨finsetExp ({0, 2} : Finset (Fin 3)), Set.mem_insert_of_mem _ rfl,
        finsetExp_le_iff.mpr (by rwa [support_finsetExp, Finset.coe_subset])⟩

/-- Concrete `[Nontrivial]` subquotient depth witness on `ℚ[X₀, X₁, X₂]`: for `I = (X₀, X₁)`
and `J = (X₀ * X₁, X₀ * X₂)`, every squarefree monomial in `I \ J` has degree at least `1`
(giving `1 ≤ depth`), while `{0}` is inclusion-maximal in `I \ J` with annihilator
`(X₁, X₂)` (giving `depth ≤ 1`, hence `depth = 1`). -/
theorem witness_subquotient_depth_finThree_rat :
    let S := MvPolynomial (Fin 3) ℚ
    let 𝔪 := idealOfVars (Fin 3) ℚ
    let I : Ideal S := Ideal.span {X 0, X 1}
    let J : Ideal S := Ideal.span {squarefreeMonomial ℚ {0, 1}, squarefreeMonomial ℚ {0, 2}}
    let Jsub : Submodule S I := Submodule.comap I.subtype (J : Submodule S S)
    J ≤ I ∧
      LinearMap.ker (LinearMap.toSpanSingleton S (I ⧸ Jsub)
        (Submodule.Quotient.mk ⟨squarefreeMonomial ℚ {0}, by
          rw [squarefreeMonomial_def, Finset.prod_singleton]
          exact Ideal.subset_span (Set.mem_insert _ _)⟩)) =
        coordVarIdeal ℚ {v : Fin 3 | v ∉ ({0} : Finset (Fin 3))} ∧
      𝔪.depth (ModuleCat.of S (I ⧸ Jsub)) = 1 := by
  classical
  intro S 𝔪 I J Jsub
  have hI_sq : IsSquarefreeMonomialIdeal I := by
    have hI_eq : I = Ideal.span ((squarefreeMonomial ℚ) '' {({0} : Finset (Fin 3)), {1}}) := by
      rw [Set.image_pair]
      simp [I, squarefreeMonomial_def]
      rfl
    exact hI_eq ▸ isSquarefreeMonomialIdeal_span_image _
  have hJ_sq : IsSquarefreeMonomialIdeal J := by
    have hJ_eq : J =
        Ideal.span ((squarefreeMonomial ℚ) '' {({0, 1} : Finset (Fin 3)), {0, 2}}) := by
      rw [Set.image_pair]
    exact hJ_eq ▸ isSquarefreeMonomialIdeal_span_image _
  have hJI : J ≤ I := Ideal.span_le.mpr fun p hp ↦ by
    rcases hp with rfl | rfl
    · exact ((mem_ideal_X0_X1_iff {0, 1}).mpr (Or.inl (by decide)))
    · exact ((mem_ideal_X0_X1_iff {0, 2}).mpr (Or.inl (by decide)))
  have huI : squarefreeMonomial ℚ ({0} : Finset (Fin 3)) ∈ I :=
    (mem_ideal_X0_X1_iff {0}).mpr (Or.inl (by decide))
  have huJ : squarefreeMonomial ℚ ({0} : Finset (Fin 3)) ∉ J := fun h ↦ by
    rcases (mem_ideal_X01_X02_iff {0}).mp h with hsub | hsub <;>
      have hc := Finset.card_le_card hsub <;> revert hc <;> decide
  have hmax : ∀ v : Fin 3, v ∉ ({0} : Finset (Fin 3)) →
      squarefreeMonomial ℚ (insert v {0}) ∈ J := fun v hv ↦ by
    rw [mem_ideal_X01_X02_iff]
    fin_cases v
    · simp at hv
    · exact Or.inl (by decide)
    · exact Or.inr (by decide)
  have hlow : (1 : ℕ∞) ≤ 𝔪.depth (ModuleCat.of S (I ⧸ Jsub)) :=
    depth_idealOfVars_subquotient_ge_of_squarefree_degree_ge 1 hI_sq hJ_sq hJI fun w hwI _ ↦ by
      rcases (mem_ideal_X0_X1_iff w).mp hwI with h0 | h1
      · exact Finset.card_pos.mpr ⟨0, h0⟩
      · exact Finset.card_pos.mpr ⟨1, h1⟩
  have hhigh : 𝔪.depth (ModuleCat.of S (I ⧸ Jsub)) ≤ 1 := by
    simpa using depth_idealOfVars_subquotient_le_of_maximal_squarefree hJ_sq huI huJ hmax
  exact ⟨hJI, annihilator_mk_squarefreeMonomial_eq_coordVarIdeal hJ_sq huI huJ hmax,
    le_antisymm hhigh hlow⟩

end ConcreteWitnesses

end MvPolynomial
