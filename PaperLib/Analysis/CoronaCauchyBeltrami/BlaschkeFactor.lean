module

public import PaperLib.Analysis.CoronaCauchyBeltrami.HardyBoundary

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Basic.Denumerable
import Mathlib.Basic.Countable.Defs
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.ClosedForm
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Isometry

/-!
# Blaschke Sub-Products, Harnack Comparison, and Blaschke Factorization

This module builds the Blaschke product toolkit on $H^\infty_b(B(0, 1))$ needed for Hoffman's
splitting theorem and the Guillory–Izuchi–Sarason theorem:

1. **Modulus, sub-products, and countable reindexing**: `Complex.norm_blaschkeSeqHInfty_apply`,
   `Complex.blaschkeSubProd`, `Complex.blaschkeSubProd_union_disjoint`,
   `Complex.blaschkeSubProd_finset_biUnion`, `Complex.isBlaschkeElement_blaschkeSeqHInfty`, and
   `Complex.isInterpolatingBlaschkeElement_blaschkeSeqHInfty`.
2. **Harnack comparison and log-product estimates**:
   `Complex.one_sub_pseudoHyperbolicExpr_sq_le_mul`,
   `Complex.tsum_one_sub_pseudoHyperbolicExpr_sq_le_two_mul_log`, and
   `Complex.exp_le_tprod_pseudoHyperbolicExpr_of_tsum_le`.
3. **Blaschke factorization of nonzero $H^\infty$ functions**:
   `Complex.exists_blaschke_mul_nonvanishing`, factoring any nonzero $f \in H^\infty_b(B(0, 1))$ as
   $f = B g$ with `IsBlaschkeElement B`, nowhere-vanishing $g$, $\|g\| \le \|f\|$, and inner
   preservation (`IsInnerElement f → IsInnerElement g`).
-/

@[expose] public section

open Set Metric Filter Function
open scoped ComplexConjugate Topology

namespace Complex

section BlaschkeSubProducts

private lemma norm_normalizedBlaschkeFactor_sub_one_bound {a w : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1)
    (hw : ‖w‖ < 1) :
    ‖normalizedBlaschkeFactor a w - 1‖ ≤ ((1 + ‖w‖) / (1 - ‖w‖)) * (1 - ‖a‖) := by
  have hden_pos := TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hw.le ha
  have hden_ge : 1 - ‖w‖ ≤ ‖1 - starRingEnd ℂ a * w‖ := by
    have htri := norm_sub_le (1 - starRingEnd ℂ a * w) (-(starRingEnd ℂ a * w))
    rw [show (1 - starRingEnd ℂ a * w) - (-(starRingEnd ℂ a * w)) = 1 by ring,
      norm_one, norm_neg, norm_mul, norm_conj] at htri
    linarith [mul_le_mul ha.le (le_refl ‖w‖) (norm_nonneg w) zero_le_one]
  have hapos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  have hunit : ‖starRingEnd ℂ a / (‖a‖ : ℂ)‖ = 1 := by
    rw [norm_div, norm_conj, Complex.norm_of_nonneg hapos.le, div_self hapos.ne']
  have hnum_le : ‖1 + (starRingEnd ℂ a / (‖a‖ : ℂ)) * w‖ ≤ 1 + ‖w‖ :=
    (norm_add_le 1 _).trans (by rw [norm_one, norm_mul, hunit, one_mul])
  have ha_nn : 0 ≤ 1 - ‖a‖ := sub_nonneg.mpr ha.le
  rw [norm_sub_rev, one_sub_normalizedBlaschkeFactor ha0 (norm_ne_zero_iff.mp hden_pos.ne'),
    norm_div, norm_mul, Complex.norm_of_nonneg ha_nn, div_le_iff₀ hden_pos]
  calc (1 - ‖a‖) * ‖1 + (starRingEnd ℂ a / (‖a‖ : ℂ)) * w‖
      ≤ (1 - ‖a‖) * (1 + ‖w‖) := mul_le_mul_of_nonneg_left hnum_le ha_nn
    _ = (((1 + ‖w‖) / (1 - ‖w‖)) * (1 - ‖a‖)) * (1 - ‖w‖) := by
        field_simp [(sub_pos.mpr hw).ne']
    _ ≤ (((1 + ‖w‖) / (1 - ‖w‖)) * (1 - ‖a‖)) * ‖1 - starRingEnd ℂ a * w‖ :=
        mul_le_mul_of_nonneg_left hden_ge
          (mul_nonneg (div_nonneg (by linarith [norm_nonneg w]) (sub_nonneg.mpr hw.le)) ha_nn)

lemma multipliable_normalizedBlaschkeFactor {ι : Type*} {z : ι → ℂ} (hz : IsBlaschkeSeq z)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    Multipliable (fun k : ι ↦ normalizedBlaschkeFactor (z k) w) := by
  have hsum : Summable (fun k : ι ↦ ‖normalizedBlaschkeFactor (z k) w - 1‖) := by
    refine (hz.2.mul_left ((1 + ‖w‖) / (1 - ‖w‖))).of_norm_bounded_eventually ?_
    filter_upwards [hz.2.tendsto_cofinite_zero.eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with k hk
    have hk0 : z k ≠ 0 := fun h0 ↦ by rw [h0, norm_zero, sub_zero] at hk; linarith
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact norm_normalizedBlaschkeFactor_sub_one_bound hk0
      (mem_ball_zero_iff.mp (hz.1 k)) (mem_ball_zero_iff.mp hw)
  simpa using multipliable_one_add_of_summable hsum

lemma multipliable_pseudoHyperbolicExpr {ι : Type*} {z : ι → ℂ} (hz : IsBlaschkeSeq z)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    Multipliable (fun k : ι ↦ TauCeti.pseudoHyperbolicExpr w (z k)) := by
  have hm := multipliable_normalizedBlaschkeFactor hz hw
  have hnorm : HasProd (fun k : ι ↦ ‖normalizedBlaschkeFactor (z k) w‖)
      ‖∏' k : ι, normalizedBlaschkeFactor (z k) w‖ := by
    refine (continuous_norm.continuousAt.tendsto.comp hm.hasProd).congr fun s ↦ ?_
    exact norm_prod s (fun k ↦ normalizedBlaschkeFactor (z k) w)
  simpa only [norm_normalizedBlaschkeFactor_eq_pseudoHyperbolicExpr] using hnorm.multipliable

lemma norm_blaschkeSeqMap_eq_tprod {ι : Type*} (u : Circle) {z : ι → ℂ} (hz : IsBlaschkeSeq z)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ‖blaschkeSeqMap u z w‖ = ∏' k : ι, TauCeti.pseudoHyperbolicExpr w (z k) := by
  rw [blaschkeSeqMap_def, norm_mul, Circle.norm_coe, one_mul]
  have hm := multipliable_normalizedBlaschkeFactor hz hw
  have hnorm : HasProd (fun k : ι ↦ TauCeti.pseudoHyperbolicExpr w (z k))
      ‖∏' k : ι, normalizedBlaschkeFactor (z k) w‖ := by
    refine (continuous_norm.continuousAt.tendsto.comp hm.hasProd).congr fun s ↦ ?_
    change ‖∏ k ∈ s, normalizedBlaschkeFactor (z k) w‖ =
      ∏ k ∈ s, TauCeti.pseudoHyperbolicExpr w (z k)
    simpa only [norm_normalizedBlaschkeFactor_eq_pseudoHyperbolicExpr] using
      norm_prod s (fun k ↦ normalizedBlaschkeFactor (z k) w)
  exact hnorm.tprod_eq.symm

lemma norm_blaschkeSeqHInfty_apply {ι : Type*} (u : Circle) {z : ι → ℂ} (hz : IsBlaschkeSeq z)
    (w : ball (0 : ℂ) 1) :
    ‖(blaschkeSeqHInfty u hz).val w‖ = ∏' k : ι, TauCeti.pseudoHyperbolicExpr w.val (z k) :=
  norm_blaschkeSeqMap_eq_tprod u hz w.property

lemma IsBlaschkeSeq.comp_equiv {ι ι' : Type*} {z : ι → ℂ} (hz : IsBlaschkeSeq z) (e : ι' ≃ ι) :
    IsBlaschkeSeq (z ∘ e) :=
  ⟨fun k ↦ hz.1 (e k), (e.summable_iff (f := fun k ↦ 1 - ‖z k‖)).mpr hz.2⟩

lemma IsUniformlySeparatedSeq.comp_equiv {ι ι' : Type*} {z : ι → ℂ}
    (hz : IsUniformlySeparatedSeq z) (e : ι' ≃ ι) :
    IsUniformlySeparatedSeq (z ∘ e) := by
  rcases hz with ⟨hball, δ, hδ, hsep⟩
  refine ⟨fun k ↦ hball (e k), δ, hδ, fun k ↦ ?_⟩
  let e' : {j : ι' // j ≠ k} ≃ {j : ι // j ≠ e k} :=
    { toFun := fun j ↦ ⟨e j.val, fun h ↦ j.property (e.injective h)⟩
      invFun := fun j ↦ ⟨e.symm j.val, fun h ↦ j.property (e.symm_apply_eq.mp h)⟩
      left_inv := fun j ↦ Subtype.ext (e.symm_apply_apply j.val)
      right_inv := fun j ↦ Subtype.ext (e.apply_symm_apply j.val) }
  obtain ⟨hm, hge⟩ := hsep (e k)
  refine ⟨(e'.multipliable_iff (f := fun j : {j : ι // j ≠ e k} ↦
    TauCeti.pseudoHyperbolicExpr (z j.val) (z (e k)))).mpr hm, ?_⟩
  have heq : (∏' j : {j : ι' // j ≠ k}, TauCeti.pseudoHyperbolicExpr ((z ∘ e) j.val) ((z ∘ e) k)) =
      ∏' j : {j : ι // j ≠ e k}, TauCeti.pseudoHyperbolicExpr (z j.val) (z (e k)) :=
    e'.tprod_eq (fun j : {j : ι // j ≠ e k} ↦ TauCeti.pseudoHyperbolicExpr (z j.val) (z (e k)))
  rw [heq]; exact hge

lemma IsBlaschkeSeq.subtype {ι : Type*} {z : ι → ℂ} (hz : IsBlaschkeSeq z) (S : Set ι) :
    IsBlaschkeSeq (fun j : S ↦ z j.val) :=
  ⟨fun j ↦ hz.1 j.val, hz.2.subtype (· ∈ S)⟩

lemma blaschkeSeqHInfty_comp_equiv {ι ι' : Type*} (u : Circle) {z : ι → ℂ}
    (hz : IsBlaschkeSeq z) (e : ι' ≃ ι) :
    blaschkeSeqHInfty u (hz.comp_equiv e) = blaschkeSeqHInfty u hz := by
  apply Subtype.ext; ext w
  simp only [coe_blaschkeSeqHInfty_apply, blaschkeSeqMap_def, Function.comp_apply]
  congr 1
  exact e.tprod_eq (fun k ↦ normalizedBlaschkeFactor (z k) w.val)

private noncomputable def factorPhase (a : ℂ) : Circle :=
  if ha0 : a = 0 then 1
  else ⟨-(starRingEnd ℂ a / (‖a‖ : ℂ)),
    mem_sphere_zero_iff_norm.mpr (by
      have hapos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
      rw [norm_neg, norm_div, norm_conj, Complex.norm_of_nonneg hapos.le, div_self hapos.ne'])⟩

private lemma normalizedBlaschkeFactor_eq_phase_mul_blaschkeFactor (a z : ℂ) :
    normalizedBlaschkeFactor a z = (factorPhase a : ℂ) * blaschkeFactor a z := by
  by_cases ha0 : a = 0
  · simp [normalizedBlaschkeFactor_def, factorPhase, ha0, blaschkeFactor_def]
  · simp only [normalizedBlaschkeFactor_def, factorPhase, ha0, ↓reduceIte, ↓reduceDIte,
      blaschkeFactor_def]
    ring

lemma blaschkeSeqHInfty_eq_finiteBlaschkeHInfty {ι : Type*} [Fintype ι] (u : Circle)
    {z : ι → ℂ} (hz : IsBlaschkeSeq z) :
    ∃ (u' : Circle) (hA : ∀ a ∈ (Finset.univ.val.map z), ‖a‖ < 1),
      blaschkeSeqHInfty u hz = finiteBlaschkeHInfty u' hA := by
  let u' : Circle := u * ∏ k : ι, factorPhase (z k)
  have hA : ∀ a ∈ (Finset.univ.val.map z), ‖a‖ < 1 := by
    intro a ha
    rcases Multiset.mem_map.mp ha with ⟨k, _, rfl⟩
    exact mem_ball_zero_iff.mp (hz.1 k)
  refine ⟨u', hA, ?_⟩
  apply Subtype.ext; ext w
  simp only [coe_blaschkeSeqHInfty_apply, blaschkeSeqMap_def, coe_finiteBlaschkeHInfty_apply,
    blaschkeProduct_def, tprod_fintype, u', Circle.coe_mul]
  have hcoe_prod : ((∏ k : ι, factorPhase (z k) : Circle) : ℂ) =
      ∏ k : ι, (factorPhase (z k) : ℂ) :=
    map_prod (Submonoid.subtype (Submonoid.unitSphere ℂ)) _ Finset.univ
  have hprod : ∏ k : ι, normalizedBlaschkeFactor (z k) w.val =
      (∏ k : ι, (factorPhase (z k) : ℂ)) * ∏ k : ι, blaschkeFactor (z k) w.val := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ ↦ normalizedBlaschkeFactor_eq_phase_mul_blaschkeFactor _ _
  have hmap : ((Finset.univ.val.map z).map fun a ↦ blaschkeFactor a w.val).prod =
      ∏ k : ι, blaschkeFactor (z k) w.val := by
    rw [Multiset.map_map]; rfl
  rw [hcoe_prod, hprod, hmap]; ring

lemma isBlaschkeElement_blaschkeSeqHInfty {ι : Type*} [Countable ι] (u : Circle)
    {z : ι → ℂ} (hz : IsBlaschkeSeq z) :
    IsBlaschkeElement (blaschkeSeqHInfty u hz) := by
  by_cases hfin : Finite ι
  · cases nonempty_fintype ι
    obtain ⟨u', hA, heq⟩ := blaschkeSeqHInfty_eq_finiteBlaschkeHInfty u hz
    exact Or.inl ⟨u', Finset.univ.val.map z, hA, heq⟩
  · obtain ⟨e⟩ : Nonempty (ι ≃ ℕ) :=
      @nonempty_equiv_of_countable ι ℕ _
        (not_finite_iff_infinite.mp hfin) inferInstance inferInstance
    refine Or.inr ⟨u, z ∘ e.symm, hz.comp_equiv e.symm, ?_⟩
    exact (blaschkeSeqHInfty_comp_equiv u hz e.symm).symm

lemma IsUniformlySeparatedSeq.injective {ι : Type*} {z : ι → ℂ}
    (hz : IsUniformlySeparatedSeq z) : Function.Injective z := by
  rcases hz with ⟨_, δ, hδ, hsep⟩
  intro i j hij
  by_contra hne
  obtain ⟨_, hge⟩ := hsep j
  have h0 : TauCeti.pseudoHyperbolicExpr (z i) (z j) = 0 := by
    rw [hij, TauCeti.pseudoHyperbolicExpr_self]
  have hprod0 : (∏' k : {k : ι // k ≠ j}, TauCeti.pseudoHyperbolicExpr (z k.val) (z j)) = 0 :=
    tprod_of_exists_eq_zero ⟨⟨i, hne⟩, h0⟩
  linarith

lemma isInterpolatingBlaschkeElement_blaschkeSeqHInfty {ι : Type*} [Countable ι] (u : Circle)
    {z : ι → ℂ} (hz : IsUniformlySeparatedSeq z) :
    IsInterpolatingBlaschkeElement (blaschkeSeqHInfty u hz.isBlaschkeSeq) := by
  by_cases hfin : Finite ι
  · classical
    cases nonempty_fintype ι
    obtain ⟨u', hA, heq⟩ := blaschkeSeqHInfty_eq_finiteBlaschkeHInfty u hz.isBlaschkeSeq
    let s : Finset ℂ := Finset.univ.image z
    have hval : s.val = Finset.univ.val.map z := by
      have hinj := hz.injective
      change (Finset.univ.image z).val = Finset.univ.val.map z
      rw [Finset.image_val, Multiset.dedup_eq_self]
      exact Finset.univ.nodup.map hinj
    have hs : ∀ a ∈ s.val, ‖a‖ < 1 := fun a ha ↦ hA a (hval ▸ ha)
    refine Or.inl ⟨u', s, hs, heq.trans ?_⟩
    apply Subtype.ext; ext w
    simp [coe_finiteBlaschkeHInfty_apply, blaschkeProduct_def, hval]
  · obtain ⟨e⟩ : Nonempty (ι ≃ ℕ) :=
      @nonempty_equiv_of_countable ι ℕ _
        (not_finite_iff_infinite.mp hfin) inferInstance inferInstance
    refine Or.inr ⟨u, z ∘ e.symm, hz.comp_equiv e.symm, ?_⟩
    exact (blaschkeSeqHInfty_comp_equiv u hz.isBlaschkeSeq e.symm).symm

/-- Sub-product of a Blaschke sequence `z` restricted to an index subset `S : Set ι`. -/
noncomputable def blaschkeSubProd {ι : Type*} (u : Circle) {z : ι → ℂ}
    (hz : IsBlaschkeSeq z) (S : Set ι) : HInftyBanachAlg (ball (0 : ℂ) 1) :=
  blaschkeSeqHInfty u (hz.subtype S)

theorem blaschkeSubProd_def {ι : Type*} (u : Circle) {z : ι → ℂ} (hz : IsBlaschkeSeq z)
    (S : Set ι) :
    blaschkeSubProd u hz S = blaschkeSeqHInfty u (hz.subtype S) := rfl

@[simp]
lemma blaschkeSubProd_empty {ι : Type*} (u : Circle) {z : ι → ℂ} (hz : IsBlaschkeSeq z) :
    blaschkeSubProd u hz (∅ : Set ι) =
      algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (u : ℂ) := by
  apply Subtype.ext; ext w
  simp [blaschkeSubProd_def, coe_blaschkeSeqHInfty_apply, blaschkeSeqMap_def,
    Algebra.algebraMap_eq_smul_one]

@[simp]
lemma blaschkeSubProd_univ {ι : Type*} (u : Circle) {z : ι → ℂ} (hz : IsBlaschkeSeq z) :
    blaschkeSubProd u hz (Set.univ : Set ι) = blaschkeSeqHInfty u hz :=
  blaschkeSeqHInfty_comp_equiv u hz (Equiv.Set.univ ι)

lemma norm_blaschkeSubProd_apply {ι : Type*} (u : Circle) {z : ι → ℂ} (hz : IsBlaschkeSeq z)
    (S : Set ι) (w : ball (0 : ℂ) 1) :
    ‖(blaschkeSubProd u hz S).val w‖ =
      ∏' j : S, TauCeti.pseudoHyperbolicExpr w.val (z j.val) :=
  norm_blaschkeSeqHInfty_apply u (hz.subtype S) w

lemma blaschkeSubProd_union_disjoint {ι : Type*} (u : Circle) {z : ι → ℂ}
    (hz : IsBlaschkeSeq z) {A B : Set ι} (hd : Disjoint A B) :
    blaschkeSubProd u hz (A ∪ B) =
      blaschkeSubProd u hz A * blaschkeSubProd 1 hz B := by
  apply Subtype.ext; ext w
  change blaschkeSeqMap u (fun j : ↑(A ∪ B) ↦ z j.val) w.val =
    blaschkeSeqMap u (fun j : A ↦ z j.val) w.val * blaschkeSeqMap 1 (fun j : B ↦ z j.val) w.val
  simp only [blaschkeSeqMap_def, Circle.coe_one, one_mul]
  have hA := multipliable_normalizedBlaschkeFactor (hz.subtype A) w.property
  have hB := multipliable_normalizedBlaschkeFactor (hz.subtype B) w.property
  have hprod := Multipliable.tprod_union_of_disjoint
    (f := fun k : ι ↦ normalizedBlaschkeFactor (z k) w.val) hd hA hB
  rw [hprod]; ring

lemma blaschkeSubProd_compl {ι : Type*} (u : Circle) {z : ι → ℂ}
    (hz : IsBlaschkeSeq z) (A : Set ι) :
    blaschkeSeqHInfty u hz =
      blaschkeSubProd u hz A * blaschkeSubProd 1 hz Aᶜ := by
  rw [← blaschkeSubProd_univ u hz, ← Set.union_compl_self A]
  exact blaschkeSubProd_union_disjoint u hz disjoint_compl_right

lemma blaschkeSubProd_finset_biUnion {ι κ : Type*} (u : Circle) {z : ι → ℂ}
    (hz : IsBlaschkeSeq z) (s : Finset κ) (A : κ → Set ι)
    (hd : (s : Set κ).Pairwise (Disjoint on A)) :
    blaschkeSubProd u hz (⋃ i ∈ s, A i) =
      algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (u : ℂ) *
        ∏ i ∈ s, blaschkeSubProd 1 hz (A i) := by
  classical
  induction s using Finset.induction_on generalizing u with
  | empty =>
    simp [Algebra.algebraMap_eq_smul_one]
  | @insert a s ha ih =>
    have hds : (s : Set κ).Pairwise (Disjoint on A) := hd.mono (by simp)
    have hdisj : Disjoint (A a) (⋃ i ∈ s, A i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      refine hd (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) ?_
      intro h; exact ha (h ▸ hi)
    have hunion : (⋃ i ∈ insert a s, A i) = A a ∪ ⋃ i ∈ s, A i := by
      ext x; simp
    rw [hunion, blaschkeSubProd_union_disjoint u hz hdisj, Finset.prod_insert ha]
    have h1 : blaschkeSubProd 1 hz (⋃ i ∈ s, A i) =
        ∏ i ∈ s, blaschkeSubProd 1 hz (A i) := by
      have := ih 1 hds
      simpa using this
    rw [h1]
    have hu : blaschkeSubProd u hz (A a) =
        algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (u : ℂ) *
          blaschkeSubProd 1 hz (A a) := by
      apply Subtype.ext; ext w
      change blaschkeSeqMap u (fun j : A a ↦ z j.val) w.val =
        (u : ℂ) * blaschkeSeqMap 1 (fun j : A a ↦ z j.val) w.val
      simp [blaschkeSeqMap_def]
    rw [hu, mul_assoc]

lemma blaschkeSubProd_singleton_mul_sdiff {ι : Type*} (u : Circle) {z : ι → ℂ}
    (hz : IsBlaschkeSeq z) {S : Set ι} {k : ι} (hk : k ∈ S) :
    ∀ w : ball (0 : ℂ) 1,
      (blaschkeSubProd u hz S).val w =
        normalizedBlaschkeFactor (z k) w.val * (blaschkeSubProd u hz (S \ {k})).val w := by
  intro w
  have hS : S = (S \ {k}) ∪ {k} :=
    (Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr hk)).symm
  have hd : Disjoint (S \ {k}) {k} := disjoint_sdiff_self_left
  have hmul : blaschkeSubProd u hz S =
      blaschkeSubProd u hz (S \ {k}) * blaschkeSubProd 1 hz {k} := by
    conv_lhs => rw [hS]
    exact blaschkeSubProd_union_disjoint u hz hd
  have happ := congrArg (fun x : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ x.val w) hmul
  change (blaschkeSubProd u hz S).val w =
    (blaschkeSubProd u hz (S \ {k})).val w * (blaschkeSubProd 1 hz {k}).val w at happ
  rw [happ, mul_comm]
  congr 1
  simp [blaschkeSubProd_def, coe_blaschkeSeqHInfty_apply, blaschkeSeqMap_def]

lemma isBlaschkeElement_blaschkeSubProd {ι : Type*} [Countable ι] (u : Circle)
    {z : ι → ℂ} (hz : IsBlaschkeSeq z) (S : Set ι) :
    IsBlaschkeElement (blaschkeSubProd u hz S) :=
  isBlaschkeElement_blaschkeSeqHInfty u (hz.subtype S)

end BlaschkeSubProducts

section HarnackAndLogProduct

/-- Harnack-type multiplicative comparison for $1 - \rho_{\mathrm{ph}}(z, \cdot)^2$: if
$\rho_{\mathrm{ph}}(a, b) \le \varepsilon < 1$, then
$1 - \rho_{\mathrm{ph}}(z, b)^2 \le \frac{1+\varepsilon}{1-\varepsilon}
(1 - \rho_{\mathrm{ph}}(z, a)^2)$. -/
lemma one_sub_pseudoHyperbolicExpr_sq_le_mul {z a b : ℂ} {ε : ℝ}
    (hz : ‖z‖ < 1) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1)
    (hε1 : ε < 1) (hab : TauCeti.pseudoHyperbolicExpr a b ≤ ε) :
    1 - TauCeti.pseudoHyperbolicExpr z b ^ 2 ≤
      ((1 + ε) / (1 - ε)) * (1 - TauCeti.pseudoHyperbolicExpr z a ^ 2) := by
  let a' : ℂ := (a - z) / (1 - starRingEnd ℂ z * a)
  let b' : ℂ := (b - z) / (1 - starRingEnd ℂ z * b)
  have ha' : ‖a'‖ < 1 := mem_ball_zero_iff.mp
    (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hz (mem_ball_zero_iff.mpr ha))
  have hb' : ‖b'‖ < 1 := mem_ball_zero_iff.mp
    (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hz (mem_ball_zero_iff.mpr hb))
  have hza : TauCeti.pseudoHyperbolicExpr z a = ‖a'‖ := by
    rw [TauCeti.pseudoHyperbolicExpr_comm, TauCeti.pseudoHyperbolicExpr_def]
  have hzb : TauCeti.pseudoHyperbolicExpr z b = ‖b'‖ := by
    rw [TauCeti.pseudoHyperbolicExpr_comm, TauCeti.pseudoHyperbolicExpr_def]
  have hab' : TauCeti.pseudoHyperbolicExpr a' b' ≤ ε := by
    rwa [TauCeti.pseudoHyperbolicExpr_unitDiscMoebiusFormula_of_norm_lt_one hz
      (mem_ball_zero_iff.mpr ha) (mem_ball_zero_iff.mpr hb)]
  rw [hza, hzb]
  let u : ℂ := (b' - a') / (1 - starRingEnd ℂ a' * b')
  have hu_eq : ‖u‖ = TauCeti.pseudoHyperbolicExpr a' b' := by
    rw [TauCeti.pseudoHyperbolicExpr_comm, TauCeti.pseudoHyperbolicExpr_def]
  have hu_le : ‖u‖ ≤ ε := hu_eq.symm ▸ hab'
  have hu_lt : ‖u‖ < 1 := hu_le.trans_lt hε1
  have hb'_eq : b' = (a' + u) / (1 + starRingEnd ℂ a' * u) := by
    have hinv := TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one ha'
      (mem_ball_zero_iff.mpr hb')
    change (u - -a') / (1 - starRingEnd ℂ (-a') * u) = b' at hinv
    rw [← hinv, map_neg]; ring
  have hden_pos : 0 < ‖1 + starRingEnd ℂ a' * u‖ := by
    have htri := norm_sub_le (1 + starRingEnd ℂ a' * u) (starRingEnd ℂ a' * u)
    rw [add_sub_cancel_right, norm_one, norm_mul, norm_conj] at htri
    nlinarith [norm_nonneg a', norm_nonneg u]
  have hden_ge : 1 - ‖u‖ ≤ ‖1 + starRingEnd ℂ a' * u‖ := by
    have htri := norm_sub_le (1 + starRingEnd ℂ a' * u) (starRingEnd ℂ a' * u)
    rw [add_sub_cancel_right, norm_one, norm_mul, norm_conj] at htri
    nlinarith [mul_le_mul ha'.le (le_refl ‖u‖) (norm_nonneg u) zero_le_one]
  have hid : 1 - ‖b'‖ ^ 2 =
      ((1 - ‖a'‖ ^ 2) * (1 - ‖u‖ ^ 2)) / ‖1 + starRingEnd ℂ a' * u‖ ^ 2 := by
    rw [hb'_eq, norm_div, div_pow, one_sub_div (pow_ne_zero 2 hden_pos.ne')]
    congr 1
    have hnorm := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub (-u) a'
    have h1 : 1 - starRingEnd ℂ a' * (-u) = 1 + starRingEnd ℂ a' * u := by ring
    have h2 : (-u) - a' = -(a' + u) := by ring
    rw [h1, h2, norm_neg, norm_neg] at hnorm
    linarith
  have h1a : 0 < 1 - ‖a'‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one ha'
  have h1u : 0 < 1 - ‖u‖ := sub_pos.mpr hu_lt
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  have hfrac : (1 - ‖u‖ ^ 2) / ‖1 + starRingEnd ℂ a' * u‖ ^ 2 ≤ (1 + ε) / (1 - ε) := by
    calc (1 - ‖u‖ ^ 2) / ‖1 + starRingEnd ℂ a' * u‖ ^ 2
        ≤ (1 - ‖u‖ ^ 2) / (1 - ‖u‖) ^ 2 :=
          div_le_div_of_nonneg_left (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hu_lt).le
            (pow_pos h1u 2) (pow_le_pow_left₀ h1u.le hden_ge 2)
      _ = (1 + ‖u‖) / (1 - ‖u‖) := by field_simp [h1u.ne']; ring
      _ ≤ (1 + ε) / (1 - ε) := by rw [div_le_div_iff₀ h1u h1ε]; nlinarith
  rw [hid, mul_div_assoc, mul_comm]
  exact mul_le_mul_of_nonneg_right hfrac h1a.le

lemma summable_one_sub_pseudoHyperbolicExpr_sq {ι : Type*} {z : ι → ℂ} (hz : IsBlaschkeSeq z)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    Summable (fun k : ι ↦ 1 - TauCeti.pseudoHyperbolicExpr w (z k) ^ 2) := by
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hden_ge : 0 < (1 - ‖w‖) ^ 2 := pow_pos (sub_pos.mpr hw1) 2
  refine (hz.2.mul_left (4 / (1 - ‖w‖) ^ 2)).of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
  · have hlt := TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one hw1
      (mem_ball_zero_iff.mp (hz.1 k))
    have hnn := TauCeti.pseudoHyperbolicExpr_nonneg w (z k)
    nlinarith
  · have hzk : ‖z k‖ < 1 := mem_ball_zero_iff.mp (hz.1 k)
    rw [TauCeti.one_sub_pseudoHyperbolicExpr_sq hw1 hzk]
    have hden_lb : 1 - ‖w‖ ≤ ‖1 - starRingEnd ℂ (z k) * w‖ := by
      have htri := norm_sub_le (1 - starRingEnd ℂ (z k) * w) (-(starRingEnd ℂ (z k) * w))
      rw [show (1 - starRingEnd ℂ (z k) * w) - (-(starRingEnd ℂ (z k) * w)) = 1 by ring,
        norm_one, norm_neg, norm_mul, norm_conj] at htri
      linarith [mul_le_mul hzk.le (le_refl ‖w‖) (norm_nonneg w) zero_le_one]
    have hnum_le : (1 - ‖w‖ ^ 2) * (1 - ‖z k‖ ^ 2) ≤ 4 * (1 - ‖z k‖) := by
      have h1 : 1 - ‖w‖ ^ 2 ≤ 2 := by nlinarith [norm_nonneg w]
      have h2 : 1 - ‖z k‖ ^ 2 ≤ 2 * (1 - ‖z k‖) := by nlinarith [norm_nonneg (z k)]
      nlinarith [TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hw1,
        TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hzk]
    rw [div_mul_eq_mul_div]
    exact div_le_div₀ (by positivity) hnum_le hden_ge
      (pow_le_pow_left₀ (sub_nonneg.mpr hw1.le) hden_lb 2)

lemma tsum_one_sub_pseudoHyperbolicExpr_sq_le_two_mul_log {ι : Type*} (u : Circle)
    {z : ι → ℂ} (hz : IsBlaschkeSeq z) {w : ball (0 : ℂ) 1}
    (hne : (blaschkeSeqHInfty u hz).val w ≠ 0) :
    (∑' k : ι, (1 - TauCeti.pseudoHyperbolicExpr w.val (z k) ^ 2)) ≤
      2 * Real.log (1 / ‖(blaschkeSeqHInfty u hz).val w‖) := by
  have hsum := summable_one_sub_pseudoHyperbolicExpr_sq hz w.property
  have hnorm_pos : 0 < ‖(blaschkeSeqHInfty u hz).val w‖ := norm_pos_iff.mpr hne
  have hm := multipliable_pseudoHyperbolicExpr hz w.property
  refine hsum.tsum_le_of_sum_le fun s ↦ ?_
  have hprod_ge : ‖(blaschkeSeqHInfty u hz).val w‖ ≤
      ∏ k ∈ s, TauCeti.pseudoHyperbolicExpr w.val (z k) := by
    rw [norm_blaschkeSeqHInfty_apply]
    refine le_of_tendsto hm.hasProd ?_
    filter_upwards [Filter.eventually_ge_atTop s] with t hst
    exact Finset.prod_le_prod_of_subset_of_le_one₀ hst
      (fun k _ ↦ TauCeti.pseudoHyperbolicExpr_nonneg w.val (z k))
      (fun k _ _ ↦ (TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one
        (mem_ball_zero_iff.mp w.property) (mem_ball_zero_iff.mp (hz.1 k))).le)
  have hsq_le : ‖(blaschkeSeqHInfty u hz).val w‖ ^ 2 ≤
      Real.exp (-(∑ k ∈ s, (1 - TauCeti.pseudoHyperbolicExpr w.val (z k) ^ 2))) := by
    calc ‖(blaschkeSeqHInfty u hz).val w‖ ^ 2
        ≤ (∏ k ∈ s, TauCeti.pseudoHyperbolicExpr w.val (z k)) ^ 2 :=
          pow_le_pow_left₀ hnorm_pos.le hprod_ge 2
      _ = ∏ k ∈ s, TauCeti.pseudoHyperbolicExpr w.val (z k) ^ 2 :=
          (Finset.prod_pow s 2 _).symm
      _ ≤ ∏ k ∈ s, Real.exp (-(1 - TauCeti.pseudoHyperbolicExpr w.val (z k) ^ 2)) := by
          refine Finset.prod_le_prod₀ (fun k _ ↦ sq_nonneg _) fun k _ ↦ ?_
          linarith [Real.add_one_le_exp (-(1 - TauCeti.pseudoHyperbolicExpr w.val (z k) ^ 2))]
      _ = Real.exp (-(∑ k ∈ s, (1 - TauCeti.pseudoHyperbolicExpr w.val (z k) ^ 2))) := by
          rw [← Real.exp_sum, Finset.sum_neg_distrib]
  have hlog := Real.log_le_log (pow_pos hnorm_pos 2) hsq_le
  rw [Real.log_pow, Real.log_exp] at hlog
  rw [one_div, Real.log_inv]
  push_cast at hlog
  linarith

lemma exp_le_tprod_pseudoHyperbolicExpr_of_tsum_le {ι : Type*} {z : ι → ℂ} {w : ℂ} {r M : ℝ}
    (hw : ‖w‖ < 1) (hz : ∀ k, ‖z k‖ < 1) (hr : 0 < r)
    (hsep : ∀ k, r ≤ TauCeti.pseudoHyperbolicExpr w (z k))
    (hsum : Summable (fun k : ι ↦ 1 - TauCeti.pseudoHyperbolicExpr w (z k) ^ 2))
    (hle : (∑' k : ι, (1 - TauCeti.pseudoHyperbolicExpr w (z k) ^ 2)) ≤ M) :
    Multipliable (fun k : ι ↦ TauCeti.pseudoHyperbolicExpr w (z k)) ∧
      Real.exp (-(M / (2 * r ^ 2))) ≤ ∏' k : ι, TauCeti.pseudoHyperbolicExpr w (z k) := by
  have h_nn : ∀ k, 0 ≤ 1 - TauCeti.pseudoHyperbolicExpr w (z k) ^ 2 := fun k ↦ by
    have hlt := TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one hw (hz k)
    have hnn := TauCeti.pseudoHyperbolicExpr_nonneg w (z k)
    nlinarith
  have hsum_1sub : Summable (fun k : ι ↦ 1 - TauCeti.pseudoHyperbolicExpr w (z k)) := by
    refine hsum.of_nonneg_of_le (fun k ↦ sub_nonneg.mpr
      (TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one hw (hz k)).le) fun k ↦ ?_
    have hnn := TauCeti.pseudoHyperbolicExpr_nonneg w (z k)
    have hlt := TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one hw (hz k)
    nlinarith
  have hm : Multipliable (fun k : ι ↦ TauCeti.pseudoHyperbolicExpr w (z k)) := by
    have hnorm_sum : Summable (fun k : ι ↦ ‖TauCeti.pseudoHyperbolicExpr w (z k) - 1‖) := by
      refine hsum_1sub.congr fun k ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr
        (TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one hw (hz k)).le), neg_sub]
    simpa using multipliable_one_add_of_summable hnorm_sum
  refine ⟨hm, ?_⟩
  refine ge_of_tendsto hm.hasProd (Eventually.of_forall fun s ↦ ?_)
  have hstep : ∀ k ∈ s,
      Real.exp (-((1 - TauCeti.pseudoHyperbolicExpr w (z k) ^ 2) / (2 * r ^ 2))) ≤
        TauCeti.pseudoHyperbolicExpr w (z k) := by
    intro k _
    set t := TauCeti.pseudoHyperbolicExpr w (z k)
    have ht_pos : 0 < t := hr.trans_le (hsep k)
    have ht_sq : r ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hr.le (hsep k) 2
    have hlog_inv : Real.log (1 / t ^ 2) ≤ (1 - t ^ 2) / r ^ 2 := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos one_pos (pow_pos ht_pos 2))
      have h2 : 1 / t ^ 2 - 1 = (1 - t ^ 2) / t ^ 2 := by field_simp [ht_pos.ne']
      rw [h2] at h1
      exact h1.trans (div_le_div_of_nonneg_left (h_nn k) (pow_pos hr 2) ht_sq)
    have hlog_t : -((1 - t ^ 2) / (2 * r ^ 2)) ≤ Real.log t := by
      rw [one_div, Real.log_inv, Real.log_pow] at hlog_inv
      push_cast at hlog_inv
      have h2r : 0 < 2 * r ^ 2 := by positivity
      have h3 : -(2 * Real.log t) * r ^ 2 ≤ 1 - t ^ 2 :=
        (le_div_iff₀ (pow_pos hr 2)).mp hlog_inv
      rw [neg_le, le_div_iff₀ h2r]
      linarith
    calc Real.exp (-((1 - t ^ 2) / (2 * r ^ 2)))
        ≤ Real.exp (Real.log t) := Real.exp_le_exp.mpr hlog_t
      _ = t := Real.exp_log ht_pos
  have hsum_s : (∑ k ∈ s, (1 - TauCeti.pseudoHyperbolicExpr w (z k) ^ 2)) ≤ M :=
    (hsum.sum_le_tsum s fun k _ ↦ h_nn k).trans hle
  calc Real.exp (-(M / (2 * r ^ 2)))
      ≤ Real.exp (-((∑ k ∈ s, (1 - TauCeti.pseudoHyperbolicExpr w (z k) ^ 2)) / (2 * r ^ 2))) :=
        Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right hsum_s (by positivity)))
    _ = ∏ k ∈ s, Real.exp (-((1 - TauCeti.pseudoHyperbolicExpr w (z k) ^ 2) / (2 * r ^ 2))) := by
        rw [← Real.exp_sum]
        congr 1
        rw [Finset.sum_neg_distrib, ← Finset.sum_div]
    _ ≤ ∏ k ∈ s, TauCeti.pseudoHyperbolicExpr w (z k) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) hstep

lemma exp_le_norm_blaschkeSeqHInfty_of_tsum_le {ι : Type*} (u : Circle) {z : ι → ℂ}
    (hz : IsBlaschkeSeq z) {w : ball (0 : ℂ) 1} {r M : ℝ} (hr : 0 < r)
    (hsep : ∀ k, r ≤ TauCeti.pseudoHyperbolicExpr w.val (z k))
    (hle : (∑' k : ι, (1 - TauCeti.pseudoHyperbolicExpr w.val (z k) ^ 2)) ≤ M) :
    Real.exp (-(M / (2 * r ^ 2))) ≤ ‖(blaschkeSeqHInfty u hz).val w‖ := by
  rw [norm_blaschkeSeqHInfty_apply]
  exact (exp_le_tprod_pseudoHyperbolicExpr_of_tsum_le (mem_ball_zero_iff.mp w.property)
    (fun k ↦ mem_ball_zero_iff.mp (hz.1 k)) hr hsep
    (summable_one_sub_pseudoHyperbolicExpr_sq hz w.property) hle).2

end HarnackAndLogProduct

section BlaschkeFactorization

private lemma normalizedBlaschkeFactor_eq_sub_mul_unit {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h a ∧ h a ≠ 0 ∧
      ∀ᶠ w in 𝓝 a, normalizedBlaschkeFactor a w = (w - a) * h w := by
  by_cases ha0 : a = 0
  · refine ⟨fun _ ↦ 1, analyticAt_const, one_ne_zero, Eventually.of_forall fun w ↦ ?_⟩
    simp [normalizedBlaschkeFactor_zero, ha0]
  · refine ⟨fun w ↦ -(starRingEnd ℂ a / (‖a‖ : ℂ)) / (1 - starRingEnd ℂ a * w), ?_, ?_, ?_⟩
    · have hden : AnalyticAt ℂ (fun w ↦ 1 - starRingEnd ℂ a * w) a :=
        analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
      exact analyticAt_const.div hden (TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball ha ha)
    · have hden := TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball ha ha
      have hapos : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha0)
      have hconj : starRingEnd ℂ a ≠ 0 := star_ne_zero.mpr ha0
      exact div_ne_zero (neg_ne_zero.mpr (div_ne_zero hconj hapos)) hden
    · refine Eventually.of_forall fun w ↦ ?_
      rw [normalizedBlaschkeFactor_def, ite_eq_right_iff.mpr fun h ↦ absurd h ha0]
      ring

private lemma finset_prod_normalizedBlaschkeFactor_tendsto_norm_one {ι : Type*} (s : Finset ι)
    {z : ι → ℂ} (hz : ∀ k ∈ s, z k ∈ ball (0 : ℂ) 1) {r₀ : ℝ} (hr₀0 : 0 ≤ r₀) (hr₀1 : r₀ < 1) :
    ∀ ε > 0, ∃ r ∈ Ioo r₀ 1, ∀ w : ℂ, ‖w‖ = r →
      1 - ε ≤ ‖∏ k ∈ s, normalizedBlaschkeFactor (z k) w‖ := by
  intro ε hε
  let P : ℂ → ℂ := fun w ↦ ∏ k ∈ s, normalizedBlaschkeFactor (z k) w
  have hP_cont : ContinuousOn P (closedBall (0 : ℂ) 1) := by
    refine continuousOn_finsetProd s fun k hk ↦ ?_
    by_cases hk0 : z k = 0
    · rw [show normalizedBlaschkeFactor (z k) = id from funext fun w ↦ by
        simp [normalizedBlaschkeFactor_zero, hk0]]
      exact continuousOn_id
    · rw [show normalizedBlaschkeFactor (z k) =
          fun w ↦ (starRingEnd ℂ (z k) / (‖z k‖ : ℂ)) *
            ((z k - w) / (1 - starRingEnd ℂ (z k) * w)) from
        funext fun _ ↦ by rw [normalizedBlaschkeFactor_def,
          ite_eq_right_iff.mpr fun h ↦ absurd h hk0]]
      exact continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).div
        (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
        fun w hw ↦ TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
          (mem_closedBall_zero_iff.mp hw) (mem_ball_zero_iff.mp (hz k hk)))
  have hP_sphere : ∀ w ∈ sphere (0 : ℂ) 1, ‖P w‖ = 1 := fun w hw ↦ by
    dsimp only [P]
    rw [norm_prod]
    exact Finset.prod_eq_one fun k hk ↦
      norm_normalizedBlaschkeFactor_eq_one_of_norm_eq_one (mem_ball_zero_iff.mp (hz k hk))
        (mem_sphere_zero_iff_norm.mp hw)
  have hunif := (isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous hP_cont
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ, hδ, hδ_bound⟩ := hunif ε hε
  let r : ℝ := max ((r₀ + 1) / 2) (1 - δ / 2)
  have hr_gt : r₀ < r := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hr_pos : 0 < r := hr₀0.trans_lt hr_gt
  have hr_lt : r < 1 := max_lt (by linarith) (by linarith)
  refine ⟨r, ⟨hr_gt, hr_lt⟩, fun w hw ↦ ?_⟩
  have hw0 : w ≠ 0 := by intro h0; rw [h0, norm_zero] at hw; linarith
  let u : ℂ := ((‖w‖⁻¹ : ℝ) : ℂ) * w
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_mul, Complex.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
  have hdist : dist w u < δ := by
    rw [dist_eq_norm]
    have hwu : w - u = (((r - 1 : ℝ) : ℂ)) * u := by
      dsimp only [u]
      have hrw : (r : ℂ) * ((‖w‖⁻¹ : ℝ) : ℂ) = 1 := by
        rw [hw, ← Complex.ofReal_mul, mul_inv_cancel₀ hr_pos.ne', Complex.ofReal_one]
      calc w - ((‖w‖⁻¹ : ℝ) : ℂ) * w
          = (1 - ((‖w‖⁻¹ : ℝ) : ℂ)) * w := by ring
        _ = (r : ℂ) * ((‖w‖⁻¹ : ℝ) : ℂ) * w - ((‖w‖⁻¹ : ℝ) : ℂ) * w := by rw [hrw, one_mul]; ring
        _ = (((r - 1 : ℝ) : ℂ)) * (((‖w‖⁻¹ : ℝ) : ℂ) * w) := by push_cast; ring
    rw [hwu, norm_mul, hu_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (sub_neg.mpr hr_lt)]
    linarith [le_max_right ((r₀ + 1) / 2) (1 - δ / 2)]
  have hP_diff := hδ_bound w (mem_closedBall_zero_iff.mpr (hw.trans_le hr_lt.le))
    u (mem_closedBall_zero_iff.mpr hu_norm.le) hdist
  rw [dist_eq_norm] at hP_diff
  have htri := norm_sub_norm_le (P u) (P w)
  rw [hP_sphere u (mem_sphere_zero_iff_norm.mpr hu_norm), norm_sub_rev] at htri
  linarith

private lemma analyticOrderAt_ne_top_of_ne_zero {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F (ball (0 : ℂ) 1)) (hne : ∃ w₀ ∈ ball (0 : ℂ) 1, F w₀ ≠ 0)
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    analyticOrderAt F a ≠ ⊤ := by
  intro htop
  have hev : ∀ᶠ z in 𝓝 a, F z = 0 := analyticOrderAt_eq_top.mp htop
  have hzero : EqOn F 0 (ball (0 : ℂ) 1) :=
    hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball (0 : ℂ) 1).isPreconnected ha hev
  obtain ⟨w₀, hw₀, hFw₀⟩ := hne
  exact hFw₀ (hzero hw₀)

private lemma factor_pow_zero {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F (ball (0 : ℂ) 1))
    {M : ℝ} (hM : ∀ w ∈ ball (0 : ℂ) 1, ‖F w‖ ≤ M) (hne : ∃ w₀ ∈ ball (0 : ℂ) 1, F w₀ ≠ 0) :
    ∃ (m : ℕ) (F₀ : ℂ → ℂ), AnalyticOnNhd ℂ F₀ (ball (0 : ℂ) 1) ∧ F₀ 0 ≠ 0 ∧
      (∀ w ∈ ball (0 : ℂ) 1, F w = w ^ m * F₀ w) ∧
      (∀ w ∈ ball (0 : ℂ) 1, ‖F₀ w‖ ≤ M) := by
  have hnot_ev : ¬ ∀ᶠ w in 𝓝 (0 : ℂ), F w = 0 := by
    intro hev
    have h0 := hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) 1).isPreconnected (mem_ball_self zero_lt_one) hev
    rcases hne with ⟨w₀, hw₀, hFw₀⟩
    exact hFw₀ (h0 hw₀)
  obtain ⟨m, g₀, hg₀_an, hg₀_ne, hg₀_ev⟩ :=
    (hF 0 (mem_ball_self zero_lt_one)).exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hnot_ev
  let F₀ : ℂ → ℂ := fun w ↦ if w = 0 then g₀ 0 else F w / w ^ m
  have hF₀_eq0 : F₀ =ᶠ[𝓝 (0 : ℂ)] g₀ := by
    filter_upwards [hg₀_ev] with w hw
    by_cases hw0 : w = 0
    · simp [F₀, hw0]
    · simp only [F₀, ite_eq_right_iff.mpr fun h ↦ absurd h hw0]
      rw [hw, sub_zero, smul_eq_mul, mul_div_cancel_left₀ _ (pow_ne_zero m hw0)]
  have hF₀_an : AnalyticOnNhd ℂ F₀ (ball (0 : ℂ) 1) := by
    intro w hw
    by_cases hw0 : w = 0
    · rw [hw0]; exact hg₀_an.congr hF₀_eq0.symm
    · have hev : F₀ =ᶠ[𝓝 w] fun z ↦ F z / z ^ m := by
        filter_upwards [isOpen_ne.mem_nhds hw0] with z hz
        simp [F₀, hz]
      exact ((hF w hw).div (analyticAt_id.pow m) (pow_ne_zero m hw0)).congr hev.symm
  have hF₀_mul : ∀ w ∈ ball (0 : ℂ) 1, F w = w ^ m * F₀ w := by
    intro w _
    by_cases hw0 : w = 0
    · subst hw0
      have h0 := hg₀_ev.self_of_nhds
      simp only [F₀, ↓reduceIte, sub_zero, smul_eq_mul] at h0 ⊢
      exact h0
    · simp only [F₀, ite_eq_right_iff.mpr fun h ↦ absurd h hw0]
      exact (mul_div_cancel₀ _ (pow_ne_zero m hw0)).symm
  have hF₀_le : ∀ w ∈ ball (0 : ℂ) 1, ‖F₀ w‖ ≤ M := by
    intro w hw
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hlim : Tendsto (fun r : ℝ ↦ M / r ^ m) (𝓝[<] 1) (𝓝 M) := by
      have h1 : Tendsto (fun r : ℝ ↦ M / r ^ m) (𝓝[<] 1) (𝓝 (M / (1 : ℝ) ^ m)) :=
        tendsto_const_nhds.div ((tendsto_id.mono_left nhdsWithin_le_nhds).pow m)
          (by norm_num)
      simpa using h1
    have hev_r := (hlim.eventually (gt_mem_nhds (by linarith : M < M + ε))).and
      (Ioo_mem_nhdsLT (show max ‖w‖ (1 / 2) < 1 from max_lt (mem_ball_zero_iff.mp hw)
        (by norm_num)))
    obtain ⟨r, hr_bound, hr_mem⟩ := hev_r.exists
    have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans hr_mem.1.le)
    have hw_cl : w ∈ closure (ball (0 : ℂ) r) := by
      rw [closure_ball (0 : ℂ) hr_pos.ne', mem_closedBall_zero_iff]
      exact ((le_max_left _ _).trans_lt hr_mem.1).le
    have hsub : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hr_mem.2
    have hdiff : DiffContOnCl ℂ F₀ (ball (0 : ℂ) r) :=
      ⟨hF₀_an.differentiableOn.mono (ball_subset_ball hr_mem.2.le),
        hF₀_an.continuousOn.mono (by rw [closure_ball _ hr_pos.ne']; exact hsub)⟩
    have hfront : ∀ z ∈ frontier (ball (0 : ℂ) r), ‖F₀ z‖ ≤ M / r ^ m := by
      intro z hz
      rw [frontier_ball (0 : ℂ) hr_pos.ne', mem_sphere_zero_iff_norm] at hz
      have hz0 : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz; linarith
      have hz1 : z ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hz]; exact hr_mem.2
      simp only [F₀, ite_eq_right_iff.mpr fun h ↦ absurd h hz0, norm_div, norm_pow, hz]
      exact div_le_div_of_nonneg_right (hM z hz1) (pow_nonneg hr_pos.le m)
    exact (Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdiff hfront hw_cl).trans
      hr_bound.le
  exact ⟨m, F₀, hF₀_an, by simpa [F₀] using hg₀_ne, hF₀_mul, hF₀_le⟩

/-- **Blaschke Factorization Theorem** for nonzero $H^\infty_b(B(0, 1))$ functions: every nonzero
$f \in H^\infty_b(B(0, 1))$ factors as $f = B \cdot g$ where $B$ is a Blaschke element, $g$ is
nowhere-vanishing on $B(0, 1)$, $\|g\| \le \|f\|$, and if $f$ is inner then $g$ is inner. -/
theorem exists_blaschke_mul_nonvanishing {f : HInftyBanachAlg (ball (0 : ℂ) 1)} (hf : f ≠ 0) :
    ∃ B g : HInftyBanachAlg (ball (0 : ℂ) 1),
      IsBlaschkeElement B ∧ f = B * g ∧ (∀ w : ball (0 : ℂ) 1, g.val w ≠ 0) ∧ ‖g‖ ≤ ‖f‖ ∧
        (IsInnerElement f → IsInnerElement g) := by
  classical
  let F : ℂ → ℂ := bcfZeroExtend f.val
  have hF_hol : DifferentiableOn ℂ F (ball (0 : ℂ) 1) :=
    (isBoundedHolomorphicOn_bcfZeroExtend f).1
  have hF_an : AnalyticOnNhd ℂ F (ball (0 : ℂ) 1) := hF_hol.analyticOnNhd isOpen_ball
  have hF_le : ∀ w ∈ ball (0 : ℂ) 1, ‖F w‖ ≤ ‖f‖ := fun w hw ↦ by
    dsimp only [F]; rw [bcfZeroExtend_of_mem f.val hw]
    exact BoundedContinuousFunction.norm_coe_le_norm f.val ⟨w, hw⟩
  have hF_ne : ∃ w₀ ∈ ball (0 : ℂ) 1, F w₀ ≠ 0 := by
    by_contra! hall
    apply hf; apply Subtype.ext; ext w
    have h1 := hall w.val w.property
    dsimp only [F] at h1
    rwa [bcfZeroExtend_of_mem f.val w.property] at h1
  obtain ⟨m, F₀, hF₀_an, hF₀_0, hF₀_mul, hF₀_le⟩ := factor_pow_zero hF_an hF_le hF_ne
  let ord : ℂ → ℕ := fun a ↦ (analyticOrderAt F₀ a).toNat
  have hord_ne_top : ∀ a ∈ ball (0 : ℂ) 1, analyticOrderAt F₀ a ≠ ⊤ := fun a ha ↦
    analyticOrderAt_ne_top_of_ne_zero hF₀_an ⟨0, mem_ball_self zero_lt_one, hF₀_0⟩ ha
  have hord_zero : ord 0 = 0 := by
    have h := (hF₀_an 0 (mem_ball_self zero_lt_one)).analyticOrderAt_eq_zero.mpr hF₀_0
    simp [ord, h]
  have hzero_fin : ∀ r ∈ Ioo (0 : ℝ) 1,
      ({a : ball (0 : ℂ) 1 | 0 < ord a.val ∧ ‖a.val‖ ≤ r}).Finite := by
    intro r hr
    have hF₀_cl : AnalyticOnNhd ℂ F₀ (closedBall (0 : ℂ) r) :=
      hF₀_an.mono (closedBall_subset_ball hr.2)
    have hsup : (Function.support (MeromorphicOn.divisor F₀ (closedBall (0 : ℂ) r))).Finite :=
      (MeromorphicOn.divisor F₀ (closedBall (0 : ℂ) r)).finiteSupport (isCompact_closedBall 0 r)
    refine (hsup.preimage (Subtype.val_injective.injOn)).subset ?_
    intro a ha
    change MeromorphicOn.divisor F₀ (closedBall (0 : ℂ) r) a.val ≠ 0
    have ha_cl : a.val ∈ closedBall (0 : ℂ) r := mem_closedBall_zero_iff.mpr ha.2
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hF₀_cl ha_cl]
    have hord_eq : (analyticOrderAt F₀ a.val).toNat = ord a.val := rfl
    rw [ENat.toNat_eq_iff (Nat.pos_iff_ne_zero.mp ha.1)] at hord_eq
    simp [hord_eq, Nat.pos_iff_ne_zero.mp ha.1]
  let Z : Set (ball (0 : ℂ) 1) := {a : ball (0 : ℂ) 1 | 0 < ord a.val}
  have hZ_count : Z.Countable := by
    let S_rad : ℕ → Set (ball (0 : ℂ) 1) := fun n ↦
      {a : ball (0 : ℂ) 1 | 0 < ord a.val ∧ ‖a.val‖ ≤ 1 - 1 / ((n : ℝ) + 2)}
    have hsub : Z ⊆ ⋃ n : ℕ, S_rad n := by
      intro a ha
      rw [Set.mem_iUnion]
      have ha1 : ‖a.val‖ < 1 := mem_ball_zero_iff.mp a.property
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - ‖a.val‖))
      refine ⟨n, ha, ?_⟩
      have hpos1 : 0 < 1 - ‖a.val‖ := sub_pos.mpr ha1
      have hpos2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hinv : 1 / ((n : ℝ) + 2) < 1 - ‖a.val‖ := by
        rw [div_lt_iff₀ hpos2]
        have h1 : 1 < (n : ℝ) * (1 - ‖a.val‖) := (div_lt_iff₀ hpos1).mp hn
        nlinarith
      linarith
    refine (Set.countable_iUnion fun n : ℕ ↦ ?_).mono hsub
    refine (hzero_fin (1 - 1 / ((n : ℝ) + 2)) ?_).countable
    constructor
    · have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    · have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      linarith
  let ι : Type := Fin m ⊕ (Σ a : Z, Fin (ord a.val.val))
  have hZ_ct : Countable Z := hZ_count.to_subtype
  have hι_ct : Countable ι :=
    @instCountableSum _ _ inferInstance (@instCountableSigma _ _ hZ_ct fun _ ↦ inferInstance)
  let z : ι → ℂ := Sum.elim (fun _ ↦ 0) (fun p ↦ p.1.val.val)
  have hz_ball : ∀ k : ι, z k ∈ ball (0 : ℂ) 1 := by
    rintro (k | ⟨a, _⟩)
    · exact mem_ball_self zero_lt_one
    · exact a.val.property
  have hz_blaschke : IsBlaschkeSeq z := by
    refine ⟨hz_ball, ?_⟩
    let M : ℝ := max ‖f‖ 1
    have hM1 : 1 ≤ M := le_max_right _ _
    have hF₀_M : ∀ w ∈ ball (0 : ℂ) 1, ‖F₀ w‖ ≤ M := fun w hw ↦
      (hF₀_le w hw).trans (le_max_left _ _)
    refine summable_of_sum_le (fun k ↦ sub_nonneg.mpr (mem_ball_zero_iff.mp (hz_ball k)).le)
      (c := (m : ℝ) + (Real.log M - Real.log ‖F₀ 0‖)) fun s ↦ ?_
    let sL : Finset (Fin m) := s.preimage Sum.inl (Sum.inl_injective.injOn)
    let sR : Finset (Σ a : Z, Fin (ord a.val.val)) := s.preimage Sum.inr (Sum.inr_injective.injOn)
    have hsplit : ∑ k ∈ s, (1 - ‖z k‖) =
        ∑ k ∈ sL, (1 - ‖(0 : ℂ)‖) + ∑ p ∈ sR, (1 - ‖p.1.val.val‖) := by
      have hdisj : Disjoint (sL.image Sum.inl) (sR.image Sum.inr) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hx2 with ⟨_, _, h⟩
        exact Sum.inl_ne_inr h.symm
      have hcov : s = sL.image Sum.inl ∪ sR.image Sum.inr := by
        ext x
        rcases x with x | x
        · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_preimage, sL, sR,
            reduceCtorEq, and_false, exists_false, or_false]
          exact ⟨fun h ↦ ⟨x, h, rfl⟩, fun ⟨_, ha, h⟩ ↦ h ▸ ha⟩
        · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_preimage, sL, sR,
            reduceCtorEq, and_false, exists_false, false_or]
          exact ⟨fun h ↦ ⟨x, h, rfl⟩, fun ⟨_, ha, h⟩ ↦ h ▸ ha⟩
      rw [hcov, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl_injective h),
        Finset.sum_image (fun _ _ _ _ h ↦ Sum.inr_injective h)]
      rfl
    have hL_le : ∑ k ∈ sL, (1 - ‖(0 : ℂ)‖) ≤ (m : ℝ) := by
      simp only [norm_zero, sub_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast (sL.card_le_univ.trans_eq (Fintype.card_fin m))
    have hR_le : ∑ p ∈ sR, (1 - ‖p.1.val.val‖) ≤ Real.log M - Real.log ‖F₀ 0‖ := by
      by_cases hsR : sR.Nonempty
      · let base : Finset Z := sR.image Sigma.fst
        have hbase_ne : base.Nonempty := hsR.image _
        obtain ⟨a_max, _, ha_max⟩ := base.exists_max_image (fun a : Z ↦ ‖a.val.val‖) hbase_ne
        have hr0 : ‖a_max.val.val‖ < 1 := mem_ball_zero_iff.mp a_max.val.property
        have hstep : ∀ R ∈ Ioo (max ‖a_max.val.val‖ (1 / 2)) 1,
            ∑ p ∈ sR, (1 - ‖p.1.val.val‖ / R) ≤ Real.log M - Real.log ‖F₀ 0‖ := by
          intro R hR
          have hR_pos : 0 < R := lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans hR.1.le)
          have hF₀_cl : AnalyticOnNhd ℂ F₀ (closedBall (0 : ℂ) |R|) := by
            rw [abs_of_pos hR_pos]; exact hF₀_an.mono (closedBall_subset_ball hR.2)
          have hjensen := hF₀_cl.circleAverage_log_norm hF₀_0
          have havg_le : Real.circleAverage (fun x ↦ Real.log ‖F₀ x‖) 0 R ≤ Real.log M := by
            refine Real.circleAverage_mono_on_of_le_circle
              (hF₀_cl.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm ?_
            intro x hx
            have hx1 : x ∈ ball (0 : ℂ) 1 := by
              rw [mem_sphere_zero_iff_norm, abs_of_pos hR_pos] at hx
              rw [mem_ball_zero_iff, hx]; exact hR.2
            rcases eq_zero_or_norm_pos (F₀ x) with h0 | hpos
            · simpa [h0] using Real.log_nonneg hM1
            · exact Real.log_le_log hpos (hF₀_M x hx1)
          have hdiv_ge : ∑ p ∈ sR, (1 - ‖p.1.val.val‖ / R) ≤
              ∑ᶠ u, (MeromorphicOn.divisor F₀ (closedBall (0 : ℂ) |R|) u : ℝ) *
                Real.log (R * ‖(0 : ℂ) - u‖⁻¹) := by
            have hfin_supp : (Function.support fun u ↦
                (MeromorphicOn.divisor F₀ (closedBall (0 : ℂ) |R|) u : ℝ) *
                  Real.log (R * ‖(0 : ℂ) - u‖⁻¹)).Finite :=
              ((MeromorphicOn.divisor F₀ (closedBall (0 : ℂ) |R|)).finiteSupport
                (isCompact_closedBall 0 |R|)).subset fun u hu ↦ by
                  intro h0; exact hu (by simp [h0])
            let baseC : Finset ℂ := base.image fun a : Z ↦ a.val.val
            have hbase_sum : ∑ p ∈ sR, (1 - ‖p.1.val.val‖ / R) ≤
                ∑ u ∈ baseC, (ord u : ℝ) * (1 - ‖u‖ / R) := by
              have hfiber : ∑ p ∈ sR, (1 - ‖p.1.val.val‖ / R) =
                  ∑ a ∈ base, ∑ p ∈ sR.filter (fun p ↦ p.1 = a), (1 - ‖p.1.val.val‖ / R) := by
                rw [Finset.sum_fiberwise_of_maps_to (fun p hp ↦ Finset.mem_image_of_mem _ hp)]
              rw [hfiber]
              have hbaseC_eq : ∑ u ∈ baseC, (ord u : ℝ) * (1 - ‖u‖ / R) =
                  ∑ a ∈ base, (ord a.val.val : ℝ) * (1 - ‖a.val.val‖ / R) :=
                Finset.sum_image fun a _ b _ h ↦ Subtype.ext (Subtype.ext h)
              rw [hbaseC_eq]
              refine Finset.sum_le_sum fun a ha ↦ ?_
              have hcongr : ∑ p ∈ sR.filter (fun p ↦ p.1 = a), (1 - ‖p.1.val.val‖ / R) =
                  ((sR.filter (fun p ↦ p.1 = a)).card : ℝ) * (1 - ‖a.val.val‖ / R) := by
                rw [Finset.sum_congr rfl (fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]),
                  Finset.sum_const, nsmul_eq_mul]
              rw [hcongr]
              have hcard : (sR.filter (fun p ↦ p.1 = a)).card ≤ ord a.val.val := by
                have hcard_le : (sR.filter (fun p ↦ p.1 = a)).card ≤
                    (Finset.univ : Finset (Fin (ord a.val.val))).card := by
                  refine Finset.card_le_card_of_injOn
                    (fun p ↦ if h : p.1 = a then (h ▸ p.2) else ⟨0, a.property⟩)
                    (fun _ _ ↦ Finset.mem_univ _) ?_
                  intro p hp q hq heq
                  have hp1 : p.1 = a := (Finset.mem_filter.mp hp).2
                  have hq1 : q.1 = a := (Finset.mem_filter.mp hq).2
                  simp only [hp1, hq1, ↓reduceDIte] at heq
                  rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
                  dsimp only at hp1 hq1 heq
                  subst hp1; subst hq1; congr
                simpa using hcard_le
              have ha_le_R : ‖a.val.val‖ ≤ R :=
                (ha_max a ha).trans ((le_max_left _ _).trans hR.1.le)
              exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard)
                (sub_nonneg.mpr ((div_le_one hR_pos).mpr ha_le_R))
            refine hbase_sum.trans ?_
            rw [finsum_eq_sum _ hfin_supp]
            have hterm_nn : ∀ u, 0 ≤ (MeromorphicOn.divisor F₀ (closedBall (0 : ℂ) |R|) u : ℝ) *
                Real.log (R * ‖(0 : ℂ) - u‖⁻¹) := fun u ↦ by
              by_cases hu : u ∈ closedBall (0 : ℂ) |R|
              · by_cases hu0 : u = 0
                · subst hu0
                  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hF₀_cl hu,
                    (hF₀_an 0 (mem_ball_self zero_lt_one)).analyticOrderAt_eq_zero.mpr hF₀_0]
                  simp
                · refine mul_nonneg (by
                    exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hF₀_cl u) ?_
                  rw [zero_sub, norm_neg]
                  have hu_le : ‖u‖ ≤ R := by
                    simpa [mem_closedBall_zero_iff, abs_of_pos hR_pos] using hu
                  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
                  exact Real.log_nonneg (by rw [← div_eq_mul_inv, one_le_div hu_pos]; exact hu_le)
              · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]; simp
            have hbase_le_term : ∀ u ∈ baseC,
                (ord u : ℝ) * (1 - ‖u‖ / R) ≤
                  (MeromorphicOn.divisor F₀ (closedBall (0 : ℂ) |R|) u : ℝ) *
                    Real.log (R * ‖(0 : ℂ) - u‖⁻¹) := by
              intro u hu
              rcases Finset.mem_image.mp hu with ⟨a, ha, rfl⟩
              have ha_lt_R : ‖a.val.val‖ < R :=
                (ha_max a ha).trans_lt ((le_max_left _ _).trans_lt hR.1)
              have ha_cl : a.val.val ∈ closedBall (0 : ℂ) |R| := by
                rw [mem_closedBall_zero_iff, abs_of_pos hR_pos]; exact ha_lt_R.le
              have ha0 : a.val.val ≠ 0 := by
                intro h0
                have hpos : 0 < ord a.val.val := a.property
                rw [h0, hord_zero] at hpos; exact lt_irrefl 0 hpos
              have ha_pos : 0 < ‖a.val.val‖ := norm_pos_iff.mpr ha0
              have hdiv_eq : (MeromorphicOn.divisor F₀ (closedBall (0 : ℂ) |R|) a.val.val : ℝ) =
                  (ord a.val.val : ℝ) := by
                rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hF₀_cl ha_cl]
                have hnt := hord_ne_top a.val.val a.val.property
                have h1 : analyticOrderAt F₀ a.val.val = (ord a.val.val : ℕ∞) :=
                  (ENat.natCast_toNat hnt).symm
                simp [h1]
              rw [hdiv_eq, zero_sub, norm_neg]
              refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
              have hratio_pos : 0 < ‖a.val.val‖ / R := div_pos ha_pos hR_pos
              have hlog := Real.log_le_sub_one_of_pos hratio_pos
              have hinv : Real.log (R * ‖a.val.val‖⁻¹) = -Real.log (‖a.val.val‖ / R) := by
                rw [← div_eq_mul_inv, ← inv_div, Real.log_inv]
              rw [hinv]; linarith
            calc ∑ u ∈ baseC, (ord u : ℝ) * (1 - ‖u‖ / R)
                ≤ ∑ u ∈ baseC, (MeromorphicOn.divisor F₀ (closedBall (0 : ℂ) |R|) u : ℝ) *
                    Real.log (R * ‖(0 : ℂ) - u‖⁻¹) := Finset.sum_le_sum hbase_le_term
              _ ≤ ∑ u ∈ baseC ∪ hfin_supp.toFinset,
                    (MeromorphicOn.divisor F₀ (closedBall (0 : ℂ) |R|) u : ℝ) *
                      Real.log (R * ‖(0 : ℂ) - u‖⁻¹) :=
                  Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
                    fun u _ _ ↦ hterm_nn u
              _ = ∑ u ∈ hfin_supp.toFinset,
                    (MeromorphicOn.divisor F₀ (closedBall (0 : ℂ) |R|) u : ℝ) *
                      Real.log (R * ‖(0 : ℂ) - u‖⁻¹) := by
                  symm
                  refine Finset.sum_subset Finset.subset_union_right fun u _ hu ↦ ?_
                  by_contra hne0
                  exact hu (hfin_supp.mem_toFinset.mpr hne0)
          linarith
        have hlim : Tendsto (fun R : ℝ ↦ ∑ p ∈ sR, (1 - ‖p.1.val.val‖ / R)) (𝓝[<] 1)
            (𝓝 (∑ p ∈ sR, (1 - ‖p.1.val.val‖))) := by
          have hterm : ∀ p ∈ sR, Tendsto (fun R : ℝ ↦ 1 - ‖p.1.val.val‖ / R) (𝓝[<] 1)
              (𝓝 (1 - ‖p.1.val.val‖)) := fun p _ ↦ by
            have h1 : Tendsto (fun R : ℝ ↦ 1 - ‖p.1.val.val‖ / R) (𝓝[<] 1)
                (𝓝 (1 - ‖p.1.val.val‖ / (1 : ℝ))) :=
              tendsto_const_nhds.sub
                (tendsto_const_nhds.div (tendsto_id.mono_left nhdsWithin_le_nhds) one_ne_zero)
            simpa using h1
          exact tendsto_finsetSum sR hterm
        exact le_of_tendsto hlim <| by
          filter_upwards [Ioo_mem_nhdsLT (max_lt hr0 (by norm_num : (1 / 2 : ℝ) < 1))] with R hR
          exact hstep R hR
      · rw [Finset.not_nonempty_iff_eq_empty.mp hsR, Finset.sum_empty]
        have h0M : ‖F₀ 0‖ ≤ M := hF₀_M 0 (mem_ball_self zero_lt_one)
        linarith [Real.log_le_log (norm_pos_iff.mpr hF₀_0) h0M]
    linarith
  let B : HInftyBanachAlg (ball (0 : ℂ) 1) := blaschkeSeqHInfty 1 hz_blaschke
  have hB_bl : IsBlaschkeElement B :=
    @isBlaschkeElement_blaschkeSeqHInfty ι hι_ct 1 z hz_blaschke
  have hfiber_fin : ∀ a ∈ ball (0 : ℂ) 1, ({k : ι | z k = a}).Finite := by
    intro a ha
    by_cases ha0 : a = 0
    · subst ha0
      refine ((Set.finite_univ (α := Fin m)).image Sum.inl).subset ?_
      rintro (k | ⟨b, _⟩) hk
      · exact ⟨k, Set.mem_univ k, rfl⟩
      · exfalso
        have hb0 : b.val.val = 0 := hk
        have hpos : 0 < ord b.val.val := b.property
        rw [hb0, hord_zero] at hpos; exact lt_irrefl 0 hpos
    · by_cases hord_pos : 0 < ord a
      · let b : Z := ⟨⟨a, ha⟩, hord_pos⟩
        refine ((Set.finite_univ (α := Fin (ord a))).image
          (fun j : Fin (ord a) ↦ Sum.inr ⟨b, j⟩)).subset ?_
        rintro (k | ⟨c, j⟩) hk
        · exact absurd hk.symm ha0
        · have hcb : c = b := Subtype.ext (Subtype.ext hk)
          subst hcb
          exact ⟨j, Set.mem_univ j, rfl⟩
      · have hemp : {k : ι | z k = a} = ∅ := by
          ext k; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rcases k with k | ⟨c, _⟩
          · exact fun h ↦ ha0 h.symm
          · intro h
            have hpos : 0 < ord c.val.val := c.property
            exact hord_pos (h ▸ hpos)
        rw [hemp]; exact Set.finite_empty
  have hF_local : ∀ a ∈ ball (0 : ℂ) 1,
      ∃ g_loc : ℂ → ℂ, AnalyticAt ℂ g_loc a ∧ g_loc a ≠ 0 ∧
        ∀ᶠ w in 𝓝 a, F w = blaschkeSeqMap 1 z w * g_loc w := by
    intro a ha
    let s : Finset ι := (hfiber_fin a ha).toFinset
    have hs_mem : ∀ k : ι, k ∈ s ↔ z k = a := fun k ↦ (hfiber_fin a ha).mem_toFinset
    have hF_ord : ∃ q : ℂ → ℂ, AnalyticAt ℂ q a ∧ q a ≠ 0 ∧
        ∀ᶠ w in 𝓝 a, F w = (w - a) ^ s.card * q w := by
      by_cases ha0 : a = 0
      · subst ha0
        have hscard : s.card = m := by
          have hs_eq : s = Finset.univ.image Sum.inl := by
            ext k; simp only [hs_mem, Finset.mem_image, Finset.mem_univ, true_and]
            rcases k with j | ⟨b, _⟩
            · simp [z]
            · simp only [z, reduceCtorEq, exists_false, iff_false]
              intro hb0
              have hpos : 0 < ord b.val.val := b.property
              have hb0' : b.val.val = 0 := hb0
              rw [hb0', hord_zero] at hpos; exact lt_irrefl 0 hpos
          rw [hs_eq, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_fin]
        refine ⟨F₀, hF₀_an 0 ha, hF₀_0, ?_⟩
        filter_upwards [isOpen_ball.mem_nhds ha] with w hw
        rw [hF₀_mul w hw, sub_zero, hscard]
      · have hnot_ev : ¬ ∀ᶠ w in 𝓝 a, F₀ w = 0 := fun hev ↦
          hF₀_0 (hF₀_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
            (convex_ball (0 : ℂ) 1).isPreconnected ha hev (mem_ball_self zero_lt_one))
        obtain ⟨d, q₀, hq₀_an, hq₀_ne, hq₀_ev⟩ :=
          (hF₀_an a ha).exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hnot_ev
        have hd_eq : d = ord a := by
          have h1 : analyticOrderAt F₀ a = (d : ℕ∞) :=
            (hF₀_an a ha).analyticOrderAt_eq_natCast.mpr ⟨q₀, hq₀_an, hq₀_ne, hq₀_ev⟩
          simp [ord, h1]
        have hscard : s.card = ord a := by
          by_cases hord_pos : 0 < ord a
          · let b : Z := ⟨⟨a, ha⟩, hord_pos⟩
            have hs_eq : s = Finset.univ.image (fun j : Fin (ord a) ↦ Sum.inr ⟨b, j⟩) := by
              ext k; simp only [hs_mem, Finset.mem_image, Finset.mem_univ, true_and]
              rcases k with j | ⟨c, j⟩
              · simp [z, Ne.symm ha0]
              · simp only [z]
                constructor
                · intro h
                  have hcb : c = b := Subtype.ext (Subtype.ext h)
                  subst hcb
                  exact ⟨j, rfl⟩
                · rintro ⟨j', h⟩
                  exact congrArg (fun p : Σ x : Z, Fin (ord x.val.val) ↦ p.1.val.val)
                    (Sum.inr_injective h.symm)
            rw [hs_eq, Finset.card_image_of_injective _ (fun j₁ j₂ h ↦ by
              have h' := Sum.inr_injective h
              exact eq_of_heq (Sigma.mk.inj_iff.mp h').2), Finset.card_fin]
          · have h0 : ord a = 0 := Nat.eq_zero_of_not_pos hord_pos
            have hs_eq : s = ∅ := by
              ext k; simp only [hs_mem, Finset.notMem_empty, iff_false]
              rcases k with _ | ⟨c, _⟩
              · exact Ne.symm ha0
              · intro h
                have hc : 0 < ord c.val.val := c.property
                have hc' : c.val.val = a := h
                rw [hc', h0] at hc; exact lt_irrefl 0 hc
            rw [hs_eq, Finset.card_empty, h0]
        refine ⟨fun w ↦ w ^ m * q₀ w, (analyticAt_id.pow m).mul hq₀_an,
          mul_ne_zero (pow_ne_zero m ha0) hq₀_ne, ?_⟩
        filter_upwards [isOpen_ball.mem_nhds ha, hq₀_ev] with w hw hq
        rw [hF₀_mul w hw, hq, smul_eq_mul, hscard, ← hd_eq]; ring
    obtain ⟨q, hq_an, hq_ne, hq_ev⟩ := hF_ord
    obtain ⟨h_fac, hh_an, hh_ne, hh_ev⟩ := normalizedBlaschkeFactor_eq_sub_mul_unit ha
    let R : HInftyBanachAlg (ball (0 : ℂ) 1) := blaschkeSubProd 1 hz_blaschke (s : Set ι)ᶜ
    have hR_an : AnalyticAt ℂ (fun w ↦ bcfZeroExtend R.val w) a :=
      ((isBoundedHolomorphicOn_bcfZeroExtend R).1.analyticOnNhd isOpen_ball) a ha
    have hR_ne : bcfZeroExtend R.val a ≠ 0 := by
      rw [bcfZeroExtend_of_mem R.val ha]
      intro h0
      rcases (coe_blaschkeSeqHInfty_eq_zero_iff 1 (hz_blaschke.subtype _) ⟨a, ha⟩).mp h0 with
        ⟨k, hk⟩
      exact k.property ((hs_mem k.val).mpr hk.symm)
    refine ⟨fun w ↦ q w / (h_fac w ^ s.card * bcfZeroExtend R.val w),
      hq_an.div ((hh_an.pow s.card).mul hR_an) (mul_ne_zero (pow_ne_zero _ hh_ne) hR_ne),
      div_ne_zero hq_ne (mul_ne_zero (pow_ne_zero _ hh_ne) hR_ne), ?_⟩
    have hden_ev : ∀ᶠ w in 𝓝 a, h_fac w ^ s.card * bcfZeroExtend R.val w ≠ 0 :=
      ((hh_an.pow s.card).mul hR_an).continuousAt.eventually_ne
        (mul_ne_zero (pow_ne_zero _ hh_ne) hR_ne)
    filter_upwards [isOpen_ball.mem_nhds ha, hq_ev, hh_ev, hden_ev] with w hw hq hh hden
    have hB_split : blaschkeSeqMap 1 z w =
        (∏ k ∈ s, normalizedBlaschkeFactor (z k) w) * bcfZeroExtend R.val w := by
      have hcomp := blaschkeSubProd_compl 1 hz_blaschke (s : Set ι)
      have happ := congrArg (fun x : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ x.val ⟨w, hw⟩) hcomp
      change blaschkeSeqMap 1 z w =
        (blaschkeSubProd 1 hz_blaschke (s : Set ι)).val ⟨w, hw⟩ * R.val ⟨w, hw⟩ at happ
      rw [happ, bcfZeroExtend_of_mem R.val hw]
      congr 1
      simp only [blaschkeSubProd_def, coe_blaschkeSeqHInfty_apply, blaschkeSeqMap_def,
        Circle.coe_one, one_mul, tprod_fintype]
      exact Finset.prod_coe_sort s (fun k ↦ normalizedBlaschkeFactor (z k) w)
    have hprod_s : ∏ k ∈ s, normalizedBlaschkeFactor (z k) w =
        (w - a) ^ s.card * h_fac w ^ s.card := by
      calc ∏ k ∈ s, normalizedBlaschkeFactor (z k) w
          = ∏ _k ∈ s, normalizedBlaschkeFactor a w :=
            Finset.prod_congr rfl fun k hk ↦ by rw [(hs_mem k).mp hk]
        _ = ((w - a) * h_fac w) ^ s.card := by rw [Finset.prod_const, hh]
        _ = (w - a) ^ s.card * h_fac w ^ s.card := mul_pow _ _ _
    rw [hB_split, hprod_s, hq]
    have hmul_eq : (w - a) ^ s.card * h_fac w ^ s.card * bcfZeroExtend R.val w *
        (q w / (h_fac w ^ s.card * bcfZeroExtend R.val w)) =
        (w - a) ^ s.card * q w * (h_fac w ^ s.card * bcfZeroExtend R.val w) /
          (h_fac w ^ s.card * bcfZeroExtend R.val w) := by ring
    rw [hmul_eq, mul_div_cancel_right₀ _ hden]
  choose g_loc hg_an hg_ne hg_ev using hF_local
  let G : ℂ → ℂ := fun w ↦ if hw : w ∈ ball (0 : ℂ) 1 then g_loc w hw w else 0
  have hG_mul : ∀ w ∈ ball (0 : ℂ) 1, F w = blaschkeSeqMap 1 z w * G w := fun w hw ↦ by
    simp only [G, hw, ↓reduceDIte]
    exact (hg_ev w hw).self_of_nhds
  have hG_eq_loc : ∀ a (ha : a ∈ ball (0 : ℂ) 1), G =ᶠ[𝓝 a] g_loc a ha := by
    intro a ha
    have hB_an : AnalyticOnNhd ℂ (blaschkeSeqMap 1 z) (ball (0 : ℂ) 1) :=
      (isBoundedHolomorphicOn_blaschkeSeqMap 1 hz_blaschke).1.analyticOnNhd isOpen_ball
    have hB_ne_zero : ∃ w₀ ∈ ball (0 : ℂ) 1, blaschkeSeqMap 1 z w₀ ≠ 0 := by
      obtain ⟨w₀, hw₀⟩ := hB_bl.exists_apply_ne_zero
      exact ⟨w₀.val, w₀.property, hw₀⟩
    have hB_ev_ne : ∀ᶠ w in 𝓝[≠] a, blaschkeSeqMap 1 z w ≠ 0 := by
      have hnt := analyticOrderAt_ne_top_of_ne_zero hB_an hB_ne_zero ha
      have hnot_ev : ¬ ∀ᶠ w in 𝓝 a, blaschkeSeqMap 1 z w = 0 :=
        fun h ↦ hnt (analyticOrderAt_eq_top.mpr h)
      exact ((hB_an a ha).eventually_eq_zero_or_eventually_ne_zero).resolve_left hnot_ev
    have hG_punct : ∀ᶠ w in 𝓝[≠] a, G w = g_loc a ha w := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds ha),
        nhdsWithin_le_nhds (hg_ev a ha), hB_ev_ne] with w hw hFeq hBne
      have h1 := hG_mul w hw
      rw [hFeq] at h1
      exact mul_left_cancel₀ hBne h1.symm
    have hG_at_a : G a = g_loc a ha a := by
      simp only [G, ha, ↓reduceDIte]
    rw [Filter.EventuallyEq, _root_.eventually_nhds_iff]
    rw [eventually_nhdsWithin_iff, _root_.eventually_nhds_iff] at hG_punct
    rcases hG_punct with ⟨U, hU, hU_open, haU⟩
    refine ⟨U, fun w hwU ↦ ?_, hU_open, haU⟩
    by_cases hwa : w = a
    · rw [hwa]; exact hG_at_a
    · exact hU w hwU hwa
  have hG_hol : DifferentiableOn ℂ G (ball (0 : ℂ) 1) := fun a ha ↦
    ((hg_an a ha).congr (hG_eq_loc a ha).symm).differentiableAt.differentiableWithinAt
  have hG_ne : ∀ w ∈ ball (0 : ℂ) 1, G w ≠ 0 := fun w hw ↦ by
    simp only [G, hw, ↓reduceDIte]; exact hg_ne w hw
  have hG_le : ∀ w ∈ ball (0 : ℂ) 1, ‖G w‖ ≤ ‖f‖ := by
    have hG_le_of_Bne : ∀ w ∈ ball (0 : ℂ) 1, blaschkeSeqMap 1 z w ≠ 0 → ‖G w‖ ≤ ‖f‖ := by
      intro w hw hBne
      have hsub_le : ∀ s : Finset ι,
          ‖F w / ∏ k ∈ s, normalizedBlaschkeFactor (z k) w‖ ≤ ‖f‖ := by
        intro s
        let R_s : HInftyBanachAlg (ball (0 : ℂ) 1) := blaschkeSubProd 1 hz_blaschke (s : Set ι)ᶜ
        let Hs : ℂ → ℂ := fun u ↦ G u * bcfZeroExtend R_s.val u
        have hHs_eq : ∀ u ∈ ball (0 : ℂ) 1,
            F u = (∏ k ∈ s, normalizedBlaschkeFactor (z k) u) * Hs u := by
          intro u hu
          have hcomp := blaschkeSubProd_compl 1 hz_blaschke (s : Set ι)
          have happ := congrArg (fun x : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ x.val ⟨u, hu⟩) hcomp
          change blaschkeSeqMap 1 z u =
            (blaschkeSubProd 1 hz_blaschke (s : Set ι)).val ⟨u, hu⟩ * R_s.val ⟨u, hu⟩ at happ
          have hBs : (blaschkeSubProd 1 hz_blaschke (s : Set ι)).val ⟨u, hu⟩ =
              ∏ k ∈ s, normalizedBlaschkeFactor (z k) u := by
            simp only [blaschkeSubProd_def, coe_blaschkeSeqHInfty_apply, blaschkeSeqMap_def,
              Circle.coe_one, one_mul, tprod_fintype]
            exact Finset.prod_coe_sort s (fun k ↦ normalizedBlaschkeFactor (z k) u)
          rw [hG_mul u hu, happ, hBs]
          dsimp only [Hs]
          rw [bcfZeroExtend_of_mem R_s.val hu]
          ring
        have hHs_hol : DifferentiableOn ℂ Hs (ball (0 : ℂ) 1) :=
          hG_hol.mul (isBoundedHolomorphicOn_bcfZeroExtend R_s).1
        have hHs_le : ‖Hs w‖ ≤ ‖f‖ := by
          refine le_of_forall_pos_le_add fun ε hε ↦ ?_
          let δ : ℝ := min (1 / 2) (ε / (2 * (‖f‖ + 1)))
          have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
          obtain ⟨r₁, hr₁, hr₁_lb⟩ := finset_prod_normalizedBlaschkeFactor_tendsto_norm_one s
            (fun k _ ↦ hz_ball k) (norm_nonneg w) (mem_ball_zero_iff.mp hw) δ hδ_pos
          have hr₁_pos : 0 < r₁ := (norm_nonneg w).trans_lt hr₁.1
          have h1δ_pos : 0 < 1 - δ := by
            dsimp only [δ]; linarith [min_le_left (1 / 2 : ℝ) (ε / (2 * (‖f‖ + 1)))]
          have hsub : closedBall (0 : ℂ) r₁ ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hr₁.2
          have hdiff : DiffContOnCl ℂ Hs (ball (0 : ℂ) r₁) :=
            ⟨hHs_hol.mono (ball_subset_ball hr₁.2.le),
              hHs_hol.continuousOn.mono (by rw [closure_ball _ hr₁_pos.ne']; exact hsub)⟩
          have hfront : ∀ u ∈ frontier (ball (0 : ℂ) r₁), ‖Hs u‖ ≤ ‖f‖ / (1 - δ) := by
            intro u hu
            rw [frontier_ball (0 : ℂ) hr₁_pos.ne', mem_sphere_zero_iff_norm] at hu
            have hu1 : u ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hu]; exact hr₁.2
            have hlb : 1 - δ ≤ ‖∏ k ∈ s, normalizedBlaschkeFactor (z k) u‖ := hr₁_lb u hu
            have heq := congrArg norm (hHs_eq u hu1)
            rw [norm_mul] at heq
            rw [le_div_iff₀ h1δ_pos]
            calc ‖Hs u‖ * (1 - δ)
                ≤ ‖Hs u‖ * ‖∏ k ∈ s, normalizedBlaschkeFactor (z k) u‖ :=
                  mul_le_mul_of_nonneg_left hlb (norm_nonneg _)
              _ = ‖F u‖ := by rw [mul_comm, ← heq]
              _ ≤ ‖f‖ := hF_le u hu1
          have hw_cl : w ∈ closure (ball (0 : ℂ) r₁) := by
            rw [closure_ball _ hr₁_pos.ne', mem_closedBall_zero_iff]; exact hr₁.1.le
          have hle_div := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdiff
            hfront hw_cl
          have hdiv_le : ‖f‖ / (1 - δ) ≤ ‖f‖ + ε := by
            rw [div_le_iff₀ h1δ_pos]
            have hδ_le1 : δ ≤ 1 / 2 := min_le_left _ _
            have hδ_le2 : δ ≤ ε / (2 * (‖f‖ + 1)) := min_le_right _ _
            have hδf : δ * ‖f‖ ≤ ε / 2 := by
              calc δ * ‖f‖ ≤ (ε / (2 * (‖f‖ + 1))) * (‖f‖ + 1) :=
                    mul_le_mul hδ_le2 (by linarith) (norm_nonneg f) (by positivity)
                _ = ε / 2 := by field_simp [(by positivity : (0 : ℝ) < ‖f‖ + 1).ne']
            nlinarith
          exact hle_div.trans hdiv_le
        have hBs_ne : (∏ k ∈ s, normalizedBlaschkeFactor (z k) w) ≠ 0 := by
          intro h0
          have heq := hHs_eq w hw
          rw [h0, zero_mul] at heq
          rw [hG_mul w hw] at heq
          exact mul_ne_zero hBne (hG_ne w hw) heq
        have hquot_eq : F w / (∏ k ∈ s, normalizedBlaschkeFactor (z k) w) = Hs w := by
          rw [hHs_eq w hw, mul_div_cancel_left₀ _ hBs_ne]
        rw [hquot_eq]; exact hHs_le
      have hm := multipliable_normalizedBlaschkeFactor hz_blaschke hw
      have hB_eq : blaschkeSeqMap 1 z w = ∏' k : ι, normalizedBlaschkeFactor (z k) w := by
        simp [blaschkeSeqMap_def]
      have hlim : Tendsto (fun s : Finset ι ↦ ‖F w / ∏ k ∈ s, normalizedBlaschkeFactor (z k) w‖)
          atTop (𝓝 ‖F w / blaschkeSeqMap 1 z w‖) := by
        rw [hB_eq] at hBne ⊢
        exact continuous_norm.continuousAt.tendsto.comp (tendsto_const_nhds.div hm.hasProd hBne)
      have hG_eq : F w / blaschkeSeqMap 1 z w = G w := by
        rw [hG_mul w hw, mul_div_cancel_left₀ _ hBne]
      rw [← hG_eq]
      exact le_of_tendsto hlim (Eventually.of_forall hsub_le)
    intro w hw
    by_cases hBne : blaschkeSeqMap 1 z w ≠ 0
    · exact hG_le_of_Bne w hw hBne
    · have hB_an : AnalyticOnNhd ℂ (blaschkeSeqMap 1 z) (ball (0 : ℂ) 1) :=
        (isBoundedHolomorphicOn_blaschkeSeqMap 1 hz_blaschke).1.analyticOnNhd isOpen_ball
      have hB_ne0 : ∃ w₀ ∈ ball (0 : ℂ) 1, blaschkeSeqMap 1 z w₀ ≠ 0 := by
        obtain ⟨w₀, hw₀⟩ := hB_bl.exists_apply_ne_zero; exact ⟨w₀.val, w₀.property, hw₀⟩
      have hnt := analyticOrderAt_ne_top_of_ne_zero hB_an hB_ne0 hw
      have hB_ev_ne : ∀ᶠ u in 𝓝[≠] w, blaschkeSeqMap 1 z u ≠ 0 :=
        ((hB_an w hw).eventually_eq_zero_or_eventually_ne_zero).resolve_left
          (fun h ↦ hnt (analyticOrderAt_eq_top.mpr h))
      have hG_cont : ContinuousAt (fun u ↦ ‖G u‖) w :=
        continuous_norm.continuousAt.comp
          (hG_hol.continuousOn.continuousAt (isOpen_ball.mem_nhds hw))
      have hlim : Tendsto (fun u ↦ ‖G u‖) (𝓝[≠] w) (𝓝 ‖G w‖) :=
        hG_cont.tendsto.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto hlim ?_
      filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hw), hB_ev_ne] with u hu hBu
      exact hG_le_of_Bne u hu hBu
  have hG_bh : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) G :=
    ⟨hG_hol, ‖f‖, norm_nonneg f, hG_le⟩
  let g : HInftyBanachAlg (ball (0 : ℂ) 1) := toHInftyBanachAlg hG_bh
  have hfg : f = B * g := by
    apply Subtype.ext; ext w
    have h1 := hG_mul w.val w.property
    dsimp only [F] at h1
    rw [bcfZeroExtend_of_mem f.val w.property] at h1
    change f.val w = blaschkeSeqMap 1 z w.val * G w.val
    exact h1
  have hg_ne' : ∀ w : ball (0 : ℂ) 1, g.val w ≠ 0 := fun w ↦ hG_ne w.val w.property
  have hg_norm : ‖g‖ ≤ ‖f‖ :=
    (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun w ↦ hG_le w.val w.property
  have hg_inner : IsInnerElement f → IsInnerElement g := by
    intro hf_in
    refine ⟨hg_norm.trans hf_in.1, ?_⟩
    have hB_in : IsInnerElement B := hB_bl.isInnerElement
    have hg_fatou := fatouRadialLimitProperty g
    filter_upwards [hf_in.2, hB_in.2, hg_fatou] with t ⟨Lf, hLf, hnf⟩ ⟨LB, hLB, hnB⟩ ⟨Lg, hLg⟩
    have hmul : HasRadialBoundaryLimitAt f t (LB * Lg) := by
      rw [hfg]; exact hLB.mul hLg
    have heq : Lf = LB * Lg := hLf.unique hmul
    have hng : ‖Lg‖ = 1 := by
      have h1 : 1 = ‖LB‖ * ‖Lg‖ := by rw [← norm_mul, ← heq, hnf]
      rw [hnB, one_mul] at h1; exact h1.symm
    exact ⟨Lg, hLg, hng⟩
  exact ⟨B, g, hB_bl, hfg, hg_ne', hg_norm, hg_inner⟩

end BlaschkeFactorization

end Complex
