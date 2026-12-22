module

public import PaperLib.Probability.Ergodic.Riesz.LInftySpace

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Norm Identification on $L^\infty(T)$ from $L^q(T)$ Norms

Following Azouzi and Trabelsi (*$L_p$-spaces with respect to conditional expectation on Riesz
spaces*, J. Math. Anal. Appl. 447 (2017), 798–816, Theorem 3.13), this module proves that two
elements `f, g ∈ hT.lInftySpace` with identical `L^q(T)` norms for all `1 < q` have equal
`L^\infty(T)` norms (`VectorLattice.ConditionalRieszTriple.eq_of_lpNorm_eq`).

## Main declarations

- `VectorLattice.ConditionalRieszTriple.eq_of_lpNorm_eq`

## References

* Youssef Azouzi, Marwa Masmoudi, *Some characterizations of ergodicity in Riesz spaces*,
  arXiv:2312.12454 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace VectorLattice

open PaperLib.VectorLattice

section Helpers

private lemma isGLB_inf_of_bdd_id {X : Type*} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
    [IsDedekindComplete X] {S : Set X} (hne : S.Nonempty) (hbdd : BddBelow S) :
    IsGLB S (latticeInf S) := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨b, hb⟩ := hbdd
  have hex : ∃ a, IsGLB S a := by
    obtain ⟨u, hu⟩ := IsDedekindComplete.exists_isLUB (S := Neg.neg '' S)
      ⟨-x₀, x₀, hx₀, rfl⟩ ⟨-b, by rintro _ ⟨x, hx, rfl⟩; exact neg_le_neg (hb hx)⟩
    refine ⟨-u, ⟨fun x hx ↦ neg_le.mp (hu.1 ⟨x, hx, rfl⟩), fun w hw ↦ le_neg.mp (hu.2 ?_)⟩⟩
    rintro _ ⟨x, hx, rfl⟩; exact neg_le_neg (hw hx)
  exact isGLB_latticeInf hex

private lemma disjoint_of_mem_principalBand_id {X : Type*} [AddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X] {a b y : X}
    (hy : y ∈ principalBand a) (hab : Disjoint a b) : Disjoint y b :=
  ((principalBand_le_iff (isBand_disjointComplementSubmodule {b})).mpr
    fun _ hz ↦ Set.mem_singleton_iff.mp hz ▸ hab) hy b (Set.mem_singleton b)

private lemma principalBandProj_posPart_self_id {X : Type*} [AddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X] [IsDedekindComplete X] (x : X) :
    principalBandProj (x⁺) x = x⁺ := by
  have hpos : principalBandProj (x⁺) (x⁺) = x⁺ :=
    principalBandProj_eq_self_of_mem_principalOrderIdeal (posPart_nonneg x)
      (mem_principalOrderIdeal_self (x⁺))
  have hneg : principalBandProj (x⁺) (x⁻) = 0 :=
    principalBandProj_eq_zero_of_disjoint_of_mem_principalOrderIdeal (disjoint_posPart_negPart x)
      (mem_principalOrderIdeal_self (x⁻))
  conv_lhs => arg 2; rw [← posPart_sub_negPart x]
  rw [map_sub, hpos, hneg, sub_zero]

private lemma isLUB_inf_nsmul_unit_id {X : Type*} [AddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X] [IsArchimedeanLatticeGroup X]
    {e u : X} (he : IsWeakOrderUnit e) (hu : 0 ≤ u) :
    IsLUB (Set.range fun n : ℕ ↦ u ⊓ ((n : ℝ) • e)) u := by
  simpa only [Nat.cast_smul_eq_nsmul ℝ] using he.isLUB_inf_nsmul hu

private lemma isLUB_mul_left_univ_id {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E]
    {e : E} {he : 0 ≤ e} {ι : Type*} {x : ι → UniversalCompletion e he}
    {a w : UniversalCompletion e he} (hw : 0 ≤ w) (hlub : IsLUB (Set.range x) a) :
    IsLUB (Set.range fun i ↦ w * x i) (w * a) := by
  let _ : IsArchimedeanLatticeGroup (UniversalCompletion e he) :=
    IsDedekindComplete.isArchimedeanLatticeGroup inferInstance
  refine ⟨by rintro _ ⟨i, rfl⟩; exact mul_mono_left hw (hlub.1 ⟨i, rfl⟩), fun b hb ↦ ?_⟩
  have hS_glb : IsGLB (Set.range fun i ↦ a - x i) 0 := by
    refine ⟨by rintro _ ⟨i, rfl⟩; exact sub_nonneg.mpr (hlub.1 ⟨i, rfl⟩), fun v hv ↦ ?_⟩
    have hub : a - v ∈ upperBounds (Set.range x) := by
      rintro _ ⟨i, rfl⟩; exact le_sub_comm.mp (hv ⟨i, rfl⟩)
    have h1 := sub_le_sub_left (hlub.2 hub) a
    rwa [sub_sub_cancel, sub_self] at h1
  have hglb_m := IsFAlgebra.isGLB_mul_left hS_glb hw
  rw [mul_zero] at hglb_m
  refine sub_nonpos.mp (hglb_m.2 ?_)
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  dsimp only
  rw [mul_sub]
  exact sub_le_sub_left (hb ⟨i, rfl⟩) (w * a)

private lemma isLUB_mul_right_univ_id {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E]
    {e : E} {he : 0 ≤ e} {ι : Type*} {x : ι → UniversalCompletion e he}
    {a w : UniversalCompletion e he} (hw : 0 ≤ w) (hlub : IsLUB (Set.range x) a) :
    IsLUB (Set.range fun i ↦ x i * w) (a * w) := by
  simpa only [mul_comm _ w] using isLUB_mul_left_univ_id hw hlub

private lemma idealPosMul_sum_right_id {X : Type*} [AddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X] [IsDedekindComplete X]
    {ι : Type*} {e x : X} (he : 0 ≤ e) (hx0 : 0 ≤ x) (hxI : x ∈ principalOrderIdeal e)
    (s : Finset ι) (y : ι → X) (hy0 : ∀ i ∈ s, 0 ≤ y i)
    (hyI : ∀ i ∈ s, y i ∈ principalOrderIdeal e) :
    idealPosMul e x (∑ i ∈ s, y i) = ∑ i ∈ s, idealPosMul e x (y i) := by
  classical
  revert hy0 hyI
  induction s using Finset.induction_on with
  | empty => intro _ _; simp [idealPosMul_zero_right he hx0 hxI]
  | insert a s ha ih =>
    intro hy0 hyI
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      idealPosMul_add_right he hx0 (hy0 a (Finset.mem_insert_self a s))
        (Finset.sum_nonneg fun i hi ↦ hy0 i (Finset.mem_insert_of_mem hi))
        hxI (hyI a (Finset.mem_insert_self a s))
        ((principalOrderIdeal e).sum_mem fun i hi ↦ hyI i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hy0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hyI i (Finset.mem_insert_of_mem hi))]

private lemma frag_mul_frag_id {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E]
    {e : E} (he : 0 ≤ e) {p q : UniversalCompletion e he}
    (hp : IsFragment p 1) (hq : IsFragment q 1) :
    p * q = p ⊓ q := by
  have h1 : (0 : UniversalCompletion e he) ≤ 1 := instIsWeakOrderUnitOneUniversalCompletion.nonneg
  obtain ⟨P, fp, fq, hfp, hfq, hp_eq, hq_eq⟩ := UniversalCompletion.exists_common_rep₂ p q
  have hsec : ∀ {u : UniversalCompletion e he} {fu : E → E}
      {hfu : ∀ r ∈ P.carrier, fu r ∈ principalOrderIdeal r},
      IsFragment u 1 → u = UniversalCompletion.mk ⟨P, fu, hfu⟩ →
      ∀ r ∈ P.carrier, IsFragment (fu r) r := by
    intro u fu hfu hu hu_eq r hr
    have hu0 := (hu.nonneg_of_nonneg h1).1; have hue := (hu.nonneg_of_nonneg h1).2
    rw [hu_eq, UniversalCompletion.zero_eq_mk_on P, UniversalCompletion.le_mk_iff] at hu0
    rw [hu_eq, UniversalCompletion.one_eq_mk_on P, UniversalCompletion.le_mk_iff] at hue
    have hd := (isFragment_iff (y := u) (x := 1)).mp hu
    rw [hu_eq, UniversalCompletion.one_eq_mk_on P, sub_eq_add_neg,
      UniversalCompletion.neg_mk, UniversalCompletion.add_mk,
      VectorLattice.disjoint_iff_of_nonneg
        (by rw [UniversalCompletion.zero_eq_mk_on P, UniversalCompletion.le_mk_iff]; exact hu0)
        (by rw [UniversalCompletion.zero_eq_mk_on P, UniversalCompletion.le_mk_iff]
            intro s hs; rw [← sub_eq_add_neg, sub_nonneg]; exact hue s hs),
      UniversalCompletion.inf_mk, UniversalCompletion.zero_eq_mk_on P,
      UniversalCompletion.mk_eq_mk_iff] at hd
    exact (isFragment_iff (y := fu r) (x := r)).mpr <|
      (disjoint_iff_of_nonneg (hu0 r hr) (sub_nonneg.mpr (hue r hr))).mpr
        (by rw [sub_eq_add_neg]; exact hd r hr)
  rw [hp_eq, hq_eq, UniversalCompletion.mul_mk, UniversalCompletion.inf_mk,
    UniversalCompletion.mk_eq_mk_iff]
  intro r hr
  have hpr := hsec hp hp_eq r hr; have hqr := hsec hq hq_eq r hr
  rw [idealMul_eq_idealPosMul_of_nonneg (P.nonneg he hr) (hpr.nonneg_of_nonneg (P.nonneg he hr)).1
    (hqr.nonneg_of_nonneg (P.nonneg he hr)).1 (hfp r hr) (hfq r hr)]
  exact idealPosMul_fragment_eq_inf (P.nonneg he hr) hpr hqr

private lemma idealPosMul_one_frag_id {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E]
    {e : E} (he : 0 ≤ e) {u p : UniversalCompletion e he} (hu0 : 0 ≤ u)
    (huI : u ∈ principalOrderIdeal (1 : UniversalCompletion e he)) (hp : IsFragment p 1) :
    idealPosMul (1 : UniversalCompletion e he) u p = u * p := by
  let _ : IsArchimedeanLatticeGroup (UniversalCompletion e he) :=
    IsDedekindComplete.isArchimedeanLatticeGroup inferInstance
  have h1 : (0 : UniversalCompletion e he) ≤ 1 := instIsWeakOrderUnitOneUniversalCompletion.nonneg
  have h1I : (1 : UniversalCompletion e he) ∈ principalOrderIdeal (1 : UniversalCompletion e he) :=
    mem_principalOrderIdeal_self _
  have hp0 := (hp.nonneg_of_nonneg h1).1; have hp1 := (hp.nonneg_of_nonneg h1).2
  have hpI := hp.mem_principalOrderIdeal h1
  have hstep_all : ∀ ε : ℝ, 0 < ε →
      idealPosMul (1 : UniversalCompletion e he) u p ≤ u * p + ε • 1 ∧
      u * p ≤ idealPosMul (1 : UniversalCompletion e he) u p + ε • 1 := by
    intro ε hε
    obtain ⟨m, _, _, hup⟩ := idealRpow_freudenthalStep_error h1 hu0 huI zero_lt_one hε
    set um := freudenthalStep 1 u m
    have hum0 := freudenthalStep_nonneg h1 u m; have hum_le := freudenthalStep_le h1 hu0 m
    have humI := (isOrderIdeal_principalOrderIdeal _).mem_of_nonneg_of_le hum0 hum_le huI
    rw [idealRpow_one h1 hu0 huI, idealRpow_one h1 hum0 humI] at hup
    obtain ⟨N, a, q, ha0, hq_frag, _, _, hu_step⟩ := freudenthalStep_isStep h1 u m
    have hq0 : ∀ i, 0 ≤ q i := fun i ↦ ((hq_frag i).nonneg_of_nonneg h1).1
    have hstep_eq : idealPosMul (1 : UniversalCompletion e he) um p = um * p := by
      dsimp only [um]; rw [hu_step, idealPosMul_comm h1
        (Finset.sum_nonneg fun i _ ↦ smul_nonneg (ha0 i) (hq0 i)) hp0 (hu_step ▸ humI) hpI,
        idealPosMul_sum_right_id h1 hp0 hpI Finset.univ (fun i ↦ a i • q i)
          (fun i _ ↦ smul_nonneg (ha0 i) (hq0 i))
          (fun i _ ↦ (isOrderIdeal_principalOrderIdeal _).mem_of_nonneg_of_le
            (smul_nonneg (ha0 i) (hq0 i))
            (smul_le_smul_of_nonneg_left ((hq_frag i).nonneg_of_nonneg h1).2 (ha0 i))
            ((principalOrderIdeal _).smul_mem (a i) h1I)),
        mul_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hqiI := (hq_frag i).mem_principalOrderIdeal h1
      rw [idealPosMul_smul_right h1 (ha0 i) hp0 (hq0 i) hpI hqiI,
        idealPosMul_fragment_eq_inf h1 hp (hq_frag i),
        mul_comm p (a i • q i), smul_mul_assoc, mul_comm (q i) p,
        frag_mul_frag_id he hp (hq_frag i)]
    refine ⟨?_, ?_⟩
    · calc idealPosMul 1 u p ≤ idealPosMul 1 (um + ε • 1) p :=
            idealPosMul_mono_left h1 huI
              ((principalOrderIdeal _).add_mem humI ((principalOrderIdeal _).smul_mem ε h1I))
              hup hp0
        _ = idealPosMul 1 um p + ε • p := by
            rw [idealPosMul_add_left h1 hum0 (smul_nonneg hε.le h1) hp0 humI
              ((principalOrderIdeal _).smul_mem ε h1I) hpI,
              idealPosMul_smul_left h1 hε.le h1 hp0 h1I hpI, idealPosMul_one_left h1 hp0 hpI]
        _ = um * p + ε • p := by rw [hstep_eq]
        _ ≤ u * p + ε • 1 :=
            add_le_add (mul_mono_right hum_le hp0) (smul_le_smul_of_nonneg_left hp1 hε.le)
    · calc u * p ≤ (um + ε • 1) * p := mul_mono_right hup hp0
        _ = um * p + ε • p := by rw [add_mul, smul_mul_assoc, one_mul]
        _ = idealPosMul 1 um p + ε • p := by rw [hstep_eq]
        _ ≤ idealPosMul 1 u p + ε • 1 :=
            add_le_add (idealPosMul_mono_left h1 humI huI hum_le hp0)
              (smul_le_smul_of_nonneg_left hp1 hε.le)
  exact le_antisymm
    (IsArchimedeanLatticeGroup.le_of_forall_add_pos_smul h1 fun ε hε ↦ (hstep_all ε hε).1)
    (IsArchimedeanLatticeGroup.le_of_forall_add_pos_smul h1 fun ε hε ↦ (hstep_all ε hε).2)

private lemma idealPosMul_one_eq_mul_id {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E]
    {e : E} (he : 0 ≤ e) {u v : UniversalCompletion e he}
    (hu0 : 0 ≤ u) (hv0 : 0 ≤ v) (huI : u ∈ principalOrderIdeal (1 : UniversalCompletion e he))
    (hvI : v ∈ principalOrderIdeal (1 : UniversalCompletion e he)) :
    idealPosMul (1 : UniversalCompletion e he) u v = u * v := by
  let _ : IsArchimedeanLatticeGroup (UniversalCompletion e he) :=
    IsDedekindComplete.isArchimedeanLatticeGroup inferInstance
  have h1 : (0 : UniversalCompletion e he) ≤ 1 := instIsWeakOrderUnitOneUniversalCompletion.nonneg
  have h1I : (1 : UniversalCompletion e he) ∈ principalOrderIdeal (1 : UniversalCompletion e he) :=
    mem_principalOrderIdeal_self _
  obtain ⟨ru, _, hru⟩ := (mem_principalOrderIdeal_iff_of_nonneg h1).mp huI
  rw [abs_of_nonneg hu0] at hru
  obtain ⟨M, hM⟩ := exists_nat_ge ru
  have huM : u ≤ ((M : ℝ) + 1) • (1 : UniversalCompletion e he) :=
    hru.trans (smul_le_smul_of_nonneg_right (by linarith) h1)
  have hM2 : (0 : ℝ) < (M : ℝ) + 2 := by positivity
  have hstep_all : ∀ ε : ℝ, 0 < ε →
      idealPosMul (1 : UniversalCompletion e he) u v ≤ u * v + ε • 1 ∧
      u * v ≤ idealPosMul (1 : UniversalCompletion e he) u v + ε • 1 := by
    intro ε hε
    set δ := ε / ((M : ℝ) + 2)
    have hδ : 0 < δ := div_pos hε hM2
    obtain ⟨m, _, _, hup⟩ := idealRpow_freudenthalStep_error h1 hv0 hvI zero_lt_one hδ
    set vm := freudenthalStep 1 v m
    have hvm0 := freudenthalStep_nonneg h1 v m; have hvm_le := freudenthalStep_le h1 hv0 m
    have hvmI := (isOrderIdeal_principalOrderIdeal _).mem_of_nonneg_of_le hvm0 hvm_le hvI
    rw [idealRpow_one h1 hv0 hvI, idealRpow_one h1 hvm0 hvmI] at hup
    obtain ⟨N, c, p, hc0, hp_frag, _, _, hv_step⟩ := freudenthalStep_isStep h1 v m
    have hp0 : ∀ i, 0 ≤ p i := fun i ↦ ((hp_frag i).nonneg_of_nonneg h1).1
    have hstep_eq : idealPosMul (1 : UniversalCompletion e he) u vm = u * vm := by
      dsimp only [vm]
      rw [hv_step, idealPosMul_sum_right_id h1 hu0 huI Finset.univ (fun i ↦ c i • p i)
        (fun i _ ↦ smul_nonneg (hc0 i) (hp0 i))
        (fun i _ ↦ (isOrderIdeal_principalOrderIdeal _).mem_of_nonneg_of_le
          (smul_nonneg (hc0 i) (hp0 i))
          (smul_le_smul_of_nonneg_left ((hp_frag i).nonneg_of_nonneg h1).2 (hc0 i))
          ((principalOrderIdeal _).smul_mem (c i) h1I)),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [idealPosMul_smul_right h1 (hc0 i) hu0 (hp0 i) huI
          ((hp_frag i).mem_principalOrderIdeal h1),
        idealPosMul_one_frag_id he hu0 huI (hp_frag i), mul_smul_comm]
    have hδM : δ * ((M : ℝ) + 1) ≤ ε :=
      (mul_le_mul_of_nonneg_left (by linarith) hδ.le).trans (div_mul_cancel₀ ε hM2.ne').le
    refine ⟨?_, ?_⟩
    · calc idealPosMul 1 u v ≤ idealPosMul 1 u (vm + δ • 1) :=
            idealPosMul_mono_right h1 huI hv0 hup
        _ = idealPosMul 1 u vm + δ • u := by
            rw [idealPosMul_add_right h1 hu0 hvm0 (smul_nonneg hδ.le h1) huI hvmI
              ((principalOrderIdeal _).smul_mem δ h1I),
              idealPosMul_smul_right h1 hδ.le hu0 h1 huI h1I, idealPosMul_one_right h1 hu0 huI]
        _ = u * vm + δ • u := by rw [hstep_eq]
        _ ≤ u * v + δ • (((M : ℝ) + 1) • 1) :=
            add_le_add (mul_mono_left hu0 hvm_le) (smul_le_smul_of_nonneg_left huM hδ.le)
        _ ≤ u * v + ε • 1 := by
            rw [smul_smul]; exact add_le_add le_rfl (smul_le_smul_of_nonneg_right hδM h1)
    · calc u * v ≤ u * (vm + δ • 1) := mul_mono_left hu0 hup
        _ = u * vm + δ • u := by rw [mul_add, mul_smul_comm, mul_one]
        _ = idealPosMul 1 u vm + δ • u := by rw [hstep_eq]
        _ ≤ idealPosMul 1 u v + δ • (((M : ℝ) + 1) • 1) :=
            add_le_add (idealPosMul_mono_right h1 huI hvm0 hvm_le)
              (smul_le_smul_of_nonneg_left huM hδ.le)
        _ ≤ idealPosMul 1 u v + ε • 1 := by
            rw [smul_smul]; exact add_le_add le_rfl (smul_le_smul_of_nonneg_right hδM h1)
  exact le_antisymm
    (IsArchimedeanLatticeGroup.le_of_forall_add_pos_smul h1 fun ε hε ↦ (hstep_all ε hε).1)
    (IsArchimedeanLatticeGroup.le_of_forall_add_pos_smul h1 fun ε hε ↦ (hstep_all ε hε).2)

private lemma idealRpow_smul_id {X : Type*} [AddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X] [IsDedekindComplete X]
    {e x : X} (he : 0 ≤ e) {c : ℝ} (hc : 0 ≤ c) (hx0 : 0 ≤ x)
    (hxI : x ∈ principalOrderIdeal e) {q : ℝ} (hq : 0 < q) :
    idealRpow e (c • x) q = (c ^ q) • idealRpow e x q := by
  have h1 : idealRpow e (c • e) q = (c ^ q) • e := by
    have h := idealRpow_step_fn he ![c] (fun i ↦ by fin_cases i; exact hc)
      ![e] (fun i ↦ by fin_cases i; exact isFragment_self e)
      (fun i j hij ↦ absurd (Subsingleton.elim i j) hij) (by simp) hq
    simpa using h
  have hmul_c : c • x = idealPosMul e (c • e) x := by
    rw [idealPosMul_smul_left he hc he hx0 (mem_principalOrderIdeal_self e) hxI,
      idealPosMul_one_left he hx0 hxI]
  rw [hmul_c, idealRpow_mul he (smul_nonneg hc he) hx0
      ((principalOrderIdeal e).smul_mem c (mem_principalOrderIdeal_self e)) hxI hq, h1,
    idealPosMul_smul_left he (Real.rpow_nonneg hc q) he (idealRpow_nonneg he hx0 hxI hq)
      (mem_principalOrderIdeal_self e) (idealRpow_mem_principalOrderIdeal he hx0 hxI hq),
    idealPosMul_one_left he (idealRpow_nonneg he hx0 hxI hq)
      (idealRpow_mem_principalOrderIdeal he hx0 hxI hq)]

private lemma univRpow_fragment_mul_id {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E]
    {e : E} (he : 0 ≤ e) {p a : UniversalCompletion e he}
    (hp : IsFragment p 1) (ha : 0 ≤ a) {q : ℝ} (hq : 0 < q) :
    univRpow e (p * a) q = p * univRpow e a q := by
  let _ : IsArchimedeanLatticeGroup (UniversalCompletion e he) :=
    IsDedekindComplete.isArchimedeanLatticeGroup inferInstance
  have h1 : (0 : UniversalCompletion e he) ≤ 1 := instIsWeakOrderUnitOneUniversalCompletion.nonneg
  have hp0 : 0 ≤ p := (hp.nonneg_of_nonneg h1).1
  have hpI : p ∈ principalOrderIdeal (1 : UniversalCompletion e he) :=
    hp.mem_principalOrderIdeal h1
  let an : ℕ → UniversalCompletion e he := fun n ↦ a ⊓ ((n : ℝ) • 1)
  have han0 : ∀ n, 0 ≤ an n := fun n ↦ le_inf ha (smul_nonneg (Nat.cast_nonneg n) h1)
  have hanI : ∀ n, an n ∈ principalOrderIdeal (1 : UniversalCompletion e he) := fun n ↦
    (isOrderIdeal_principalOrderIdeal _).mem_of_nonneg_of_le (han0 n) inf_le_right
      ((principalOrderIdeal _).smul_mem _ (mem_principalOrderIdeal_self _))
  have hlub_a : IsLUB (Set.range an) a :=
    isLUB_inf_nsmul_unit_id instIsWeakOrderUnitOneUniversalCompletion ha
  have hlub_pa : IsLUB (Set.range fun n ↦ p * an n) (p * a) := isLUB_mul_left_univ_id hp0 hlub_a
  have hlub_lhs : IsLUB (Set.range fun n ↦ univRpow e (p * an n) q) (univRpow e (p * a) q) :=
    univRpow_orderContinuous_below he hq (fun n ↦ IsFAlgebra.mul_nonneg hp0 (han0 n)) hlub_pa
  have hlub_rq : IsLUB (Set.range fun n ↦ univRpow e (an n) q) (univRpow e a q) :=
    univRpow_orderContinuous_below he hq han0 hlub_a
  have hlub_rhs : IsLUB (Set.range fun n ↦ p * univRpow e (an n) q) (p * univRpow e a q) :=
    isLUB_mul_left_univ_id hp0 hlub_rq
  have hstep : ∀ n : ℕ, univRpow e (p * an n) q = p * univRpow e (an n) q := fun n ↦ by
    have hpa_I : p * an n ∈ principalOrderIdeal (1 : UniversalCompletion e he) := by
      rw [← idealPosMul_one_eq_mul_id he hp0 (han0 n) hpI (hanI n)]
      exact idealPosMul_mem_principalOrderIdeal h1 hpI (han0 n) (hanI n)
    rw [univRpow_eq_idealRpow he (IsFAlgebra.mul_nonneg hp0 (han0 n)) hpa_I hq,
      univRpow_eq_idealRpow he (han0 n) (hanI n) hq,
      ← idealPosMul_one_eq_mul_id he hp0 (han0 n) hpI (hanI n),
      idealRpow_mul h1 hp0 (han0 n) hpI (hanI n) hq,
      idealRpow_fragment h1 hp hq,
      idealPosMul_one_eq_mul_id he hp0 (idealRpow_nonneg h1 (han0 n) (hanI n) hq) hpI
        (idealRpow_mem_principalOrderIdeal h1 (han0 n) (hanI n) hq)]
  have hlub_lhs' : IsLUB (Set.range fun n ↦ p * univRpow e (an n) q) (univRpow e (p * a) q) := by
    convert hlub_lhs using 1; ext z; simp [hstep]
  exact hlub_lhs'.unique hlub_rhs

private lemma isLUB_compOf_nat_sub_posPart_univ {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E]
    {e : E} {he : 0 ≤ e} (x : UniversalCompletion e he) :
    IsLUB (Set.range fun n : ℕ ↦
      compOf (1 : UniversalCompletion e he) (((n : ℝ) • 1 - |x|)⁺)) 1 := by
  let _ : IsArchimedeanLatticeGroup (UniversalCompletion e he) :=
    IsDedekindComplete.isArchimedeanLatticeGroup inferInstance
  have h1 : (0 : UniversalCompletion e he) ≤ 1 := instIsWeakOrderUnitOneUniversalCompletion.nonneg
  let c : ℕ → UniversalCompletion e he := fun n ↦ compOf 1 (((n : ℝ) • 1 - |x|)⁺)
  refine ⟨by
    rintro _ ⟨n, rfl⟩
    exact ((isFragment_compOf 1 _).nonneg_of_nonneg h1).2, fun w hw ↦ ?_⟩
  set z := (1 : UniversalCompletion e he) - (w ⊓ 1)
  have hz0 : 0 ≤ z := sub_nonneg.mpr inf_le_right
  have hz1 : z ≤ 1 := sub_le_self _ (le_inf ((hw ⟨0, rfl⟩).trans' (compOf_nonneg h1 _)) h1)
  have hle_nsmul : ∀ n : ℕ, n • compOf (1 : UniversalCompletion e he) z ≤ |x| := fun n ↦ by
    have hc_le : c n ≤ w ⊓ 1 :=
      le_inf (hw ⟨n, rfl⟩) ((isFragment_compOf 1 _).nonneg_of_nonneg h1).2
    have hz_le_compl : z ≤ 1 - c n := sub_le_sub_left hc_le 1
    have hdisj_zc : Disjoint z (c n) :=
      disjoint_of_abs_le_left
        (by
          rw [abs_of_nonneg hz0,
            abs_of_nonneg (sub_nonneg.mpr ((isFragment_compOf 1 _).nonneg_of_nonneg h1).2)]
          exact hz_le_compl)
        ((isFragment_iff _ _).mp (isFragment_compOf 1 _)).symm
    have hinf_zc : z ⊓ c n = 0 := (disjoint_iff_of_nonneg hz0 (compOf_nonneg h1 _)).mp hdisj_zc
    set y := (((n : ℝ) • (1 : UniversalCompletion e he) - |x|)⁺)
    have hy0 : 0 ≤ y := posPart_nonneg _
    have h1y_le : (1 : UniversalCompletion e he) ⊓ y ≤ c n :=
      (isLUB_inf_nsmul_compOf h1 hy0).1 ⟨1, by simp⟩
    have hinf_zy : z ⊓ y = 0 := by
      have hle : z ⊓ y ≤ z ⊓ c n := by
        calc z ⊓ y = (z ⊓ 1) ⊓ y := by rw [inf_eq_left.mpr hz1]
          _ = z ⊓ (1 ⊓ y) := inf_assoc z 1 y
          _ ≤ z ⊓ c n := inf_le_inf_left z h1y_le
      exact le_antisymm (hle.trans_eq hinf_zc) (le_inf hz0 hy0)
    have hp0 : principalBandProj z y = 0 := by
      rw [principalBandProj_def]
      exact (bandProj_eq_zero_iff _).mpr fun v hv ↦
        (disjoint_of_mem_principalBand_id hv ((disjoint_iff_of_nonneg hz0 hy0).mpr hinf_zy)).symm
    have hle0 : principalBandProj z ((n : ℝ) • 1 - |x|) ≤ 0 :=
      (bandProj_mono (principalBand z) _ (le_sup_left : _ ≤ y)).trans_eq hp0
    rw [map_sub, map_smul, sub_nonpos] at hle0
    have hcomp_eq : principalBandProj z (1 : UniversalCompletion e he) = compOf 1 z := rfl
    rw [hcomp_eq, Nat.cast_smul_eq_nsmul ℝ n (compOf 1 z)] at hle0
    exact hle0.trans (bandProj_le _ _ (abs_nonneg x))
  have hcomp0 : compOf (1 : UniversalCompletion e he) z = 0 :=
    IsArchimedeanLatticeGroup.eq_zero_of_forall_nsmul_le (compOf_nonneg h1 z) (abs_nonneg x)
      hle_nsmul
  have hz_eq0 : z = 0 := by
    have h1z : (1 : UniversalCompletion e he) ⊓ z ≤ compOf 1 z :=
      (isLUB_inf_nsmul_compOf h1 hz0).1 ⟨1, by simp⟩
    rw [hcomp0, inf_eq_right.mpr hz1] at h1z
    exact le_antisymm h1z hz0
  exact (sub_eq_zero.mp hz_eq0).symm ▸ inf_le_left

private lemma compOf_posPart_sub_mul_le {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E]
    {e : E} (he : 0 ≤ e) {w : UniversalCompletion e he} (hw : 0 ≤ w) (M : ℕ) :
    compOf (1 : UniversalCompletion e he) (((M : ℝ) • 1 - w)⁺) * w ≤ (M : ℝ) • 1 := by
  let _ : IsArchimedeanLatticeGroup (UniversalCompletion e he) :=
    IsDedekindComplete.isArchimedeanLatticeGroup inferInstance
  have h1 : (0 : UniversalCompletion e he) ≤ 1 := instIsWeakOrderUnitOneUniversalCompletion.nonneg
  set d : UniversalCompletion e he := (M : ℝ) • 1 - w
  set c : UniversalCompletion e he := compOf 1 (d⁺)
  have hc_frag : IsFragment c 1 := isFragment_compOf 1 _
  have hc0 : 0 ≤ c := (hc_frag.nonneg_of_nonneg h1).1
  have hc1 : c ≤ 1 := (hc_frag.nonneg_of_nonneg h1).2
  have hcI : c ∈ principalOrderIdeal (1 : UniversalCompletion e he) :=
    hc_frag.mem_principalOrderIdeal h1
  have hc_disj_neg : Disjoint c (d⁻) := by
    rw [disjoint_iff_of_nonneg hc0 (negPart_nonneg d)]
    have hlub_d := isLUB_inf_nsmul_compOf h1 (posPart_nonneg d)
    have hdisj_pn := posPart_inf_negPart_eq_zero d
    have hall_n : ∀ n : ℕ, ((1 : UniversalCompletion e he) ⊓ (n • d⁺)) ⊓ d⁻ = 0 := fun n ↦ by
      have hle1 : (1 ⊓ (n • d⁺)) ⊓ d⁻ ≤ (n • d⁺) ⊓ d⁻ := inf_le_inf_right _ inf_le_right
      have hdisj_n := disjoint_smul_left (n : ℝ)
        ((disjoint_iff_of_nonneg (posPart_nonneg d) (negPart_nonneg d)).mpr hdisj_pn)
      rw [Nat.cast_smul_eq_nsmul] at hdisj_n
      exact le_antisymm
        (hle1.trans_eq ((disjoint_iff_of_nonneg (nsmul_nonneg (posPart_nonneg d) n)
          (negPart_nonneg d)).mp hdisj_n))
        (le_inf (le_inf h1 (nsmul_nonneg (posPart_nonneg d) n)) (negPart_nonneg d))
    have hlub_inf := isLUB_image_inf_right hlub_d (d⁻)
    exact le_antisymm (hlub_inf.2 (by rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩; exact (hall_n n).le))
      (le_inf hc0 (negPart_nonneg d))
  have hproj_neg : principalBandProj c (d⁻) = 0 := by
    rw [principalBandProj_def]
    exact (bandProj_eq_zero_iff _).mpr fun y hy ↦
      (disjoint_of_mem_principalBand_id hy hc_disj_neg).symm
  have hproj_d : 0 ≤ principalBandProj c d := by
    conv_rhs => rw [← posPart_sub_negPart d]
    rw [map_sub, hproj_neg, sub_zero]
    exact bandProj_nonneg (principalBand c) _ (posPart_nonneg d)
  dsimp only [d] at hproj_d
  rw [map_sub, map_smul, sub_nonneg] at hproj_d
  have hproj_one : principalBandProj c (1 : UniversalCompletion e he) = c := by
    rw [← compOf_def, compOf_eq_self_of_isFragment hc_frag]
  rw [hproj_one] at hproj_d
  have hproj_w_le : principalBandProj c w ≤ (M : ℝ) • 1 :=
    hproj_d.trans (smul_le_smul_of_nonneg_left hc1 (Nat.cast_nonneg M))
  let wk : ℕ → UniversalCompletion e he := fun k ↦ w ⊓ ((k : ℝ) • 1)
  have hwk0 : ∀ k, 0 ≤ wk k := fun k ↦ le_inf hw (smul_nonneg (Nat.cast_nonneg k) h1)
  have hwkI : ∀ k, wk k ∈ principalOrderIdeal (1 : UniversalCompletion e he) := fun k ↦
    (isOrderIdeal_principalOrderIdeal _).mem_of_nonneg_of_le (hwk0 k) inf_le_right
      ((principalOrderIdeal _).smul_mem _ (mem_principalOrderIdeal_self _))
  have hlub_wk : IsLUB (Set.range fun k ↦ c * wk k) (c * w) :=
    isLUB_mul_left_univ_id hc0
      (isLUB_inf_nsmul_unit_id instIsWeakOrderUnitOneUniversalCompletion hw)
  refine hlub_wk.2 ?_
  rintro _ ⟨k, rfl⟩
  have hmul_eq : c * wk k = principalBandProj c (wk k) := by
    rw [← idealPosMul_one_eq_mul_id he hc0 (hwk0 k) hcI (hwkI k),
      idealPosMul_fragment_eq_principalBandProj h1 hc_frag (hwk0 k)]
  dsimp only
  rw [hmul_eq]
  exact (bandProj_mono (principalBand c) _ inf_le_left).trans hproj_w_le

private lemma exists_pos_fragment_le_of_pos_le_unit_id {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E]
    {e : E} (he : 0 ≤ e) {a : UniversalCompletion e he} (ha0 : 0 ≤ a) (ha_pos : 0 < a) :
    ∃ (k : ℕ) (b : UniversalCompletion e he),
      IsFragment b 1 ∧ 0 < b ∧ (((k + 1 : ℕ) : ℝ)⁻¹) • b ≤ a := by
  let _ : IsArchimedeanLatticeGroup (UniversalCompletion e he) :=
    IsDedekindComplete.isArchimedeanLatticeGroup inferInstance
  have h1 : (0 : UniversalCompletion e he) ≤ 1 := instIsWeakOrderUnitOneUniversalCompletion.nonneg
  let bk : ℕ → UniversalCompletion e he :=
    fun k ↦ compOf (1 : UniversalCompletion e he)
      (a - (((k + 1 : ℕ) : ℝ)⁻¹) • (1 : UniversalCompletion e he))⁺
  have hex_k : ∃ k : ℕ, bk k ≠ 0 := by
    by_contra! hall
    have ha_le_inv : ∀ k : ℕ,
        a ≤ (((k + 1 : ℕ) : ℝ)⁻¹) • (1 : UniversalCompletion e he) := by
      intro k
      have h0 : bk k = 0 := hall k
      have hinf0 : (1 : UniversalCompletion e he) ⊓
          (a - (((k + 1 : ℕ) : ℝ)⁻¹) • (1 : UniversalCompletion e he))⁺ = 0 := by
        have hle := ((isLUB_inf_nsmul_compOf h1
          (posPart_nonneg (a - (((k + 1 : ℕ) : ℝ)⁻¹) • (1 : UniversalCompletion e he)))).1
          ⟨1, rfl⟩).trans_eq h0
        simp only [one_smul] at hle
        exact le_antisymm hle (le_inf h1 (posPart_nonneg _))
      have hpos0 : (a - (((k + 1 : ℕ) : ℝ)⁻¹) • (1 : UniversalCompletion e he))⁺ = 0 :=
        instIsWeakOrderUnitOneUniversalCompletion.eq_zero_of_inf_abs_eq_zero
          (by rwa [abs_of_nonneg (posPart_nonneg _), inf_comm])
      exact sub_nonpos.mp (posPart_eq_zero.mp hpos0)
    have hnsmul : ∀ n : ℕ, n • a ≤ (1 : UniversalCompletion e he) := by
      intro n
      rcases n with _ | n
      · simpa using h1
      · have h1' := smul_le_smul_of_nonneg_left (ha_le_inv n) (Nat.cast_nonneg (α := ℝ) (n + 1))
        rw [smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)),
          one_smul, Nat.cast_smul_eq_nsmul] at h1'
        exact h1'
    exact ha_pos.ne' (IsArchimedeanLatticeGroup.eq_zero_of_forall_nsmul_le ha0 h1 hnsmul)
  obtain ⟨k, hbk_ne⟩ := hex_k
  refine ⟨k, bk k, isFragment_compOf 1 _,
    lt_of_le_of_ne ((isFragment_compOf 1 _).nonneg_of_nonneg h1).1 (Ne.symm hbk_ne), ?_⟩
  set d := a - (((k + 1 : ℕ) : ℝ)⁻¹) • (1 : UniversalCompletion e he)
  have hproj_d : principalBandProj (d⁺) d = d⁺ := principalBandProj_posPart_self_id d
  have hproj0 : 0 ≤ principalBandProj (d⁺) d := by rw [hproj_d]; exact posPart_nonneg d
  dsimp only [d] at hproj0
  rw [map_sub, map_smul, sub_nonneg, ← compOf_def] at hproj0
  exact hproj0.trans (bandProj_le (principalBand _) _ ha0)

end Helpers

section LpToLInftyIdent

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E] {e : E} {T : E →ₗ[ℝ] E}

private lemma lInfty_exp_mul_fragment_le_of_lpNorm_eq (hT : ConditionalRieszTriple E e T)
    {f g : UniversalCompletion e hT.nonneg_unit}
    (hf : f ∈ principalOrderIdeal (1 : UniversalCompletion e hT.nonneg_unit))
    (hg : g ∈ principalOrderIdeal (1 : UniversalCompletion e hT.nonneg_unit))
    (heq : ∀ q : ℝ, 1 < q → hT.lpNorm q f = hT.lpNorm q g)
    {p : UniversalCompletion e hT.nonneg_unit} (hp_frag : IsFragment p 1)
    {ε : ℝ} (hε : 0 < ε)
    (hp_le_g : (hT.lInftyNorm f + ε • (1 : UniversalCompletion e hT.nonneg_unit)) * p ≤ |g|)
    {q : ℝ} (hq : 1 < q) :
    idealRpow (1 : UniversalCompletion e hT.nonneg_unit)
        (hT.lInftyNorm f + ε • (1 : UniversalCompletion e hT.nonneg_unit)) q *
      hT.extCondExpPos p ≤
    idealRpow (1 : UniversalCompletion e hT.nonneg_unit) (hT.lInftyNorm f) q := by
  have h1 : (0 : UniversalCompletion e hT.nonneg_unit) ≤ 1 :=
    instIsWeakOrderUnitOneUniversalCompletion.nonneg
  have h1I : (1 : UniversalCompletion e hT.nonneg_unit) ∈
      principalOrderIdeal (1 : UniversalCompletion e hT.nonneg_unit) :=
    mem_principalOrderIdeal_self _
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq_inv0 : 0 < 1 / q := one_div_pos.mpr hq0
  have hf_inf := ConditionalRieszTriple.principalOrderIdeal_one_le_lInftySpace hT hf
  have hg_inf := ConditionalRieszTriple.principalOrderIdeal_one_le_lInftySpace hT hg
  have hw0 : 0 ≤ hT.lInftyNorm f := ConditionalRieszTriple.lInftyNorm_nonneg hT hf_inf
  have hfw : |f| ≤ hT.lInftyNorm f := ConditionalRieszTriple.abs_le_lInftyNorm hT hf_inf
  obtain ⟨u, hu0, huR, hu_eq⟩ := ConditionalRieszTriple.lInftyNorm_mem_range_extCondExp hT hf_inf
  obtain ⟨rf, hrf0, hrf⟩ := (mem_principalOrderIdeal_iff_of_nonneg h1).mp hf
  have hwI : hT.lInftyNorm f ∈ principalOrderIdeal (1 : UniversalCompletion e hT.nonneg_unit) :=
    (isOrderIdeal_principalOrderIdeal _).mem_of_nonneg_of_le hw0
      (ConditionalRieszTriple.lInftyNorm_le_of_abs_le_smul hT hrf0 hrf)
      ((principalOrderIdeal _).smul_mem _ h1I)
  have hfI : |f| ∈ principalOrderIdeal (1 : UniversalCompletion e hT.nonneg_unit) :=
    (isOrderIdeal_principalOrderIdeal _).mem_of_nonneg_of_le (abs_nonneg f) hfw hwI
  have hgI : |g| ∈ principalOrderIdeal (1 : UniversalCompletion e hT.nonneg_unit) :=
    (isOrderIdeal_principalOrderIdeal _).abs_mem hg
  have hp0 : 0 ≤ p := (hp_frag.nonneg_of_nonneg h1).1
  have hpI : p ∈ principalOrderIdeal (1 : UniversalCompletion e hT.nonneg_unit) :=
    hp_frag.mem_principalOrderIdeal h1
  let _ : IsWeakOrderUnit e := hT.isWeakOrderUnit
  have h1_cone : (1 : UniversalCompletion e hT.nonneg_unit) ∈ hT.l1Cone := by
    rw [← univEmbed_unit e]; exact ConditionalRieszTriple.univEmbed_mem_l1Cone hT hT.nonneg_unit
  have h_exp_eq : hT.extCondExpPos (univRpow e |f| q) = hT.extCondExpPos (univRpow e |g| q) := by
    have hpow_I : ∀ {h : UniversalCompletion e hT.nonneg_unit},
        |h| ∈ principalOrderIdeal (1 : UniversalCompletion e hT.nonneg_unit) →
        hT.extCondExpPos (univRpow e |h| q) ∈
          principalOrderIdeal (1 : UniversalCompletion e hT.nonneg_unit) := by
      intro h hhI
      obtain ⟨rh, hrh0, hrh⟩ := (mem_principalOrderIdeal_iff_of_nonneg h1).mp hhI
      rw [abs_abs] at hrh
      have hh_cone : univRpow e |h| q ∈ hT.l1Cone :=
        ConditionalRieszTriple.mem_l1Cone_of_nonneg_of_le hT
          (univRpow_nonneg hT.nonneg_unit (abs_nonneg h) hq0)
          ((univRpow_mono hT.nonneg_unit (abs_nonneg h) hrh hq0).trans_eq (by
            rw [univRpow_smul hT.nonneg_unit hrh0 h1 hq0,
              univRpow_fragment hT.nonneg_unit (isFragment_self 1) hq0]))
          ((ConditionalRieszTriple.extCondExpPos_smul hT (Real.rpow_nonneg hrh0 q) h1_cone).1)
      refine (mem_principalOrderIdeal_iff_of_nonneg h1).mpr
        ⟨rh ^ q, Real.rpow_nonneg hrh0 q, ?_⟩
      rw [abs_of_nonneg (ConditionalRieszTriple.extCondExpPos_nonneg hT hh_cone)]
      calc hT.extCondExpPos (univRpow e |h| q)
          ≤ hT.extCondExpPos ((rh ^ q) • (1 : UniversalCompletion e hT.nonneg_unit)) :=
            ConditionalRieszTriple.extCondExpPos_mono hT
              (univRpow_nonneg hT.nonneg_unit (abs_nonneg h) hq0)
              ((univRpow_mono hT.nonneg_unit (abs_nonneg h) hrh hq0).trans_eq (by
                rw [univRpow_smul hT.nonneg_unit hrh0 h1 hq0,
                  univRpow_fragment hT.nonneg_unit (isFragment_self 1) hq0]))
              ((ConditionalRieszTriple.extCondExpPos_smul hT (Real.rpow_nonneg hrh0 q) h1_cone).1)
        _ = (rh ^ q) • 1 := by
            rw [(ConditionalRieszTriple.extCondExpPos_smul hT
              (Real.rpow_nonneg hrh0 q) h1_cone).2, ← univEmbed_unit e,
              ConditionalRieszTriple.extCondExpPos_univEmbed hT hT.nonneg_unit, hT.map_unit]
    have hf_cone := (ConditionalRieszTriple.mem_lpSpace_iff hT hq.le).mp
      (ConditionalRieszTriple.lInftySpace_le_lpSpace hT hq.le hf_inf)
    have hg_cone := (ConditionalRieszTriple.mem_lpSpace_iff hT hq.le).mp
      (ConditionalRieszTriple.lInftySpace_le_lpSpace hT hq.le hg_inf)
    have hTf0 := ConditionalRieszTriple.extCondExpPos_nonneg hT hf_cone
    have hTg0 := ConditionalRieszTriple.extCondExpPos_nonneg hT hg_cone
    have hTfI := hpow_I hfI
    have hTgI := hpow_I hgI
    have hpow_q :=
      congrArg (fun x ↦ idealRpow (1 : UniversalCompletion e hT.nonneg_unit) x q) (heq q hq)
    simp_rw [ConditionalRieszTriple.lpNorm_def] at hpow_q
    rwa [univRpow_eq_idealRpow hT.nonneg_unit hTf0 hTfI hq_inv0,
      univRpow_eq_idealRpow hT.nonneg_unit hTg0 hTgI hq_inv0,
      idealRpow_rpow h1 hTf0 hTfI hq_inv0 hq0,
      idealRpow_rpow h1 hTg0 hTgI hq_inv0 hq0,
      one_div_mul_cancel hq0.ne',
      idealRpow_one h1 hTf0 hTfI, idealRpow_one h1 hTg0 hTgI] at hpow_q
  have hwe0 : 0 ≤ hT.lInftyNorm f + ε • (1 : UniversalCompletion e hT.nonneg_unit) :=
    add_nonneg hw0 (smul_nonneg hε.le h1)
  have hweI : hT.lInftyNorm f + ε • (1 : UniversalCompletion e hT.nonneg_unit) ∈
      principalOrderIdeal (1 : UniversalCompletion e hT.nonneg_unit) :=
    (principalOrderIdeal _).add_mem hwI ((principalOrderIdeal _).smul_mem ε h1I)
  have hweq0 := idealRpow_nonneg h1 hwe0 hweI hq0
  have hweqI := idealRpow_mem_principalOrderIdeal h1 hwe0 hweI hq0
  have h1' : univRpow e ((hT.lInftyNorm f + ε • 1) * p) q ≤ univRpow e |g| q :=
    univRpow_mono hT.nonneg_unit (IsFAlgebra.mul_nonneg hwe0 hp0) hp_le_g hq0
  have h2' := ConditionalRieszTriple.extCondExpPos_mono hT
    (univRpow_nonneg hT.nonneg_unit (IsFAlgebra.mul_nonneg hwe0 hp0) hq0) h1'
    ((ConditionalRieszTriple.mem_lpSpace_iff hT hq.le).mp
      (ConditionalRieszTriple.lInftySpace_le_lpSpace hT hq.le hg_inf))
  rw [← h_exp_eq] at h2'
  have h3' : hT.extCondExpPos (univRpow e |f| q) ≤
      idealRpow (1 : UniversalCompletion e hT.nonneg_unit) (hT.lInftyNorm f) q := by
    have hu_rpow :=
      ConditionalRieszTriple.range_extCondExp_univRpow_mem_l1Cone hT huR hu0 hq0
    rw [hu_eq] at hu_rpow
    calc hT.extCondExpPos (univRpow e |f| q)
        ≤ hT.extCondExpPos (univRpow e (hT.lInftyNorm f) q) :=
          ConditionalRieszTriple.extCondExpPos_mono hT
            (univRpow_nonneg hT.nonneg_unit (abs_nonneg f) hq0)
            (univRpow_mono hT.nonneg_unit (abs_nonneg f) hfw hq0) hu_rpow.1
      _ = univRpow e (hT.lInftyNorm f) q := hu_rpow.2
      _ = idealRpow (1 : UniversalCompletion e hT.nonneg_unit) (hT.lInftyNorm f) q :=
          univRpow_eq_idealRpow hT.nonneg_unit hw0 hwI hq0
  have h4' := h2'.trans h3'
  have h_mul_rpow : idealRpow (1 : UniversalCompletion e hT.nonneg_unit)
      ((hT.lInftyNorm f + ε • 1) * p) q =
      idealRpow (1 : UniversalCompletion e hT.nonneg_unit) (hT.lInftyNorm f + ε • 1) q * p := by
    rw [← idealPosMul_one_eq_mul_id hT.nonneg_unit hwe0 hp0 hweI hpI,
      ← idealPosMul_one_eq_mul_id hT.nonneg_unit hweq0 hp0 hweqI hpI,
      idealRpow_mul h1 hwe0 hp0 hweI hpI hq0, idealRpow_fragment h1 hp_frag hq0]
  have hwep_I : (hT.lInftyNorm f + ε • (1 : UniversalCompletion e hT.nonneg_unit)) * p ∈
      principalOrderIdeal (1 : UniversalCompletion e hT.nonneg_unit) := by
    rw [← idealPosMul_one_eq_mul_id hT.nonneg_unit hwe0 hp0 hweI hpI]
    exact idealPosMul_mem_principalOrderIdeal h1 hweI hp0 hpI
  have hp_cone : p ∈ hT.l1Cone :=
    ConditionalRieszTriple.mem_l1Cone_of_nonneg_of_le hT hp0
      (hp_frag.nonneg_of_nonneg h1).2 h1_cone
  let hT1 := ConditionalRieszTriple.conditionalRieszTriple_extCondExp hT
  let u_we : ↥hT.l1Space := u + ε • hT.l1Unit
  have hu_weR : u_we ∈ LinearMap.range hT.extCondExp :=
    (LinearMap.range hT.extCondExp).add_mem huR
      ((LinearMap.range hT.extCondExp).smul_mem ε hT1.unit_mem_range)
  have hu_we0 : 0 ≤ u_we := add_nonneg hu0 (smul_nonneg hε.le hT1.nonneg_unit)
  have hu_we_rpow :=
    ConditionalRieszTriple.range_extCondExp_univRpow_mem_l1Cone hT hu_weR hu_we0 hq0
  have hu_we_val : univRpow e u_we.val q =
      idealRpow (1 : UniversalCompletion e hT.nonneg_unit) (hT.lInftyNorm f + ε • 1) q := by
    have hval : u_we.val = hT.lInftyNorm f + ε • 1 := by
      change u.val + ε • (1 : UniversalCompletion e hT.nonneg_unit) = _; rw [hu_eq]
    rw [hval, univRpow_eq_idealRpow hT.nonneg_unit hwe0 hweI hq0]
  let ur : ↥hT.l1Space := ⟨univRpow e u_we.val q, by
    rw [ConditionalRieszTriple.mem_l1Space_iff,
      abs_of_nonneg (univRpow_nonneg hT.nonneg_unit hu_we0 hq0)]
    exact hu_we_rpow.1⟩
  have hurR : ur ∈ LinearMap.range hT.extCondExp := ⟨ur, by
    apply Subtype.ext
    rw [ConditionalRieszTriple.extCondExp_of_nonneg hT
      (univRpow_nonneg hT.nonneg_unit hu_we0 hq0)]
    exact hu_we_rpow.2⟩
  have h_ext_pull :=
    (ConditionalRieszTriple.extCondExpPos_mul_of_mem_range_extCondExp hT
      hurR (univRpow_nonneg hT.nonneg_unit hu_we0 hq0) hp_cone).2
  change hT.extCondExpPos (univRpow e u_we.val q * p) = univRpow e u_we.val q * hT.extCondExpPos p
    at h_ext_pull
  rw [hu_we_val] at h_ext_pull
  rwa [univRpow_eq_idealRpow hT.nonneg_unit (IsFAlgebra.mul_nonneg hwe0 hp0) hwep_I hq0,
    h_mul_rpow, h_ext_pull] at h4'

private lemma lInftyNorm_le_of_forall_lpNorm_eq_of_mem_principalOrderIdeal
    (hT : ConditionalRieszTriple E e T)
    {f g : UniversalCompletion e hT.nonneg_unit}
    (hf : f ∈ principalOrderIdeal (1 : UniversalCompletion e hT.nonneg_unit))
    (hg : g ∈ principalOrderIdeal (1 : UniversalCompletion e hT.nonneg_unit))
    (heq : ∀ q : ℝ, 1 < q → hT.lpNorm q f = hT.lpNorm q g) :
    hT.lInftyNorm g ≤ hT.lInftyNorm f := by
  let _ : IsWeakOrderUnit e := hT.isWeakOrderUnit
  let _ : IsArchimedeanLatticeGroup (UniversalCompletion e hT.nonneg_unit) :=
    IsDedekindComplete.isArchimedeanLatticeGroup inferInstance
  have h1 : (0 : UniversalCompletion e hT.nonneg_unit) ≤ 1 :=
    instIsWeakOrderUnitOneUniversalCompletion.nonneg
  have h1I : (1 : UniversalCompletion e hT.nonneg_unit) ∈
      principalOrderIdeal (1 : UniversalCompletion e hT.nonneg_unit) :=
    mem_principalOrderIdeal_self _
  have hf_inf := ConditionalRieszTriple.principalOrderIdeal_one_le_lInftySpace hT hf
  set w := hT.lInftyNorm f
  have hw0 : 0 ≤ w := ConditionalRieszTriple.lInftyNorm_nonneg hT hf_inf
  obtain ⟨u_f, _, hu_fR, hu_f_eq⟩ :=
    ConditionalRieszTriple.lInftyNorm_mem_range_extCondExp hT hf_inf
  obtain ⟨rf, hrf0, hrf⟩ := (mem_principalOrderIdeal_iff_of_nonneg h1).mp hf
  have hw_le_rf : w ≤ rf • (1 : UniversalCompletion e hT.nonneg_unit) :=
    ConditionalRieszTriple.lInftyNorm_le_of_abs_le_smul hT hrf0 hrf
  have hwI : w ∈ principalOrderIdeal (1 : UniversalCompletion e hT.nonneg_unit) :=
    (isOrderIdeal_principalOrderIdeal _).mem_of_nonneg_of_le hw0 hw_le_rf
      ((principalOrderIdeal _).smul_mem _ h1I)
  obtain ⟨M, hM⟩ := exists_nat_ge rf
  have hwM : w ≤ ((M : ℝ) + 1) • (1 : UniversalCompletion e hT.nonneg_unit) :=
    hw_le_rf.trans (smul_le_smul_of_nonneg_right (by linarith) h1)
  have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have habs_g_le_w : |g| ≤ w := by
    refine IsArchimedeanLatticeGroup.le_of_forall_add_pos_smul h1 fun ε hε ↦ ?_
    set p := compOf (1 : UniversalCompletion e hT.nonneg_unit) ((|g| - (w + ε • 1))⁺)
    have hp_frag : IsFragment p 1 := isFragment_compOf 1 _
    have hp0 : 0 ≤ p := (hp_frag.nonneg_of_nonneg h1).1
    have hpI : p ∈ principalOrderIdeal (1 : UniversalCompletion e hT.nonneg_unit) :=
      hp_frag.mem_principalOrderIdeal h1
    have hp_eq_zero : p = 0 := by
      by_contra hp_ne
      have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp_ne)
      have h1_cone : (1 : UniversalCompletion e hT.nonneg_unit) ∈ hT.l1Cone := by
        rw [← univEmbed_unit e]; exact ConditionalRieszTriple.univEmbed_mem_l1Cone hT hT.nonneg_unit
      have hp_cone : p ∈ hT.l1Cone :=
        ConditionalRieszTriple.mem_l1Cone_of_nonneg_of_le hT hp0
          (hp_frag.nonneg_of_nonneg h1).2 h1_cone
      set a := hT.extCondExpPos p
      have ha0 : 0 ≤ a := ConditionalRieszTriple.extCondExpPos_nonneg hT hp_cone
      have ha_pos : 0 < a := lt_of_le_of_ne ha0 fun h0 ↦
        hp_pos.ne' ((ConditionalRieszTriple.extCondExpPos_eq_zero_iff hT hp_cone).mp h0.symm)
      obtain ⟨k, b, hb_frag, hb_pos, hb_le_a⟩ :=
        exists_pos_fragment_le_of_pos_le_unit_id hT.nonneg_unit ha0 ha_pos
      have hb0 : 0 ≤ b := (hb_frag.nonneg_of_nonneg h1).1
      have hbI : b ∈ principalOrderIdeal (1 : UniversalCompletion e hT.nonneg_unit) :=
        hb_frag.mem_principalOrderIdeal h1
      obtain ⟨N_q, hNq⟩ := exists_nat_ge (((k + 1 : ℕ) : ℝ) * ((M : ℝ) + 1) / ε + 2)
      set q : ℝ := (N_q : ℝ) + 2
      have hq : 1 < q := by linarith [Nat.cast_nonneg (α := ℝ) N_q]
      have hq0 : 0 < q := zero_lt_one.trans hq
      have h_coeff_gt : 1 < (((k + 1 : ℕ) : ℝ)⁻¹) * (1 + q * (ε / ((M : ℝ) + 1))) := by
        rw [inv_eq_one_div, one_div_mul_eq_div, one_lt_div (by positivity)]
        have h1' : ((k + 1 : ℕ) : ℝ) * ((M : ℝ) + 1) / ε + 2 ≤ q := by linarith
        have h2' : ((k + 1 : ℕ) : ℝ) * ((M : ℝ) + 1) ≤ (q - 2) * ε :=
          (div_le_iff₀ hε).mp (by linarith)
        have h3' : ((k + 1 : ℕ) : ℝ) ≤ (q - 2) * (ε / ((M : ℝ) + 1)) := by
          rw [mul_div_assoc']; exact (le_div_iff₀ hM1_pos).mpr h2'
        have h4' : 0 < ε / ((M : ℝ) + 1) := div_pos hε hM1_pos
        linarith
      have hp_le_g : (w + ε • 1) * p ≤ |g| := by
        set d := |g| - (w + ε • 1)
        have hp_disj_neg : Disjoint p (d⁻) := by
          rw [disjoint_iff_of_nonneg hp0 (negPart_nonneg d)]
          have hlub_d := isLUB_inf_nsmul_compOf h1 (posPart_nonneg d)
          have hdisj_pn := posPart_inf_negPart_eq_zero d
          have hall_n : ∀ n : ℕ, (1 ⊓ (n • d⁺)) ⊓ d⁻ = 0 := fun n ↦ by
            have hle1 : (1 ⊓ (n • d⁺)) ⊓ d⁻ ≤ (n • d⁺) ⊓ d⁻ := inf_le_inf_right _ inf_le_right
            have hdisj_n := disjoint_smul_left (n : ℝ)
              ((disjoint_iff_of_nonneg (posPart_nonneg d) (negPart_nonneg d)).mpr hdisj_pn)
            rw [Nat.cast_smul_eq_nsmul] at hdisj_n
            exact le_antisymm
              (hle1.trans_eq ((disjoint_iff_of_nonneg (nsmul_nonneg (posPart_nonneg d) n)
                (negPart_nonneg d)).mp hdisj_n))
              (le_inf (le_inf h1 (nsmul_nonneg (posPart_nonneg d) n)) (negPart_nonneg d))
          have hlub_inf := isLUB_image_inf_right hlub_d (d⁻)
          exact le_antisymm (hlub_inf.2 (by rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩; exact (hall_n n).le))
            (le_inf hp0 (negPart_nonneg d))
        have hproj_neg : principalBandProj p (d⁻) = 0 := by
          rw [principalBandProj_def]
          exact (bandProj_eq_zero_iff _).mpr fun y hy ↦
            (disjoint_of_mem_principalBand_id hy hp_disj_neg).symm
        have hproj_d : 0 ≤ principalBandProj p d := by
          conv_rhs => rw [← posPart_sub_negPart d]
          rw [map_sub, hproj_neg, sub_zero]
          exact bandProj_nonneg (principalBand p) _ (posPart_nonneg d)
        dsimp only [d] at hproj_d
        rw [map_sub, sub_nonneg] at hproj_d
        have hproj_w : principalBandProj p (w + ε • 1) = (w + ε • 1) * p := by
          have hwe_nonneg : (0 : UniversalCompletion e hT.nonneg_unit) ≤ w + ε • 1 :=
            add_nonneg hw0 (smul_nonneg hε.le h1)
          have hwe_ideal : w + ε • 1 ∈
              principalOrderIdeal (1 : UniversalCompletion e hT.nonneg_unit) :=
            (principalOrderIdeal _).add_mem hwI ((principalOrderIdeal _).smul_mem ε h1I)
          have h1' : (w + ε • 1) * p =
              idealPosMul (1 : UniversalCompletion e hT.nonneg_unit) (w + ε • 1) p :=
            (idealPosMul_one_eq_mul_id hT.nonneg_unit hwe_nonneg hp0 hwe_ideal hpI).symm
          rw [h1', idealPosMul_comm (e := (1 : UniversalCompletion e hT.nonneg_unit)) h1
            hwe_nonneg hp0 hwe_ideal hpI,
            idealPosMul_fragment_eq_principalBandProj h1 hp_frag hwe_nonneg]
        exact hproj_w ▸ hproj_d.trans (bandProj_le (principalBand p) _ (abs_nonneg g))
      have h_exp_bound : idealRpow (1 : UniversalCompletion e hT.nonneg_unit) (w + ε • 1) q * a ≤
          idealRpow (1 : UniversalCompletion e hT.nonneg_unit) w q :=
        lInfty_exp_mul_fragment_le_of_lpNorm_eq hT hf hg heq hp_frag hε hp_le_g hq
      have hwe0 : 0 ≤ w + ε • (1 : UniversalCompletion e hT.nonneg_unit) :=
        add_nonneg hw0 (smul_nonneg hε.le h1)
      have hweI : w + ε • (1 : UniversalCompletion e hT.nonneg_unit) ∈
          principalOrderIdeal (1 : UniversalCompletion e hT.nonneg_unit) :=
        (principalOrderIdeal _).add_mem hwI ((principalOrderIdeal _).smul_mem ε h1I)
      have hwq0 := idealRpow_nonneg h1 hw0 hwI hq0
      have h_eps_rpow : (ε ^ q) • (1 : UniversalCompletion e hT.nonneg_unit) ≤
          idealRpow (1 : UniversalCompletion e hT.nonneg_unit) (w + ε • 1) q := by
        calc (ε ^ q) • (1 : UniversalCompletion e hT.nonneg_unit)
            = (ε ^ q) • idealRpow (1 : UniversalCompletion e hT.nonneg_unit) 1 q := by
              rw [idealRpow_one_unit h1 hq0]
          _ = idealRpow (1 : UniversalCompletion e hT.nonneg_unit) (ε • 1) q :=
              (idealRpow_smul_id h1 hε.le h1 h1I hq0).symm
          _ ≤ idealRpow (1 : UniversalCompletion e hT.nonneg_unit) (w + ε • 1) q :=
              idealRpow_mono h1 (smul_nonneg hε.le h1) (le_add_of_nonneg_left hw0) hweI hq0
      have h_bern_rpow : (1 + q * (ε / ((M : ℝ) + 1))) •
          idealRpow (1 : UniversalCompletion e hT.nonneg_unit) w q ≤
          idealRpow (1 : UniversalCompletion e hT.nonneg_unit) (w + ε • 1) q := by
        set α := ε / ((M : ℝ) + 1)
        have hα0 : 0 < α := div_pos hε hM1_pos
        have hαw_le : α • w ≤ ε • (1 : UniversalCompletion e hT.nonneg_unit) := by
          calc α • w ≤ α • (((M : ℝ) + 1) • (1 : UniversalCompletion e hT.nonneg_unit)) :=
                smul_le_smul_of_nonneg_left hwM hα0.le
            _ = (α * ((M : ℝ) + 1)) • 1 := by rw [smul_smul]
            _ = ε • 1 := by dsimp only [α]; rw [div_mul_cancel₀ ε hM1_pos.ne']
        have h1α_le : (1 + α) • w ≤ w + ε • 1 := by
          rw [add_smul, one_smul]; exact add_le_add le_rfl hαw_le
        have hbern_1 : (1 + q * α) • (1 : UniversalCompletion e hT.nonneg_unit) ≤
            idealRpow (1 : UniversalCompletion e hT.nonneg_unit) ((1 + α) • 1) q := by
          have h1' := one_add_mul_le_idealRpow h1
            (smul_nonneg hα0.le h1) ((principalOrderIdeal _).smul_mem α h1I) hq.le
          rw [smul_smul] at h1'
          calc (1 + q * α) • (1 : UniversalCompletion e hT.nonneg_unit)
              = (1 : ℝ) • 1 + (q * α) • 1 := add_smul 1 (q * α) 1
            _ = 1 + (q * α) • 1 := by rw [one_smul]
            _ ≤ idealRpow (1 : UniversalCompletion e hT.nonneg_unit) (1 + α • 1) q := h1'
            _ = idealRpow (1 : UniversalCompletion e hT.nonneg_unit) ((1 + α) • 1) q := by
              rw [add_smul, one_smul]
        have hmul_1w : ((1 + α) • (1 : UniversalCompletion e hT.nonneg_unit)) * w =
            (1 + α) • w := by rw [smul_mul_assoc, one_mul]
        calc (1 + q * α) • idealRpow (1 : UniversalCompletion e hT.nonneg_unit) w q
            = ((1 + q * α) • (1 : UniversalCompletion e hT.nonneg_unit)) *
                idealRpow (1 : UniversalCompletion e hT.nonneg_unit) w q := by
              rw [smul_mul_assoc, one_mul]
          _ ≤ idealRpow (1 : UniversalCompletion e hT.nonneg_unit) ((1 + α) • 1) q *
                idealRpow (1 : UniversalCompletion e hT.nonneg_unit) w q :=
              mul_mono_right hbern_1 hwq0
          _ = idealRpow (1 : UniversalCompletion e hT.nonneg_unit) ((1 + α) • w) q := by
              have h1α1_0 : 0 ≤ (1 + α) • (1 : UniversalCompletion e hT.nonneg_unit) :=
                smul_nonneg (by positivity) h1
              have h1α1_I : (1 + α) • (1 : UniversalCompletion e hT.nonneg_unit) ∈
                  principalOrderIdeal (1 : UniversalCompletion e hT.nonneg_unit) :=
                (principalOrderIdeal _).smul_mem (1 + α) h1I
              rw [← idealPosMul_one_eq_mul_id hT.nonneg_unit
                (idealRpow_nonneg h1 h1α1_0 h1α1_I hq0) hwq0
                (idealRpow_mem_principalOrderIdeal h1 h1α1_0 h1α1_I hq0)
                (idealRpow_mem_principalOrderIdeal h1 hw0 hwI hq0),
                ← idealRpow_mul h1 h1α1_0 hw0 h1α1_I hwI hq0,
                idealPosMul_one_eq_mul_id hT.nonneg_unit h1α1_0 hw0 h1α1_I hwI, hmul_1w]
          _ ≤ idealRpow (1 : UniversalCompletion e hT.nonneg_unit) (w + ε • 1) q :=
              idealRpow_mono h1 (smul_nonneg (by positivity) hw0) h1α_le hweI hq0
      have hb_idem : b * b = b := by
        rw [← idealPosMul_one_eq_mul_id hT.nonneg_unit hb0 hb0 hbI hbI,
          idealPosMul_fragment_self (e := (1 : UniversalCompletion e hT.nonneg_unit)) h1 hb_frag]
      have hwq_mul_b : idealRpow (1 : UniversalCompletion e hT.nonneg_unit) w q * b = 0 := by
        have h1' : (((k + 1 : ℕ) : ℝ)⁻¹ * (1 + q * (ε / ((M : ℝ) + 1)))) •
            (idealRpow (1 : UniversalCompletion e hT.nonneg_unit) w q * b) ≤
            idealRpow (1 : UniversalCompletion e hT.nonneg_unit) w q := by
          calc (((k + 1 : ℕ) : ℝ)⁻¹ * (1 + q * (ε / ((M : ℝ) + 1)))) •
                (idealRpow (1 : UniversalCompletion e hT.nonneg_unit) w q * b)
              = (1 + q * (ε / ((M : ℝ) + 1))) •
                  ((((k + 1 : ℕ) : ℝ)⁻¹) •
                    (idealRpow (1 : UniversalCompletion e hT.nonneg_unit) w q * b)) := by
                  rw [mul_comm, ← smul_smul]
            _ = (1 + q * (ε / ((M : ℝ) + 1))) •
                  (idealRpow (1 : UniversalCompletion e hT.nonneg_unit) w q *
                    ((((k + 1 : ℕ) : ℝ)⁻¹) • b)) := by
                  congr 1; exact (mul_smul_comm _ _ _).symm
            _ ≤ (1 + q * (ε / ((M : ℝ) + 1))) •
                  (idealRpow (1 : UniversalCompletion e hT.nonneg_unit) w q * a) :=
                  smul_le_smul_of_nonneg_left (mul_mono_left hwq0 hb_le_a) (by positivity)
            _ = ((1 + q * (ε / ((M : ℝ) + 1))) •
                  idealRpow (1 : UniversalCompletion e hT.nonneg_unit) w q) * a :=
                  (smul_mul_assoc _ _ _).symm
            _ ≤ idealRpow (1 : UniversalCompletion e hT.nonneg_unit) (w + ε • 1) q * a :=
                  mul_mono_right h_bern_rpow ha0
            _ ≤ idealRpow (1 : UniversalCompletion e hT.nonneg_unit) w q := h_exp_bound
        have hwqb0 : 0 ≤ idealRpow (1 : UniversalCompletion e hT.nonneg_unit) w q * b :=
          IsFAlgebra.mul_nonneg hwq0 hb0
        have h2' := mul_mono_right h1' hb0
        have hassoc_b : (idealRpow (1 : UniversalCompletion e hT.nonneg_unit) w q * b) * b =
            idealRpow (1 : UniversalCompletion e hT.nonneg_unit) w q * (b * b) := mul_assoc _ _ _
        rw [smul_mul_assoc, hassoc_b, hb_idem] at h2'
        set y := idealRpow (1 : UniversalCompletion e hT.nonneg_unit) w q * b
        set δ_c := (((k + 1 : ℕ) : ℝ)⁻¹ * (1 + q * (ε / ((M : ℝ) + 1)))) - 1
        have hδ_pos : 0 < δ_c := sub_pos.mpr h_coeff_gt
        have h_diff : δ_c • y ≤ 0 := by
          dsimp only [δ_c]; rw [sub_smul, one_smul]; exact sub_nonpos.mpr h2'
        have hy_le0 : y ≤ 0 := by
          calc y = δ_c⁻¹ • (δ_c • y) := by rw [smul_smul, inv_mul_cancel₀ hδ_pos.ne', one_smul]
            _ ≤ δ_c⁻¹ • (0 : UniversalCompletion e hT.nonneg_unit) :=
                smul_le_smul_of_nonneg_left h_diff (by positivity)
            _ = 0 := smul_zero _
        exact le_antisymm hy_le0 hwqb0
      have hb_le0 : (((k + 1 : ℕ) : ℝ)⁻¹ * (ε ^ q)) • b ≤
          idealRpow (1 : UniversalCompletion e hT.nonneg_unit) w q := by
        calc (((k + 1 : ℕ) : ℝ)⁻¹ * (ε ^ q)) • b
            = (ε ^ q) • ((((k + 1 : ℕ) : ℝ)⁻¹) • b) := by rw [mul_comm, ← smul_smul]
          _ ≤ (ε ^ q) • a := smul_le_smul_of_nonneg_left hb_le_a (by positivity)
          _ = ((ε ^ q) • (1 : UniversalCompletion e hT.nonneg_unit)) * a := by
              rw [smul_mul_assoc, one_mul]
          _ ≤ idealRpow (1 : UniversalCompletion e hT.nonneg_unit) (w + ε • 1) q * a :=
              mul_mono_right h_eps_rpow ha0
          _ ≤ idealRpow (1 : UniversalCompletion e hT.nonneg_unit) w q := h_exp_bound
      have hb_mul0 := mul_mono_right hb_le0 hb0
      rw [smul_mul_assoc, hb_idem, hwq_mul_b] at hb_mul0
      set δ_e := ((k + 1 : ℕ) : ℝ)⁻¹ * (ε ^ q)
      have hδe_pos : 0 < δ_e := by positivity
      have hb_eq0 : b ≤ 0 := by
        calc b = δ_e⁻¹ • (δ_e • b) := by rw [smul_smul, inv_mul_cancel₀ hδe_pos.ne', one_smul]
          _ ≤ δ_e⁻¹ • (0 : UniversalCompletion e hT.nonneg_unit) :=
              smul_le_smul_of_nonneg_left hb_mul0 (by positivity)
          _ = 0 := smul_zero _
      exact hb_pos.ne' (le_antisymm hb_eq0 hb0)
    have hdisj_w : Disjoint (1 : UniversalCompletion e hT.nonneg_unit) ((|g| - (w + ε • 1))⁺) := by
      have h1' : (1 : UniversalCompletion e hT.nonneg_unit) ⊓ (|g| - (w + ε • 1))⁺ ≤ p :=
        (isLUB_inf_nsmul_compOf h1 (posPart_nonneg (|g| - (w + ε • 1)))).1 ⟨1, by simp⟩
      rw [hp_eq_zero] at h1'
      rw [disjoint_iff_of_nonneg h1 (posPart_nonneg _)]
      exact le_antisymm h1' (le_inf h1 (posPart_nonneg _))
    have hpos_zero : (|g| - (w + ε • 1))⁺ = 0 :=
      instIsWeakOrderUnitOneUniversalCompletion.eq_zero_of_inf_abs_eq_zero
        (by rwa [abs_of_nonneg (posPart_nonneg _), inf_comm,
          ← disjoint_iff_of_nonneg h1 (posPart_nonneg _)])
    exact sub_nonpos.mp (posPart_eq_zero.mp hpos_zero)
  exact (ConditionalRieszTriple.lInftyNorm_le_of_abs_le_mem_range hT hu_fR
    (habs_g_le_w.trans_eq hu_f_eq.symm)).trans_eq hu_f_eq

private lemma lInftyNorm_le_of_forall_lpNorm_eq (hT : ConditionalRieszTriple E e T)
    {f g : UniversalCompletion e hT.nonneg_unit} (hf : f ∈ hT.lInftySpace)
    (hg : g ∈ hT.lInftySpace) (heq : ∀ q : ℝ, 1 < q → hT.lpNorm q f = hT.lpNorm q g) :
    hT.lInftyNorm g ≤ hT.lInftyNorm f := by
  let _ : IsArchimedeanLatticeGroup (UniversalCompletion e hT.nonneg_unit) :=
    IsDedekindComplete.isArchimedeanLatticeGroup inferInstance
  have h1 : (0 : UniversalCompletion e hT.nonneg_unit) ≤ 1 :=
    instIsWeakOrderUnitOneUniversalCompletion.nonneg
  let hT1 := ConditionalRieszTriple.conditionalRieszTriple_extCondExp hT
  let _ : IsVectorSublattice (LinearMap.range hT.extCondExp) := hT1.isVectorSublattice_range
  let _ : IsDedekindComplete ↥(LinearMap.range hT.extCondExp) := hT1.isDedekindComplete_range
  obtain ⟨uf, huf0, hufR, huf_eq⟩ := ConditionalRieszTriple.lInftyNorm_mem_range_extCondExp hT hf
  obtain ⟨ug, hug0, hugR, hug_eq⟩ := ConditionalRieszTriple.lInftyNorm_mem_range_extCondExp hT hg
  set wf := hT.lInftyNorm f
  set wg := hT.lInftyNorm g
  have hwf0 : 0 ≤ wf := ConditionalRieszTriple.lInftyNorm_nonneg hT hf
  have hwg0 : 0 ≤ wg := ConditionalRieszTriple.lInftyNorm_nonneg hT hg
  have h_comp_mem : ∀ (u : ↥hT.l1Space) (M : ℕ), u ∈ LinearMap.range hT.extCondExp →
      0 ≤ u →
      ∃ c : ↥hT.l1Space, c ∈ LinearMap.range hT.extCondExp ∧
        c.val = compOf (1 : UniversalCompletion e hT.nonneg_unit) (((M : ℝ) • 1 - u.val)⁺) := by
    intro u M huR _hu0
    let c1 : ↥hT.l1Space := compOf hT.l1Unit (((M : ℝ) • hT.l1Unit - u)⁺)
    have hc1R : c1 ∈ LinearMap.range hT.extCondExp := by
      have hlub1 := isLUB_inf_nsmul_compOf hT1.nonneg_unit
        (posPart_nonneg ((M : ℝ) • hT.l1Unit - u))
      have hlub2 := isLUB_latticeSup (IsDedekindComplete.exists_isLUB (Set.range_nonempty _)
        (⟨hT.l1Unit, by rintro _ ⟨k, rfl⟩; exact inf_le_left⟩ :
          BddAbove (Set.range fun k : ℕ ↦ hT.l1Unit ⊓ (k • ((M : ℝ) • hT.l1Unit - u)⁺))))
      dsimp only [c1]
      rw [hlub1.unique hlub2]
      refine hT1.latticeSup_mem_range (Set.range_nonempty _) ?_
        ⟨hT.l1Unit, by rintro _ ⟨k, rfl⟩; exact inf_le_left⟩
      rintro _ ⟨k, rfl⟩
      exact hT1.inf_mem_range hT1.unit_mem_range
        ((LinearMap.range hT.extCondExp).toAddSubmonoid.nsmul_mem
          (hT1.posPart_mem_range ((LinearMap.range hT.extCondExp).sub_mem
            ((LinearMap.range hT.extCondExp).smul_mem _ hT1.unit_mem_range) huR)) k)
    have hc1_val : c1.val =
        compOf (1 : UniversalCompletion e hT.nonneg_unit) (((M : ℝ) • 1 - u.val)⁺) := by
      have hlub1 := isLUB_inf_nsmul_compOf hT1.nonneg_unit
        (posPart_nonneg ((M : ℝ) • hT.l1Unit - u))
      have hlub_val := (ConditionalRieszTriple.isRegularSublattice_l1Space hT).isLUB
        (Set.range_nonempty _) hlub1
      have hlub_eu := isLUB_inf_nsmul_compOf h1 (posPart_nonneg ((M : ℝ) • 1 - u.val))
      have hl1u : (hT.l1Unit : ↥hT.l1Space).val = 1 := by
        let _ : IsWeakOrderUnit e := hT.isWeakOrderUnit
        rw [← hT.l1Embed_unit, hT.coe_l1Embed, univEmbed_unit e]
      have hset_eq : Subtype.val '' Set.range (fun k : ℕ ↦
          hT.l1Unit ⊓ (k • ((M : ℝ) • hT.l1Unit - u)⁺)) =
          Set.range (fun k : ℕ ↦
            (1 : UniversalCompletion e hT.nonneg_unit) ⊓ (k • ((M : ℝ) • 1 - u.val)⁺)) := by
        ext w
        simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
        have hcoe : ∀ k : ℕ,
            (hT.l1Unit ⊓ (k • ((M : ℝ) • hT.l1Unit - u)⁺)).val =
              (1 : UniversalCompletion e hT.nonneg_unit) ⊓ (k • ((M : ℝ) • 1 - u.val)⁺) :=
          fun k ↦ by
            change hT.l1Unit.val ⊓ (k • ((M : ℝ) • hT.l1Unit.val - u.val)⁺) = _
            rw [hl1u]
        simp only [hcoe]
      exact (hset_eq ▸ hlub_val).unique hlub_eu
    exact ⟨c1, hc1R, hc1_val⟩
  let rM_seq : ℕ → ↥hT.l1Space := fun M ↦ (h_comp_mem uf M hufR huf0).choose
  let sN_seq : ℕ → ↥hT.l1Space := fun N ↦ (h_comp_mem ug N hugR hug0).choose
  have hrM_R : ∀ M, rM_seq M ∈ LinearMap.range hT.extCondExp := fun M ↦
    (h_comp_mem uf M hufR huf0).choose_spec.1
  have hrM_val : ∀ M, (rM_seq M).val =
      compOf (1 : UniversalCompletion e hT.nonneg_unit) (((M : ℝ) • 1 - wf)⁺) := fun M ↦
    (h_comp_mem uf M hufR huf0).choose_spec.2.trans (by rw [huf_eq])
  have hsN_R : ∀ N, sN_seq N ∈ LinearMap.range hT.extCondExp := fun N ↦
    (h_comp_mem ug N hugR hug0).choose_spec.1
  have hsN_val : ∀ N, (sN_seq N).val =
      compOf (1 : UniversalCompletion e hT.nonneg_unit) (((N : ℝ) • 1 - wg)⁺) := fun N ↦
    (h_comp_mem ug N hugR hug0).choose_spec.2.trans (by rw [hug_eq])
  have hcut : ∀ M N : ℕ, ((rM_seq M).val * (sN_seq N).val) * |g| ≤ wf := by
    intro M N
    let r : ↥hT.l1Space := rM_seq M ⊓ sN_seq N
    have hrR : r ∈ LinearMap.range hT.extCondExp := hT1.inf_mem_range (hrM_R M) (hsN_R N)
    have hr_frag_M : IsFragment (rM_seq M).val 1 := by
      rw [hrM_val M]; exact isFragment_compOf 1 _
    have hs_frag_N : IsFragment (sN_seq N).val 1 := by
      rw [hsN_val N]; exact isFragment_compOf 1 _
    have hr_val : r.val = (rM_seq M).val * (sN_seq N).val := by
      change (rM_seq M).val ⊓ (sN_seq N).val = (rM_seq M).val * (sN_seq N).val
      exact (frag_mul_frag_id hT.nonneg_unit hr_frag_M hs_frag_N).symm
    have hr_frag : IsFragment r.val 1 := by
      rw [show r.val = (rM_seq M).val ⊓ (sN_seq N).val from rfl]
      exact hr_frag_M.inf_mem h1 hs_frag_N
    have hr0 : (0 : UniversalCompletion e hT.nonneg_unit) ≤ r.val :=
      (hr_frag.nonneg_of_nonneg h1).1
    have hr1 : r.val ≤ 1 := (hr_frag.nonneg_of_nonneg h1).2
    have hrf_I : r.val * f ∈ principalOrderIdeal (1 : UniversalCompletion e hT.nonneg_unit) := by
      refine (mem_principalOrderIdeal_iff_of_nonneg h1).mpr ⟨(M : ℝ), Nat.cast_nonneg M, ?_⟩
      rw [abs_mul, abs_of_nonneg hr0]
      calc r.val * |f| ≤ (rM_seq M).val * |f| :=
            mul_mono_right (inf_le_left : (rM_seq M).val ⊓ (sN_seq N).val ≤
                (rM_seq M).val) (abs_nonneg f)
        _ ≤ (rM_seq M).val * wf :=
            mul_mono_left (hr_frag_M.nonneg_of_nonneg h1).1
              (ConditionalRieszTriple.abs_le_lInftyNorm hT hf)
        _ ≤ (M : ℝ) • 1 := by
            rw [hrM_val M]; exact compOf_posPart_sub_mul_le hT.nonneg_unit hwf0 M
    have hrg_I : r.val * g ∈ principalOrderIdeal (1 : UniversalCompletion e hT.nonneg_unit) := by
      refine (mem_principalOrderIdeal_iff_of_nonneg h1).mpr ⟨(N : ℝ), Nat.cast_nonneg N, ?_⟩
      rw [abs_mul, abs_of_nonneg hr0]
      calc r.val * |g| ≤ (sN_seq N).val * |g| :=
            mul_mono_right (inf_le_right : (rM_seq M).val ⊓ (sN_seq N).val ≤ (sN_seq N).val)
              (abs_nonneg g)
        _ ≤ (sN_seq N).val * wg :=
            mul_mono_left (hs_frag_N.nonneg_of_nonneg h1).1
              (ConditionalRieszTriple.abs_le_lInftyNorm hT hg)
        _ ≤ (N : ℝ) • 1 := by
            rw [hsN_val N]; exact compOf_posPart_sub_mul_le hT.nonneg_unit hwg0 N
    have hlp_eq : ∀ q : ℝ, 1 < q → hT.lpNorm q (r.val * f) = hT.lpNorm q (r.val * g) := by
      intro q hq
      have hq0 : 0 < q := zero_lt_one.trans hq
      have hq_inv0 : 0 < 1 / q := one_div_pos.mpr hq0
      have hpull : ∀ {h : UniversalCompletion e hT.nonneg_unit}, h ∈ hT.lInftySpace →
          hT.lpNorm q (r.val * h) = r.val * hT.lpNorm q h := by
        intro h hh
        have hh_cone := (ConditionalRieszTriple.mem_lpSpace_iff hT hq.le).mp
          (ConditionalRieszTriple.lInftySpace_le_lpSpace hT hq.le hh)
        rw [ConditionalRieszTriple.lpNorm_def, ConditionalRieszTriple.lpNorm_def,
          abs_mul, abs_of_nonneg hr0,
          univRpow_fragment_mul_id hT.nonneg_unit hr_frag (abs_nonneg h) hq0,
          (ConditionalRieszTriple.extCondExpPos_mul_of_mem_range_extCondExp hT hrR hr0 hh_cone).2,
          univRpow_fragment_mul_id hT.nonneg_unit hr_frag
            (ConditionalRieszTriple.extCondExpPos_nonneg hT hh_cone) hq_inv0]
      rw [hpull hf, hpull hg, heq q hq]
    have hnorm_le :=
      lInftyNorm_le_of_forall_lpNorm_eq_of_mem_principalOrderIdeal hT hrf_I hrg_I hlp_eq
    have hr_f_le : hT.lInftyNorm (r.val * f) ≤ wf := by
      refine (ConditionalRieszTriple.lInftyNorm_le_of_abs_le_mem_range hT hufR ?_).trans_eq
        huf_eq
      rw [abs_mul, abs_of_nonneg hr0, huf_eq]
      calc r.val * |f| ≤ 1 * |f| := mul_mono_right hr1 (abs_nonneg f)
        _ = |f| := one_mul _
        _ ≤ wf := ConditionalRieszTriple.abs_le_lInftyNorm hT hf
    have hrg_inf := ConditionalRieszTriple.principalOrderIdeal_one_le_lInftySpace hT hrg_I
    calc ((rM_seq M).val * (sN_seq N).val) * |g|
        = r.val * |g| := by rw [← hr_val]
      _ = |r.val * g| := by rw [abs_mul, abs_of_nonneg hr0]
      _ ≤ hT.lInftyNorm (r.val * g) := ConditionalRieszTriple.abs_le_lInftyNorm hT hrg_inf
      _ ≤ hT.lInftyNorm (r.val * f) := hnorm_le
      _ ≤ wf := hr_f_le
  have hcut_M : ∀ M : ℕ, (rM_seq M).val * |g| ≤ wf := by
    intro M
    have hlub_s : IsLUB (Set.range fun N : ℕ ↦ (sN_seq N).val) 1 := by
      have h1' := isLUB_compOf_nat_sub_posPart_univ wg
      rw [abs_of_nonneg hwg0] at h1'
      convert h1' using 1; ext w; simp [hsN_val]
    have hrM0 : (0 : UniversalCompletion e hT.nonneg_unit) ≤ (rM_seq M).val := by
      rw [hrM_val M]; exact ((isFragment_compOf 1 _).nonneg_of_nonneg h1).1
    have hlub_mul := isLUB_mul_left_univ_id (IsFAlgebra.mul_nonneg hrM0 (abs_nonneg g)) hlub_s
    rw [mul_one] at hlub_mul
    refine hlub_mul.2 ?_
    rintro _ ⟨N, rfl⟩
    calc ((rM_seq M).val * |g|) * (sN_seq N).val
        = ((rM_seq M).val * (sN_seq N).val) * |g| := by ring
      _ ≤ wf := hcut M N
  have habs_g_le : |g| ≤ wf := by
    have hlub_r : IsLUB (Set.range fun M : ℕ ↦ (rM_seq M).val) 1 := by
      have h1' := isLUB_compOf_nat_sub_posPart_univ wf
      rw [abs_of_nonneg hwf0] at h1'
      convert h1' using 1; ext w; simp [hrM_val]
    have hlub_mul := isLUB_mul_right_univ_id (abs_nonneg g) hlub_r
    rw [one_mul] at hlub_mul
    exact hlub_mul.2 (by rintro _ ⟨M, rfl⟩; exact hcut_M M)
  exact (ConditionalRieszTriple.lInftyNorm_le_of_abs_le_mem_range hT hufR
    (habs_g_le.trans_eq huf_eq.symm)).trans_eq huf_eq

/-- **Norm identification from $L^q(T)$ norms** (Azouzi–Trabelsi 2017, Theorem 3.13):
if `f, g ∈ hT.lInftySpace` satisfy `hT.lpNorm q f = hT.lpNorm q g` for all `1 < q`, then
`hT.lInftyNorm f = hT.lInftyNorm g`. -/
theorem ConditionalRieszTriple.eq_of_lpNorm_eq (hT : ConditionalRieszTriple E e T)
    {f g : UniversalCompletion e hT.nonneg_unit} (hf : f ∈ hT.lInftySpace)
    (hg : g ∈ hT.lInftySpace) (heq : ∀ q : ℝ, 1 < q → hT.lpNorm q f = hT.lpNorm q g) :
    hT.lInftyNorm f = hT.lInftyNorm g :=
  le_antisymm
    (lInftyNorm_le_of_forall_lpNorm_eq hT hg hf fun q hq ↦ (heq q hq).symm)
    (lInftyNorm_le_of_forall_lpNorm_eq hT hf hg heq)

end LpToLInftyIdent

end VectorLattice
