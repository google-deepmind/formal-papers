module

public import PaperLib.Probability.Ergodic.Riesz.UniversalEmbed
public import PaperLib.Algebra.VectorLattice.IdealRpowContinuity

import PaperLib.Algebra.VectorLattice.OrderIdealAlgebra
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real Power Functional Calculus on the Positive Cone of a Universal Completion

This module extends the principal-ideal real power calculus `idealRpow 1 · q` (`q > 0`) from
`principalOrderIdeal (1 : UniversalCompletion e he)` to the entire positive cone
`(UniversalCompletion e he)⁺` via monotone truncation:
`univRpow e u q := latticeSup (Set.range fun n : ℕ ↦ idealRpow 1 (u ⊓ ((n : ℝ) • 1)) q)`.

## Main declarations

- `VectorLattice.univRpow`, `VectorLattice.isLUB_univRpow`, `VectorLattice.univRpow_nonneg`,
  `VectorLattice.univRpow_eq_idealRpow`
- `VectorLattice.univRpow_zero`, `VectorLattice.univRpow_one`, `VectorLattice.univRpow_mono`,
  `VectorLattice.univRpow_fragment`, `VectorLattice.univRpow_step_fn`,
  `VectorLattice.univRpow_smul`, `VectorLattice.univRpow_orderContinuous_below`,
  `VectorLattice.univRpow_univEmbed`
- `VectorLattice.mul_le_young_univ`, `VectorLattice.univRpow_add_le_rpow_two`

## References

* Youssef Azouzi, Marwa Masmoudi, *Some characterizations of ergodicity in Riesz spaces*,
  arXiv:2312.12454 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace VectorLattice

open PaperLib.VectorLattice

section Helpers

private lemma isLUB_sup_of_bdd_ur {X : Type*} [PartialOrder X] [Zero X]
    [IsDedekindComplete X] {S : Set X} (hne : S.Nonempty)
    (hbdd : BddAbove S) : IsLUB S (latticeSup S) :=
  isLUB_latticeSup (IsDedekindComplete.exists_isLUB hne hbdd)

private lemma isGLB_inf_of_bdd_ur {X : Type*} [AddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] [IsDedekindComplete X] {S : Set X} (hne : S.Nonempty)
    (hbdd : BddBelow S) : IsGLB S (latticeInf S) :=
  isGLB_latticeInf (IsDedekindComplete.exists_isGLB hne hbdd)

private lemma add_eq_sup_of_disjoint_ur {X : Type*} [AddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] {a b : X} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : Disjoint a b) :
    a + b = a ⊔ b := by
  have hinf : a ⊓ b = 0 := (disjoint_iff_of_nonneg ha hb).mp hab
  have hdiff : a + b - (a ⊔ b) = a ⊓ b := by
    calc a + b - (a ⊔ b) = a + b + (-a ⊓ -b) := by rw [sub_eq_add_neg, neg_sup]
      _ = (a + b + -a) ⊓ (a + b + -b) := add_inf _ _ _
      _ = b ⊓ a := by simp
      _ = a ⊓ b := inf_comm _ _
  rw [hinf] at hdiff
  exact sub_eq_zero.mp hdiff

private lemma disjoint_of_le_of_nonneg_ur {X : Type*} [AddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] {a b c d : X} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hac : a ≤ c) (hbd : b ≤ d) (hcd : Disjoint c d) : Disjoint a b :=
  disjoint_of_abs_le_left (by rw [abs_of_nonneg ha]; exact hac.trans (le_abs_self c))
    (disjoint_of_abs_le_right (by rw [abs_of_nonneg hb]; exact hbd.trans (le_abs_self d)) hcd)

private lemma disjoint_of_mem_principalBand_ur {X : Type*} [AddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X] {b y : X}
    (hy : y ∈ principalBand b) {z : X} (hab : Disjoint b z) :
    Disjoint y z :=
  ((principalBand_le_iff (isBand_disjointComplementSubmodule {z})).mpr
    fun _ hz ↦ (Set.mem_singleton_iff.mp hz ▸ hab)) hy z (Set.mem_singleton z)

private lemma isFragment_sub_of_le_ur {X : Type*} [AddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] {e p q : X} (he : 0 ≤ e)
    (hp : IsFragment p e) (hq : IsFragment q e) (hpq : p ≤ q) : IsFragment (q - p) e := by
  have hp0 := (hp.nonneg_of_nonneg he).1; have hqe := (hq.nonneg_of_nonneg he).2
  rw [isFragment_iff] at hp hq ⊢
  rw [show e - (q - p) = (e - q) + p by abel]
  exact disjoint_add_right
    (disjoint_of_le_of_nonneg_ur (sub_nonneg.mpr hpq) (sub_nonneg.mpr hqe)
      (sub_le_self _ hp0) le_rfl hq)
    (disjoint_of_le_of_nonneg_ur (sub_nonneg.mpr hpq) hp0 (sub_le_sub_right hqe p) le_rfl hp.symm)

private lemma principalBandProj_posPart_self_ur {X : Type*} [AddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X] [IsDedekindComplete X] (x : X) :
    principalBandProj (x⁺) x = x⁺ := by
  rw [principalBandProj_def]
  conv_lhs => arg 2; rw [← posPart_sub_negPart x]
  rw [map_sub, (bandProj_eq_self_iff _).mpr (mem_principalBand_self (x⁺)),
    (bandProj_eq_zero_iff _).mpr fun y hy ↦
      (disjoint_of_mem_principalBand_ur hy (disjoint_posPart_negPart x)).symm, sub_zero]

private lemma nsmul_compOf_posPart_sub_le_ur {X : Type*} [AddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X] [IsDedekindComplete X]
    {e u : X} (hu : 0 ≤ u) (n : ℕ) :
    (n : ℝ) • compOf e ((u - (n : ℝ) • e)⁺) ≤ u := by
  set a := (u - (n : ℝ) • e)⁺
  have hproj_sub : principalBandProj a (u - (n : ℝ) • e) = a :=
    principalBandProj_posPart_self_ur (u - (n : ℝ) • e)
  have hproj_nonneg : 0 ≤ principalBandProj a (u - (n : ℝ) • e) := by
    rw [hproj_sub]; exact posPart_nonneg _
  rw [map_sub, sub_nonneg] at hproj_nonneg
  have hleft : principalBandProj a ((n : ℝ) • e) = (n : ℝ) • compOf e a := by
    rw [map_smul, compOf_def]
  exact hleft ▸ hproj_nonneg.trans (bandProj_le (principalBand a) _ hu)

private lemma principalBandProj_le_of_disjoint_posPart_sub_ur {X : Type*} [AddCommGroup X]
    [Lattice X] [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X] [IsDedekindComplete X]
    {e u p : X} (hp : IsFragment p e) (c : ℝ) (hdisj : Disjoint p ((u - c • e)⁺)) :
    principalBandProj p u ≤ c • p := by
  have hproj_pos_zero : principalBandProj p ((u - c • e)⁺) = 0 := by
    rw [principalBandProj_def]
    exact (bandProj_eq_zero_iff _).mpr fun y hy ↦
      (disjoint_of_mem_principalBand_ur hy hdisj).symm
  have hproj_sub : principalBandProj p (u - c • e) ≤ 0 :=
    hproj_pos_zero ▸ bandProj_mono (principalBand p) _ le_sup_left
  rw [map_sub, map_smul, sub_nonpos] at hproj_sub
  have hpe : principalBandProj p e = p := by
    rw [← compOf_def, compOf_eq_self_of_isFragment hp]
  rwa [hpe] at hproj_sub

private lemma eq_principalBandProj_add_compl_ur {X : Type*} [AddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X] [IsDedekindComplete X]
    {e p x : X} (he : IsWeakOrderUnit e) (hp : IsFragment p e) (hx : 0 ≤ x) :
    x = principalBandProj p x + principalBandProj (e - p) x := by
  set a := principalBandProj p x
  set b := principalBandProj (e - p) x
  have ha0 : 0 ≤ a := bandProj_nonneg (principalBand p) _ hx
  have hb0 : 0 ≤ b := bandProj_nonneg (principalBand (e - p)) _ hx
  have ha_mem : a ∈ principalBand p := bandProj_mem (principalBand p) _ x
  have hb_mem : b ∈ principalBand (e - p) := bandProj_mem (principalBand (e - p)) _ x
  have hpq_disj : Disjoint p (e - p) := (isFragment_iff (y := p) (x := e)).mp hp
  have hab_disj : Disjoint a b :=
    (disjoint_of_mem_principalBand_ur hb_mem
      (disjoint_of_mem_principalBand_ur ha_mem hpq_disj).symm).symm
  have hab_le : a + b ≤ x := by
    rw [add_eq_sup_of_disjoint_ur ha0 hb0 hab_disj]
    exact sup_le (bandProj_le (principalBand p) _ hx) (bandProj_le (principalBand (e - p)) _ hx)
  set d := x - (a + b)
  have hd0 : 0 ≤ d := sub_nonneg.mpr hab_le
  have hd_p : principalBandProj p d = 0 := by
    dsimp only [d]; rw [map_sub, map_add]
    have ha_p : principalBandProj p a = a := by
      rw [principalBandProj_def]; exact (bandProj_eq_self_iff _).mpr ha_mem
    have hb_p : principalBandProj p b = 0 := by
      rw [principalBandProj_def]
      exact (bandProj_eq_zero_iff _).mpr fun y hy ↦
        (disjoint_of_mem_principalBand_ur hy
          (disjoint_of_mem_principalBand_ur hb_mem hpq_disj.symm).symm).symm
    dsimp only [a, b]
    rw [ha_p, hb_p]; abel
  have hd_q : principalBandProj (e - p) d = 0 := by
    dsimp only [d]; rw [map_sub, map_add]
    have ha_q : principalBandProj (e - p) a = 0 := by
      rw [principalBandProj_def]
      exact (bandProj_eq_zero_iff _).mpr fun y hy ↦
        (disjoint_of_mem_principalBand_ur hy
          (disjoint_of_mem_principalBand_ur ha_mem hpq_disj).symm).symm
    have hb_q : principalBandProj (e - p) b = b := by
      rw [principalBandProj_def]; exact (bandProj_eq_self_iff _).mpr hb_mem
    dsimp only [a, b]
    rw [ha_q, hb_q]; abel
  have hdisj_p : Disjoint p d := by
    rw [disjoint_iff_of_nonneg (hp.nonneg_of_nonneg he.nonneg).1 hd0]
    have hinf_mem : p ⊓ d ∈ principalBand p :=
      (isBand_principalBand p).isOrderIdeal.mem_of_nonneg_of_le
        (le_inf (hp.nonneg_of_nonneg he.nonneg).1 hd0) inf_le_left (mem_principalBand_self p)
    have hproj_inf : principalBandProj p (p ⊓ d) = p ⊓ d := by
      rw [principalBandProj_def]; exact (bandProj_eq_self_iff _).mpr hinf_mem
    have hle : p ⊓ d ≤ principalBandProj p d :=
      hproj_inf ▸ bandProj_mono (principalBand p) _ inf_le_right
    exact le_antisymm (hle.trans_eq hd_p) (le_inf (hp.nonneg_of_nonneg he.nonneg).1 hd0)
  have hdisj_q : Disjoint (e - p) d := by
    have hq0 := ((isFragment_symm_sub.mp hp).nonneg_of_nonneg he.nonneg).1
    rw [disjoint_iff_of_nonneg hq0 hd0]
    have hinf_mem : (e - p) ⊓ d ∈ principalBand (e - p) :=
      (isBand_principalBand (e - p)).isOrderIdeal.mem_of_nonneg_of_le
        (le_inf hq0 hd0) inf_le_left (mem_principalBand_self (e - p))
    have hproj_inf : principalBandProj (e - p) ((e - p) ⊓ d) = (e - p) ⊓ d := by
      rw [principalBandProj_def]; exact (bandProj_eq_self_iff _).mpr hinf_mem
    have hle : (e - p) ⊓ d ≤ principalBandProj (e - p) d :=
      hproj_inf ▸ bandProj_mono (principalBand (e - p)) _ inf_le_right
    exact le_antisymm (hle.trans_eq hd_q) (le_inf hq0 hd0)
  have hdisj_e : Disjoint e d := by
    have he_eq : e = p + (e - p) := by abel
    rw [he_eq]; exact (disjoint_add_right hdisj_p.symm hdisj_q.symm).symm
  have hinf_abs : |d| ⊓ e = 0 :=
    (disjoint_iff_of_nonneg (abs_nonneg d) he.nonneg).mp
      (by rw [abs_of_nonneg hd0]; exact hdisj_e.symm)
  exact sub_eq_zero.mp (he.eq_zero_of_inf_abs_eq_zero hinf_abs)

private lemma isLUB_inf_nsmul_unit_ur {X : Type*} [AddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X] [IsArchimedeanLatticeGroup X]
    {e u : X} (he : IsWeakOrderUnit e) (hu : 0 ≤ u) :
    IsLUB (Set.range fun n : ℕ ↦ u ⊓ ((n : ℝ) • e)) u := by
  refine ⟨by rintro _ ⟨n, rfl⟩; exact inf_le_left, fun w hw ↦ ?_⟩
  set uw := u ⊓ w
  have h0 : (0 : X) ≤ u ⊓ ((0 : ℕ) : ℝ) • e := le_inf hu (by simp)
  have huw0 : 0 ≤ uw := le_inf hu (h0.trans (hw ⟨0, rfl⟩))
  set d := u - uw
  have hd0 : 0 ≤ d := sub_nonneg.mpr inf_le_left
  have hd_eq : d = 0 := by
    by_contra hd_ne
    have hd_pos : 0 < d := lt_of_le_of_ne hd0 (Ne.symm hd_ne)
    have hdisj_false : ¬ Disjoint d e := fun hdisj ↦
      hd_pos.ne'
        (he.eq_zero_of_inf_abs_eq_zero ((disjoint_iff_of_nonneg (abs_nonneg d) he.nonneg).mp
            (by rwa [abs_of_nonneg hd0])))
    rw [disjoint_iff_of_nonneg hd0 he.nonneg] at hdisj_false
    set c := d ⊓ e
    have hc0 : 0 ≤ c := le_inf hd0 he.nonneg
    have hc_pos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hdisj_false)
    have hnsmul_le : ∀ n : ℕ, n • c ≤ u := fun n ↦ by
      induction n with
      | zero => simpa using hu
      | succ n ih =>
        have h1 : n • c ≤ (n : ℝ) • e := by
          rw [← Nat.cast_smul_eq_nsmul ℝ]
          exact smul_le_smul_of_nonneg_left inf_le_right (Nat.cast_nonneg n)
        have h2 : n • c ≤ u ⊓ ((n : ℝ) • e) := le_inf ih h1
        have h4 : n • c ≤ uw := le_inf ih (h2.trans (hw ⟨n, rfl⟩))
        calc (n + 1) • c = c + n • c := succ_nsmul' _ _
          _ ≤ d + uw := add_le_add inf_le_left h4
          _ = u := sub_add_cancel u uw
    exact hc_pos.ne' (IsArchimedeanLatticeGroup.eq_zero_of_forall_nsmul_le hc0 hu hnsmul_le)
  exact (sub_eq_zero.mp hd_eq) ▸ inf_le_right

private lemma isGLB_smul_sub_of_isLUB_ur {X : Type*} [AddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X]
    {ι : Type*} [Nonempty ι] {x : ι → X} {a : X} (hlub : IsLUB (Set.range x) a)
    {c : ℝ} (hc : 0 ≤ c) :
    IsGLB (Set.range fun i ↦ c • (a - x i)) 0 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨by rintro _ ⟨i, rfl⟩; exact smul_nonneg hc (sub_nonneg.mpr (hlub.1 ⟨i, rfl⟩)),
    fun z hz ↦ ?_⟩
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simpa using hz ⟨i₀, rfl⟩
  · have hub : a - c⁻¹ • z ∈ upperBounds (Set.range x) := by
      rintro _ ⟨i, rfl⟩
      have hzi : z ≤ c • (a - x i) := hz ⟨i, rfl⟩
      have h1 : c⁻¹ • z ≤ a - x i := by
        calc c⁻¹ • z ≤ c⁻¹ • (c • (a - x i)) := smul_le_smul_of_nonneg_left hzi (by positivity)
          _ = a - x i := by rw [smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul]
      exact le_sub_comm.mp h1
    have hle0 : c⁻¹ • z ≤ 0 := by
      have hsub := sub_le_sub_left (hlub.2 hub) a; rwa [sub_sub_cancel, sub_self] at hsub
    calc z = c • (c⁻¹ • z) := by rw [smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]
      _ ≤ c • (0 : X) := smul_le_smul_of_nonneg_left hle0 hc_pos.le
      _ = 0 := smul_zero c

private lemma isLUB_of_monotone_nat_of_isOrderContinuous_ur {X : Type*} {Y : Type*}
    [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [Module ℝ X]
    [AddCommGroup Y] [Lattice Y] [IsOrderedAddMonoid Y] [Module ℝ Y]
    {φ : X →ₗ[ℝ] Y} (hφ_cont : IsOrderContinuous φ) (hφ_mono : Monotone φ)
    {u : ℕ → X} (hu_mono : Monotone u) {a : X} (hlub : IsLUB (Set.range u) a) :
    IsLUB (Set.range fun n ↦ φ (u n)) (φ a) := by
  let u' : ULift ℕ → X := fun n ↦ u n.down
  have ht : OrderTendsto u' a := by
    refine orderTendsto_iff.mpr ⟨Set.range fun n : ℕ ↦ a - u n, ⟨a - u 0, 0, rfl⟩, ?_, ⟨?_, ?_⟩, ?_⟩
    · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
      exact ⟨a - u (max m n), ⟨max m n, rfl⟩,
        sub_le_sub_left (hu_mono (le_max_left m n)) a,
        sub_le_sub_left (hu_mono (le_max_right m n)) a⟩
    · rintro _ ⟨n, rfl⟩; exact sub_nonneg.mpr (hlub.1 ⟨n, rfl⟩)
    · intro w hw
      have hub : a - w ∈ upperBounds (Set.range u) := by
        rintro _ ⟨n, rfl⟩; exact le_sub_comm.mp (hw ⟨n, rfl⟩)
      have hsub := sub_le_sub_left (hlub.2 hub) a; rwa [sub_sub_cancel, sub_self] at hsub
    · rintro _ ⟨n₀, rfl⟩
      refine ⟨⟨n₀⟩, fun n hn ↦ ?_⟩
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hlub.1 ⟨n.down, rfl⟩))]
      exact sub_le_sub_left (hu_mono hn) a
  have hφt := (isOrderContinuous_iff.mp hφ_cont) u' a ht
  refine ⟨by rintro _ ⟨n, rfl⟩; exact hφ_mono (hlub.1 ⟨n, rfl⟩), fun w hw ↦ ?_⟩
  obtain ⟨S, ⟨s₀, hs₀⟩, _, hglb, hbound⟩ := orderTendsto_iff.mp hφt
  refine sub_nonpos.mp (hglb.2 fun s hs ↦ ?_)
  obtain ⟨⟨n₀⟩, hn₀⟩ := hbound s hs
  have h1 : φ a - w ≤ φ a - φ (u n₀) := sub_le_sub_left (hw ⟨n₀, rfl⟩) _
  have h2 : φ a - φ (u n₀) ≤ |φ (u' ⟨n₀⟩) - φ a| := by rw [abs_sub_comm]; exact le_abs_self _
  exact (h1.trans h2).trans (hn₀ ⟨n₀⟩ le_rfl)

private lemma mul_comm_ur {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E] {e : E} {he : 0 ≤ e}
    (x y : UniversalCompletion e he) : x * y = y * x := by
  obtain ⟨P, f, g, hf, hg, rfl, rfl⟩ := UniversalCompletion.exists_common_rep₂ x y
  rw [UniversalCompletion.mul_mk, UniversalCompletion.mul_mk, UniversalCompletion.mk_eq_mk_iff]
  exact fun p hp ↦ idealMul_comm (P.nonneg he hp) (hf p hp) (hg p hp)

private lemma mul_add_ur {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E] {e : E} {he : 0 ≤ e}
    (x y z : UniversalCompletion e he) : x * (y + z) = x * y + x * z := by
  obtain ⟨P, f, g, h, hf, hg, hh, rfl, rfl, rfl⟩ := UniversalCompletion.exists_common_rep₃ x y z
  rw [UniversalCompletion.add_mk, UniversalCompletion.mul_mk, UniversalCompletion.mul_mk,
    UniversalCompletion.mul_mk, UniversalCompletion.add_mk, UniversalCompletion.mk_eq_mk_iff]
  exact fun p hp ↦ idealMul_add_right (P.nonneg he hp) (hf p hp) (hg p hp) (hh p hp)

private lemma mul_sub_ur {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E] {e : E} {he : 0 ≤ e}
    (x y z : UniversalCompletion e he) : x * (y - z) = x * y - x * z := by
  obtain ⟨P, f, g, h, hf, hg, hh, rfl, rfl, rfl⟩ := UniversalCompletion.exists_common_rep₃ x y z
  rw [sub_eq_add_neg, UniversalCompletion.neg_mk, UniversalCompletion.add_mk,
    UniversalCompletion.mul_mk, UniversalCompletion.mul_mk, UniversalCompletion.mul_mk,
    sub_eq_add_neg, UniversalCompletion.neg_mk, UniversalCompletion.add_mk,
    UniversalCompletion.mk_eq_mk_iff]
  intro p hp
  rw [← sub_eq_add_neg, idealMul_sub_right (P.nonneg he hp) (hf p hp) (hg p hp) (hh p hp),
    sub_eq_add_neg]

private lemma sub_mul_ur {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E] {e : E} {he : 0 ≤ e}
    (x y z : UniversalCompletion e he) : (x - y) * z = x * z - y * z := by
  rw [mul_comm_ur, mul_sub_ur, mul_comm_ur z x, mul_comm_ur z y]

private lemma mul_mono_ur {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E] {e : E} {he : 0 ≤ e}
    {x x' y y' : UniversalCompletion e he} (hxx : x ≤ x') (hyy : y ≤ y')
    (hx : 0 ≤ x) (hy : 0 ≤ y) : x * y ≤ x' * y' := by
  have h_nonneg_mul : ∀ {a b : UniversalCompletion e he}, 0 ≤ a → 0 ≤ b → 0 ≤ a * b := by
    intro a b ha hb
    obtain ⟨P, fa, fb, hfa, hfb, rfl, rfl⟩ := UniversalCompletion.exists_common_rep₂ a b
    rw [UniversalCompletion.zero_eq_mk_on P, UniversalCompletion.le_mk_iff] at ha hb
    rw [UniversalCompletion.zero_eq_mk_on P, UniversalCompletion.mul_mk,
      UniversalCompletion.le_mk_iff]
    exact fun p hp ↦ idealMul_nonneg_of_nonneg (P.nonneg he hp) (ha p hp) (hb p hp)
      (hfa p hp) (hfb p hp)
  have h1 : x * y ≤ x' * y := by
    have hd : 0 ≤ (x' - x) * y := h_nonneg_mul (sub_nonneg.mpr hxx) hy
    rw [sub_mul_ur, sub_nonneg] at hd; exact hd
  have h2 : x' * y ≤ x' * y' := by
    have hd : 0 ≤ x' * (y' - y) := h_nonneg_mul (hx.trans hxx) (sub_nonneg.mpr hyy)
    rw [mul_sub_ur, sub_nonneg] at hd; exact hd
  exact h1.trans h2

private lemma mul_smul_comm_ur {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E] {e : E} {he : 0 ≤ e}
    (c : ℝ) (x y : UniversalCompletion e he) : x * (c • y) = c • (x * y) := by
  obtain ⟨P, f, g, hf, hg, rfl, rfl⟩ := UniversalCompletion.exists_common_rep₂ x y
  rw [UniversalCompletion.smul_mk, UniversalCompletion.mul_mk, UniversalCompletion.mul_mk,
    UniversalCompletion.smul_mk, UniversalCompletion.mk_eq_mk_iff]
  exact fun p hp ↦ idealMul_smul_right (P.nonneg he hp) c (hf p hp) (hg p hp)

private lemma mul_one_ur {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E] {e : E} {he : 0 ≤ e}
    (x : UniversalCompletion e he) : x * 1 = x := by
  obtain ⟨a, rfl⟩ := UniversalCompletion.exists_rep x
  rw [UniversalCompletion.one_eq_mk_on a.part, UniversalCompletion.mul_mk,
    UniversalCompletion.mk_eq_mk_iff]
  exact fun p hp ↦
    (idealMul_comm (a.part.nonneg he hp) (a.mem p hp)
      (mem_principalOrderIdeal_self p)).trans
      (idealMul_one_left (a.part.nonneg he hp) (a.mem p hp))

private lemma mul_sum_ur {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E] {e : E} {he : 0 ≤ e}
    {ι : Type*} (x : UniversalCompletion e he) (s : Finset ι)
    (f : ι → UniversalCompletion e he) : x * ∑ i ∈ s, f i = ∑ i ∈ s, x * f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    obtain ⟨a, rfl⟩ := UniversalCompletion.exists_rep x
    rw [UniversalCompletion.zero_eq_mk_on a.part, UniversalCompletion.mul_mk,
      UniversalCompletion.mk_eq_mk_iff]
    intro p hp
    rw [idealMul_def, posPart_zero, negPart_zero,
      idealPosMul_zero_right (a.part.nonneg he hp) (posPart_nonneg _)
        ((principalOrderIdeal _).posPart_mem (a.mem p hp)),
      idealPosMul_zero_right (a.part.nonneg he hp) (negPart_nonneg _)
        ((principalOrderIdeal _).negPart_mem (a.mem p hp))]
    abel
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, mul_add_ur, ih]

private lemma frag_mul_frag_ur {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E] {e : E} (he : 0 ≤ e)
    {p q : UniversalCompletion e he} (hp : IsFragment p 1) (hq : IsFragment q 1) :
    p * q = p ⊓ q := by
  have h1 : (0 : UniversalCompletion e he) ≤ 1 := instIsWeakOrderUnitOneUniversalCompletion.nonneg
  obtain ⟨P, fp, fq, hfp, hfq, hp_eq, hq_eq⟩ := UniversalCompletion.exists_common_rep₂ p q
  have hsec_frag : ∀ {u : UniversalCompletion e he} {fu : E → E}
      {hfu : ∀ r ∈ P.carrier, fu r ∈ principalOrderIdeal r},
      IsFragment u 1 → u = UniversalCompletion.mk ⟨P, fu, hfu⟩ →
      ∀ r ∈ P.carrier, IsFragment (fu r) r := by
    intro u fu hfu hu hu_eq r hr
    have hu0 := (hu.nonneg_of_nonneg h1).1
    have hue := (hu.nonneg_of_nonneg h1).2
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
  have hpr := hsec_frag hp hp_eq r hr
  have hqr := hsec_frag hq hq_eq r hr
  rw [idealMul_eq_idealPosMul_of_nonneg (P.nonneg he hr) (hpr.nonneg_of_nonneg (P.nonneg he hr)).1
    (hqr.nonneg_of_nonneg (P.nonneg he hr)).1 (hfp r hr) (hfq r hr)]
  exact idealPosMul_fragment_eq_inf (P.nonneg he hr) hpr hqr

private lemma idealPosMul_one_eq_mul_ur {E : Type*} [AddCommGroup E] [Lattice E]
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
  obtain ⟨rv, _, hrv⟩ := (mem_principalOrderIdeal_iff_of_nonneg h1).mp hvI
  rw [abs_of_nonneg hv0] at hrv
  obtain ⟨M, hM⟩ := exists_nat_ge (max ru rv)
  have huM : u ≤ ((M : ℝ) + 1) • (1 : UniversalCompletion e he) :=
    hru.trans (smul_le_smul_of_nonneg_right (by linarith [le_max_left ru rv]) h1)
  have hvM : v ≤ ((M : ℝ) + 1) • (1 : UniversalCompletion e he) :=
    hrv.trans (smul_le_smul_of_nonneg_right (by linarith [le_max_right ru rv]) h1)
  have hstep_all : ∀ ε : ℝ, 0 < ε →
      idealPosMul (1 : UniversalCompletion e he) u v ≤ u * v + ε • 1 ∧
      u * v ≤ idealPosMul (1 : UniversalCompletion e he) u v + ε • 1 := by
    intro ε hε
    set δ := min 1 (ε / (2 * ((M : ℝ) + 3)))
    have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
    have hδ1 : δ ≤ 1 := min_le_left _ _
    obtain ⟨m₁, _, _, hup_u⟩ := idealRpow_freudenthalStep_error h1 hu0 huI zero_lt_one hδ
    obtain ⟨m₂, _, _, hup_v⟩ := idealRpow_freudenthalStep_error h1 hv0 hvI zero_lt_one hδ
    have hum0 := freudenthalStep_nonneg h1 u m₁; have hum_le := freudenthalStep_le h1 hu0 m₁
    have hvm0 := freudenthalStep_nonneg h1 v m₂; have hvm_le := freudenthalStep_le h1 hv0 m₂
    have humI := (isOrderIdeal_principalOrderIdeal _).mem_of_nonneg_of_le hum0 hum_le huI
    have hvmI := (isOrderIdeal_principalOrderIdeal _).mem_of_nonneg_of_le hvm0 hvm_le hvI
    rw [idealRpow_one h1 hu0 huI, idealRpow_one h1 hum0 humI] at hup_u
    rw [idealRpow_one h1 hv0 hvI, idealRpow_one h1 hvm0 hvmI] at hup_v
    set um := freudenthalStep 1 u m₁; set vm := freudenthalStep 1 v m₂
    obtain ⟨N₁, a, q, ha0, hq_frag, hdisj_q, hsum_q, hu_step⟩ := freudenthalStep_isStep h1 u m₁
    obtain ⟨N₂, b, p, hb0, hp_frag, hdisj_p, hsum_p, hv_step⟩ := freudenthalStep_isStep h1 v m₂
    have hstep_eq : idealPosMul (1 : UniversalCompletion e he) um vm = um * vm := by
      dsimp only [um, vm]; rw [hu_step, hv_step,
        idealPosMul_step_fn_step_fn h1 a ha0 q hq_frag hdisj_q hsum_q b hb0 p hp_frag,
        mul_comm_ur (∑ i, a i • q i), mul_sum_ur (ι := Fin N₁) _ Finset.univ _]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_comm_ur, mul_sum_ur (ι := Fin N₂) _ Finset.univ _]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_comm_ur, mul_smul_comm_ur, mul_comm_ur (b j • p j), mul_smul_comm_ur,
        smul_smul, frag_mul_frag_ur he (hq_frag i) (hp_frag j)]
    have hvm_up_M : vm + δ • 1 ≤ ((M : ℝ) + 2) • (1 : UniversalCompletion e he) := by
      have h1' : ((M : ℝ) + 1) • (1 : UniversalCompletion e he) + (1 : ℝ) • 1 =
          ((M : ℝ) + 2) • 1 := by rw [← add_smul]; ring_nf
      exact (add_le_add (hvm_le.trans hvM) (smul_le_smul_of_nonneg_right hδ1 h1)).trans_eq h1'
    have hδM : 2 * (δ * ((M : ℝ) + 2)) ≤ ε := by
      have h1' : δ * ((M : ℝ) + 2) ≤ δ * ((M : ℝ) + 3) :=
        mul_le_mul_of_nonneg_left (by linarith) hδ.le
      have h2' : δ * ((M : ℝ) + 3) ≤ ε / 2 := by
        have hle := mul_le_mul_of_nonneg_right (min_le_right 1 (ε / (2 * ((M : ℝ) + 3))))
          (by positivity : (0 : ℝ) ≤ (M : ℝ) + 3)
        have hcancel : ε / (2 * ((M : ℝ) + 3)) * ((M : ℝ) + 3) = ε / 2 := by
          field_simp
        linarith
      linarith
    have hmid1 : idealPosMul (1 : UniversalCompletion e he) u v ≤
        idealPosMul (1 : UniversalCompletion e he) um vm + (2 * (δ * ((M : ℝ) + 2))) • 1 := by
      calc idealPosMul (1 : UniversalCompletion e he) u v
          ≤ idealPosMul (1 : UniversalCompletion e he) (um + δ • 1) (vm + δ • 1) :=
            (idealPosMul_mono_left h1 huI
              ((principalOrderIdeal _).add_mem humI ((principalOrderIdeal _).smul_mem _ h1I))
              hup_u hv0).trans
              (idealPosMul_mono_right h1
                ((principalOrderIdeal _).add_mem humI ((principalOrderIdeal _).smul_mem _ h1I))
                hv0 hup_v)
        _ = idealPosMul (1 : UniversalCompletion e he) um vm +
              δ • idealPosMul (1 : UniversalCompletion e he) um 1 +
              δ • idealPosMul (1 : UniversalCompletion e he) 1 (vm + δ • 1) := by
            rw [idealPosMul_add_left h1 hum0 (smul_nonneg hδ.le h1)
                (add_nonneg hvm0 (smul_nonneg hδ.le h1)) humI
                ((principalOrderIdeal _).smul_mem _ h1I)
                ((principalOrderIdeal _).add_mem hvmI ((principalOrderIdeal _).smul_mem _ h1I)),
              idealPosMul_add_right h1 hum0 hvm0 (smul_nonneg hδ.le h1) humI hvmI
                ((principalOrderIdeal _).smul_mem _ h1I),
              idealPosMul_smul_right h1 hδ.le hum0 h1 humI h1I,
              idealPosMul_smul_left h1 hδ.le h1 (add_nonneg hvm0 (smul_nonneg hδ.le h1)) h1I
                ((principalOrderIdeal _).add_mem hvmI ((principalOrderIdeal _).smul_mem _ h1I)),
              add_assoc]
        _ ≤ idealPosMul (1 : UniversalCompletion e he) um vm +
              δ • (((M : ℝ) + 2) • 1) + δ • (((M : ℝ) + 2) • 1) := by
            rw [idealPosMul_one_right h1 hum0 humI,
              idealPosMul_one_left h1 (add_nonneg hvm0 (smul_nonneg hδ.le h1))
                ((principalOrderIdeal _).add_mem hvmI ((principalOrderIdeal _).smul_mem _ h1I))]
            have hum_M2 : um ≤ ((M : ℝ) + 2) • (1 : UniversalCompletion e he) :=
              (hum_le.trans huM).trans (smul_le_smul_of_nonneg_right (by linarith) h1)
            exact add_le_add
              (add_le_add (le_rfl : idealPosMul 1 um vm ≤ _)
                (smul_le_smul_of_nonneg_left hum_M2 hδ.le))
              (smul_le_smul_of_nonneg_left hvm_up_M hδ.le)
        _ = idealPosMul (1 : UniversalCompletion e he) um vm + (2 * (δ * ((M : ℝ) + 2))) • 1 := by
            rw [smul_smul, two_mul, add_smul]; abel
    have hmid2 : u * v ≤ um * vm + (2 * (δ * ((M : ℝ) + 2))) • 1 := by
      have h1u : δ • um = um * (δ • 1) := by
        conv_lhs => rw [← mul_one_ur um]
        rw [← mul_smul_comm_ur]
      have h1v : δ • (vm + δ • 1) = (vm + δ • 1) * (δ • 1) := by
        conv_lhs => rw [← mul_one_ur (vm + δ • 1)]
        rw [← mul_smul_comm_ur]
      have hadd_mul : ∀ x y z : UniversalCompletion e he, (x + y) * z = x * z + y * z :=
        fun x y z ↦ by rw [mul_comm_ur, mul_add_ur, mul_comm_ur z x, mul_comm_ur z y]
      calc u * v
          ≤ (um + δ • 1) * (vm + δ • 1) := mul_mono_ur hup_u hup_v hu0 hv0
        _ = um * (vm + δ • 1) + (δ • 1) * (vm + δ • 1) := hadd_mul _ _ _
        _ = um * vm + um * (δ • 1) + (δ • 1) * (vm + δ • 1) := by rw [mul_add_ur]
        _ = um * vm + δ • um + δ • (vm + δ • 1) := by
            rw [← h1u, mul_comm_ur (δ • 1) (vm + δ • 1), ← h1v]
        _ ≤ um * vm + δ • (((M : ℝ) + 2) • 1) + δ • (((M : ℝ) + 2) • 1) := by
            have hum_M2 : um ≤ ((M : ℝ) + 2) • (1 : UniversalCompletion e he) :=
              (hum_le.trans huM).trans (smul_le_smul_of_nonneg_right (by linarith) h1)
            exact add_le_add
              (add_le_add (le_rfl : um * vm ≤ _) (smul_le_smul_of_nonneg_left hum_M2 hδ.le))
              (smul_le_smul_of_nonneg_left hvm_up_M hδ.le)
        _ = um * vm + (2 * (δ * ((M : ℝ) + 2))) • 1 := by
            rw [smul_smul, two_mul, add_smul]; abel
    refine ⟨?_, ?_⟩
    · refine hmid1.trans ?_
      rw [hstep_eq]
      exact add_le_add (mul_mono_ur hum_le hvm_le hum0 hvm0)
        (smul_le_smul_of_nonneg_right hδM h1)
    · refine hmid2.trans ?_
      rw [← hstep_eq]
      exact add_le_add
        ((idealPosMul_mono_left h1 humI huI hum_le hvm0).trans
          (idealPosMul_mono_right h1 huI hvm0 hvm_le))
        (smul_le_smul_of_nonneg_right hδM h1)
  exact le_antisymm
    (IsArchimedeanLatticeGroup.le_of_forall_add_pos_smul h1 fun ε hε ↦ (hstep_all ε hε).1)
    (IsArchimedeanLatticeGroup.le_of_forall_add_pos_smul h1 fun ε hε ↦ (hstep_all ε hε).2)

end Helpers

section UnivRpow

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E] {e : E}

/-- Real-power functional calculus `u ^ q` (`q > 0`) on the positive cone of
`UniversalCompletion e he`, defined via monotone truncation `u ⊓ (n • 1)`. -/
noncomputable def univRpow (e : E) {he : 0 ≤ e} (u : UniversalCompletion e he) (q : ℝ) :
    UniversalCompletion e he :=
  latticeSup (Set.range fun n : ℕ ↦
    idealRpow (1 : UniversalCompletion e he) (u ⊓ ((n : ℝ) • 1)) q)

private lemma univRpow_bddAbove (he : 0 ≤ e) {u : UniversalCompletion e he} (hu : 0 ≤ u)
    {q : ℝ} (hq : 0 < q) :
    BddAbove (Set.range fun n : ℕ ↦
      idealRpow (1 : UniversalCompletion e he) (u ⊓ ((n : ℝ) • 1)) q) := by
  let _ : IsArchimedeanLatticeGroup (UniversalCompletion e he) :=
    IsDedekindComplete.isArchimedeanLatticeGroup inferInstance
  have h1 : (0 : UniversalCompletion e he) ≤ 1 := instIsWeakOrderUnitOneUniversalCompletion.nonneg
  have hw1 : IsWeakOrderUnit (1 : UniversalCompletion e he) :=
    instIsWeakOrderUnitOneUniversalCompletion
  let q_exc : ℕ → UniversalCompletion e he :=
    fun n ↦ compOf 1 ((u - ((n + 1 : ℕ) : ℝ) • (1 : UniversalCompletion e he))⁺)
  have hq_frag : ∀ n, IsFragment (q_exc n) 1 := fun _ ↦ isFragment_compOf 1 _
  have hq_anti : Antitone q_exc := antitone_nat_of_succ_le fun n ↦
    compOf_mono h1 (posPart_nonneg _)
      (sup_le_sup_right (sub_le_sub_left
        (smul_le_smul_of_nonneg_right (by exact_mod_cast Nat.le_succ (n + 1)) h1) _) 0)
  set qInf := latticeInf (Set.range q_exc)
  have hqInf_glb : IsGLB (Set.range q_exc) qInf :=
    isGLB_inf_of_bdd_ur (Set.range_nonempty q_exc)
      ⟨0, by rintro _ ⟨n, rfl⟩; exact ((hq_frag n).nonneg_of_nonneg h1).1⟩
  have hqInf0 : 0 ≤ qInf :=
    hqInf_glb.2 (by rintro _ ⟨n, rfl⟩; exact ((hq_frag n).nonneg_of_nonneg h1).1)
  have hqInf_zero : qInf = 0 := by
    refine IsArchimedeanLatticeGroup.eq_zero_of_forall_nsmul_le hqInf0 hu fun n ↦ ?_
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    calc (n : ℝ) • qInf
        ≤ ((n + 1 : ℕ) : ℝ) • qInf :=
          smul_le_smul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hqInf0
      _ ≤ ((n + 1 : ℕ) : ℝ) • q_exc n :=
          smul_le_smul_of_nonneg_left (hqInf_glb.1 ⟨n, rfl⟩) (by positivity)
      _ ≤ u := nsmul_compOf_posPart_sub_le_ur hu (n + 1)
  let p : ℕ → UniversalCompletion e he
    | 0 => 1 - q_exc 0
    | n + 1 => q_exc n - q_exc (n + 1)
  have hp_frag : ∀ n, IsFragment (p n) 1 := fun n ↦ by
    rcases n with _ | n
    · exact isFragment_sub_of_le_ur h1 (hq_frag 0) (isFragment_self 1)
        ((hq_frag 0).nonneg_of_nonneg h1).2
    · exact isFragment_sub_of_le_ur h1 (hq_frag (n + 1)) (hq_frag n) (hq_anti (Nat.le_succ n))
  have hp_le_compl : ∀ n, p n ≤ 1 - q_exc n := fun n ↦ by
    rcases n with _ | n
    · exact le_rfl
    · exact sub_le_sub_right ((hq_frag n).nonneg_of_nonneg h1).2 _
  have hp_le_q_prev : ∀ n, p (n + 1) ≤ q_exc n := fun n ↦
    sub_le_self _ ((hq_frag (n + 1)).nonneg_of_nonneg h1).1
  have hp_disj : ∀ m n, m ≠ n → Disjoint (p m) (p n) := by
    suffices hlt : ∀ m n, m < n → Disjoint (p m) (p n) by
      intro m n hmn
      rcases lt_trichotomy m n with h | rfl | h
      · exact hlt m n h
      · exact absurd rfl hmn
      · exact (hlt n m h).symm
    intro m n hmn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hmn
    exact disjoint_of_le_of_nonneg_ur
      ((hp_frag m).nonneg_of_nonneg h1).1 ((hp_frag (m + k + 1)).nonneg_of_nonneg h1).1
      (hp_le_compl m) ((hp_le_q_prev (m + k)).trans (hq_anti (Nat.le_add_right m k)))
      (hq_frag m).symm
  have hp_lub : IsLUB (Set.range p) 1 := by
    refine ⟨by rintro _ ⟨n, rfl⟩; exact ((hp_frag n).nonneg_of_nonneg h1).2, fun w hw ↦ ?_⟩
    have hpartial : ∀ n : ℕ, 1 - q_exc n ≤ w := fun n ↦ by
      induction n with
      | zero => exact hw ⟨0, rfl⟩
      | succ n ih =>
        have hdisj_step : Disjoint (1 - q_exc n) (p (n + 1)) :=
          disjoint_of_le_of_nonneg_ur (sub_nonneg.mpr ((hq_frag n).nonneg_of_nonneg h1).2)
            ((hp_frag (n + 1)).nonneg_of_nonneg h1).1 le_rfl (hp_le_q_prev n) (hq_frag n).symm
        have hsum_eq : 1 - q_exc (n + 1) = (1 - q_exc n) ⊔ p (n + 1) := by
          have h1' : 1 - q_exc (n + 1) = (1 - q_exc n) + p (n + 1) := by dsimp only [p]; abel
          rw [h1', add_eq_sup_of_disjoint_ur (sub_nonneg.mpr ((hq_frag n).nonneg_of_nonneg h1).2)
            ((hp_frag (n + 1)).nonneg_of_nonneg h1).1 hdisj_step]
        rw [hsum_eq]; exact sup_le ih (hw ⟨n + 1, rfl⟩)
    exact sub_nonpos.mp
      (hqInf_zero ▸ hqInf_glb.2 (by rintro _ ⟨n, rfl⟩; exact sub_le_comm.mp (hpartial n)))
  let P : CountableOrthPartition (1 : UniversalCompletion e he) :=
    { seq := p, isFragment := hp_frag, pairwiseDisjoint := hp_disj, isLUB_range := hp_lub }
  have hproj_bound : ∀ n : ℕ, principalBandProj (p n) u ≤ ((n + 1 : ℕ) : ℝ) • p n := fun n ↦ by
    refine principalBandProj_le_of_disjoint_posPart_sub_ur (hp_frag n) ((n + 1 : ℕ) : ℝ) ?_
    set a := (u - ((n + 1 : ℕ) : ℝ) • (1 : UniversalCompletion e he))⁺
    have ha0 : 0 ≤ a := posPart_nonneg _
    have h1q_disj_a : Disjoint (1 - q_exc n) a := by
      rw [disjoint_iff_of_nonneg (sub_nonneg.mpr ((hq_frag n).nonneg_of_nonneg h1).2) ha0]
      have hinf_comp : (1 - q_exc n) ⊓ q_exc n = 0 :=
        (disjoint_iff_of_nonneg (sub_nonneg.mpr ((hq_frag n).nonneg_of_nonneg h1).2)
          ((hq_frag n).nonneg_of_nonneg h1).1).mp (hq_frag n).symm
      have hlub_a := isLUB_inf_nsmul_compOf h1 ha0
      have h1_le : (1 - q_exc n) ⊓ (1 • a) ≤ (1 - q_exc n) ⊓ q_exc n :=
        le_inf inf_le_left
          ((le_inf (inf_le_left.trans (sub_le_self _ ((hq_frag n).nonneg_of_nonneg h1).1))
            inf_le_right).trans (hlub_a.1 ⟨1, rfl⟩))
      rw [one_nsmul] at h1_le
      exact le_antisymm (h1_le.trans_eq hinf_comp)
        (le_inf (sub_nonneg.mpr ((hq_frag n).nonneg_of_nonneg h1).2) ha0)
    exact disjoint_of_le_of_nonneg_ur
      ((hp_frag n).nonneg_of_nonneg h1).1 ha0 (hp_le_compl n) le_rfl h1q_disj_a
  let sec : ℕ → UniversalCompletion e he := fun n ↦ (((n + 1 : ℕ) : ℝ) ^ q) • p n
  have hsec_disj : (Set.range sec).Pairwise Disjoint := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hne
    exact disjoint_smul_left (((m + 1 : ℕ) : ℝ) ^ q)
      (disjoint_smul_right (((n + 1 : ℕ) : ℝ) ^ q) (hp_disj m n fun h ↦ hne (congrArg sec h)))
  obtain ⟨u_lat, hu_lat⟩ := isLaterallyComplete_universalCompletion
    (Set.range sec) (Set.range_nonempty sec)
    (by rintro _ ⟨n, rfl⟩; exact smul_nonneg (by positivity) ((hp_frag n).nonneg_of_nonneg h1).1)
    hsec_disj
  refine ⟨u_lat, ?_⟩
  rintro _ ⟨m, rfl⟩; dsimp only
  set x := u ⊓ ((m : ℝ) • 1)
  have hx0 : 0 ≤ x := le_inf hu (smul_nonneg (Nat.cast_nonneg (α := ℝ) m) h1)
  have hxI : x ∈ principalOrderIdeal (1 : UniversalCompletion e he) :=
    (isOrderIdeal_principalOrderIdeal _).mem_of_nonneg_of_le hx0 inf_le_right
      ((principalOrderIdeal _).smul_mem _ (mem_principalOrderIdeal_self _))
  rw [← hw1.principalBandProj_self (idealRpow (1 : UniversalCompletion e he) x q)]
  refine (isLUB_principalBandProj_of_nonneg h1 P (idealRpow_nonneg h1 hx0 hxI hq)).2 ?_
  rintro _ ⟨n, rfl⟩
  have hdecomp := eq_principalBandProj_add_compl_ur hw1 (hp_frag n) hx0
  have hpart1 : principalBandProj (p n) x ≤ ((n + 1 : ℕ) : ℝ) • p n :=
    (bandProj_mono (principalBand (p n)) _ inf_le_left).trans (hproj_bound n)
  have hpart2 : principalBandProj (1 - p n) x ≤ (m : ℝ) • (1 - p n) :=
    (bandProj_mono (principalBand (1 - p n)) _ inf_le_right).trans_eq
      ((map_smul _ _ _).trans (by
        rw [← principalBandProj_def, ← compOf_def,
          compOf_eq_self_of_isFragment (isFragment_symm_sub.mp (hp_frag n))]))
  let pf : Fin 2 → UniversalCompletion e he := ![p n, 1 - p n]
  let cf : Fin 2 → ℝ := ![((n + 1 : ℕ) : ℝ), (m : ℝ)]
  have hpf_frag : ∀ i, IsFragment (pf i) 1 := fun i ↦ by
    fin_cases i; exacts [hp_frag n, isFragment_symm_sub.mp (hp_frag n)]
  have hpf_disj : ∀ i j, i ≠ j → Disjoint (pf i) (pf j) := fun i j hij ↦ by
    rcases i with ⟨_ | _ | i, hi⟩ <;> rcases j with ⟨_ | _ | j, hj⟩ <;>
      first | exact absurd rfl hij | exact hp_frag n | exact (hp_frag n).symm | omega
  have hpf_sum : ∑ i, pf i = 1 := by simp [Fin.sum_univ_two, pf]
  have hx_le_step : x ≤ ∑ i, cf i • pf i := by
    rw [hdecomp, Fin.sum_univ_two]; exact add_le_add hpart1 hpart2
  have hcf0 : ∀ i, 0 ≤ cf i := fun i ↦ by
    fin_cases i; exacts [Nat.cast_nonneg (n + 1), Nat.cast_nonneg m]
  have hrpow_le := (idealRpow_mono h1 hx0 hx_le_step
    ((principalOrderIdeal _).sum_mem fun i _ ↦
      (principalOrderIdeal _).smul_mem _ ((hpf_frag i).mem_principalOrderIdeal h1))
    hq).trans_eq (idealRpow_step_fn h1 cf hcf0 pf hpf_frag hpf_disj hpf_sum hq)
  have hproj_step : principalBandProj (p n) (∑ i, (cf i ^ q) • pf i) = sec n := by
    rw [Fin.sum_univ_two, map_add, map_smul, map_smul]
    have hp_self : principalBandProj (p n) (pf 0) = p n := by
      have h0 : pf 0 = p n := rfl
      rw [h0, principalBandProj_def]; exact (bandProj_eq_self_iff _).mpr (mem_principalBand_self _)
    have hp_orth : principalBandProj (p n) (pf 1) = 0 := by
      have h1' : pf 1 = 1 - p n := rfl
      rw [h1', principalBandProj_def]
      exact (bandProj_eq_zero_iff _).mpr fun y hy ↦
        (disjoint_of_mem_principalBand_ur hy (hp_frag n)).symm
    rw [hp_self, hp_orth, smul_zero, add_zero]; rfl
  exact ((bandProj_mono (principalBand (p n)) _ hrpow_le).trans_eq hproj_step).trans
    (hu_lat.1 ⟨n, rfl⟩)

/-- `univRpow e u q` is the least upper bound of `idealRpow 1 (u ⊓ (n • 1)) q` (`n : ℕ`). -/
theorem isLUB_univRpow (he : 0 ≤ e) {u : UniversalCompletion e he} (hu : 0 ≤ u)
    {q : ℝ} (hq : 0 < q) :
    IsLUB (Set.range fun n : ℕ ↦
      idealRpow (1 : UniversalCompletion e he) (u ⊓ ((n : ℝ) • 1)) q)
      (univRpow e u q) :=
  isLUB_sup_of_bdd_ur (Set.range_nonempty _) (univRpow_bddAbove he hu hq)

/-- Nonnegativity of `univRpow e u q` for `0 ≤ u` and `0 < q`. -/
theorem univRpow_nonneg (he : 0 ≤ e) {u : UniversalCompletion e he} (hu : 0 ≤ u)
    {q : ℝ} (hq : 0 < q) :
    0 ≤ univRpow e u q := by
  have h1 : (0 : UniversalCompletion e he) ≤ 1 := instIsWeakOrderUnitOneUniversalCompletion.nonneg
  have hle := (isLUB_univRpow he hu hq).1 ⟨0, rfl⟩
  dsimp only at hle
  simp only [Nat.cast_zero, zero_smul, inf_of_le_right hu, idealRpow_zero h1 hq] at hle
  exact hle

/-- On `principalOrderIdeal (1 : UniversalCompletion e he)`, `univRpow e u q` agrees with
`idealRpow 1 u q`. -/
theorem univRpow_eq_idealRpow (he : 0 ≤ e) {u : UniversalCompletion e he} (hu0 : 0 ≤ u)
    (huI : u ∈ principalOrderIdeal (1 : UniversalCompletion e he)) {q : ℝ} (hq : 0 < q) :
    univRpow e u q = idealRpow (1 : UniversalCompletion e he) u q := by
  have h1 : (0 : UniversalCompletion e he) ≤ 1 := instIsWeakOrderUnitOneUniversalCompletion.nonneg
  obtain ⟨r, _, hr⟩ := (mem_principalOrderIdeal_iff_of_nonneg h1).mp huI
  rw [abs_of_nonneg hu0] at hr
  obtain ⟨N, hN⟩ := exists_nat_ge r
  have huN : u ≤ (N : ℝ) • (1 : UniversalCompletion e he) :=
    hr.trans (smul_le_smul_of_nonneg_right hN h1)
  have hlub := isLUB_univRpow he hu0 hq
  refine le_antisymm (hlub.2 ?_) ?_
  · rintro _ ⟨n, rfl⟩
    exact idealRpow_mono h1
      (le_inf hu0 (smul_nonneg (Nat.cast_nonneg (α := ℝ) n) h1)) inf_le_left huI hq
  · have hN_eq : u ⊓ ((N : ℝ) • 1) = u := inf_eq_left.mpr huN
    have hmem := hlub.1 ⟨N, rfl⟩; dsimp only at hmem; rwa [hN_eq] at hmem

/-- `univRpow e 0 q = 0` for `0 < q`. -/
@[simp]
theorem univRpow_zero (he : 0 ≤ e) {q : ℝ} (hq : 0 < q) :
    univRpow e (0 : UniversalCompletion e he) q = 0 := by
  have h1 : (0 : UniversalCompletion e he) ≤ 1 := instIsWeakOrderUnitOneUniversalCompletion.nonneg
  rw [univRpow_eq_idealRpow he le_rfl (principalOrderIdeal _).zero_mem hq, idealRpow_zero h1 hq]

/-- `univRpow e u 1 = u` for `0 ≤ u`. -/
@[simp]
theorem univRpow_one (he : 0 ≤ e) {u : UniversalCompletion e he} (hu : 0 ≤ u) :
    univRpow e u 1 = u := by
  let _ : IsArchimedeanLatticeGroup (UniversalCompletion e he) :=
    IsDedekindComplete.isArchimedeanLatticeGroup inferInstance
  have h1 : (0 : UniversalCompletion e he) ≤ 1 := instIsWeakOrderUnitOneUniversalCompletion.nonneg
  have h_eq : (fun n : ℕ ↦
      idealRpow (1 : UniversalCompletion e he) (u ⊓ ((n : ℝ) • 1)) 1) =
      fun n : ℕ ↦ u ⊓ ((n : ℝ) • 1) := funext fun n ↦
    idealRpow_one h1 (le_inf hu (smul_nonneg (Nat.cast_nonneg (α := ℝ) n) h1))
      ((isOrderIdeal_principalOrderIdeal _).mem_of_nonneg_of_le
        (le_inf hu (smul_nonneg (Nat.cast_nonneg (α := ℝ) n) h1)) inf_le_right
        ((principalOrderIdeal _).smul_mem _ (mem_principalOrderIdeal_self _)))
  have hlub := isLUB_univRpow he hu zero_lt_one
  rw [h_eq] at hlub
  exact hlub.unique (isLUB_inf_nsmul_unit_ur instIsWeakOrderUnitOneUniversalCompletion hu)

/-- Monotonicity of `univRpow e · q` on `(UniversalCompletion e he)⁺`. -/
theorem univRpow_mono (he : 0 ≤ e) {u v : UniversalCompletion e he} (hu : 0 ≤ u)
    (huv : u ≤ v) {q : ℝ} (hq : 0 < q) :
    univRpow e u q ≤ univRpow e v q := by
  have h1 : (0 : UniversalCompletion e he) ≤ 1 := instIsWeakOrderUnitOneUniversalCompletion.nonneg
  refine (isLUB_univRpow he hu hq).2 ?_
  rintro _ ⟨n, rfl⟩
  have hle : u ⊓ ((n : ℝ) • 1) ≤ v ⊓ ((n : ℝ) • 1) := inf_le_inf_right _ huv
  have hvnI : v ⊓ ((n : ℝ) • 1) ∈ principalOrderIdeal (1 : UniversalCompletion e he) :=
    (isOrderIdeal_principalOrderIdeal _).mem_of_nonneg_of_le
      (le_inf (hu.trans huv) (smul_nonneg (Nat.cast_nonneg (α := ℝ) n) h1)) inf_le_right
      ((principalOrderIdeal _).smul_mem _ (mem_principalOrderIdeal_self _))
  exact (idealRpow_mono h1
    (le_inf hu (smul_nonneg (Nat.cast_nonneg (α := ℝ) n) h1)) hle hvnI hq).trans
    ((isLUB_univRpow he (hu.trans huv) hq).1 ⟨n, rfl⟩)

/-- Fragments of `1` are idempotent under `univRpow e · q` (`q > 0`). -/
theorem univRpow_fragment (he : 0 ≤ e) {p : UniversalCompletion e he} (hp : IsFragment p 1)
    {q : ℝ} (hq : 0 < q) :
    univRpow e p q = p := by
  have h1 : (0 : UniversalCompletion e he) ≤ 1 := instIsWeakOrderUnitOneUniversalCompletion.nonneg
  rw [univRpow_eq_idealRpow he (hp.nonneg_of_nonneg h1).1 (hp.mem_principalOrderIdeal h1) hq,
    idealRpow_fragment h1 hp hq]

/-- Evaluation of `univRpow e · q` (`q > 0`) on finite step functions `∑ i, c i • p i`. -/
theorem univRpow_step_fn (he : 0 ≤ e) {k : ℕ} (c : Fin k → ℝ) (hc : ∀ i, 0 ≤ c i)
    (p : Fin k → UniversalCompletion e he) (hp : ∀ i, IsFragment (p i) 1)
    (hdisj : ∀ i j, i ≠ j → Disjoint (p i) (p j)) (hsum : ∑ i, p i = 1)
    {q : ℝ} (hq : 0 < q) :
    univRpow e (∑ i, c i • p i) q = ∑ i, (c i ^ q) • p i := by
  have h1 : (0 : UniversalCompletion e he) ≤ 1 := instIsWeakOrderUnitOneUniversalCompletion.nonneg
  have hstep0 : 0 ≤ ∑ i, c i • p i :=
    Finset.sum_nonneg fun i _ ↦ smul_nonneg (hc i) ((hp i).nonneg_of_nonneg h1).1
  have hstepI : ∑ i, c i • p i ∈ principalOrderIdeal (1 : UniversalCompletion e he) :=
    (principalOrderIdeal _).sum_mem fun i _ ↦
      (principalOrderIdeal _).smul_mem _ ((hp i).mem_principalOrderIdeal h1)
  rw [univRpow_eq_idealRpow he hstep0 hstepI hq,
    idealRpow_step_fn h1 c hc p hp hdisj hsum hq]

private lemma univRpow_smul_le (he : 0 ≤ e) {c : ℝ} (hc : 0 < c) {u : UniversalCompletion e he}
    (hu : 0 ≤ u) {q : ℝ} (hq : 0 < q) :
    univRpow e (c • u) q ≤ (c ^ q) • univRpow e u q := by
  have h1 : (0 : UniversalCompletion e he) ≤ 1 := instIsWeakOrderUnitOneUniversalCompletion.nonneg
  obtain ⟨M, hM⟩ := exists_nat_ge c⁻¹
  have hcM : 1 ≤ c * (M : ℝ) := by
    calc (1 : ℝ) = c * c⁻¹ := (mul_inv_cancel₀ hc.ne').symm
      _ ≤ c * (M : ℝ) := mul_le_mul_of_nonneg_left hM hc.le
  refine (isLUB_univRpow he (smul_nonneg hc.le hu) hq).2 ?_
  rintro _ ⟨n, rfl⟩
  have htrunc : (c • u) ⊓ ((n : ℝ) • 1) ≤ c • (u ⊓ (((M * n : ℕ) : ℝ) • 1)) := by
    have hsmul_inf : c • (u ⊓ (((M * n : ℕ) : ℝ) • 1)) =
        (c • u) ⊓ (c • (((M * n : ℕ) : ℝ) • 1)) := by
      refine le_antisymm
        (le_inf (smul_le_smul_of_nonneg_left inf_le_left hc.le)
          (smul_le_smul_of_nonneg_left inf_le_right hc.le)) ?_
      have h2' : c⁻¹ • ((c • u) ⊓ (c • (((M * n : ℕ) : ℝ) • 1))) ≤
          u ⊓ (((M * n : ℕ) : ℝ) • 1) := by
        refine le_inf ?_ ?_
        · calc c⁻¹ • ((c • u) ⊓ (c • (((M * n : ℕ) : ℝ) • 1)))
              ≤ c⁻¹ • (c • u) := smul_le_smul_of_nonneg_left inf_le_left (by positivity)
            _ = u := by rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
        · calc c⁻¹ • ((c • u) ⊓ (c • (((M * n : ℕ) : ℝ) • 1)))
              ≤ c⁻¹ • (c • (((M * n : ℕ) : ℝ) • 1)) :=
                smul_le_smul_of_nonneg_left inf_le_right (by positivity)
            _ = ((M * n : ℕ) : ℝ) • 1 := by rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
      have hcc : (c • u) ⊓ (c • (((M * n : ℕ) : ℝ) • 1)) =
          c • (c⁻¹ • ((c • u) ⊓ (c • (((M * n : ℕ) : ℝ) • 1)))) := by
        have h1' : (c * c⁻¹) • ((c • u) ⊓ (c • (((M * n : ℕ) : ℝ) • 1))) =
            (c • u) ⊓ (c • (((M * n : ℕ) : ℝ) • 1)) := by
          rw [mul_inv_cancel₀ hc.ne', one_smul]
        conv_lhs at h1' => rw [mul_smul]
        exact h1'.symm
      exact hcc.trans_le (smul_le_smul_of_nonneg_left h2' hc.le)
    rw [hsmul_inf, smul_smul]
    refine inf_le_inf_left _ (smul_le_smul_of_nonneg_right ?_ h1)
    calc (n : ℝ) = 1 * (n : ℝ) := (one_mul _).symm
      _ ≤ (c * (M : ℝ)) * (n : ℝ) := mul_le_mul_of_nonneg_right hcM (Nat.cast_nonneg n)
      _ = c * ((M * n : ℕ) : ℝ) := by push_cast; ring
  have hMn0 : 0 ≤ u ⊓ (((M * n : ℕ) : ℝ) • 1) :=
    le_inf hu (smul_nonneg (Nat.cast_nonneg (α := ℝ) _) h1)
  have hMnI : u ⊓ (((M * n : ℕ) : ℝ) • 1) ∈ principalOrderIdeal (1 : UniversalCompletion e he) :=
    (isOrderIdeal_principalOrderIdeal _).mem_of_nonneg_of_le hMn0 inf_le_right
      ((principalOrderIdeal _).smul_mem _ (mem_principalOrderIdeal_self _))
  calc idealRpow (1 : UniversalCompletion e he) ((c • u) ⊓ ((n : ℝ) • 1)) q
      ≤ idealRpow (1 : UniversalCompletion e he) (c • (u ⊓ (((M * n : ℕ) : ℝ) • 1))) q :=
        idealRpow_mono h1
          (le_inf (smul_nonneg hc.le hu) (smul_nonneg (Nat.cast_nonneg (α := ℝ) n) h1))
          htrunc ((principalOrderIdeal _).smul_mem c hMnI) hq
    _ = (c ^ q) • idealRpow (1 : UniversalCompletion e he) (u ⊓ (((M * n : ℕ) : ℝ) • 1)) q :=
        idealRpow_smul h1 hc.le hMn0 hMnI hq
    _ ≤ (c ^ q) • univRpow e u q :=
        smul_le_smul_of_nonneg_left ((isLUB_univRpow he hu hq).1 ⟨M * n, rfl⟩)
          (Real.rpow_nonneg hc.le q)

/-- Positive homogeneity `univRpow e (c • u) q = (c ^ q) • univRpow e u q` for `0 ≤ c`, `0 ≤ u`,
and `0 < q`. -/
theorem univRpow_smul (he : 0 ≤ e) {c : ℝ} (hc : 0 ≤ c) {u : UniversalCompletion e he}
    (hu : 0 ≤ u) {q : ℝ} (hq : 0 < q) :
    univRpow e (c • u) q = (c ^ q) • univRpow e u q := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp [Real.zero_rpow hq.ne', univRpow_zero he hq]
  · refine le_antisymm (univRpow_smul_le he hc_pos hu hq) ?_
    have hinv := univRpow_smul_le he (inv_pos.mpr hc_pos) (smul_nonneg hc_pos.le hu) hq
    rw [smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul] at hinv
    have hcq : 0 < c ^ q := Real.rpow_pos_of_pos hc_pos q
    calc (c ^ q) • univRpow e u q
        ≤ (c ^ q) • (((c⁻¹) ^ q) • univRpow e (c • u) q) :=
          smul_le_smul_of_nonneg_left hinv hcq.le
      _ = ((c * c⁻¹) ^ q) • univRpow e (c • u) q := by
          rw [smul_smul, ← Real.mul_rpow hc_pos.le (inv_nonneg.mpr hc_pos.le)]
      _ = univRpow e (c • u) q := by
          rw [mul_inv_cancel₀ hc_pos.ne', Real.one_rpow, one_smul]

/-- Order continuity from below of `univRpow e · q` (`q > 0`) on `(UniversalCompletion e he)⁺`. -/
theorem univRpow_orderContinuous_below (he : 0 ≤ e) {a : UniversalCompletion e he} {q : ℝ}
    (hq : 0 < q) {ι : Type*} [Nonempty ι] {u : ι → UniversalCompletion e he}
    (hu0 : ∀ i, 0 ≤ u i) (hlub : IsLUB (Set.range u) a) :
    IsLUB (Set.range fun i ↦ univRpow e (u i) q) (univRpow e a q) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have ha0 : 0 ≤ a := (hu0 i₀).trans (hlub.1 ⟨i₀, rfl⟩)
  have h1 : (0 : UniversalCompletion e he) ≤ 1 := instIsWeakOrderUnitOneUniversalCompletion.nonneg
  refine ⟨by rintro _ ⟨i, rfl⟩; exact univRpow_mono he (hu0 i) (hlub.1 ⟨i, rfl⟩) hq,
    fun w hw ↦ ?_⟩
  refine (isLUB_univRpow he ha0 hq).2 ?_
  rintro _ ⟨n, rfl⟩
  have hlub_trunc : IsLUB (Set.range fun i ↦ u i ⊓ ((n : ℝ) • 1)) (a ⊓ ((n : ℝ) • 1)) := by
    have himg := isLUB_image_inf_right hlub ((n : ℝ) • (1 : UniversalCompletion e he))
    convert himg using 1; ext x; simp
  have ha_trunc0 : 0 ≤ a ⊓ ((n : ℝ) • 1) :=
    le_inf ha0 (smul_nonneg (Nat.cast_nonneg (α := ℝ) n) h1)
  have ha_truncI : a ⊓ ((n : ℝ) • 1) ∈ principalOrderIdeal (1 : UniversalCompletion e he) :=
    (isOrderIdeal_principalOrderIdeal _).mem_of_nonneg_of_le ha_trunc0 inf_le_right
      ((principalOrderIdeal _).smul_mem _ (mem_principalOrderIdeal_self _))
  have hrpow_lub := idealRpow_orderContinuous_below h1 ha_trunc0 ha_truncI hq
    (fun i ↦ le_inf (hu0 i) (smul_nonneg (Nat.cast_nonneg (α := ℝ) n) h1)) hlub_trunc
  refine hrpow_lub.2 ?_
  rintro _ ⟨i, rfl⟩
  exact ((isLUB_univRpow he (hu0 i) hq).1 ⟨n, rfl⟩).trans (hw ⟨i, rfl⟩)

/-- Compatibility of `univRpow` with `univEmbed` on `principalOrderIdeal e`:
`univRpow e (univEmbed e x) q = univEmbed e (idealRpow e x q)`. -/
theorem univRpow_univEmbed [IsWeakOrderUnit e] {x : E} (hx0 : 0 ≤ x)
    (hxI : x ∈ principalOrderIdeal e) {q : ℝ} (hq : 0 < q) :
    univRpow e (univEmbed e x) q = univEmbed e (idealRpow e x q) := by
  let _ : IsArchimedeanLatticeGroup (UniversalCompletion e ‹IsWeakOrderUnit e›.nonneg) :=
    IsDedekindComplete.isArchimedeanLatticeGroup inferInstance
  have he : 0 ≤ e := ‹IsWeakOrderUnit e›.nonneg
  have h1 : (0 : UniversalCompletion e he) ≤ 1 := instIsWeakOrderUnitOneUniversalCompletion.nonneg
  obtain ⟨r, hr0, hr⟩ := (mem_principalOrderIdeal_iff_of_nonneg he).mp hxI
  have hx1 : univEmbed e x ∈ principalOrderIdeal (1 : UniversalCompletion e he) :=
    (mem_principalOrderIdeal_iff_of_nonneg h1).mpr ⟨r, hr0, by
      rw [← (isLatticeHom_univEmbed e).map_abs, ← univEmbed_unit e, ← map_smul]
      exact (isLatticeHom_univEmbed e).monotone hr⟩
  rw [univRpow_eq_idealRpow he ((isLatticeHom_univEmbed e).nonneg_of_nonneg hx0) hx1 hq]
  have hcomp_embed : ∀ y : E, 0 ≤ y → univEmbed e (compOf e y) = compOf 1 (univEmbed e y) := by
    intro y hy0
    have hlub_emb := isLUB_of_monotone_nat_of_isOrderContinuous_ur
      (isOrderContinuous_univEmbed e) (isLatticeHom_univEmbed e).monotone
      (fun m n hmn ↦ inf_le_inf_left _ (nsmul_le_nsmul_left hy0 hmn))
      (isLUB_inf_nsmul_compOf he hy0)
    have heq_seq : (fun n : ℕ ↦ univEmbed e (e ⊓ (n • y))) =
        fun n : ℕ ↦ (1 : UniversalCompletion e he) ⊓ (n • univEmbed e y) := funext fun n ↦ by
      rw [(isLatticeHom_univEmbed e).map_inf, univEmbed_unit e, map_nsmul]
    rw [heq_seq] at hlub_emb
    exact hlub_emb.unique
      (isLUB_inf_nsmul_compOf h1 ((isLatticeHom_univEmbed e).nonneg_of_nonneg hy0))
  have hstep_embed : ∀ m : ℕ,
      univEmbed e (freudenthalStep e x m) = freudenthalStep 1 (univEmbed e x) m := by
    intro m; rw [freudenthalStep_def, freudenthalStep_def, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul]; congr 1
    rw [hcomp_embed _ (posPart_nonneg _), (isLatticeHom_univEmbed e).map_posPart, map_sub,
      map_smul, univEmbed_unit e]
  have h_err_both : ∀ ε : ℝ, 0 < ε →
      idealRpow 1 (univEmbed e x) q ≤ univEmbed e (idealRpow e x q) + ε • 1 ∧
      univEmbed e (idealRpow e x q) ≤ idealRpow 1 (univEmbed e x) q + ε • 1 := by
    intro ε hε
    obtain ⟨m1, _, _, hup1⟩ := idealRpow_freudenthalStep_error he hx0 hxI hq (half_pos hε)
    obtain ⟨m2, _, _, hup2⟩ := idealRpow_freudenthalStep_error h1
      ((isLatticeHom_univEmbed e).nonneg_of_nonneg hx0) hx1 hq (half_pos hε)
    set m := max m1 m2
    have hxm0 := freudenthalStep_nonneg he x m
    have hxmI := (isOrderIdeal_principalOrderIdeal e).mem_of_nonneg_of_le
      hxm0 (freudenthalStep_le he hx0 m) hxI
    have hy_m0 := freudenthalStep_nonneg h1 (univEmbed e x) m
    have hy_mI := (isOrderIdeal_principalOrderIdeal _).mem_of_nonneg_of_le hy_m0
      (freudenthalStep_le h1 ((isLatticeHom_univEmbed e).nonneg_of_nonneg hx0) m) hx1
    have hstep_rpow : idealRpow 1 (freudenthalStep 1 (univEmbed e x) m) q =
        univEmbed e (idealRpow e (freudenthalStep e x m) q) := by
      obtain ⟨N, c, p, hc0, hp, hdisj, hsum, hstep⟩ := freudenthalStep_isStep he x m
      have hstep1 : freudenthalStep 1 (univEmbed e x) m = ∑ i, c i • univEmbed e (p i) := by
        rw [← hstep_embed m, hstep, map_sum]; exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
      have hp1 : ∀ i, IsFragment (univEmbed e (p i)) 1 := fun i ↦ by
        have h1' := IsLatticeHom.map_disjoint (isLatticeHom_univEmbed e) (hp i)
        rwa [map_sub, univEmbed_unit e] at h1'
      rw [hstep1, hstep,
        idealRpow_step_fn h1 c hc0 (fun i ↦ univEmbed e (p i)) hp1
          (fun i j hij ↦ IsLatticeHom.map_disjoint (isLatticeHom_univEmbed e) (hdisj i j hij))
          (by rw [← map_sum, hsum, univEmbed_unit e]) hq,
        idealRpow_step_fn he c hc0 p hp hdisj hsum hq, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (map_smul _ _ _).symm
    have h_err1 : idealRpow e x q ≤ idealRpow e (freudenthalStep e x m) q + (ε / 2) • e :=
      hup1.trans (add_le_add (idealRpow_mono he (freudenthalStep_nonneg he x m1)
        (freudenthalStep_mono he x (le_max_left m1 m2)) hxmI hq) le_rfl)
    have h_err2 : idealRpow 1 (univEmbed e x) q ≤
        idealRpow 1 (freudenthalStep 1 (univEmbed e x) m) q + (ε / 2) • 1 :=
      hup2.trans (add_le_add (idealRpow_mono h1 (freudenthalStep_nonneg h1 (univEmbed e x) m2)
        (freudenthalStep_mono h1 (univEmbed e x) (le_max_right m1 m2)) hy_mI hq) le_rfl)
    have h_low1 := (isLatticeHom_univEmbed e).monotone
      (idealRpow_mono he hxm0 (freudenthalStep_le he hx0 m) hxI hq)
    have h_low2 := idealRpow_mono h1 hy_m0
      (freudenthalStep_le h1 ((isLatticeHom_univEmbed e).nonneg_of_nonneg hx0) m) hx1 hq
    have hhalf_le : (ε / 2) • (1 : UniversalCompletion e he) ≤ ε • 1 :=
      smul_le_smul_of_nonneg_right (by linarith) h1
    refine ⟨(h_err2.trans (add_le_add (hstep_rpow.trans_le h_low1) le_rfl)).trans
      (add_le_add le_rfl hhalf_le), ?_⟩
    have h1' := (isLatticeHom_univEmbed e).monotone h_err1
    rw [map_add, map_smul, univEmbed_unit e, ← hstep_rpow] at h1'
    exact (h1'.trans (add_le_add h_low2 le_rfl)).trans (add_le_add le_rfl hhalf_le)
  exact le_antisymm
    (IsArchimedeanLatticeGroup.le_of_forall_add_pos_smul h1 fun ε hε ↦ (h_err_both ε hε).1)
    (IsArchimedeanLatticeGroup.le_of_forall_add_pos_smul h1 fun ε hε ↦ (h_err_both ε hε).2)

/-- **Young's inequality** on `(UniversalCompletion e he)⁺`: for conjugate exponents `1 < p, q`
(`p⁻¹ + q⁻¹ = 1`), `u * v ≤ p⁻¹ • univRpow e u p + q⁻¹ • univRpow e v q`. -/
theorem mul_le_young_univ (he : 0 ≤ e) {u v : UniversalCompletion e he} (hu : 0 ≤ u)
    (hv : 0 ≤ v) {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hpq : p⁻¹ + q⁻¹ = 1) :
    u * v ≤ p⁻¹ • univRpow e u p + q⁻¹ • univRpow e v q := by
  let _ : IsArchimedeanLatticeGroup (UniversalCompletion e he) :=
    IsDedekindComplete.isArchimedeanLatticeGroup inferInstance
  have h1 : (0 : UniversalCompletion e he) ≤ 1 := instIsWeakOrderUnitOneUniversalCompletion.nonneg
  have hp0 : 0 < p := zero_lt_one.trans hp; have hq0 : 0 < q := zero_lt_one.trans hq
  set R := p⁻¹ • univRpow e u p + q⁻¹ • univRpow e v q
  have htrunc_le : ∀ n : ℕ, (u ⊓ ((n : ℝ) • 1)) * (v ⊓ ((n : ℝ) • 1)) ≤ R := fun n ↦ by
    set un := u ⊓ ((n : ℝ) • 1); set vn := v ⊓ ((n : ℝ) • 1)
    have hun0 := le_inf hu (smul_nonneg (Nat.cast_nonneg (α := ℝ) n) h1)
    have hvn0 := le_inf hv (smul_nonneg (Nat.cast_nonneg (α := ℝ) n) h1)
    have hunI := (isOrderIdeal_principalOrderIdeal _).mem_of_nonneg_of_le hun0 inf_le_right
      ((principalOrderIdeal _).smul_mem _ (mem_principalOrderIdeal_self _))
    have hvnI := (isOrderIdeal_principalOrderIdeal _).mem_of_nonneg_of_le hvn0 inf_le_right
      ((principalOrderIdeal _).smul_mem _ (mem_principalOrderIdeal_self _))
    rw [← idealPosMul_one_eq_mul_ur he hun0 hvn0 hunI hvnI]
    exact (idealPosMul_le_young h1 hun0 hvn0 hunI hvnI hp hq hpq).trans (add_le_add
      (smul_le_smul_of_nonneg_left ((isLUB_univRpow he hu hp0).1 ⟨n, rfl⟩) (inv_nonneg.mpr hp0.le))
      (smul_le_smul_of_nonneg_left ((isLUB_univRpow he hv hq0).1 ⟨n, rfl⟩) (inv_nonneg.mpr hq0.le)))
  have hlub_u := isLUB_inf_nsmul_unit_ur instIsWeakOrderUnitOneUniversalCompletion hu
  have h_bdd_right : ∀ {w : UniversalCompletion e he}, 0 ≤ w → (∃ m : ℕ, w ≤ (m : ℝ) • 1) →
      (∀ n : ℕ, (u ⊓ ((n : ℝ) • 1)) * w ≤ R) → u * w ≤ R := by
    rintro w hw0 ⟨m, hwm⟩ hnw
    refine sub_nonpos.mp ((isGLB_smul_sub_of_isLUB_ur hlub_u (Nat.cast_nonneg (α := ℝ) m)).2 ?_)
    rintro _ ⟨n, rfl⟩; dsimp only
    calc u * w - R ≤ u * w - (u ⊓ ((n : ℝ) • 1)) * w := sub_le_sub_left (hnw n) (u * w)
      _ = (u - (u ⊓ ((n : ℝ) • 1))) * w := (sub_mul_ur _ _ _).symm
      _ ≤ (u - (u ⊓ ((n : ℝ) • 1))) * ((m : ℝ) • 1) :=
          mul_mono_ur le_rfl hwm (sub_nonneg.mpr inf_le_left) hw0
      _ = (m : ℝ) • (u - (u ⊓ ((n : ℝ) • 1))) := by rw [mul_smul_comm_ur, mul_one_ur]
  obtain ⟨P, fu, fv, fR, hfu, hfv, hfR, hu_eq, hv_eq, hR_eq⟩ :=
    UniversalCompletion.exists_common_rep₃ u v R
  rw [hu_eq, hv_eq, hR_eq, UniversalCompletion.mul_mk, UniversalCompletion.le_mk_iff]
  intro s hsP
  have hvs0 : 0 ≤ fv s := by
    rw [hv_eq, UniversalCompletion.zero_eq_mk_on P, UniversalCompletion.le_mk_iff] at hv
    exact hv s hsP
  obtain ⟨r, _, hr⟩ := (mem_principalOrderIdeal_iff_of_nonneg (P.nonneg he hsP)).mp (hfv s hsP)
  rw [abs_of_nonneg hvs0] at hr
  obtain ⟨M, hM⟩ := exists_nat_ge r
  classical
  let ws : UniversalCompletion e he := UniversalCompletion.mk
    ⟨P, fun t ↦ if t = s then fv s else 0, fun t _ ↦ by
      split_ifs with hts
      · exact hts ▸ hfv s hsP
      · exact (principalOrderIdeal t).zero_mem⟩
  have hws0 : 0 ≤ ws := by
    dsimp only [ws]; rw [UniversalCompletion.zero_eq_mk_on P, UniversalCompletion.le_mk_iff]
    intro t _; split_ifs; exacts [hvs0, le_rfl]
  have hws_le_v : ws ≤ v := by
    dsimp only [ws]; rw [hv_eq, UniversalCompletion.le_mk_iff]
    intro t htP; split_ifs with hts
    · rw [hts]
    · rw [hv_eq, UniversalCompletion.zero_eq_mk_on P, UniversalCompletion.le_mk_iff] at hv
      exact hv t htP
  have hws_le_M : ws ≤ (M : ℝ) • 1 := by
    dsimp only [ws]; rw [UniversalCompletion.one_eq_mk_on P, UniversalCompletion.smul_mk,
      UniversalCompletion.le_mk_iff]
    intro t htP; split_ifs with hts
    · rw [hts]; exact hr.trans (smul_le_smul_of_nonneg_right hM (P.nonneg he hsP))
    · exact smul_nonneg (Nat.cast_nonneg (α := ℝ) M) (P.nonneg he htP)
  have huws : u * ws ≤ R := h_bdd_right hws0 ⟨M, hws_le_M⟩ fun n ↦ by
    set k := max n M
    have hk_v : ws ≤ v ⊓ ((k : ℝ) • 1) :=
      le_inf hws_le_v
        (hws_le_M.trans (smul_le_smul_of_nonneg_right (by exact_mod_cast le_max_right n M) h1))
    exact (mul_mono_ur
      (inf_le_inf_left u (smul_le_smul_of_nonneg_right (by exact_mod_cast le_max_left n M) h1))
      hk_v (le_inf hu (smul_nonneg (Nat.cast_nonneg (α := ℝ) n) h1)) hws0).trans (htrunc_le k)
  rw [hu_eq, hR_eq, UniversalCompletion.mul_mk, UniversalCompletion.le_mk_iff] at huws
  simpa only [ws, ↓reduceIte] using huws s hsP

/-- Convexity bound `univRpow e (u + v) p ≤ ((2 : ℝ) ^ (p - 1)) • (univRpow e u p + univRpow e v p)`
for `0 ≤ u, v` and `1 ≤ p`. -/
theorem univRpow_add_le_rpow_two (he : 0 ≤ e) {u v : UniversalCompletion e he}
    (hu : 0 ≤ u) (hv : 0 ≤ v) {p : ℝ} (hp : 1 ≤ p) :
    univRpow e (u + v) p ≤ ((2 : ℝ) ^ (p - 1)) • (univRpow e u p + univRpow e v p) := by
  have h1 : (0 : UniversalCompletion e he) ≤ 1 := instIsWeakOrderUnitOneUniversalCompletion.nonneg
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  refine (isLUB_univRpow he (add_nonneg hu hv) hp0).2 ?_
  rintro _ ⟨n, rfl⟩; dsimp only
  set w := (u + v) ⊓ ((n : ℝ) • 1); set un := u ⊓ ((n : ℝ) • 1); set vn := v ⊓ ((n : ℝ) • 1)
  have hmemI : ∀ {z : UniversalCompletion e he}, 0 ≤ z → z ≤ (n : ℝ) • 1 →
      z ∈ principalOrderIdeal (1 : UniversalCompletion e he) := fun hz0 hzle ↦
    (isOrderIdeal_principalOrderIdeal _).mem_of_nonneg_of_le hz0 hzle
      ((principalOrderIdeal _).smul_mem _ (mem_principalOrderIdeal_self _))
  have hw0 := le_inf (add_nonneg hu hv) (smul_nonneg (Nat.cast_nonneg (α := ℝ) n) h1)
  have hun0 := le_inf hu (smul_nonneg (Nat.cast_nonneg (α := ℝ) n) h1)
  have hvn0 := le_inf hv (smul_nonneg (Nat.cast_nonneg (α := ℝ) n) h1)
  have hunI := hmemI hun0 inf_le_right; have hvnI := hmemI hvn0 inf_le_right
  have hw_le_sum : w ≤ un + vn := by
    have h1' : w ≤ u + vn := by
      rw [add_inf]; exact le_inf inf_le_left (inf_le_right.trans (le_add_of_nonneg_left hu))
    rw [inf_add]; exact le_inf h1' (inf_le_right.trans (le_add_of_nonneg_right hvn0))
  have hsum_rpow : idealRpow (1 : UniversalCompletion e he) (un + vn) p ≤
      ((2 : ℝ) ^ (p - 1)) • (idealRpow (1 : UniversalCompletion e he) un p +
        idealRpow (1 : UniversalCompletion e he) vn p) := by
    let _ : IsArchimedeanLatticeGroup (UniversalCompletion e he) :=
      IsDedekindComplete.isArchimedeanLatticeGroup inferInstance
    refine IsArchimedeanLatticeGroup.le_of_forall_add_pos_smul h1 fun ε hε ↦ ?_
    obtain ⟨r1, _, hr1⟩ := (mem_principalOrderIdeal_iff_of_nonneg h1).mp hunI
    rw [abs_of_nonneg hun0] at hr1
    obtain ⟨r2, _, hr2⟩ := (mem_principalOrderIdeal_iff_of_nonneg h1).mp hvnI
    rw [abs_of_nonneg hvn0] at hr2
    obtain ⟨M1, hM1⟩ := exists_nat_ge r1; obtain ⟨M2, hM2⟩ := exists_nat_ge r2
    have hunM : un ≤ (M1 : ℝ) • 1 := hr1.trans (smul_le_smul_of_nonneg_right hM1 h1)
    have hvnM : vn ≤ (M2 : ℝ) • 1 := hr2.trans (smul_le_smul_of_nonneg_right hM2 h1)
    obtain ⟨m1, _, _, hup⟩ := idealRpow_freudenthalStep_error h1 (add_nonneg hun0 hvn0)
      ((principalOrderIdeal _).add_mem hunI hvnI) hp0 (half_pos hε)
    have hden_pos : 0 < 2 * (p * (((M1 + M2 + 2 : ℕ) : ℝ) ^ (p - 1))) + 1 := by positivity
    obtain ⟨k0, hk0⟩ := exists_pow_lt_of_lt_one (div_pos (half_pos hε) hden_pos)
      (by norm_num : (2 : ℝ)⁻¹ < 1)
    set m := max (max m1 (max M1 M2)) k0
    have hpow_lt :
        (2 : ℝ)⁻¹ ^ m < (ε / 2) / (2 * (p * (((M1 + M2 + 2 : ℕ) : ℝ) ^ (p - 1))) + 1) :=
      (pow_le_pow_of_le_one (by positivity) (by norm_num) (le_max_right _ k0)).trans_lt hk0
    obtain ⟨N, a, b, pf, ha0, hb0, hpf, hdisj, hsum, hstep_u, hstep_v⟩ :=
      freudenthalStep_joint_step h1 un vn m
    have hpf0 : ∀ i, 0 ≤ pf i := fun i ↦ ((hpf i).nonneg_of_nonneg h1).1
    have hu_up : un ≤ freudenthalStep 1 un m + ((2 : ℝ)⁻¹ ^ m) • 1 := by
      have habs := abs_sub_freudenthalStep_le h1 hun0 (by rwa [← Nat.cast_smul_eq_nsmul ℝ])
        (((le_max_left M1 M2).trans (le_max_right m1 _)).trans (le_max_left _ k0))
      rwa [abs_of_nonneg (sub_nonneg.mpr (freudenthalStep_le h1 hun0 m)),
        sub_le_iff_le_add'] at habs
    have hv_up : vn ≤ freudenthalStep 1 vn m + ((2 : ℝ)⁻¹ ^ m) • 1 := by
      have habs := abs_sub_freudenthalStep_le h1 hvn0 (by rwa [← Nat.cast_smul_eq_nsmul ℝ])
        (((le_max_right M1 M2).trans (le_max_right m1 _)).trans (le_max_left _ k0))
      rwa [abs_of_nonneg (sub_nonneg.mpr (freudenthalStep_le h1 hvn0 m)),
        sub_le_iff_le_add'] at habs
    have hsum_up : un + vn ≤ (freudenthalStep 1 un m + freudenthalStep 1 vn m) +
        (2 * ((2 : ℝ)⁻¹ ^ m)) • 1 :=
      (add_le_add hu_up hv_up).trans_eq (by rw [two_mul, add_smul]; abel)
    have hstep_sum_eq : freudenthalStep 1 un m + freudenthalStep 1 vn m =
        ∑ i, (a i + b i) • pf i := by
      rw [hstep_u, hstep_v, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (add_smul _ _ _).symm
    have hstep_conv : idealRpow (1 : UniversalCompletion e he)
        (freudenthalStep 1 un m + freudenthalStep 1 vn m) p ≤
        ((2 : ℝ) ^ (p - 1)) • (idealRpow (1 : UniversalCompletion e he) (freudenthalStep 1 un m) p +
          idealRpow (1 : UniversalCompletion e he) (freudenthalStep 1 vn m) p) := by
      rw [hstep_sum_eq, hstep_u, hstep_v,
        idealRpow_step_fn h1 (fun i ↦ a i + b i) (fun i ↦ add_nonneg (ha0 i) (hb0 i))
          pf hpf hdisj hsum hp0,
        idealRpow_step_fn h1 a ha0 pf hpf hdisj hsum hp0,
        idealRpow_step_fn h1 b hb0 pf hpf hdisj hsum hp0,
        ← Finset.sum_add_distrib, Finset.smul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← add_smul, smul_smul]
      refine smul_le_smul_of_nonneg_right ?_ (hpf0 i)
      have hreal : (a i + b i) ^ p ≤ ((2 : ℝ) ^ (p - 1)) * (a i ^ p + b i ^ p) := by
        have hconv := (convexOn_rpow hp).2
          (Set.mem_Ici.mpr (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (ha0 i)))
          (Set.mem_Ici.mpr (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hb0 i)))
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        simp only [smul_eq_mul] at hconv
        have harg : (1 / 2 : ℝ) * (2 * a i) + (1 / 2 : ℝ) * (2 * b i) = a i + b i := by ring
        rw [harg, Real.mul_rpow (by norm_num) (ha0 i), Real.mul_rpow (by norm_num) (hb0 i)] at hconv
        have hpow2 : (1 / 2 : ℝ) * ((2 : ℝ) ^ p * a i ^ p) + (1 / 2 : ℝ) * ((2 : ℝ) ^ p * b i ^ p) =
            ((2 : ℝ) ^ (p - 1)) * (a i ^ p + b i ^ p) := by
          rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2) p 1, Real.rpow_one]
          ring
        linarith
      linarith
    have hmono_uv :
        ((2 : ℝ) ^ (p - 1)) • (idealRpow (1 : UniversalCompletion e he) (freudenthalStep 1 un m) p +
          idealRpow (1 : UniversalCompletion e he) (freudenthalStep 1 vn m) p) ≤
        ((2 : ℝ) ^ (p - 1)) • (idealRpow (1 : UniversalCompletion e he) un p +
          idealRpow (1 : UniversalCompletion e he) vn p) :=
      smul_le_smul_of_nonneg_left
        (add_le_add (idealRpow_mono h1 (freudenthalStep_nonneg h1 un m)
            (freudenthalStep_le h1 hun0 m) hunI hp0)
          (idealRpow_mono h1 (freudenthalStep_nonneg h1 vn m)
            (freudenthalStep_le h1 hvn0 m) hvnI hp0)) (by positivity)
    rcases eq_or_lt_of_le hp with rfl | hp_gt
    · rw [idealRpow_one h1 (add_nonneg hun0 hvn0) ((principalOrderIdeal _).add_mem hunI hvnI),
        idealRpow_one h1 hun0 hunI, idealRpow_one h1 hvn0 hvnI]
      simp only [sub_self, Real.rpow_zero, one_smul]
      exact le_add_of_nonneg_right (smul_nonneg hε.le h1)
    · set s_step := freudenthalStep 1 un m + freudenthalStep 1 vn m
      set s_up := s_step + (2 * ((2 : ℝ)⁻¹ ^ m)) • 1
      have hsum_le_M : s_up ≤ ((M1 + M2 + 2 : ℕ) : ℝ) • 1 := by
        have hpow1 : (2 : ℝ)⁻¹ ^ m ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
        have h3' : (2 * ((2 : ℝ)⁻¹ ^ m)) • (1 : UniversalCompletion e he) ≤ (2 : ℝ) • 1 :=
          smul_le_smul_of_nonneg_right (by linarith) h1
        have hcast : ((M1 + M2 + 2 : ℕ) : ℝ) • (1 : UniversalCompletion e he) =
            (M1 : ℝ) • 1 + (M2 : ℝ) • 1 + (2 : ℝ) • 1 := by push_cast; rw [add_smul, add_smul]
        rw [hcast]
        exact add_le_add (add_le_add ((freudenthalStep_le h1 hun0 m).trans hunM)
          ((freudenthalStep_le h1 hvn0 m).trans hvnM)) h3'
      have hs_step0 : 0 ≤ s_step :=
        add_nonneg (freudenthalStep_nonneg h1 un m) (freudenthalStep_nonneg h1 vn m)
      have hs_up0 : 0 ≤ s_up := add_nonneg hs_step0 (smul_nonneg (by positivity) h1)
      have hs_upI := (isOrderIdeal_principalOrderIdeal _).mem_of_nonneg_of_le hs_up0 hsum_le_M
        ((principalOrderIdeal _).smul_mem _ (mem_principalOrderIdeal_self _))
      have hs_stepI := (isOrderIdeal_principalOrderIdeal _).mem_of_nonneg_of_le hs_step0
        (le_add_of_nonneg_right (smul_nonneg (by positivity) h1)) hs_upI
      have hconv := mul_sub_le_idealRpow h1 hs_step0 hs_up0 hs_stepI hs_upI hp_gt
      have hpm1 : 0 < p - 1 := sub_pos.mpr hp_gt
      have hsup_rpow_le : idealRpow (1 : UniversalCompletion e he) s_up (p - 1) ≤
          (((M1 + M2 + 2 : ℕ) : ℝ) ^ (p - 1)) • 1 :=
        (idealRpow_mono h1 hs_up0 hsum_le_M
          ((principalOrderIdeal _).smul_mem _ (mem_principalOrderIdeal_self _)) hpm1).trans_eq
          (by rw [idealRpow_smul h1 (Nat.cast_nonneg _) h1 (mem_principalOrderIdeal_self _) hpm1,
            idealRpow_one_unit h1 hpm1])
      have hsub_prod : idealRpow (1 : UniversalCompletion e he) s_up p -
          idealPosMul (1 : UniversalCompletion e he)
            (idealRpow (1 : UniversalCompletion e he) s_up (p - 1)) s_step =
          idealPosMul (1 : UniversalCompletion e he)
            (idealRpow (1 : UniversalCompletion e he) s_up (p - 1))
            ((2 * ((2 : ℝ)⁻¹ ^ m)) • 1) := by
        have hsum_prod := idealPosMul_add_right h1
          (idealRpow_nonneg h1 hs_up0 hs_upI hpm1) hs_step0
          (smul_nonneg (by positivity : (0 : ℝ) ≤ 2 * ((2 : ℝ)⁻¹ ^ m)) h1)
          (idealRpow_mem_principalOrderIdeal h1 hs_up0 hs_upI hpm1) hs_stepI
          ((principalOrderIdeal _).smul_mem (2 * ((2 : ℝ)⁻¹ ^ m)) (mem_principalOrderIdeal_self _))
        have hsup_eq : s_step + (2 * ((2 : ℝ)⁻¹ ^ m)) • 1 = s_up := rfl
        rw [hsup_eq, idealPosMul_comm h1 (idealRpow_nonneg h1 hs_up0 hs_upI hpm1) hs_up0
            (idealRpow_mem_principalOrderIdeal h1 hs_up0 hs_upI hpm1) hs_upI] at hsum_prod
        conv_lhs at hsum_prod => arg 2; rw [← idealRpow_one h1 hs_up0 hs_upI]
        rw [idealRpow_add_rpow h1 hs_up0 hs_upI zero_lt_one hpm1, add_sub_cancel 1 p] at hsum_prod
        exact (eq_sub_of_add_eq' hsum_prod.symm).symm
      have hp_expand : p • idealRpow (1 : UniversalCompletion e he) s_up p =
          idealRpow (1 : UniversalCompletion e he) s_up p +
            (p - 1) • idealRpow (1 : UniversalCompletion e he) s_up p := by
        have h1' : (1 + (p - 1)) • idealRpow (1 : UniversalCompletion e he) s_up p =
            idealRpow (1 : UniversalCompletion e he) s_up p +
              (p - 1) • idealRpow (1 : UniversalCompletion e he) s_up p := by
          rw [add_smul, one_smul]
        rwa [add_sub_cancel] at h1'
      have hdiff_sup : idealRpow (1 : UniversalCompletion e he) s_up p -
          idealRpow (1 : UniversalCompletion e he) s_step p ≤ ε • 1 := by
        have h1' : idealRpow (1 : UniversalCompletion e he) s_up p -
            idealRpow (1 : UniversalCompletion e he) s_step p ≤
            p • idealPosMul (1 : UniversalCompletion e he)
              (idealRpow (1 : UniversalCompletion e he) s_up (p - 1))
              ((2 * ((2 : ℝ)⁻¹ ^ m)) • 1) := by
          rw [← hsub_prod, smul_sub, sub_le_sub_iff, hp_expand]
          calc idealRpow (1 : UniversalCompletion e he) s_up p +
                  p • idealPosMul (1 : UniversalCompletion e he)
                    (idealRpow (1 : UniversalCompletion e he) s_up (p - 1)) s_step
              ≤ idealRpow (1 : UniversalCompletion e he) s_up p +
                  (idealRpow (1 : UniversalCompletion e he) s_step p +
                    (p - 1) • idealRpow (1 : UniversalCompletion e he) s_up p) :=
                add_le_add_right hconv _
            _ = (idealRpow (1 : UniversalCompletion e he) s_up p +
                  (p - 1) • idealRpow (1 : UniversalCompletion e he) s_up p) +
                  idealRpow (1 : UniversalCompletion e he) s_step p := by ac_rfl
        have h2' : idealPosMul (1 : UniversalCompletion e he)
            (idealRpow (1 : UniversalCompletion e he) s_up (p - 1))
            ((2 * ((2 : ℝ)⁻¹ ^ m)) • 1) ≤
            (2 * ((2 : ℝ)⁻¹ ^ m) * (((M1 + M2 + 2 : ℕ) : ℝ) ^ (p - 1))) • 1 := by
          rw [idealPosMul_smul_right h1 (by positivity : (0 : ℝ) ≤ 2 * ((2 : ℝ)⁻¹ ^ m))
              (idealRpow_nonneg h1 hs_up0 hs_upI hpm1) h1
              (idealRpow_mem_principalOrderIdeal h1 hs_up0 hs_upI hpm1)
              (mem_principalOrderIdeal_self _),
            idealPosMul_one_right h1 (idealRpow_nonneg h1 hs_up0 hs_upI hpm1)
              (idealRpow_mem_principalOrderIdeal h1 hs_up0 hs_upI hpm1)]
          exact (smul_le_smul_of_nonneg_left hsup_rpow_le (by positivity)).trans_eq
            (smul_smul _ _ _)
        have hcoeff_le : p * (2 * ((2 : ℝ)⁻¹ ^ m) * (((M1 + M2 + 2 : ℕ) : ℝ) ^ (p - 1))) ≤ ε := by
          have h1'' : p * (2 * ((2 : ℝ)⁻¹ ^ m) * (((M1 + M2 + 2 : ℕ) : ℝ) ^ (p - 1))) ≤
              (2 * (p * (((M1 + M2 + 2 : ℕ) : ℝ) ^ (p - 1))) + 1) * ((2 : ℝ)⁻¹ ^ m) := by
            nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) m,
              Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) (M1 + M2 + 2)) (p - 1)]
          have h2'' : (2 * (p * (((M1 + M2 + 2 : ℕ) : ℝ) ^ (p - 1))) + 1) * ((2 : ℝ)⁻¹ ^ m) ≤
              ε / 2 :=
            (mul_le_mul_of_nonneg_left hpow_lt.le hden_pos.le).trans
              (mul_div_cancel₀ _ hden_pos.ne').le
          linarith
        exact (h1'.trans (smul_le_smul_of_nonneg_left h2' hp0.le)).trans
          ((smul_smul _ _ _).trans_le (smul_le_smul_of_nonneg_right hcoeff_le h1))
      exact (idealRpow_mono h1 (add_nonneg hun0 hvn0) hsum_up hs_upI hp0).trans
        ((sub_le_iff_le_add'.mp hdiff_sup).trans
          (add_le_add_left (hstep_conv.trans hmono_uv) _))
  calc idealRpow (1 : UniversalCompletion e he) ((u + v) ⊓ ((n : ℝ) • 1)) p
      ≤ idealRpow (1 : UniversalCompletion e he) (un + vn) p :=
        idealRpow_mono h1 hw0 hw_le_sum ((principalOrderIdeal _).add_mem hunI hvnI) hp0
    _ ≤ ((2 : ℝ) ^ (p - 1)) • (idealRpow (1 : UniversalCompletion e he) un p +
          idealRpow (1 : UniversalCompletion e he) vn p) := hsum_rpow
    _ ≤ ((2 : ℝ) ^ (p - 1)) • (univRpow e u p + univRpow e v p) :=
        smul_le_smul_of_nonneg_left
          (add_le_add ((isLUB_univRpow he hu hp0).1 ⟨n, rfl⟩)
            ((isLUB_univRpow he hv hp0).1 ⟨n, rfl⟩))
          (by positivity)

end UnivRpow

end VectorLattice
