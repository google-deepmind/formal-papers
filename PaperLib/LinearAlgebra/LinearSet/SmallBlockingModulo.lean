module

public import PaperLib.LinearAlgebra.LinearSet.Basic
public import PaperLib.LinearAlgebra.LinearSet.PlanarBlockingSet
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.FieldTheory.Finite.GaloisField

import PaperLib.LinearAlgebra.LinearSet.AffineRedeiPolynomial
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic

/-!
# Szőnyi's Modulo-`p` Theorem and Interval Bounds for Small Minimal Planar Blocking Sets

Modulo-`p` line-intersection congruence and sharp size interval bounds for small minimal
`2`-blocking sets in finite projective planes `ℙ K V` (`Module.finrank K V = 3`), proved under
standard Lean axioms via bivariate Rédei polynomials and projective line double counting.

## Main declarations

* `Projectivization.ringChar_dvd_line_inter_ncard_sub_one_of_small_minimal`: divisibility form
  `ringChar K ∣ ((L : Set (ℙ K V)) ∩ B).ncard - 1` of Szőnyi's modulo-`p` theorem for small
  minimal `2`-blocking sets `B ⊆ ℙ K V` (`Module.finrank K V = 3`,
  `2 * B.ncard < 3 * (Nat.card K + 1)`).
* `Projectivization.line_inter_ncard_modEq_one_of_small_minimal`: congruence form
  `((L : Set (ℙ K V)) ∩ B).ncard ≡ 1 [MOD ringChar K]` of Szőnyi's modulo-`p` theorem.
* `Projectivization.exists_pow_small_minimal_blockingSet_bounds`: Szőnyi's interval bound for
  nontrivial small minimal `2`-blocking sets (`Nat.card K + 1 < B.ncard`), producing an exponent
  `e ≥ 1` (`s = ringChar K ^ e`) with uniform `s`-divisibility of line excesses, lower bound
  `Nat.card K ≤ (s + 2) * (B.ncard - (Nat.card K + 1))`, quadratic inequality
  `(Nat.card K * s + 1) * B.ncard < B.ncard ^ 2 + Nat.card K ^ 2 * s`, and radical upper bound
  when `4 * Nat.card K ^ 2 * s ≤ (Nat.card K * s + 1) ^ 2`.
* `Projectivization.exists_baer_subplane_four_counterexample_radical`: Baer subplane witness in
  `ℙ (GaloisField 2 2) (Fin 3 → GaloisField 2 2)` (`PG(2, 4)`) of size `7` satisfying the
  quadratic inequality at `e = 1` while violating the radical bound for every `e ≥ 1`.
* `Projectivization.exists_small_minimal_line_mod_three_witness`: odd-characteristic witness in
  `ℙ (ZMod 3) (Fin 3 → ZMod 3)` (`PG(2, 3)`) realizing both congruence classes `1` and `4` modulo
  `3` and witnessing sharpness of `Nat.card K + 1 < B.ncard`.

## References

* Sam Adriaensen, Peter Sziklai, Zsuzsa Weiner, *A note on short minimal codes from
  subgeometries*, arXiv:2511.15372 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped LinearAlgebra.Projectivization

namespace Projectivization

/-! ### 1. Multiplicity Extraction and Projective-to-Affine Chart Reduction -/

section AffineChartAndMultiplicity

private lemma rootMultiplicity_pow_eq {K : Type*} [Field K] {g : Polynomial K} (hg : g ≠ 0)
    (n : ℕ) (c : K) : (g ^ n).rootMultiplicity c = n * g.rootMultiplicity c := by
  induction n with
  | zero =>
    rw [pow_zero, zero_mul, Polynomial.rootMultiplicity_eq_zero]
    simp [Polynomial.IsRoot.def]
  | succ n ih =>
    rw [pow_succ', Polynomial.rootMultiplicity_mul (mul_ne_zero hg (pow_ne_zero n hg)), ih]
    ring

private lemma rootMultiplicity_finset_prod_eq {K : Type*} [Field K] {ι : Type*} (S : Finset ι)
    (f : ι → Polynomial K) (hf : ∀ i ∈ S, f i ≠ 0) (c : K) :
    (∏ i ∈ S, f i).rootMultiplicity c = ∑ i ∈ S, (f i).rootMultiplicity c := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, Polynomial.rootMultiplicity_eq_zero]
    simp [Polynomial.IsRoot.def]
  | insert a S ha ih =>
    have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self a S)
    have hfS : ∀ i ∈ S, f i ≠ 0 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      Polynomial.rootMultiplicity_mul (mul_ne_zero hfa (Finset.prod_ne_zero_iff.mpr hfS)),
      ih hfS]

private lemma pow_dvd_affine_inter_of_hasseDeriv_eq_zero {K : Type*} [Field K] [Finite K]
    {U : Finset (K × K)} {G F : Polynomial (Polynomial K)} {d : ℕ}
    (hdecomp : affineRedeiPoly U =
      (Polynomial.X ^ Nat.card K - Polynomial.X) * G +
        Polynomial.C (Polynomial.X ^ Nat.card K - Polynomial.X) * F)
    (hblock : ∀ y₀ c : K, ∃ u ∈ U, y₀ * u.1 + u.2 = c)
    (hGX : ∀ k : ℕ, 0 < k → k < ringChar K ^ d → Polynomial.hasseDeriv k G = 0)
    (y₀ c₀ : K) :
    ringChar K ^ d ∣ {u ∈ (U : Set (K × K)) | y₀ * u.1 + u.2 = c₀}.ncard - 1 := by
  classical
  let _ := Fintype.ofFinite K
  let m : K → ℕ := fun c ↦ (U.filter fun u ↦ y₀ * u.1 + u.2 = c).card
  have hm_eq : ∀ c : K, m c = {u ∈ (U : Set (K × K)) | y₀ * u.1 + u.2 = c}.ncard := fun c ↦ by
    dsimp only [m]
    rw [← Set.ncard_coe_finset, Finset.coe_filter]; rfl
  have hm1 : ∀ c : K, 1 ≤ m c := fun c ↦ by
    obtain ⟨u, huU, huc⟩ := hblock y₀ c
    exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨huU, huc⟩⟩
  have hev := congrArg (FiniteField.evalY (-y₀)) hdecomp
  rw [evalY_affineRedeiPoly, map_add, map_mul, map_mul, map_sub, map_pow, FiniteField.evalY_X,
    FiniteField.evalY_C, show (Polynomial.X ^ Nat.card K - Polynomial.X : Polynomial K).eval (-y₀) =
      0 by rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Nat.card_eq_fintype_card, FiniteField.pow_card, sub_self],
    map_zero, zero_mul, add_zero] at hev
  have hprod_lhs : (∏ u ∈ U, (Polynomial.X - Polynomial.C (u.2 - u.1 * -y₀))) =
      (Polynomial.X ^ Nat.card K - Polynomial.X) *
        ∏ c : K, (Polynomial.X - Polynomial.C c) ^ (m c - 1) := by
    have hfib : (∏ u ∈ U, (Polynomial.X - Polynomial.C (u.2 - u.1 * -y₀))) =
        ∏ c : K, (Polynomial.X - Polynomial.C c) ^ m c := by
      rw [← Finset.prod_fiberwise_of_maps_to
        (g := fun u : K × K ↦ y₀ * u.1 + u.2) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun c _ ↦ ?_
      rw [Finset.prod_congr rfl (g := fun _ ↦ Polynomial.X - Polynomial.C c) fun u hu ↦ by
        rw [show u.2 - u.1 * -y₀ = c by linear_combination (Finset.mem_filter.mp hu).2],
        Finset.prod_const]
    rw [hfib, ← FiniteField.prod_X_sub_C_eq_X_pow_natCard_sub_X, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun c _ ↦ ?_
    conv_lhs => rw [show m c = 1 + (m c - 1) by have := hm1 c; omega, pow_add, pow_one]
  rw [hprod_lhs] at hev
  have hprod_eq : (∏ c : K, (Polynomial.X - Polynomial.C c) ^ (m c - 1)) =
      FiniteField.evalY (-y₀) G :=
    mul_left_cancel₀ (Polynomial.X_pow_sub_X_ne_zero Finite.one_lt_card) hev
  obtain ⟨g, hg⟩ : ∃ g : Polynomial K, FiniteField.evalY (-y₀) G = g ^ ringChar K ^ d := by
    rw [FiniteField.exists_pow_iff_forall_hasseDeriv_eq_zero]
    intro k hk0 hkl
    rw [FiniteField.hasseDeriv_evalY, hGX k hk0 hkl, map_zero]
  have hprod_ne : (∏ c : K, (Polynomial.X - Polynomial.C c) ^ (m c - 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun c _ ↦ pow_ne_zero _ (Polynomial.X_sub_C_ne_zero c)
  have hg_ne : g ≠ 0 := fun hg0 ↦ by
    have hp : (ringChar K).Prime := CharP.char_is_prime K (ringChar K)
    rw [hg0, zero_pow (pow_ne_zero d hp.ne_zero)] at hg
    exact hprod_ne (hprod_eq.trans hg)
  have hrm := congrArg (fun P : Polynomial K ↦ P.rootMultiplicity c₀) (hprod_eq.trans hg)
  rw [rootMultiplicity_finset_prod_eq Finset.univ
    (fun c : K ↦ (Polynomial.X - Polynomial.C c) ^ (m c - 1))
    (fun c _ ↦ pow_ne_zero _ (Polynomial.X_sub_C_ne_zero c)) c₀,
    rootMultiplicity_pow_eq hg_ne,
    Finset.sum_eq_single c₀
      (fun c _ hcc₀ ↦ by
        rw [rootMultiplicity_pow_eq (Polynomial.X_sub_C_ne_zero c),
          Polynomial.rootMultiplicity_X_sub_C, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hcc₀),
          mul_zero])
      (fun hc₀ ↦ absurd (Finset.mem_univ c₀) hc₀),
    rootMultiplicity_pow_eq (Polynomial.X_sub_C_ne_zero c₀),
    Polynomial.rootMultiplicity_X_sub_C, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
    mul_one] at hrm
  rw [← hm_eq c₀, hrm]
  exact dvd_mul_right _ _

private lemma exists_isTangentLineAt_of_isEssentialPoint {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] {B : Set (ℙ K V)} (hB : IsBlockingSet 2 B) {p : ℙ K V}
    (hp : IsEssentialPoint 2 B p) :
    ∃ L : Projectivization.Subspace K V, IsTangentLineAt L B p := by
  have hnot := hp.not_isBlockingSet_sdiff
  rw [isBlockingSet_iff] at hnot
  push Not at hnot
  obtain ⟨L, hL, hmiss⟩ := hnot
  obtain ⟨q, hqL, hqB⟩ := (isBlockingSet_iff.mp hB) L hL
  have hqp : q = p := by by_contra hne; exact hmiss q hqL ⟨hqB, hne⟩
  subst hqp
  refine ⟨L, isTangentLineAt_iff.mpr ⟨hL, ?_⟩⟩
  ext r
  simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_singleton_iff]
  refine ⟨fun ⟨hrL, hrB⟩ ↦ ?_, fun hr ↦ hr ▸ ⟨hqL, hqB⟩⟩
  by_contra hne
  exact hmiss r hrL ⟨hrB, hne⟩

private lemma isMinimalBlockingSet_mapEquiv_image_iff {K V V' : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V'] (e : V ≃ₗ[K] V') {k : ℕ}
    {B : Set (ℙ K V)} :
    IsMinimalBlockingSet k (mapEquiv e '' B) ↔ IsMinimalBlockingSet k B := by
  rw [isMinimalBlockingSet_iff_minimal, isMinimalBlockingSet_iff_minimal,
    isBlockingSet_mapEquiv_image_iff]
  refine and_congr_right fun _ ↦ ⟨fun h B' hsub hB' ↦ ?_, fun h B' hsub hB' ↦ ?_⟩
  · exact Set.image_injective.mpr (mapEquiv e).injective
      (h (mapEquiv e '' B') (Set.image_mono hsub) ((isBlockingSet_mapEquiv_image_iff e).mpr hB'))
  · have hpre : mapEquiv e.symm '' B' ⊆ B := by
      rintro p ⟨q, hqB', rfl⟩
      obtain ⟨p₀, hp₀B, hqp₀⟩ := hsub hqB'
      rw [← hqp₀, ← mapEquiv_symm, (mapEquiv e).symm_apply_apply]
      exact hp₀B
    have heq := h (mapEquiv e.symm '' B') hpre ((isBlockingSet_mapEquiv_image_iff e.symm).mpr hB')
    calc B' = mapEquiv e '' (mapEquiv e.symm '' B') := by
          rw [← mapEquiv_symm, ← Set.image_comp, Equiv.self_comp_symm, Set.image_id]
      _ = mapEquiv e '' B := by rw [heq]

private def infinityLine (K : Type*) [Field K] : Projectivization.Subspace K (Fin 3 → K) :=
  (LinearMap.ker (LinearMap.proj (2 : Fin 3))).projectivization

private lemma submodule_infinityLine (K : Type*) [Field K] :
    (infinityLine K).submodule = LinearMap.ker (LinearMap.proj (2 : Fin 3)) :=
  Subspace.submodule.apply_symm_apply _

private lemma mem_infinityLine_mk_iff {K : Type*} [Field K] {v : Fin 3 → K} (hv : v ≠ 0) :
    mk K v hv ∈ infinityLine K ↔ v 2 = 0 := by
  rw [← Subspace.mem_submodule_iff _ hv, submodule_infinityLine, LinearMap.mem_ker,
    LinearMap.proj_apply]

private lemma yInftyVec_ne_zero (K : Type*) [Field K] : (![0, 1, 0] : Fin 3 → K) ≠ 0 := by
  intro h; have h1 := congrFun h 1; simp at h1

private def yInfty (K : Type*) [Field K] : ℙ K (Fin 3 → K) :=
  mk K ![0, 1, 0] (yInftyVec_ne_zero K)

private lemma yInfty_mem_infinityLine (K : Type*) [Field K] : yInfty K ∈ infinityLine K :=
  (mem_infinityLine_mk_iff (yInftyVec_ne_zero K)).mpr rfl

private lemma affineVec_ne_zero {K : Type*} [Field K] (x y : K) :
    (![x, y, 1] : Fin 3 → K) ≠ 0 := by
  intro h; have h2 := congrFun h 2; simp at h2

private def affineChart {K : Type*} [Field K] (u : K × K) : ℙ K (Fin 3 → K) :=
  mk K ![u.1, u.2, 1] (affineVec_ne_zero u.1 u.2)

private lemma affineChart_injective {K : Type*} [Field K] :
    Function.Injective (affineChart (K := K)) := by
  intro u u' h
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff' K _ _ _ _).mp h
  have hc1 : (c : K) = 1 := by have h2 := congrFun hc 2; simpa using h2
  have h0 : (c : K) * u'.1 = u.1 := by simpa using congrFun hc 0
  have h1 : (c : K) * u'.2 = u.2 := by simpa using congrFun hc 1
  rw [hc1, one_mul] at h0 h1
  exact Prod.ext h0.symm h1.symm

private lemma exists_affineChart_eq_of_notMem_infinityLine {K : Type*} [Field K]
    {q : ℙ K (Fin 3 → K)} (hq : q ∉ infinityLine K) :
    ∃ u : K × K, affineChart u = q := by
  induction q using ind with
  | h v hv =>
    have hv2 : v 2 ≠ 0 := fun h0 ↦ hq ((mem_infinityLine_mk_iff hv).mpr h0)
    refine ⟨((v 2)⁻¹ * v 0, (v 2)⁻¹ * v 1), ?_⟩
    rw [affineChart, mk_eq_mk_iff']
    refine ⟨Units.mk0 (v 2)⁻¹ (inv_ne_zero hv2), ?_⟩
    ext i; fin_cases i <;> simp [inv_mul_cancel₀ hv2]

private def nonVertForm {K : Type*} [Field K] (y₀ c : K) : (Fin 3 → K) →ₗ[K] K :=
  y₀ • LinearMap.proj (0 : Fin 3) + LinearMap.proj 1 - c • LinearMap.proj 2

private def nonVertLine {K : Type*} [Field K] (y₀ c : K) :
    Projectivization.Subspace K (Fin 3 → K) :=
  (LinearMap.ker (nonVertForm y₀ c)).projectivization

private lemma submodule_nonVertLine {K : Type*} [Field K] (y₀ c : K) :
    (nonVertLine y₀ c).submodule = LinearMap.ker (nonVertForm y₀ c) :=
  Subspace.submodule.apply_symm_apply _

private lemma finrank_nonVertLine {K : Type*} [Field K] (y₀ c : K) :
    Module.finrank K (nonVertLine y₀ c).submodule = 2 := by
  rw [submodule_nonVertLine]
  have hsurj : Function.Surjective (nonVertForm y₀ c) := fun r ↦ ⟨![0, r, 0], by simp [nonVertForm]⟩
  have h := LinearMap.finrank_range_add_finrank_ker (nonVertForm y₀ c)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
    Module.finrank_fin_fun] at h
  omega

private lemma yInfty_notMem_nonVertLine {K : Type*} [Field K] (y₀ c : K) :
    yInfty K ∉ nonVertLine y₀ c := by
  rw [yInfty, ← Subspace.mem_submodule_iff _ (yInftyVec_ne_zero K), submodule_nonVertLine,
    LinearMap.mem_ker]
  simp [nonVertForm]

private lemma affineChart_mem_nonVertLine_iff {K : Type*} [Field K] (y₀ c : K) (u : K × K) :
    affineChart u ∈ nonVertLine y₀ c ↔ y₀ * u.1 + u.2 = c := by
  rw [affineChart, ← Subspace.mem_submodule_iff _ (affineVec_ne_zero u.1 u.2),
    submodule_nonVertLine, LinearMap.mem_ker]
  simp [nonVertForm, sub_eq_zero]

private lemma exists_eq_nonVertLine_of_yInfty_notMem {K : Type*} [Field K]
    {M : Projectivization.Subspace K (Fin 3 → K)} (hM : Module.finrank K M.submodule = 2)
    (hy : yInfty K ∉ M) :
    ∃ y₀ c : K, M = nonVertLine y₀ c := by
  have hdual_dim : Module.finrank K M.dualAnnihilator.submodule = 1 := by
    have h := Subspace.finrank_submodule_add_finrank_dualAnnihilator M
    rw [hM, Module.finrank_fin_fun] at h; omega
  let b := Module.finBasisOfFinrankEq K M.dualAnnihilator.submodule hdual_dim
  let α : (Fin 3 → K) →ₗ[K] K := (b 0 : Module.Dual K (Fin 3 → K))
  have hα_ne : α ≠ 0 := fun h0 ↦ b.ne_zero 0 (Subtype.ext h0)
  have hα_mem : α ∈ M.submodule.dualAnnihilator := by
    rw [← Subspace.submodule_dualAnnihilator]; exact (b 0).property
  have hM_le_ker : M.submodule ≤ LinearMap.ker α := fun v hv ↦
    LinearMap.mem_ker.mpr ((Submodule.mem_dualAnnihilator α).mp hα_mem v hv)
  have hα_surj : Function.Surjective α := fun r ↦ by
    obtain ⟨w, hw⟩ : ∃ w, α w ≠ 0 := by
      by_contra hall; push Not at hall; exact hα_ne (LinearMap.ext hall)
    exact ⟨(r * (α w)⁻¹) • w, by simp [mul_assoc, inv_mul_cancel₀ hw]⟩
  have hker_dim : Module.finrank K (LinearMap.ker α) = 2 := by
    have h := LinearMap.finrank_range_add_finrank_ker α
    rw [LinearMap.range_eq_top.mpr hα_surj, finrank_top, Module.finrank_self,
      Module.finrank_fin_fun] at h; omega
  have hM_eq_ker : M.submodule = LinearMap.ker α :=
    Submodule.eq_of_le_of_finrank_eq hM_le_ker (hM.trans hker_dim.symm)
  have ha₁ : α ![0, 1, 0] ≠ 0 := fun h0 ↦
    hy ((Subspace.mem_submodule_iff M (yInftyVec_ne_zero K)).mp
      (hM_eq_ker.symm ▸ LinearMap.mem_ker.mpr h0))
  let y₀ : K := (α ![0, 1, 0])⁻¹ * α ![1, 0, 0]
  let c : K := -((α ![0, 1, 0])⁻¹ * α ![0, 0, 1])
  refine ⟨y₀, c, Subspace.submodule.injective ?_⟩
  rw [hM_eq_ker, submodule_nonVertLine]
  ext v
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  have hv_decomp : v = v 0 • ![1, 0, 0] + v 1 • ![0, 1, 0] + v 2 • ![0, 0, 1] := by
    ext i; fin_cases i <;> simp
  have hform : nonVertForm y₀ c v = (α ![0, 1, 0])⁻¹ * α v := by
    conv_rhs => rw [hv_decomp]
    simp only [map_add, map_smul, smul_eq_mul, nonVertForm, LinearMap.sub_apply,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.proj_apply, y₀, c]
    have hinv : α ![0, 1, 0] * (α ![0, 1, 0])⁻¹ = 1 := mul_inv_cancel₀ ha₁
    linear_combination -v 1 * hinv
  rw [hform, mul_eq_zero, inv_eq_zero]
  exact ⟨fun h0 ↦ Or.inr h0, fun h ↦ h.resolve_left ha₁⟩

private lemma exists_chart_of_isTangentLineAt {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (hdim : Module.finrank K V = 3) {LInf : Projectivization.Subspace K V} {B : Set (ℙ K V)}
    {pInf : ℙ K V} (htang : IsTangentLineAt LInf B pInf) :
    ∃ e : V ≃ₗ[K] (Fin 3 → K),
      Subspace.map e.toLinearMap e.injective LInf = infinityLine K ∧
      mapEquiv e pInf = yInfty K := by
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  have hLInf_dim : Module.finrank K LInf.submodule = 2 := (isTangentLineAt_iff.mp htang).1
  have hpInf_mem : pInf ∈ LInf := (mem_linePencil_iff.mp htang.mem_linePencil).1
  let v₁ : V := pInf.rep
  have hv₁_ne : v₁ ≠ 0 := pInf.rep_ne_zero
  have hv₁_L : v₁ ∈ LInf.submodule :=
    (Subspace.mem_submodule_iff LInf hv₁_ne).mpr (pInf.mk_rep.symm ▸ hpInf_mem)
  let u₁ : LInf.submodule := ⟨v₁, hv₁_L⟩
  have hu₁_ne : u₁ ≠ 0 := fun h0 ↦ hv₁_ne (congrArg Subtype.val h0)
  let P₁ : Submodule K LInf.submodule := K ∙ u₁
  have hP₁_dim : Module.finrank K P₁ = 1 := finrank_span_singleton hu₁_ne
  obtain ⟨P₀, hP₀⟩ := Submodule.exists_isCompl P₁
  have hP₀_dim : Module.finrank K P₀ = 1 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq P₁ P₀
    rw [hP₀.sup_eq_top, hP₀.inf_eq_bot, finrank_top, finrank_bot, hP₁_dim, hLInf_dim] at h; omega
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl LInf.submodule
  have hW_dim : Module.finrank K W = 1 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq LInf.submodule W
    rw [hW.sup_eq_top, hW.inf_eq_bot, finrank_top, finrank_bot, hLInf_dim, hdim] at h; omega
  let b₀ := Module.finBasisOfFinrankEq K P₀ hP₀_dim
  let b₂ := Module.finBasisOfFinrankEq K W hW_dim
  let v₀ : V := ((b₀ 0 : P₀) : LInf.submodule)
  let v₂ : V := (b₂ 0 : W)
  let g : (Fin 3 → K) →ₗ[K] V :=
    (LinearMap.proj (0 : Fin 3)).smulRight v₀ +
      (LinearMap.proj (1 : Fin 3)).smulRight v₁ +
      (LinearMap.proj (2 : Fin 3)).smulRight v₂
  have hg_inj : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker] at hc
    have hsum : c 0 • v₀ + c 1 • v₁ + c 2 • v₂ = 0 := by simpa [g] using hc
    have heq_neg : c 0 • v₀ + c 1 • v₁ = -(c 2 • v₂) := eq_neg_of_add_eq_zero_left hsum
    have hLW : c 0 • v₀ + c 1 • v₁ ∈ LInf.submodule ⊓ W :=
      ⟨LInf.submodule.add_mem (LInf.submodule.smul_mem _ ((b₀ 0 : P₀) : LInf.submodule).property)
        (LInf.submodule.smul_mem _ hv₁_L),
        heq_neg ▸ W.neg_mem (W.smul_mem _ (b₂ 0).property)⟩
    rw [hW.inf_eq_bot, Submodule.mem_bot] at hLW
    have hc2 : c 2 = 0 := (smul_eq_zero.mp (neg_eq_zero.mp (heq_neg ▸ hLW))).resolve_right
      (fun h0 ↦ b₂.ne_zero 0 (Subtype.ext h0))
    have hsumL : c 0 • ((b₀ 0 : P₀) : LInf.submodule) + c 1 • u₁ = 0 := Subtype.ext hLW
    have hP₀₁ : c 0 • ((b₀ 0 : P₀) : LInf.submodule) ∈ P₀ ⊓ P₁ :=
      ⟨P₀.smul_mem _ (b₀ 0).property,
        (eq_neg_of_add_eq_zero_left hsumL) ▸
          P₁.neg_mem (P₁.smul_mem _ (Submodule.mem_span_singleton_self u₁))⟩
    rw [inf_comm, hP₀.inf_eq_bot, Submodule.mem_bot] at hP₀₁
    have hc0 : c 0 = 0 := (smul_eq_zero.mp hP₀₁).resolve_right
      (fun h0 ↦ b₀.ne_zero 0 (Subtype.ext (Subtype.ext (congrArg Subtype.val h0))))
    rw [hc0, zero_smul, zero_add] at hsumL
    have hc1 : c 1 = 0 := (smul_eq_zero.mp hsumL).resolve_right hu₁_ne
    rw [Submodule.mem_bot]; ext i; fin_cases i <;> assumption
  let φ : (Fin 3 → K) ≃ₗ[K] V := LinearEquiv.ofBijective g ⟨hg_inj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_fin_fun, hdim])).mp hg_inj⟩
  refine ⟨φ.symm, ?_, ?_⟩
  · apply Subspace.submodule.injective
    rw [Subspace.submodule_map, submodule_infinityLine]
    apply Submodule.eq_of_le_of_finrank_eq
    · intro w hw
      obtain ⟨x, hxL, rfl⟩ := Submodule.mem_map.mp hw
      have htop : (⟨x, hxL⟩ : LInf.submodule) ∈ P₁ ⊔ P₀ := by rw [hP₀.sup_eq_top]; trivial
      obtain ⟨z₁, hz₁, z₀, hz₀, hzx⟩ := Submodule.mem_sup.mp htop
      obtain ⟨a₁, rfl⟩ := Submodule.mem_span_singleton.mp hz₁
      have hz₀_span : (⟨z₀, hz₀⟩ : P₀) ∈ Submodule.span K (Set.range b₀) := by
        rw [b₀.span_eq]; trivial
      obtain ⟨f₀, hf₀⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hz₀_span
      have hf₀' : f₀ 0 • v₀ = (z₀ : V) := by
        have := congrArg (fun t : P₀ ↦ (t : V)) hf₀
        rwa [Fin.sum_univ_one] at this
      have hx_eq : x = φ ![f₀ 0, a₁, 0] := by
        have hval := congrArg Subtype.val hzx
        dsimp only [u₁] at hval
        change x = g ![f₀ 0, a₁, 0]
        simp [g, hf₀', ← hval, add_comm]
      change φ.symm x ∈ LinearMap.ker (LinearMap.proj (2 : Fin 3))
      rw [hx_eq, φ.symm_apply_apply, LinearMap.mem_ker]; rfl
    · have hfin_inf :
          Module.finrank K (LinearMap.ker (LinearMap.proj (2 : Fin 3) : (Fin 3 → K) →ₗ[K] K)) =
            2 := by
        have hsurj : Function.Surjective (LinearMap.proj (2 : Fin 3) : (Fin 3 → K) →ₗ[K] K) :=
          fun r ↦ ⟨![0, 0, r], rfl⟩
        have h := LinearMap.finrank_range_add_finrank_ker
          (LinearMap.proj (2 : Fin 3) : (Fin 3 → K) →ₗ[K] K)
        rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
          Module.finrank_fin_fun] at h; omega
      rw [(φ.symm.submoduleMap LInf.submodule).finrank_eq.symm, hLInf_dim, hfin_inf]
  · have hv₁_eq : v₁ = φ ![0, 1, 0] := by change v₁ = g ![0, 1, 0]; simp [g]
    have hpInf_eq : pInf = mk K v₁ hv₁_ne := pInf.mk_rep.symm
    rw [hpInf_eq, mapEquiv_mk, yInfty]
    congr 1
    exact φ.symm_apply_eq.mpr hv₁_eq

private lemma exists_affine_model_of_notMem_line {K V : Type*} [Field K] [Finite K]
    [AddCommGroup V] [Module K V] (hdim : Module.finrank K V = 3) {B : Set (ℙ K V)} {k' : ℕ}
    (hmin : IsMinimalBlockingSet 2 B) (hcard : B.ncard = Nat.card K + 1 + k')
    {L : Projectivization.Subspace K V} (hL : Module.finrank K L.submodule = 2)
    {pInf : ℙ K V} (hpInfB : pInf ∈ B) (hpInfL : pInf ∉ L) :
    ∃ (U : Finset (K × K)) (yL cL : K),
      U.card = Nat.card K + k' ∧
      (∀ y₀ c : K, ∃ u ∈ U, y₀ * u.1 + u.2 = c) ∧
      (∀ u₀ ∈ U, ¬ ∀ y₀ c : K, ∃ u ∈ U, u ≠ u₀ ∧ y₀ * u.1 + u.2 = c) ∧
      (∀ y₀ c : K, ∃ M : Projectivization.Subspace K V,
        Module.finrank K M.submodule = 2 ∧
        {u ∈ (U : Set (K × K)) | y₀ * u.1 + u.2 = c}.ncard = ((M : Set (ℙ K V)) ∩ B).ncard) ∧
      {u ∈ (U : Set (K × K)) | yL * u.1 + u.2 = cL}.ncard = ((L : Set (ℙ K V)) ∩ B).ncard := by
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  have : Finite (ℙ K V) := by have : Finite V := Module.finite_of_finite K; infer_instance
  obtain ⟨LInf, htang⟩ :=
    exists_isTangentLineAt_of_isEssentialPoint hmin.isBlockingSet (hmin.isEssentialPoint hpInfB)
  obtain ⟨e, he_inf, he_p⟩ := exists_chart_of_isTangentLineAt hdim htang
  let B₁ : Set (ℙ K (Fin 3 → K)) := mapEquiv e '' B
  have hB₁_min : IsMinimalBlockingSet 2 B₁ := (isMinimalBlockingSet_mapEquiv_image_iff e).mpr hmin
  have hB₁_card : B₁.ncard = Nat.card K + 1 + k' := by
    rw [Set.ncard_image_of_injective B (mapEquiv e).injective, hcard]
  have htang₁ : IsTangentLineAt (infinityLine K) B₁ (yInfty K) := by
    rw [← he_inf, ← he_p]
    exact (isTangentLineAt_mapEquiv_iff e).mpr htang
  have htang₁_inter : (infinityLine K : Set (ℙ K (Fin 3 → K))) ∩ B₁ = {yInfty K} :=
    (isTangentLineAt_iff.mp htang₁).2
  let Uset : Set (K × K) := affineChart ⁻¹' (B₁ \ (infinityLine K : Set (ℙ K (Fin 3 → K))))
  let hUfin := Set.toFinite Uset
  let U : Finset (K × K) := hUfin.toFinset
  have hU_coe : (U : Set (K × K)) = Uset := hUfin.coe_toFinset
  have himg_U : affineChart '' Uset = B₁ \ {yInfty K} := by
    ext q
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_sdiff, SetLike.mem_coe,
      Set.mem_singleton_iff, Uset]
    refine ⟨?_, fun ⟨hqB₁, hq_ne⟩ ↦ ?_⟩
    · rintro ⟨u, ⟨huB₁, hu_inf⟩, rfl⟩
      exact ⟨huB₁, fun heq ↦ hu_inf (heq ▸ yInfty_mem_infinityLine K)⟩
    · have hq_inf : q ∉ infinityLine K := fun hqL ↦
        hq_ne (Set.mem_singleton_iff.mp (htang₁_inter ▸ ⟨hqL, hqB₁⟩))
      obtain ⟨u, rfl⟩ := exists_affineChart_eq_of_notMem_infinityLine hq_inf
      exact ⟨u, ⟨hqB₁, hq_inf⟩, rfl⟩
  have hy_mem_B₁ : yInfty K ∈ B₁ := htang₁.mem_set
  have hU_card : U.card = Nat.card K + k' := by
    have h1 : Uset.ncard = (B₁ \ {yInfty K}).ncard := by
      rw [← himg_U, Set.ncard_image_of_injective _ affineChart_injective]
    rw [← Set.ncard_coe_finset, hU_coe, h1,
      Set.ncard_sdiff (Set.singleton_subset_iff.mpr hy_mem_B₁), Set.ncard_singleton, hB₁_card]
    omega
  have hnonVert_inter : ∀ y₀ c : K,
      affineChart '' {u ∈ (U : Set (K × K)) | y₀ * u.1 + u.2 = c} =
        (nonVertLine y₀ c : Set (ℙ K (Fin 3 → K))) ∩ B₁ := fun y₀ c ↦ by
    ext q
    simp only [Set.mem_image, hU_coe, Set.mem_preimage, Set.mem_sdiff, SetLike.mem_coe,
      Set.mem_inter_iff, Uset]
    refine ⟨?_, fun ⟨hqM, hqB₁⟩ ↦ ?_⟩
    · rintro ⟨u, ⟨⟨huB₁, _⟩, hline⟩, rfl⟩
      exact ⟨(affineChart_mem_nonVertLine_iff y₀ c u).mpr hline, huB₁⟩
    · have hq_inf : q ∉ infinityLine K := fun hq_inf ↦ by
        have hsing : q ∈ ({yInfty K} : Set (ℙ K (Fin 3 → K))) :=
          htang₁_inter ▸ ⟨hq_inf, hqB₁⟩
        exact yInfty_notMem_nonVertLine y₀ c ((Set.mem_singleton_iff.mp hsing) ▸ hqM)
      obtain ⟨u, rfl⟩ := exists_affineChart_eq_of_notMem_infinityLine hq_inf
      exact ⟨u, ⟨⟨hqB₁, hq_inf⟩, (affineChart_mem_nonVertLine_iff y₀ c u).mp hqM⟩, rfl⟩
  have hnonVert_ncard : ∀ y₀ c : K,
      {u ∈ (U : Set (K × K)) | y₀ * u.1 + u.2 = c}.ncard =
        ((nonVertLine y₀ c : Set (ℙ K (Fin 3 → K))) ∩ B₁).ncard := fun y₀ c ↦ by
    rw [← hnonVert_inter y₀ c, Set.ncard_image_of_injective _ affineChart_injective]
  have hblock : ∀ y₀ c : K, ∃ u ∈ U, y₀ * u.1 + u.2 = c := fun y₀ c ↦ by
    obtain ⟨q, hq⟩ := hB₁_min.isBlockingSet (nonVertLine y₀ c) (finrank_nonVertLine y₀ c)
    rw [← hnonVert_inter y₀ c] at hq
    obtain ⟨u, ⟨huU, hline⟩, _⟩ := hq
    exact ⟨u, huU, hline⟩
  have hminU : ∀ u₀ ∈ U, ¬ ∀ y₀ c : K, ∃ u ∈ U, u ≠ u₀ ∧ y₀ * u.1 + u.2 = c := by
    intro u₀ hu₀ hall
    have hu₀_set : u₀ ∈ Uset := hU_coe ▸ hu₀
    have hqu₀_ne : yInfty K ≠ affineChart u₀ := fun heq ↦
      hu₀_set.2 (heq ▸ yInfty_mem_infinityLine K)
    obtain ⟨M₀, hM₀_tang⟩ := exists_isTangentLineAt_of_isEssentialPoint
      hB₁_min.isBlockingSet (hB₁_min.isEssentialPoint hu₀_set.1)
    have hM₀_dim := (isTangentLineAt_iff.mp hM₀_tang).1
    have hM₀_inter := (isTangentLineAt_iff.mp hM₀_tang).2
    have hy_not_M₀ : yInfty K ∉ M₀ := fun hyM₀ ↦ by
      have hsing : yInfty K ∈ ({affineChart u₀} : Set (ℙ K (Fin 3 → K))) :=
        hM₀_inter ▸ ⟨hyM₀, hy_mem_B₁⟩
      exact hqu₀_ne (Set.mem_singleton_iff.mp hsing)
    obtain ⟨y₀, c, rfl⟩ := exists_eq_nonVertLine_of_yInfty_notMem hM₀_dim hy_not_M₀
    obtain ⟨u, huU, hu_ne, hline⟩ := hall y₀ c
    have hu_in : affineChart u ∈ (nonVertLine y₀ c : Set (ℙ K (Fin 3 → K))) ∩ B₁ := by
      rw [← hnonVert_inter y₀ c]; exact ⟨u, ⟨huU, hline⟩, rfl⟩
    rw [hM₀_inter, Set.mem_singleton_iff] at hu_in
    exact hu_ne (affineChart_injective hu_in)
  have hpull_line : ∀ y₀ c : K, ∃ M : Projectivization.Subspace K V,
      Module.finrank K M.submodule = 2 ∧
      {u ∈ (U : Set (K × K)) | y₀ * u.1 + u.2 = c}.ncard = ((M : Set (ℙ K V)) ∩ B).ncard := by
    intro y₀ c
    let M : Projectivization.Subspace K V :=
      Subspace.map e.symm.toLinearMap e.symm.injective (nonVertLine y₀ c)
    have hM_dim : Module.finrank K M.submodule = 2 := by
      rw [Subspace.submodule_map, (e.symm.submoduleMap _).finrank_eq.symm, finrank_nonVertLine]
    have himg_M : mapEquiv e '' ((M : Set (ℙ K V)) ∩ B) =
        (nonVertLine y₀ c : Set (ℙ K (Fin 3 → K))) ∩ B₁ := by
      rw [Set.image_inter (mapEquiv e).injective]; congr 1
      ext q
      simp only [Set.mem_image, SetLike.mem_coe, M, Subspace.mem_map_iff]
      refine ⟨?_, fun hq ↦ ⟨(mapEquiv e).symm q, ⟨q, hq, ?_⟩, (mapEquiv e).apply_symm_apply q⟩⟩
      · rintro ⟨_, ⟨q₀, hq₀, rfl⟩, rfl⟩
        change mapEquiv e (mapEquiv e.symm q₀) ∈ nonVertLine y₀ c
        rw [← mapEquiv_symm, (mapEquiv e).apply_symm_apply]
        exact hq₀
      · change mapEquiv e.symm q = (mapEquiv e).symm q
        rw [mapEquiv_symm]
    exact ⟨M, hM_dim, by
      rw [hnonVert_ncard y₀ c, ← himg_M, Set.ncard_image_of_injective _ (mapEquiv e).injective]⟩
  let L₁ : Projectivization.Subspace K (Fin 3 → K) := Subspace.map e.toLinearMap e.injective L
  have hL₁_dim : Module.finrank K L₁.submodule = 2 := by
    rw [Subspace.submodule_map, (e.submoduleMap L.submodule).finrank_eq.symm, hL]
  have hy_not_L₁ : yInfty K ∉ L₁ := by
    rw [← he_p]; intro hmem
    obtain ⟨q, hqL, hqe⟩ := (Subspace.mem_map_iff _ _ _).mp hmem
    exact hpInfL (((mapEquiv e).injective hqe) ▸ hqL)
  obtain ⟨yL, cL, hL₁_eq⟩ := exists_eq_nonVertLine_of_yInfty_notMem hL₁_dim hy_not_L₁
  have hL_ncard : {u ∈ (U : Set (K × K)) | yL * u.1 + u.2 = cL}.ncard =
      ((L : Set (ℙ K V)) ∩ B).ncard := by
    rw [hnonVert_ncard yL cL, ← hL₁_eq]
    have himg_L : mapEquiv e '' ((L : Set (ℙ K V)) ∩ B) =
        (L₁ : Set (ℙ K (Fin 3 → K))) ∩ B₁ := by
      rw [Set.image_inter (mapEquiv e).injective, Subspace.coe_map]; rfl
    rw [← himg_L, Set.ncard_image_of_injective _ (mapEquiv e).injective]
  exact ⟨U, yL, cL, hU_card, hblock, hminU, hpull_line, hL_ncard⟩

end AffineChartAndMultiplicity

/-! ### 2. Szőnyi's Modulo-`p` Theorem -/

section SzonyiModuloP

private lemma finite_subspace_of_finrank_pos {K V : Type*} [Field K] [Finite K] [AddCommGroup V]
    [Module K V] (hpos : 0 < Module.finrank K V) :
    Finite (Projectivization.Subspace K V) := by
  have : FiniteDimensional K V := Module.finite_of_finrank_pos hpos
  have : Finite (ℙ K V) := by have : Finite V := Module.finite_of_finite K; infer_instance
  exact Finite.of_injective (SetLike.coe : Projectivization.Subspace K V → Set (ℙ K V))
    SetLike.coe_injective

private lemma ncard_line_eq_card_add_one {K V : Type*} [Field K] [Finite K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {L : Projectivization.Subspace K V}
    (hL : Module.finrank K L.submodule = 2) :
    (L : Set (ℙ K V)).ncard = Nat.card K + 1 := by
  rw [ncard_subspace_eq_qSum, hL, qSum_succ, qSum_one, pow_one, add_comm]

private lemma exists_linePencil_finset_sum_of_notMem {K V : Type*} [Field K] [Finite K]
    [AddCommGroup V] [Module K V] (hdim : Module.finrank K V = 3) {B : Set (ℙ K V)} {Q : ℙ K V}
    (hQB : Q ∉ B) :
    ∃ Pset : Finset (Projectivization.Subspace K V),
      (∀ M, M ∈ Pset ↔ M ∈ linePencil Q) ∧
      Pset.card = Nat.card K + 1 ∧
      ∑ M ∈ Pset, ((M : Set (ℙ K V)) ∩ B).ncard = B.ncard := by
  classical
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  have : Finite (ℙ K V) := by have : Finite V := Module.finite_of_finite K; infer_instance
  have : Finite (Projectivization.Subspace K V) := finite_subspace_of_finrank_pos (by omega)
  let hPfin := Set.toFinite (linePencil Q)
  let Pset := hPfin.toFinset
  let hBfin := Set.toFinite B
  let Bfin := hBfin.toFinset
  refine ⟨Pset, fun M ↦ hPfin.mem_toFinset, ?_, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card (linePencil Q) hPfin, ncard_linePencil, hdim,
      show 3 - 1 = 2 by omega, qSum_succ, qSum_one, pow_one, add_comm]
  · have hBcard : B.ncard = Bfin.card := Set.ncard_eq_toFinset_card B hBfin
    have hMcard : ∀ M : Projectivization.Subspace K V,
        ((M : Set (ℙ K V)) ∩ B).ncard = (Bfin.filter fun P ↦ P ∈ M).card := fun M ↦ by
      rw [← Set.ncard_coe_finset, Finset.coe_filter]
      congr 1; ext P; simp [Bfin, hBfin.mem_toFinset, and_comm]
    simp_rw [hMcard, hBcard]
    rw [← Finset.card_biUnion]
    · congr 1; ext P
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      refine ⟨fun ⟨_, _, hPB, _⟩ ↦ hPB, fun hPB ↦ ?_⟩
      have hPB' : P ∈ B := hBfin.mem_toFinset.mp hPB
      have hPQ : P ≠ Q := fun heq ↦ hQB (heq ▸ hPB')
      exact ⟨joinLine Q P, hPfin.mem_toFinset.mpr (joinLine_mem_linePencil hPQ),
        hPB, mem_joinLine_right Q P⟩
    · intro M₁ hM₁ M₂ hM₂ hne
      refine Finset.disjoint_left.mpr fun P hP₁ hP₂ ↦ ?_
      rw [Finset.mem_filter] at hP₁ hP₂
      have hPB : P ∈ B := hBfin.mem_toFinset.mp hP₁.1
      have hPQ : P ≠ Q := fun heq ↦ hQB (heq ▸ hPB)
      have hdisj := linePencil_pairwiseDisjoint Q (hPfin.mem_toFinset.mp hM₁)
        (hPfin.mem_toFinset.mp hM₂) hne
      exact Set.disjoint_left.mp hdisj ⟨hP₁.2, hPQ⟩ ⟨hP₂.2, hPQ⟩

/-- **Szőnyi's modulo-`p` theorem (divisibility form)**: if `B ⊆ ℙ K V` (`Module.finrank K V = 3`)
over a finite field `K` is a minimal `2`-blocking set satisfying
`2 * B.ncard < 3 * (Nat.card K + 1)`, then `ringChar K ∣ ((L : Set (ℙ K V)) ∩ B).ncard - 1` for
every projective line `L` (`Module.finrank K L.submodule = 2`). -/
theorem ringChar_dvd_line_inter_ncard_sub_one_of_small_minimal
    {K V : Type*} [Field K] [Finite K] [AddCommGroup V] [Module K V]
    (hdim : Module.finrank K V = 3) {B : Set (ℙ K V)}
    (hmin : IsMinimalBlockingSet 2 B)
    (hsmall : 2 * B.ncard < 3 * (Nat.card K + 1))
    (L : Projectivization.Subspace K V) (hL : Module.finrank K L.submodule = 2) :
    ringChar K ∣ ((L : Set (ℙ K V)) ∩ B).ncard - 1 := by
  classical
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  have : Finite (ℙ K V) := by have : Finite V := Module.finite_of_finite K; infer_instance
  set q := Nat.card K
  set p := ringChar K
  have hp : p.Prime := CharP.char_is_prime K p
  have hbb : q + 1 ≤ B.ncard := by
    have h := bose_burton_card_le (by omega : 1 ≤ 2) (by rw [hdim]; omega) hmin.isBlockingSet
    rwa [hdim, show 3 - 2 + 1 = 2 by omega, qSum_succ, qSum_one, pow_one, add_comm] at h
  by_cases hgt : q + 1 < B.ncard
  · let k' : ℕ := B.ncard - (q + 1)
    have hcard : B.ncard = q + 1 + k' := by omega
    have hk'_lt_q : k' < q := by omega
    have hL_card : (L : Set (ℙ K V)).ncard = q + 1 := ncard_line_eq_card_add_one hL
    have hex_out : ∃ pInf ∈ B, pInf ∉ L := by
      by_contra hsub; push Not at hsub
      have hle := Set.ncard_le_ncard hsub (Set.toFinite (L : Set (ℙ K V)))
      omega
    obtain ⟨pInf, hpInfB, hpInfL⟩ := hex_out
    obtain ⟨U, yL, cL, hU_card, hblock, hminU, _, hL_ncard⟩ :=
      exists_affine_model_of_notMem_line hdim hmin hcard hL hpInfB hpInfL
    obtain ⟨G, F, hdecomp, htotG, htotF, hG_mon, hG_deg⟩ :=
      exists_affineRedeiPoly_decomp hU_card hk'_lt_q hblock
    have hcop := not_irreducible_dvd_both_of_minimal_affine hdecomp hminU
    have hq1 : 1 < q := Finite.one_lt_card
    have hGX1 := hasseDeriv_pow_vanish_of_small_affine (e := 0) hU_card
      (by simpa [q] using hq1) (by simp only [pow_zero]; omega) hdecomp htotG htotF hG_mon hG_deg
      hcop (fun k hk0 hkl ↦ by simp at hkl; omega) (fun j hj0 hjl ↦ by simp at hjl; omega)
    have hdvd := pow_dvd_affine_inter_of_hasseDeriv_eq_zero (d := 1) hdecomp hblock hGX1 yL cL
    rwa [pow_one, hL_ncard] at hdvd
  · have hB_eq : B.ncard = q + 1 := by omega
    by_cases hsub : (L : Set (ℙ K V)) ⊆ B
    · rw [Set.inter_eq_self_of_subset_left hsub, ncard_line_eq_card_add_one hL,
        Nat.add_sub_cancel]
      let _ := Fintype.ofFinite K
      obtain ⟨⟨n, hn⟩, _, hcard⟩ := FiniteField.card K p
      rw [Nat.card_eq_fintype_card, hcard]
      exact dvd_pow_self p hn.ne'
    · obtain ⟨Q, hQL, hQB⟩ := Set.not_subset.mp hsub
      obtain ⟨Pset, hPmem, hPset_card, hsum⟩ := exists_linePencil_finset_sum_of_notMem hdim hQB
      have h1_le : ∀ M ∈ Pset, 1 ≤ ((M : Set (ℙ K V)) ∩ B).ncard := fun M hM ↦ by
        have hMQ := (mem_linePencil_iff.mp ((hPmem M).mp hM)).2
        exact (Set.ncard_pos (Set.toFinite _)).mpr (hmin.isBlockingSet M hMQ)
      have hsum_ones : ∑ _M ∈ Pset, (1 : ℕ) = B.ncard := by
        rw [Finset.sum_const, smul_eq_mul, mul_one, hPset_card, hB_eq]
      have hall_eq := (Finset.sum_eq_sum_iff_of_le h1_le).mp (hsum_ones.trans hsum.symm)
      have hLQ : L ∈ Pset := (hPmem L).mpr (mem_linePencil_iff.mpr ⟨hQL, hL⟩)
      rw [← hall_eq L hLQ, Nat.sub_self]
      exact dvd_zero p

/-- **Szőnyi's modulo-`p` theorem (congruence form)**: if `B ⊆ ℙ K V` (`Module.finrank K V = 3`)
over a finite field `K` is a minimal `2`-blocking set satisfying
`2 * B.ncard < 3 * (Nat.card K + 1)`, then `((L : Set (ℙ K V)) ∩ B).ncard ≡ 1 [MOD ringChar K]`
for every projective line `L` (`Module.finrank K L.submodule = 2`). -/
theorem line_inter_ncard_modEq_one_of_small_minimal
    {K V : Type*} [Field K] [Finite K] [AddCommGroup V] [Module K V]
    (hdim : Module.finrank K V = 3) {B : Set (ℙ K V)}
    (hmin : IsMinimalBlockingSet 2 B)
    (hsmall : 2 * B.ncard < 3 * (Nat.card K + 1))
    (L : Projectivization.Subspace K V) (hL : Module.finrank K L.submodule = 2) :
    ((L : Set (ℙ K V)) ∩ B).ncard ≡ 1 [MOD ringChar K] := by
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  have : Finite (ℙ K V) := by have : Finite V := Module.finite_of_finite K; infer_instance
  have h1 : 1 ≤ ((L : Set (ℙ K V)) ∩ B).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr (hmin.isBlockingSet L hL)
  exact ((Nat.modEq_iff_dvd' h1).mpr
    (ringChar_dvd_line_inter_ncard_sub_one_of_small_minimal hdim hmin hsmall L hL)).symm

end SzonyiModuloP

/-! ### 3. Szőnyi's Interval Bounds and Projective Line Double Counting -/

section SzonyiIntervalBounds

private lemma line_inter_sub_one_le_of_minimal {K V : Type*} [Field K] [Finite K] [AddCommGroup V]
    [Module K V] (hdim : Module.finrank K V = 3) {B : Set (ℙ K V)}
    (hmin : IsMinimalBlockingSet 2 B) (hgt : Nat.card K + 1 < B.ncard)
    {L : Projectivization.Subspace K V} (hL : Module.finrank K L.submodule = 2) :
    ((L : Set (ℙ K V)) ∩ B).ncard - 1 ≤ B.ncard - (Nat.card K + 1) := by
  classical
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  have : Finite (ℙ K V) := by have : Finite V := Module.finite_of_finite K; infer_instance
  have hnot_sub : ¬ (L : Set (ℙ K V)) ⊆ B := by
    intro hsub
    have hL_card := ncard_line_eq_card_add_one hL
    have hex : ∃ P ∈ B, P ∉ L := by
      by_contra hall; push Not at hall
      have hle := Set.ncard_le_ncard hall (Set.toFinite (L : Set (ℙ K V)))
      omega
    obtain ⟨P, hPB, hPL⟩ := hex
    have hL_blk : IsBlockingSet 2 (L : Set (ℙ K V)) :=
      isBlockingSet_subspace_of_le (by rw [hdim, hL]; omega)
    exact (hmin.isEssentialPoint hPB).not_isBlockingSet_sdiff
      (hL_blk.mono fun Q hQL ↦ ⟨hsub hQL, fun hQP ↦ hPL (hQP ▸ hQL)⟩)
  obtain ⟨Q, hQL, hQB⟩ := Set.not_subset.mp hnot_sub
  obtain ⟨Pset, hPmem, hPset_card, hsum⟩ := exists_linePencil_finset_sum_of_notMem hdim hQB
  have hLQ : L ∈ Pset := (hPmem L).mpr (mem_linePencil_iff.mpr ⟨hQL, hL⟩)
  rw [← Finset.add_sum_erase _ _ hLQ] at hsum
  have herase_ge : Nat.card K ≤ ∑ M ∈ Pset.erase L, ((M : Set (ℙ K V)) ∩ B).ncard := by
    calc Nat.card K = ∑ _M ∈ Pset.erase L, 1 := by
          rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hLQ, hPset_card]
          omega
      _ ≤ ∑ M ∈ Pset.erase L, ((M : Set (ℙ K V)) ∩ B).ncard :=
          Finset.sum_le_sum fun M hM ↦ by
            have hM' := mem_linePencil_iff.mp ((hPmem M).mp (Finset.mem_of_mem_erase hM))
            exact (Set.ncard_pos (Set.toFinite _)).mpr (hmin.isBlockingSet M hM'.2)
  omega

private lemma exists_planar_line_finset_double_count {K V : Type*} [Field K] [Finite K]
    [AddCommGroup V] [Module K V] (hdim : Module.finrank K V = 3) (B : Set (ℙ K V)) :
    ∃ lines : Finset (Projectivization.Subspace K V),
      (∀ L, L ∈ lines ↔ Module.finrank K L.submodule = 2) ∧
      lines.card = Nat.card K ^ 2 + Nat.card K + 1 ∧
      ∑ L ∈ lines, ((L : Set (ℙ K V)) ∩ B).ncard = B.ncard * (Nat.card K + 1) ∧
      ∑ L ∈ lines, ((L : Set (ℙ K V)) ∩ B).ncard * (((L : Set (ℙ K V)) ∩ B).ncard - 1) =
        B.ncard * (B.ncard - 1) := by
  classical
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  have : Finite (ℙ K V) := by have : Finite V := Module.finite_of_finite K; infer_instance
  have : Finite (Projectivization.Subspace K V) := finite_subspace_of_finrank_pos (by omega)
  let linesSet : Set (Projectivization.Subspace K V) :=
    {L | Module.finrank K L.submodule = 2}
  let hLfin := Set.toFinite linesSet
  let lines := hLfin.toFinset
  let hBfin := Set.toFinite B
  let Bfin := hBfin.toFinset
  have hBcard : B.ncard = Bfin.card := Set.ncard_eq_toFinset_card B hBfin
  have hmem_lines : ∀ L, L ∈ lines ↔ Module.finrank K L.submodule = 2 := fun L ↦ hLfin.mem_toFinset
  have hMcard : ∀ L : Projectivization.Subspace K V,
      ((L : Set (ℙ K V)) ∩ B).ncard = (Bfin.filter fun P ↦ P ∈ L).card := fun L ↦ by
    rw [← Set.ncard_coe_finset, Finset.coe_filter]
    congr 1; ext P; simp [Bfin, hBfin.mem_toFinset, and_comm]
  have hlines_card : lines.card = Nat.card K ^ 2 + Nat.card K + 1 := by
    rw [← Set.ncard_eq_toFinset_card linesSet hLfin]
    have hset : linesSet =
        {H : Projectivization.Subspace K V |
          (⊥ : Projectivization.Subspace K V) ≤ H ∧
            Module.finrank K H.submodule = Module.finrank K V - 1} := by
      ext L; simp [linesSet, hdim]
    rw [hset, ncard_hyperplanes_containing ⊥ (by omega), hdim, Subspace.submodule.map_bot,
      finrank_bot, Nat.sub_zero, qSum_succ, qSum_succ, qSum_one, pow_one]
    ring
  have hsum1 : ∑ L ∈ lines, ((L : Set (ℙ K V)) ∩ B).ncard = B.ncard * (Nat.card K + 1) := by
    simp_rw [hMcard, Finset.card_filter]
    rw [Finset.sum_comm]
    have hpencil : ∀ P ∈ Bfin,
        (∑ L ∈ lines, if P ∈ L then 1 else 0) = Nat.card K + 1 := fun P _ ↦ by
      rw [← Finset.card_filter]
      have hcoe : ((lines.filter fun L ↦ P ∈ L : Finset _) : Set _) = linePencil P := by
        ext L; simp [hmem_lines, mem_linePencil_iff, and_comm]
      rw [← Set.ncard_coe_finset, hcoe, ncard_linePencil, hdim, show 3 - 1 = 2 by omega,
        qSum_succ, qSum_one, pow_one, add_comm]
    rw [Finset.sum_congr rfl hpencil, Finset.sum_const, smul_eq_mul, hBcard]
  have hsum2 : ∑ L ∈ lines,
      ((L : Set (ℙ K V)) ∩ B).ncard * (((L : Set (ℙ K V)) ∩ B).ncard - 1) =
        B.ncard * (B.ncard - 1) := by
    have hoff : ∀ S : Finset (ℙ K V), S.card * (S.card - 1) = S.offDiag.card := fun S ↦ by
      rw [Finset.offDiag_card, Nat.mul_sub_one]
    simp_rw [hMcard, hoff]
    rw [hBcard, hoff Bfin]
    have hmaps : ∀ pq ∈ Bfin.offDiag, joinLine pq.1 pq.2 ∈ lines := fun pq hpq ↦
      (hmem_lines _).mpr (finrank_submodule_joinLine_eq_two_iff.mpr (Finset.mem_offDiag.mp hpq).2.2)
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine (Finset.sum_congr rfl fun L hL ↦ ?_).symm
    have hLdim : Module.finrank K L.submodule = 2 := (hmem_lines L).mp hL
    congr 1
    ext ⟨P, Q⟩
    simp only [Finset.mem_filter, Finset.mem_offDiag]
    refine ⟨fun ⟨⟨hPB, hQB, hPQ⟩, hjoin⟩ ↦
      ⟨⟨hPB, hjoin ▸ mem_joinLine_left P Q⟩, ⟨hQB, hjoin ▸ mem_joinLine_right P Q⟩, hPQ⟩,
      fun ⟨⟨hPB, hPL⟩, ⟨hQB, hQL⟩, hPQ⟩ ↦ ⟨⟨hPB, hQB, hPQ⟩, ?_⟩⟩
    apply Subspace.submodule.injective
    exact Submodule.eq_of_le_of_finrank_eq
      (Subspace.submodule.monotone (joinLine_le_iff.mpr ⟨hPL, hQL⟩))
      ((finrank_submodule_joinLine_eq_two_iff.mpr hPQ).trans hLdim.symm)
  exact ⟨lines, hmem_lines, hlines_card, hsum1, hsum2⟩

private lemma radical_bound_of_quad {q p e b : ℕ} (hs1 : 1 ≤ p ^ e) (h2s : 2 * p ^ e ≤ q)
    (hsmall : 2 * b < 3 * (q + 1)) (hquad : (q * p ^ e + 1) * b < b ^ 2 + q ^ 2 * p ^ e)
    (hdisc : 4 * q ^ 2 * p ^ e ≤ (q * p ^ e + 1) ^ 2) :
    2 * (b : ℝ) ≤ (q * p ^ e + 1 : ℝ) -
      Real.sqrt ((q * p ^ e + 1 : ℝ) ^ 2 - 4 * (q : ℝ) ^ 2 * (p : ℝ) ^ e) := by
  set s := p ^ e
  have hdisc_z : 4 * (q : ℤ) ^ 2 * (s : ℤ) ≤ ((q : ℤ) * (s : ℤ) + 1) ^ 2 := by
    exact_mod_cast hdisc
  have h2s_z : 2 * (s : ℤ) ≤ (q : ℤ) := by exact_mod_cast h2s
  have hs_ge_4 : 4 ≤ s := by
    by_contra hs_lt4; push Not at hs_lt4
    change 1 ≤ s at hs1
    interval_cases s
    · push_cast at hdisc_z h2s_z
      have hid : 4 * (q : ℤ) ^ 2 * 1 - ((q : ℤ) * 1 + 1) ^ 2 =
          3 * ((q : ℤ) - 2) ^ 2 + 10 * ((q : ℤ) - 2) + 7 := by ring
      linarith [sq_nonneg ((q : ℤ) - 2)]
    · push_cast at hdisc_z h2s_z
      have hid : 4 * (q : ℤ) ^ 2 * 2 - ((q : ℤ) * 2 + 1) ^ 2 =
          4 * ((q : ℤ) - 4) ^ 2 + 28 * ((q : ℤ) - 4) + 47 := by ring
      linarith [sq_nonneg ((q : ℤ) - 4)]
    · push_cast at hdisc_z h2s_z
      have hid : 4 * (q : ℤ) ^ 2 * 3 - ((q : ℤ) * 3 + 1) ^ 2 =
          3 * ((q : ℤ) - 6) ^ 2 + 30 * ((q : ℤ) - 6) + 71 := by ring
      linarith [sq_nonneg ((q : ℤ) - 6)]
  have h4q : q * 4 ≤ q * s := Nat.mul_le_mul_left q hs_ge_4
  have h2b_lt : 2 * b < q * s + 1 := by omega
  have hquad_r : ((q : ℝ) * (s : ℝ) + 1) * (b : ℝ) <
      (b : ℝ) ^ 2 + (q : ℝ) ^ 2 * (s : ℝ) := by exact_mod_cast hquad
  have hdiff_nonneg : (0 : ℝ) ≤ ((q : ℝ) * (s : ℝ) + 1) - 2 * (b : ℝ) := by
    have hle : 2 * (b : ℝ) ≤ (q : ℝ) * (s : ℝ) + 1 := by exact_mod_cast h2b_lt.le
    linarith
  have hsq_ge : ((q : ℝ) * (s : ℝ) + 1) ^ 2 - 4 * (q : ℝ) ^ 2 * (s : ℝ) ≤
      (((q : ℝ) * (s : ℝ) + 1) - 2 * (b : ℝ)) ^ 2 := by
    have hid : (((q : ℝ) * (s : ℝ) + 1) - 2 * (b : ℝ)) ^ 2 -
        (((q : ℝ) * (s : ℝ) + 1) ^ 2 - 4 * (q : ℝ) ^ 2 * (s : ℝ)) =
        4 * ((b : ℝ) ^ 2 + (q : ℝ) ^ 2 * (s : ℝ) - ((q : ℝ) * (s : ℝ) + 1) * (b : ℝ)) := by ring
    linarith
  have hsqrt_le : Real.sqrt (((q : ℝ) * (s : ℝ) + 1) ^ 2 - 4 * (q : ℝ) ^ 2 * (s : ℝ)) ≤
      ((q : ℝ) * (s : ℝ) + 1) - 2 * (b : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨hdiff_nonneg, hsq_ge⟩
  have hs_cast : (s : ℝ) = (p : ℝ) ^ e := by dsimp only [s]; push_cast; rfl
  rw [hs_cast] at hsqrt_le
  linarith

/-- **Szőnyi's interval bound for small minimal planar blocking sets**: if `B ⊆ ℙ K V`
(`Module.finrank K V = 3`) over a finite field `K` is a minimal `2`-blocking set satisfying
`2 * B.ncard < 3 * (Nat.card K + 1)` and `Nat.card K + 1 < B.ncard`, then there exists an
exponent `e ≥ 1` (`s = ringChar K ^ e`) such that:
1. `s ∣ ((L : Set (ℙ K V)) ∩ B).ncard - 1` for every projective line `L`;
2. `Nat.card K ≤ (s + 2) * (B.ncard - (Nat.card K + 1))`;
3. `(Nat.card K * s + 1) * B.ncard < B.ncard ^ 2 + Nat.card K ^ 2 * s`;
4. whenever `4 * Nat.card K ^ 2 * s ≤ (Nat.card K * s + 1) ^ 2`, `2 * (B.ncard : ℝ)` is bounded
   above by `(Nat.card K * s + 1 : ℝ) - Real.sqrt ((Nat.card K * s + 1 : ℝ) ^ 2 -
   4 * (Nat.card K : ℝ) ^ 2 * s)`. -/
theorem exists_pow_small_minimal_blockingSet_bounds
    {K V : Type*} [Field K] [Finite K] [AddCommGroup V] [Module K V]
    (hdim : Module.finrank K V = 3) {B : Set (ℙ K V)}
    (hmin : IsMinimalBlockingSet 2 B)
    (hsmall : 2 * B.ncard < 3 * (Nat.card K + 1))
    (hgt : Nat.card K + 1 < B.ncard) :
    ∃ e : ℕ, 1 ≤ e ∧
      (∀ L : Projectivization.Subspace K V, Module.finrank K L.submodule = 2 →
        ringChar K ^ e ∣ ((L : Set (ℙ K V)) ∩ B).ncard - 1) ∧
      Nat.card K ≤ (ringChar K ^ e + 2) * (B.ncard - (Nat.card K + 1)) ∧
      (Nat.card K * ringChar K ^ e + 1) * B.ncard <
        B.ncard ^ 2 + Nat.card K ^ 2 * ringChar K ^ e ∧
      (4 * Nat.card K ^ 2 * ringChar K ^ e ≤ (Nat.card K * ringChar K ^ e + 1) ^ 2 →
        2 * (B.ncard : ℝ) ≤ (Nat.card K * ringChar K ^ e + 1 : ℝ) -
          Real.sqrt ((Nat.card K * ringChar K ^ e + 1 : ℝ) ^ 2 -
            4 * (Nat.card K : ℝ) ^ 2 * (ringChar K ^ e : ℝ))) := by
  classical
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  have : Finite (ℙ K V) := by have : Finite V := Module.finite_of_finite K; infer_instance
  set q := Nat.card K
  set p := ringChar K
  set b := B.ncard
  have hp : p.Prime := CharP.char_is_prime K p
  have hq1 : 1 < q := Finite.one_lt_card
  let k' : ℕ := b - (q + 1)
  have hk'1 : 1 ≤ k' := by omega
  have hb_eq : b = q + 1 + k' := by omega
  have hk'_lt_q : k' < q := by omega
  obtain ⟨P₁, P₂, hP₁B, hP₂B, hP₁₂⟩ := (Set.one_lt_ncard_iff (Set.toFinite B)).mp (by omega)
  let L₀ := joinLine P₁ P₂
  have hL₀_dim : Module.finrank K L₀.submodule = 2 :=
    finrank_submodule_joinLine_eq_two_iff.mpr hP₁₂
  have hL₀_ge2 : 2 ≤ ((L₀ : Set (ℙ K V)) ∩ B).ncard := by
    have hpair : ({P₁, P₂} : Set (ℙ K V)) ⊆ (L₀ : Set (ℙ K V)) ∩ B := by
      intro P hP
      rcases Set.mem_insert_iff.mp hP with hPP₁ | hP2
      · rw [hPP₁]
        exact ⟨mem_joinLine_left P₁ P₂, hP₁B⟩
      · rw [Set.mem_singleton_iff.mp hP2]
        exact ⟨mem_joinLine_right P₁ P₂, hP₂B⟩
    have hle := Set.ncard_le_ncard hpair (Set.toFinite _)
    rwa [Set.ncard_pair hP₁₂] at hle
  let Pgood : ℕ → Prop := fun d ↦
    ∀ L : Projectivization.Subspace K V, Module.finrank K L.submodule = 2 →
      p ^ d ∣ ((L : Set (ℙ K V)) ∩ B).ncard - 1
  have hPgood_1 : Pgood 1 := fun L hL ↦ by
    rw [pow_one]
    exact ringChar_dvd_line_inter_ncard_sub_one_of_small_minimal hdim hmin hsmall L hL
  have hPgood_le : ∀ d : ℕ, Pgood d → p ^ d ≤ k' := fun d hd ↦
    (Nat.le_of_dvd (by omega) (hd L₀ hL₀_dim)).trans
      (line_inter_sub_one_le_of_minimal hdim hmin hgt hL₀_dim)
  let goodSet : Finset ℕ := (Finset.range (k' + 1)).filter Pgood
  have h1_mem : 1 ∈ goodSet :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hPgood_1⟩
  let e : ℕ := goodSet.max' ⟨1, h1_mem⟩
  have he1 : 1 ≤ e := Finset.le_max' goodSet 1 h1_mem
  have hdvd_all : Pgood e := (Finset.mem_filter.mp (Finset.max'_mem goodSet ⟨1, h1_mem⟩)).2
  have hs_le_k' : p ^ e ≤ k' := hPgood_le e hdvd_all
  have hnot_succ : ¬ Pgood (e + 1) := fun hsucc ↦ by
    have he1_le : e + 1 ≤ k' := (Nat.lt_pow_self hp.one_lt).le.trans (hPgood_le (e + 1) hsucc)
    have hle := Finset.le_max' goodSet (e + 1)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hsucc⟩)
    omega
  set s := p ^ e
  have hs1 : 1 ≤ s := Nat.one_le_pow e p hp.pos
  have hsq : s < q := hs_le_k'.trans_lt hk'_lt_q
  have hlow : q ≤ (s + 2) * k' := by
    by_contra hlt_low; push Not at hlt_low
    apply hnot_succ
    intro L hL
    have hex_out : ∃ pInf ∈ B, pInf ∉ L := by
      by_contra hsub; push Not at hsub
      have hle := Set.ncard_le_ncard hsub (Set.toFinite (L : Set (ℙ K V)))
      have hL_card := ncard_line_eq_card_add_one hL
      omega
    obtain ⟨pInf, hpInfB, hpInfL⟩ := hex_out
    obtain ⟨U, yL, cL, hU_card, hblock, hminU, hpull_line, hL_ncard⟩ :=
      exists_affine_model_of_notMem_line hdim hmin hb_eq hL hpInfB hpInfL
    obtain ⟨G, F, hdecomp, htotG, htotF, hG_mon, hG_deg⟩ :=
      exists_affineRedeiPoly_decomp hU_card hk'_lt_q hblock
    have hcop := not_irreducible_dvd_both_of_minimal_affine hdecomp hminU
    have hmult : ∀ y₀ c : K,
        1 ≤ {u ∈ (U : Set (K × K)) | y₀ * u.1 + u.2 = c}.ncard ∧
          p ^ e ∣ {u ∈ (U : Set (K × K)) | y₀ * u.1 + u.2 = c}.ncard - 1 := fun y₀ c ↦ by
      obtain ⟨M, hMdim, hMcard⟩ := hpull_line y₀ c
      rw [hMcard]
      exact ⟨(Set.ncard_pos (Set.toFinite _)).mpr (hmin.isBlockingSet M hMdim),
        hdvd_all M hMdim⟩
    obtain ⟨hGX, hFY⟩ :=
      hasseDeriv_eq_zero_of_affine_inter_dvd hk'_lt_q hdecomp htotG htotF hmult
    have hsmall_aff : (ringChar K ^ e + 2) * k' - ringChar K ^ e < Nat.card K + k' := by
      change (s + 2) * k' - s < q + k'
      omega
    have hGX_succ := hasseDeriv_pow_vanish_of_small_affine hU_card hsq hsmall_aff
      hdecomp htotG htotF hG_mon hG_deg hcop hGX hFY
    have hdvd_L := pow_dvd_affine_inter_of_hasseDeriv_eq_zero (d := e + 1)
      hdecomp hblock hGX_succ yL cL
    rwa [hL_ncard] at hdvd_L
  obtain ⟨lines, hmem_lines, hlines_card, hsum1, hsum2⟩ :=
    exists_planar_line_finset_double_count hdim B
  change lines.card = q ^ 2 + q + 1 at hlines_card
  change ∑ L ∈ lines, ((L : Set (ℙ K V)) ∩ B).ncard = b * (q + 1) at hsum1
  change ∑ L ∈ lines, ((L : Set (ℙ K V)) ∩ B).ncard * (((L : Set (ℙ K V)) ∩ B).ncard - 1) =
    b * (b - 1) at hsum2
  have hsum_nonneg : (0 : ℤ) ≤
      (b : ℤ) * ((b : ℤ) - 1) - ((s : ℤ) + 1) * ((b : ℤ) * ((q : ℤ) + 1)) +
        ((q : ℤ) ^ 2 + (q : ℤ) + 1) * ((s : ℤ) + 1) := by
    let m : Projectivization.Subspace K V → ℕ := fun L ↦ ((L : Set (ℙ K V)) ∩ B).ncard
    have hterm_nonneg : ∀ L ∈ lines,
        (0 : ℤ) ≤ ((m L : ℤ) - 1) * ((m L : ℤ) - 1 - (s : ℤ)) := fun L hL ↦ by
      have hLdim := (hmem_lines L).mp hL
      have hm1 : 1 ≤ m L := (Set.ncard_pos (Set.toFinite _)).mpr (hmin.isBlockingSet L hLdim)
      obtain ⟨r, hr⟩ := hdvd_all L hLdim
      have hmr : (m L : ℤ) - 1 = (s : ℤ) * (r : ℤ) := by
        have hcast : ((m L - 1 : ℕ) : ℤ) = (s : ℤ) * (r : ℤ) := by exact_mod_cast hr
        omega
      rw [hmr]
      rcases Nat.eq_zero_or_pos r with rfl | hr_pos
      · simp
      · have hsr : (s : ℤ) ≤ (s : ℤ) * (r : ℤ) := le_mul_of_one_le_right (by omega) (by omega)
        exact mul_nonneg (by omega) (by omega)
    have hterm_id : ∀ L ∈ lines,
        ((m L : ℤ) - 1) * ((m L : ℤ) - 1 - (s : ℤ)) =
          ((m L * (m L - 1) : ℕ) : ℤ) - ((s : ℤ) + 1) * (m L : ℤ) + ((s : ℤ) + 1) :=
      fun L hL ↦ by
        have hm1 : 1 ≤ m L :=
          (Set.ncard_pos (Set.toFinite _)).mpr (hmin.isBlockingSet L ((hmem_lines L).mp hL))
        rw [Nat.cast_mul, Nat.cast_sub hm1, Nat.cast_one]; ring
    have h0 := Finset.sum_nonneg hterm_nonneg
    rw [Finset.sum_congr rfl hterm_id, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h0
    have hsum1_z : (∑ x ∈ lines, (m x : ℤ)) = (b : ℤ) * ((q : ℤ) + 1) := by exact_mod_cast hsum1
    have hsum2_z : (∑ x ∈ lines, ((m x * (m x - 1) : ℕ) : ℤ)) = (b : ℤ) * ((b : ℤ) - 1) := by
      have h1 : (∑ x ∈ lines, ((m x * (m x - 1) : ℕ) : ℤ)) = ((b * (b - 1) : ℕ) : ℤ) := by
        exact_mod_cast hsum2
      rw [h1, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
    have hcard_z : (lines.card : ℤ) = (q : ℤ) ^ 2 + (q : ℤ) + 1 := by exact_mod_cast hlines_card
    rwa [hsum1_z, hsum2_z, hcard_z] at h0
  have hquad : (q * s + 1) * b < b ^ 2 + q ^ 2 * s := by
    have hquad_z : ((q : ℤ) * (s : ℤ) + 1) * (b : ℤ) <
        (b : ℤ) ^ 2 + (q : ℤ) ^ 2 * (s : ℤ) := by
      have hid : (b : ℤ) ^ 2 + (q : ℤ) ^ 2 * (s : ℤ) - ((q : ℤ) * (s : ℤ) + 1) * (b : ℤ) =
          ((b : ℤ) * ((b : ℤ) - 1) - ((s : ℤ) + 1) * ((b : ℤ) * ((q : ℤ) + 1)) +
            ((q : ℤ) ^ 2 + (q : ℤ) + 1) * ((s : ℤ) + 1)) +
            ((q : ℤ) + (s : ℤ) + 1) * ((b : ℤ) - ((q : ℤ) + 1)) + (q : ℤ) := by ring
      have hmul_nn : (0 : ℤ) ≤ ((q : ℤ) + (s : ℤ) + 1) * ((b : ℤ) - ((q : ℤ) + 1)) :=
        mul_nonneg (by omega) (by omega)
      have hq_pos : (0 : ℤ) < (q : ℤ) := by omega
      linarith
    exact_mod_cast hquad_z
  refine ⟨e, he1, hdvd_all, hlow, hquad, fun hdisc ↦ ?_⟩
  have hrad := radical_bound_of_quad hs1 (by omega : 2 * p ^ e ≤ q) hsmall hquad hdisc
  simpa using hrad

end SzonyiIntervalBounds

/-! ### 4. Concrete Sharpness and Counterexample Witnesses -/

section SharpnessWitnesses

private abbrev GF4 := GaloisField 2 2

private noncomputable def baerEmbed : (Fin 3 → ZMod 2) →ₗ[ZMod 2] (Fin 3 → GF4) where
  toFun x i := algebraMap (ZMod 2) GF4 (x i)
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp [Algebra.smul_def]

private lemma baerEmbed_injective : Function.Injective baerEmbed := by
  intro x y hxy
  exact funext fun i ↦ (algebraMap (ZMod 2) GF4).injective (congrFun hxy i)

private noncomputable def baerSubmodule : Submodule (ZMod 2) (Fin 3 → GF4) :=
  LinearMap.range baerEmbed

private lemma finrank_baerSubmodule : Module.finrank (ZMod 2) baerSubmodule = 3 := by
  rw [baerSubmodule, LinearMap.finrank_range_of_inj baerEmbed_injective, Module.finrank_fin_fun]

private lemma card_gf4 : Nat.card GF4 = 4 := by
  rw [GaloisField.card 2 2 (by norm_num)]
  norm_num

private lemma ringChar_gf4 : ringChar GF4 = 2 :=
  ringChar.eq GF4 2

private lemma finrank_zmod2_gf4 : Module.finrank (ZMod 2) GF4 = 2 := by
  have h := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := GF4)
  rw [card_gf4, Nat.card_zmod] at h
  have hle : Module.finrank (ZMod 2) GF4 ≤ 2 := by
    by_contra hgt; push Not at hgt
    have h8 : 8 ≤ 2 ^ Module.finrank (ZMod 2) GF4 :=
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ Module.finrank (ZMod 2) GF4 := Nat.pow_le_pow_right (by omega) hgt
    omega
  have hpos : 1 ≤ Module.finrank (ZMod 2) GF4 := Module.finrank_pos
  interval_cases Module.finrank (ZMod 2) GF4
  · norm_num at h
  · rfl

private lemma isSubgeometry_baerSubmodule : IsSubgeometry GF4 baerSubmodule := by
  rw [isSubgeometry_iff]
  refine ⟨by rw [finrank_baerSubmodule, Module.finrank_fin_fun], ?_⟩
  rw [span_linearSet]
  have hsingle : ∀ i : Fin 3, (Pi.single i (1 : GF4) : Fin 3 → GF4) ∈ baerSubmodule := fun i ↦ by
    refine ⟨Pi.single i 1, ?_⟩
    ext j; by_cases hji : j = i <;> simp [baerEmbed, hji]
  have htop : Submodule.span GF4 (baerSubmodule : Set (Fin 3 → GF4)) = ⊤ := by
    rw [eq_top_iff]; intro v _
    have hv : v = v 0 • Pi.single (0 : Fin 3) (1 : GF4) +
        v 1 • Pi.single 1 1 + v 2 • Pi.single 2 1 := by ext i; fin_cases i <;> simp
    rw [hv]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ (v 0) (Submodule.subset_span (hsingle 0)))
      (Submodule.smul_mem _ (v 1) (Submodule.subset_span (hsingle 1))))
      (Submodule.smul_mem _ (v 2) (Submodule.subset_span (hsingle 2)))
  rw [htop, Submodule.projectivization.map_top]

private lemma ncard_baerLinearSet : (linearSet GF4 baerSubmodule).ncard = 7 := by
  have hz2 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  let f : ℙ (ZMod 2) (Fin 3 → ZMod 2) → ℙ GF4 (Fin 3 → GF4) := fun p ↦
    mk GF4 (baerEmbed p.rep)
      (fun h0 ↦ p.rep_ne_zero (baerEmbed_injective (h0.trans baerEmbed.map_zero.symm)))
  have hf_inj : Function.Injective f := by
    intro p q hpq
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff' GF4 _ _ _ _).mp hpq
    have hc_ne : c ≠ 0 := fun hc0 ↦
      p.rep_ne_zero (baerEmbed_injective (by simpa [hc0] using hc.symm))
    have hex_i : ∃ i : Fin 3, q.rep i ≠ 0 := by
      by_contra hall; push Not at hall; exact q.rep_ne_zero (funext hall)
    obtain ⟨i, hqi⟩ := hex_i
    have hci := congrFun hc i
    simp only [Pi.smul_apply, smul_eq_mul, baerEmbed, LinearMap.coe_mk, AddHom.coe_mk,
      hz2 _ hqi, map_one, mul_one] at hci
    have hpi : p.rep i ≠ 0 := fun hp0 ↦ hc_ne (by simpa [hp0] using hci)
    rw [hz2 _ hpi, map_one] at hci
    have hrep_eq : baerEmbed p.rep = baerEmbed q.rep := by
      ext j; simpa [hci] using (congrFun hc j).symm
    rw [← p.mk_rep, ← q.mk_rep]
    exact (mk_eq_mk_iff' _ _ _ _ _).mpr ⟨1, by simp [baerEmbed_injective hrep_eq]⟩
  have hrange : Set.range f = linearSet GF4 baerSubmodule := by
    ext P
    simp only [Set.mem_range, mem_linearSet_iff, baerSubmodule, LinearMap.mem_range]
    refine ⟨?_, ?_⟩
    · rintro ⟨p, rfl⟩
      exact ⟨baerEmbed p.rep, ⟨p.rep, rfl⟩, _, rfl⟩
    · rintro ⟨u, ⟨x, rfl⟩, hu, rfl⟩
      have hx : x ≠ 0 := fun h0 ↦ hu (by simp [h0])
      let p := mk (ZMod 2) x hx
      obtain ⟨c, hc⟩ := (mk_eq_mk_iff' (ZMod 2) _ _ _ _).mp p.mk_rep
      have hc_ne : c ≠ 0 := fun hc0 ↦ p.rep_ne_zero (by simpa [hc0] using hc.symm)
      have hc1 : c = 1 := hz2 c hc_ne
      have hrep : p.rep = x := by
        ext j; simpa [hc1] using (congrFun hc j).symm
      exact ⟨p, (mk_eq_mk_iff' GF4 _ _ _ _).mpr ⟨1, by simp [hrep]⟩⟩
  rw [← hrange, ← Set.image_univ, Set.ncard_image_of_injective _ hf_inj, ncard_univ_eq_qSum,
    Module.finrank_fin_fun, Nat.card_zmod, qSum_succ, qSum_succ, qSum_one]
  norm_num

private lemma isMinimalBlockingSet_baerLinearSet :
    IsMinimalBlockingSet 2 (linearSet GF4 baerSubmodule) := by
  have hdim3 : Module.finrank GF4 (Fin 3 → GF4) = 3 := Module.finrank_fin_fun GF4
  have hblk : IsBlockingSet 2 (linearSet GF4 baerSubmodule) := isBlockingSet_iff.mpr fun L hL ↦ by
    let L_F2 : Submodule (ZMod 2) (Fin 3 → GF4) := L.submodule.restrictScalars (ZMod 2)
    have hV_F2 : Module.finrank (ZMod 2) (Fin 3 → GF4) = 6 := by
      rw [← Module.finrank_mul_finrank (ZMod 2) GF4 (Fin 3 → GF4), finrank_zmod2_gf4, hdim3]
    have hL_F2 : Module.finrank (ZMod 2) L_F2 = 4 := by
      change Module.finrank (ZMod 2) L.submodule = 4
      rw [← Module.finrank_mul_finrank (ZMod 2) GF4 L.submodule, finrank_zmod2_gf4, hL]
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq L_F2 baerSubmodule
    have hsup_le : Module.finrank (ZMod 2) ↥(L_F2 ⊔ baerSubmodule) ≤ 6 :=
      hV_F2 ▸ Submodule.finrank_le (L_F2 ⊔ baerSubmodule)
    rw [hL_F2, finrank_baerSubmodule] at hgrass
    have hinf_pos : 0 < Module.finrank (ZMod 2) ↥(L_F2 ⊓ baerSubmodule) := by omega
    have hne_bot : L_F2 ⊓ baerSubmodule ≠ ⊥ := fun hbot ↦ by
      rw [hbot, finrank_bot] at hinf_pos; omega
    obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    exact ⟨mk GF4 u hu_ne, (Subspace.mem_submodule_iff L hu_ne).mp hu_mem.1,
      mem_linearSet_iff.mpr ⟨u, hu_mem.2, hu_ne, rfl⟩⟩
  refine isMinimalBlockingSet_iff.mpr ⟨hblk, fun P hPB ↦ ?_⟩
  have hsec : ∀ L ∈ linePencil P, ¬ IsTangentLineAt L (linearSet GF4 baerSubmodule) P →
      2 ≤ (((L : Set (ℙ GF4 (Fin 3 → GF4))) ∩ linearSet GF4 baerSubmodule) \ {P}).ncard := by
    intro L hLP hnot_tang
    rw [isTangentLineAt_iff_inter_diff_eq_empty hLP hPB] at hnot_tang
    obtain ⟨Q, ⟨hQL, hQB⟩, hQP⟩ := Set.ne_empty_iff_nonempty.mp hnot_tang
    have hle := natCard_le_ncard_sdiff_singleton_of_two_mem_linearSet hLP.1 hQL hPB hQB
      (Ne.symm hQP)
    rwa [Nat.card_zmod] at hle
  have hcnt := ncard_tangentLines_gt_of_secant_bound hPB (by rw [hdim3]; omega) hsec (by
    rw [ncard_baerLinearSet, hdim3, card_gf4, show 3 - 1 = 2 by omega, show 3 - 2 = 1 by omega,
      qSum_succ, qSum_one, pow_one]
    norm_num)
  rw [hdim3, show 3 - 2 = 1 by omega, qSum_one] at hcnt
  have hne : {L ∈ linePencil P | IsTangentLineAt L (linearSet GF4 baerSubmodule) P}.Nonempty :=
    (Set.ncard_pos (Set.toFinite _)).mp (by omega)
  obtain ⟨L, _, htang⟩ := hne
  exact isEssentialPoint_of_isTangentLineAt htang

/-- **Sharpness of the discriminant guard (Baer subplane in `PG(2, 4)`)**: in
`ℙ (GaloisField 2 2) (Fin 3 → GaloisField 2 2)` (`Nat.card K = 4`, `ringChar K = 2`), the Baer
subplane `B = linearSet K U` (`IsSubgeometry K U`, `B.ncard = 7`) is a small minimal `2`-blocking
set with `Nat.card K + 1 < B.ncard` satisfying the quadratic inequality at `e = 1`, while
violating the radical upper bound for every `e ≥ 1`. -/
theorem exists_baer_subplane_four_counterexample_radical :
    ∃ U : Submodule (ZMod 2) (Fin 3 → GaloisField 2 2),
      IsSubgeometry (GaloisField 2 2) U ∧
      IsMinimalBlockingSet 2 (linearSet (GaloisField 2 2) U) ∧
      2 * (linearSet (GaloisField 2 2) U).ncard <
        3 * (Nat.card (GaloisField 2 2) + 1) ∧
      Nat.card (GaloisField 2 2) + 1 <
        (linearSet (GaloisField 2 2) U).ncard ∧
      (Nat.card (GaloisField 2 2) * ringChar (GaloisField 2 2) ^ 1 + 1) *
          (linearSet (GaloisField 2 2) U).ncard <
        (linearSet (GaloisField 2 2) U).ncard ^ 2 +
          Nat.card (GaloisField 2 2) ^ 2 * ringChar (GaloisField 2 2) ^ 1 ∧
      ∀ e : ℕ, 1 ≤ e →
        ¬ (2 * ((linearSet (GaloisField 2 2) U).ncard : ℝ) ≤
            (Nat.card (GaloisField 2 2) * ringChar (GaloisField 2 2) ^ e + 1 : ℝ) -
              Real.sqrt ((Nat.card (GaloisField 2 2) *
                  ringChar (GaloisField 2 2) ^ e + 1 : ℝ) ^ 2 -
                4 * (Nat.card (GaloisField 2 2) : ℝ) ^ 2 *
                  (ringChar (GaloisField 2 2) ^ e : ℝ))) := by
  refine ⟨baerSubmodule, isSubgeometry_baerSubmodule, isMinimalBlockingSet_baerLinearSet,
    by rw [ncard_baerLinearSet, card_gf4]; omega,
    by rw [ncard_baerLinearSet, card_gf4]; omega,
    by rw [ncard_baerLinearSet, card_gf4, ringChar_gf4]; omega,
    fun e he1 hle ↦ ?_⟩
  rw [ncard_baerLinearSet, card_gf4, ringChar_gf4] at hle
  push_cast at hle
  by_cases he2 : e = 1
  · subst he2
    have hnn := Real.sqrt_nonneg (((4 : ℝ) * 2 ^ 1 + 1) ^ 2 - 4 * 4 ^ 2 * 2 ^ 1)
    linarith
  · have hge2 : 2 ≤ e := by omega
    set s : ℝ := (2 : ℝ) ^ e
    have hs4 : (4 : ℝ) ≤ s := by
      have hnat : 4 ≤ 2 ^ e :=
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ e := Nat.pow_le_pow_right (by omega) hge2
      dsimp only [s]
      exact_mod_cast hnat
    set D : ℝ := (4 * s + 1) ^ 2 - 4 * (4 : ℝ) ^ 2 * s
    have h4s13_nn : 0 ≤ 4 * s - 13 := by linarith
    have hsq_lt : (4 * s - 13) ^ 2 < D := by
      have hid : D - (4 * s - 13) ^ 2 = 48 * s - 168 := by dsimp only [D]; ring
      linarith
    have hlt_sqrt : 4 * s - 13 < Real.sqrt D := (Real.lt_sqrt h4s13_nn).mpr hsq_lt
    linarith

private lemma stdF3_ne_zero (i : Fin 3) : (Pi.single i (1 : ZMod 3) : Fin 3 → ZMod 3) ≠ 0 := by
  intro h; have hi := congrFun h i; simp at hi

private def stdF3Point (i : Fin 3) : ℙ (ZMod 3) (Fin 3 → ZMod 3) :=
  mk (ZMod 3) (Pi.single i 1) (stdF3_ne_zero i)

private lemma stdF3Point_ne_of_ne {i j : Fin 3} (hij : i ≠ j) :
    stdF3Point i ≠ stdF3Point j := by
  intro heq
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff' (ZMod 3) _ _ _ _).mp heq
  have hi := congrFun hc i
  simp [Pi.single_eq_of_ne hij] at hi

/-- **Odd-characteristic modulo-`3` witness and sharpness of `Nat.card K + 1 < B.ncard`**: in
`ℙ (ZMod 3) (Fin 3 → ZMod 3)` (`PG(2, 3)`), a projective line `B = (L₁ : Set _)` of cardinality
`4` is a small minimal `2`-blocking set meeting `L₁` in `4 ≡ 1 [MOD 3]` points and a transverse
line `L₂` in `1 ≡ 1 [MOD 3]` point, while violating `Nat.card (ZMod 3) ≤ (s + 2) * (B.ncard - 4)`
for every `s : ℕ`. -/
theorem exists_small_minimal_line_mod_three_witness :
    ∃ (B : Set (ℙ (ZMod 3) (Fin 3 → ZMod 3)))
      (L₁ L₂ : Projectivization.Subspace (ZMod 3) (Fin 3 → ZMod 3)),
      IsMinimalBlockingSet 2 B ∧
      2 * B.ncard < 3 * (Nat.card (ZMod 3) + 1) ∧
      Module.finrank (ZMod 3) L₁.submodule = 2 ∧
      Module.finrank (ZMod 3) L₂.submodule = 2 ∧
      ((L₁ : Set (ℙ (ZMod 3) (Fin 3 → ZMod 3))) ∩ B).ncard = 4 ∧
      ((L₂ : Set (ℙ (ZMod 3) (Fin 3 → ZMod 3))) ∩ B).ncard = 1 ∧
      ∀ s : ℕ, ¬ (Nat.card (ZMod 3) ≤ (s + 2) * (B.ncard - (Nat.card (ZMod 3) + 1))) := by
  have hdim : Module.finrank (ZMod 3) (Fin 3 → ZMod 3) = 3 := Module.finrank_fin_fun (ZMod 3)
  let L₁ := joinLine (stdF3Point 0) (stdF3Point 1)
  let L₂ := joinLine (stdF3Point 0) (stdF3Point 2)
  have hL₁_dim : Module.finrank (ZMod 3) L₁.submodule = 2 :=
    finrank_submodule_joinLine_eq_two_iff.mpr (stdF3Point_ne_of_ne (by decide))
  have hL₂_dim : Module.finrank (ZMod 3) L₂.submodule = 2 :=
    finrank_submodule_joinLine_eq_two_iff.mpr (stdF3Point_ne_of_ne (by decide))
  let B : Set (ℙ (ZMod 3) (Fin 3 → ZMod 3)) := (L₁ : Set (ℙ (ZMod 3) (Fin 3 → ZMod 3)))
  have hB_card : B.ncard = 4 := by
    dsimp only [B]
    rw [ncard_line_eq_card_add_one hL₁_dim, Nat.card_zmod]
  have hB_min : IsMinimalBlockingSet 2 B := by
    refine isMinimalBlockingSet_iff.mpr
      ⟨isBlockingSet_subspace_of_le (by rw [hdim, hL₁_dim]; omega),
        fun p hp ↦ isEssentialPoint_iff.mpr ⟨hp, fun hblk ↦ ?_⟩⟩
    have hbb := bose_burton_card_le (by omega : 1 ≤ 2) (by rw [hdim]; omega) hblk
    rw [hdim, Nat.card_zmod, Set.ncard_sdiff (Set.singleton_subset_iff.mpr hp),
      Set.ncard_singleton, hB_card, show 3 - 2 + 1 = 2 by omega, qSum_succ, qSum_one] at hbb
    omega
  have hp₂_not_L₁ : stdF3Point 2 ∉ L₁ := by
    intro hk
    dsimp only [L₁, stdF3Point] at hk
    rw [← Subspace.mem_submodule_iff _ (stdF3_ne_zero 2), submodule_joinLine, submodule_mk,
      submodule_mk, Submodule.mem_sup] at hk
    obtain ⟨u, hu, v, hv, huv⟩ := hk
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hv
    have h2 := congrFun huv 2
    simp at h2
  have hL₂_inter : (L₂ : Set (ℙ (ZMod 3) (Fin 3 → ZMod 3))) ∩ B = {stdF3Point 0} := by
    ext q
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_singleton_iff, B]
    refine ⟨fun ⟨hq₂, hq₁⟩ ↦ ?_, fun hq ↦ hq ▸ ⟨mem_joinLine_left _ _, mem_joinLine_left _ _⟩⟩
    by_contra hne
    have hle₁ := Subspace.submodule.monotone (joinLine_le_iff.mpr ⟨mem_joinLine_left _ _, hq₁⟩)
    have hle₂ := Subspace.submodule.monotone (joinLine_le_iff.mpr ⟨mem_joinLine_left _ _, hq₂⟩)
    have hjoin_dim : Module.finrank (ZMod 3) (joinLine (stdF3Point 0) q).submodule = 2 :=
      finrank_submodule_joinLine_eq_two_iff.mpr (Ne.symm hne)
    have heq₁ := Submodule.eq_of_le_of_finrank_eq hle₁ (hjoin_dim.trans hL₁_dim.symm)
    have heq₂ := Submodule.eq_of_le_of_finrank_eq hle₂ (hjoin_dim.trans hL₂_dim.symm)
    have hL₁₂ : L₁ = L₂ := Subspace.submodule.injective (heq₁.symm.trans heq₂)
    exact hp₂_not_L₁ (hL₁₂.symm ▸ mem_joinLine_right _ _)
  refine ⟨B, L₁, L₂, hB_min, by rw [hB_card, Nat.card_zmod]; omega, hL₁_dim, hL₂_dim, ?_, ?_, ?_⟩
  · rw [Set.inter_self]; exact hB_card
  · rw [hL₂_inter, Set.ncard_singleton]
  · intro s
    rw [hB_card, Nat.card_zmod]
    omega

end SharpnessWitnesses

end Projectivization
