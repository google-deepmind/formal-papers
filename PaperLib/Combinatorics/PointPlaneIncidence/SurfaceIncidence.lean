module

public import PaperLib.Combinatorics.PointPlaneIncidence.PickBerwald
public import PaperLib.Combinatorics.PointPlaneIncidence.LineHilbert
public import PaperLib.Combinatorics.PointPlaneIncidence.BertiniSlice

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Tactic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Expand
import TauCeti.RingTheory.MvPolynomial.Homogeneous.LinearForm
import TauCeti.RingTheory.MvPolynomial.Homogeneous.PDeriv
import TauCeti.RingTheory.MvPolynomial.Homogeneous.ProjectiveNullstellensatz
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Saturation
import TauCeti.RingTheory.MvPolynomial.LinearSubst

/-!
# Line–Line Incidences on Irreducible Surfaces of Degree `≥ 3`

This module combines the Pick–Berwald / Salmon–Cayley non-vanishing theorems
(`PickBerwald.not_dvd_surfABC_of_irreducible`, `PickBerwald.not_dvd_surfMinors_of_irreducible`)
with `BertiniSlice.card_lines_on_surface_inter_le` and `LineHilbert.card_meets_hilbert_davis_le`
to prove `Projectivization.card_meets_deg_ge_three_le`.
-/

open scoped Finset

namespace Projectivization

/-! ### 5. Degree `≥ 3` line–line incidence bound on irreducible surfaces -/

private lemma eq_C_of_hom_zero {K : Type*} [Field K] {f : MvPolynomial (Fin 4) K}
    (hf : f.IsHomogeneous 0) : f = MvPolynomial.C (f.coeff 0) := by
  apply MvPolynomial.ext
  intro s
  rw [MvPolynomial.coeff_C]
  split_ifs with hs0
  · subst hs0; rfl
  · by_contra hne
    have hdeg := hf hne
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hdeg
    simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg
    apply hs0; ext i
    have hle : s i ≤ ∑ j : Fin 4, s j :=
      Finset.single_le_sum (f := fun j : Fin 4 ↦ s j) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hi : s i = 0 := by omega
    exact hi

private lemma exists_basis_with_right' {K : Type*} [Field K] {L : ProjLine K} {v : Fin 4 → K}
    (hvL : v ∈ L.val) (hv0 : v ≠ 0) :
    ∃ (u : Fin 4 → K) (h : LinearIndependent K ![u, v]), L = ProjLine.ofBasis h := by
  obtain ⟨u₀, v₀, h₀, rfl⟩ := L.exists_basis
  obtain ⟨s, t, rfl⟩ := (ProjLine.mem_ofBasis_iff h₀).mp hvL
  have hspan_eq {u : Fin 4 → K} (hu : u ∈ (ProjLine.ofBasis h₀).val)
      (hli : LinearIndependent K ![u, s • u₀ + t • v₀]) :
      ProjLine.ofBasis h₀ = ProjLine.ofBasis hli := by
    apply Subtype.ext
    have hle : (ProjLine.ofBasis hli).val ≤ (ProjLine.ofBasis h₀).val := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact hu
      · exact (ProjLine.mem_ofBasis_iff h₀).mpr ⟨s, t, rfl⟩
    exact (Submodule.eq_of_le_of_finrank_eq hle
      (by rw [(ProjLine.ofBasis hli).property, (ProjLine.ofBasis h₀).property])).symm
  by_cases hs : s = 0
  · subst hs
    have ht0 : t ≠ 0 := fun ht ↦ hv0 (by simp [ht])
    have hli : LinearIndependent K ![u₀, (0 : K) • u₀ + t • v₀] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hsum : c 0 • u₀ + (c 1 * t) • v₀ = 0 := by
        simpa [Fin.sum_univ_two, smul_smul] using hc
      have h01 := Fintype.linearIndependent_iff.mp h₀ ![c 0, c 1 * t]
        (by simpa [Fin.sum_univ_two] using hsum)
      intro i; fin_cases i
      · exact h01 0
      · exact (mul_eq_zero.mp (h01 1)).resolve_right ht0
    exact ⟨u₀, hli, hspan_eq (ProjLine.mem_ofBasis_left h₀) hli⟩
  · have hli : LinearIndependent K ![v₀, s • u₀ + t • v₀] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hsum : (c 1 * s) • u₀ + (c 0 + c 1 * t) • v₀ = 0 := by
        have h1 : c 0 • v₀ + c 1 • (s • u₀ + t • v₀) = 0 := by
          simpa [Fin.sum_univ_two] using hc
        rw [smul_add, smul_smul, smul_smul] at h1
        have h2 : (c 1 * s) • u₀ + (c 0 • v₀ + (c 1 * t) • v₀) = 0 := by
          rw [← h1]; abel
        rwa [← add_smul] at h2
      have h01 := Fintype.linearIndependent_iff.mp h₀ ![c 1 * s, c 0 + c 1 * t]
        (by simpa [Fin.sum_univ_two] using hsum)
      have hc1 : c 1 = 0 := (mul_eq_zero.mp (h01 0)).resolve_right hs
      have hc0 : c 0 = 0 := by simpa [hc1] using h01 1
      intro i; fin_cases i
      · exact hc0
      · exact hc1
    exact ⟨v₀, hli, hspan_eq (ProjLine.mem_ofBasis_right h₀) hli⟩

/-- If a homogeneous polynomial `f` of degree `D` does not vanish on a line `L`, yet vanishes at
every nonzero intersection point of `L` with a line `M ∈ ℬ` from a pairwise-skew family `ℬ`, then
`L` meets at most `D` lines in `ℬ`. -/
private theorem card_meets_of_not_vanishesOnLine_at_inter_le {K : Type*} [Field K] {D : ℕ}
    {f : MvPolynomial (Fin 4) K} (hf : f.IsHomogeneous D)
    {L : ProjLine K} (hL : ¬ VanishesOnLine f L)
    (ℬ : Finset (ProjLine K))
    (hℬ_skew : ∀ M₁ ∈ ℬ, ∀ M₂ ∈ ℬ, M₁ ≠ M₂ → ¬ M₁.Meets M₂)
    (h_inter : ∀ M ∈ ℬ, ∀ w ∈ L.val, w ∈ M.val → w ≠ 0 → MvPolynomial.eval w f = 0)
    [DecidablePred fun M : ProjLine K ↦ L.Meets M] :
    #{M ∈ ℬ | L.Meets M} ≤ D := by
  classical
  have hex_ne : ∃ v ∈ L.val, MvPolynomial.eval v f ≠ 0 := by
    by_contra hall; push Not at hall; exact hL (vanishesOnLine_iff.mpr hall)
  obtain ⟨v, hvL, hv_ne⟩ := hex_ne
  rcases Nat.eq_zero_or_pos D with rfl | hDpos
  · have hfc : f = MvPolynomial.C (f.coeff 0) := eq_C_of_hom_zero hf
    have hc0 : f.coeff 0 ≠ 0 := by rw [hfc] at hv_ne; simpa using hv_ne
    have hempty : {M ∈ ℬ | L.Meets M} = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro M hM
      rw [Finset.mem_filter] at hM
      obtain ⟨w, hw0, hwL, hwM⟩ := ProjLine.meets_iff_exists_ne_zero.mp hM.2
      have h0 := h_inter M hM.1 w hwL hwM hw0
      rw [hfc] at h0
      exact hc0 (by simpa using h0)
    simp [hempty]
  have hv0 : v ≠ 0 := fun h0 ↦ by
    subst h0
    have := hf.eval_smul (0 : K) (0 : Fin 4 → K)
    rw [zero_smul, zero_pow hDpos.ne', zero_mul] at this
    exact hv_ne this
  obtain ⟨u, hli, rfl⟩ := exists_basis_with_right' hvL hv0
  let p : Polynomial K := linePoly u v f
  have hp_ne : p ≠ 0 := fun hp0 ↦ hv_ne <| by
    have htop := coeff_linePoly_top hf u v
    change p.coeff D = _ at htop
    rw [← htop, hp0, Polynomial.coeff_zero]
  have hroot_exists : ∀ M ∈ {M ∈ ℬ | (ProjLine.ofBasis hli).Meets M},
      ∃ t : K, u + t • v ∈ M.val ∧ p.IsRoot t := by
    intro M hM
    rw [Finset.mem_filter] at hM
    obtain ⟨w, hw0, hwL, hwM⟩ := ProjLine.meets_iff_exists_ne_zero.mp hM.2
    obtain ⟨s, t, rfl⟩ := (ProjLine.mem_ofBasis_iff hli).mp hwL
    have hs0 : s ≠ 0 := by
      rintro rfl
      have ht0 : t ≠ 0 := fun ht ↦ hw0 (by simp [ht])
      have hvM : v ∈ M.val := by
        have h1 : t • v ∈ M.val := by simpa using hwM
        simpa [inv_smul_smul₀ ht0] using M.val.smul_mem t⁻¹ h1
      exact hv_ne (h_inter M hM.1 v hvL hvM hv0)
    have h1 : s⁻¹ • (s • u + t • v) = u + (s⁻¹ * t) • v := by
      rw [smul_add, inv_smul_smul₀ hs0, smul_smul]
    have hmemM : u + (s⁻¹ * t) • v ∈ M.val := h1 ▸ M.val.smul_mem s⁻¹ hwM
    have hmemL : u + (s⁻¹ * t) • v ∈ (ProjLine.ofBasis hli).val :=
      (ProjLine.mem_ofBasis_iff hli).mpr ⟨1, s⁻¹ * t, by simp⟩
    have hne0 : u + (s⁻¹ * t) • v ≠ 0 := by
      intro h0
      have := Fintype.linearIndependent_iff.mp hli ![1, s⁻¹ * t]
        (by simpa [Fin.sum_univ_two] using h0) 0
      exact one_ne_zero this
    refine ⟨s⁻¹ * t, hmemM, ?_⟩
    rw [Polynomial.IsRoot.def, eval_linePoly]
    exact h_inter M hM.1 _ hmemL hmemM hne0
  let S := {M ∈ ℬ | (ProjLine.ofBasis hli).Meets M}
  choose tVal htMem htRoot using fun (M : S) ↦ hroot_exists M.val M.property
  have hinj : Function.Injective tVal := fun M₁ M₂ hEq ↦ by
    apply Subtype.ext
    by_contra hne
    have hmeet : M₁.val.Meets M₂.val := by
      refine ProjLine.meets_iff_exists_ne_zero.mpr ⟨u + tVal M₁ • v, ?_, htMem M₁, hEq ▸ htMem M₂⟩
      intro h0
      have := Fintype.linearIndependent_iff.mp hli ![1, tVal M₁]
        (by simpa [Fin.sum_univ_two] using h0) 0
      exact one_ne_zero this
    exact hℬ_skew M₁.val (Finset.mem_filter.mp M₁.property).1 M₂.val
        (Finset.mem_filter.mp M₂.property).1 hne hmeet
  have hmem_roots : ∀ M : S, tVal M ∈ p.roots.toFinset := fun M ↦
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp_ne).mpr (htRoot M))
  have hcard1 : Fintype.card S ≤ p.roots.toFinset.card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_le_of_injective (fun M ↦ ⟨tVal M, hmem_roots M⟩)
      (fun M₁ M₂ h ↦ hinj (congrArg Subtype.val h))
  calc #{M ∈ ℬ | (ProjLine.ofBasis hli).Meets M}
      = Fintype.card S := (Fintype.card_coe S).symm
    _ ≤ p.roots.toFinset.card := hcard1
    _ ≤ p.roots.card := Multiset.toFinset_card_le p.roots
    _ ≤ p.natDegree := Polynomial.card_roots' p
    _ ≤ D := natDegree_linePoly_le hf u v

private theorem card_meets_deg_ge_three_of_pderiv2 {K : Type*} [Field K] [IsAlgClosed K]
    {p : ℕ} [CharP K p] {e : ℕ} (he : 3 ≤ e) (hchar : p = 0 ∨ 10 * e < p)
    {g : MvPolynomial (Fin 4) K} (hg_hom : g.IsHomogeneous e) (hg_irr : Irreducible g)
    (hp2 : MvPolynomial.pderiv 2 g ≠ 0)
    (𝒜 ℬ : Finset (ProjLine K))
    (h𝒜_skew : ∀ L₁ ∈ 𝒜, ∀ L₂ ∈ 𝒜, L₁ ≠ L₂ → ¬ L₁.Meets L₂)
    (hℬ_skew : ∀ M₁ ∈ ℬ, ∀ M₂ ∈ ℬ, M₁ ≠ M₂ → ¬ M₁.Meets M₂)
    (h𝒜_sub : ∀ L ∈ 𝒜, VanishesOnLine g L)
    (hℬ_sub : ∀ M ∈ ℬ, VanishesOnLine g M)
    [DecidablePred fun x : ProjLine K × ProjLine K ↦ x.1.Meets x.2] :
    #((𝒜 ×ˢ ℬ).filter fun x ↦ x.1.Meets x.2) ≤ 400 * (e * (#𝒜 + #ℬ) + e ^ 3) := by
  classical
  have he2 : 2 ≤ e := by omega
  have hex_h : ∃ (d_h : ℕ) (h : MvPolynomial (Fin 4) K),
      d_h ≤ 10 * e - 14 ∧ h.IsHomogeneous d_h ∧ ¬ g ∣ h ∧
      ∀ L₁ L₂ : ProjLine K, L₁ ≠ L₂ → VanishesOnLine g L₁ → VanishesOnLine g L₂ →
        ∀ v : Fin 4 → K, v ∈ L₁.val → v ∈ L₂.val → v 3 ≠ 0 →
          MvPolynomial.eval v (MvPolynomial.pderiv 2 g) ≠ 0 → MvPolynomial.eval v h = 0 := by
    by_cases hdisc : g ∣ surfDisc g
    · have hnotAll : ¬ (g ∣ surfA g ∧ g ∣ surfB g ∧ g ∣ surfC g) :=
        fun hABC ↦ not_dvd_surfABC_of_irreducible he2 (hchar.imp id fun h ↦ by omega)
          hg_hom hg_irr hp2 hABC
      have hvan_all : ∀ L₁ L₂ : ProjLine K, L₁ ≠ L₂ → VanishesOnLine g L₁ → VanishesOnLine g L₂ →
          ∀ v : Fin 4 → K, v ∈ L₁.val → v ∈ L₂.val → v 3 ≠ 0 →
            MvPolynomial.eval v (MvPolynomial.pderiv 2 g) ≠ 0 →
            MvPolynomial.eval v (surfA g) = 0 ∧ MvPolynomial.eval v (surfB g) = 0 ∧
              MvPolynomial.eval v (surfC g) = 0 := by
        intro L₁ L₂ hne hL₁ hL₂ v hv1 hv2 hv3 hgp2
        have hdv : MvPolynomial.eval v (surfDisc g) = 0 := by
          obtain ⟨q, hq⟩ := hdisc
          rw [hq, map_mul, vanishesOnLine_iff.mp hL₁ v hv1, zero_mul]
        exact surfABC_eval_zero_of_meets_of_disc_zero hg_hom hne hL₁ hL₂ hv1 hv2 hv3 hgp2 hdv
      by_cases hA : g ∣ surfA g
      · by_cases hB : g ∣ surfB g
        · have hC : ¬ g ∣ surfC g := fun hC ↦ hnotAll ⟨hA, hB, hC⟩
          exact ⟨3 * e - 4, surfC g, by omega, isHomogeneous_surfC he2 hg_hom, hC,
            fun L₁ L₂ hne hL₁ hL₂ v hv1 hv2 hv3 hgp2 ↦
              (hvan_all L₁ L₂ hne hL₁ hL₂ v hv1 hv2 hv3 hgp2).2.2⟩
        · exact ⟨3 * e - 4, surfB g, by omega, isHomogeneous_surfB he2 hg_hom, hB,
            fun L₁ L₂ hne hL₁ hL₂ v hv1 hv2 hv3 hgp2 ↦
              (hvan_all L₁ L₂ hne hL₁ hL₂ v hv1 hv2 hv3 hgp2).2.1⟩
      · exact ⟨3 * e - 4, surfA g, by omega, isHomogeneous_surfA he2 hg_hom, hA,
          fun L₁ L₂ hne hL₁ hL₂ v hv1 hv2 hv3 hgp2 ↦
            (hvan_all L₁ L₂ hne hL₁ hL₂ v hv1 hv2 hv3 hgp2).1⟩
    · have hnotAll : ¬ (g ∣ surfMinor0 g ∧ g ∣ surfMinor1 g ∧
          g ∣ surfMinor2 g ∧ g ∣ surfMinor3 g) :=
        fun hM ↦ not_dvd_surfMinors_of_irreducible he hchar hg_hom hg_irr hp2 hdisc hM
      by_cases h0 : g ∣ surfMinor0 g
      · by_cases h1 : g ∣ surfMinor1 g
        · by_cases h2 : g ∣ surfMinor2 g
          · have h3 : ¬ g ∣ surfMinor3 g := fun h3 ↦ hnotAll ⟨h0, h1, h2, h3⟩
            exact ⟨10 * e - 14, surfMinor3 g, le_rfl, isHomogeneous_surfMinor3 he hg_hom, h3,
              fun L₁ L₂ hne hL₁ hL₂ v hv1 hv2 hv3 hgp2 ↦
                (surfMinors_eval_zero_of_meets hg_hom hne hL₁ hL₂ hv1 hv2 hv3 hgp2).2.2.2⟩
          · exact ⟨10 * e - 14, surfMinor2 g, le_rfl, isHomogeneous_surfMinor2 he hg_hom, h2,
              fun L₁ L₂ hne hL₁ hL₂ v hv1 hv2 hv3 hgp2 ↦
                (surfMinors_eval_zero_of_meets hg_hom hne hL₁ hL₂ hv1 hv2 hv3 hgp2).2.2.1⟩
        · exact ⟨10 * e - 14, surfMinor1 g, le_rfl, isHomogeneous_surfMinor1 he hg_hom, h1,
            fun L₁ L₂ hne hL₁ hL₂ v hv1 hv2 hv3 hgp2 ↦
              (surfMinors_eval_zero_of_meets hg_hom hne hL₁ hL₂ hv1 hv2 hv3 hgp2).2.1⟩
      · exact ⟨10 * e - 14, surfMinor0 g, le_rfl, isHomogeneous_surfMinor0 he hg_hom, h0,
          fun L₁ L₂ hne hL₁ hL₂ v hv1 hv2 hv3 hgp2 ↦
            (surfMinors_eval_zero_of_meets hg_hom hne hL₁ hL₂ hv1 hv2 hv3 hgp2).1⟩
  obtain ⟨d_h, h, hd_h, hh_hom, hndvd_h, hvan_h⟩ := hex_h
  let H : MvPolynomial (Fin 4) K := MvPolynomial.X 3 * MvPolynomial.pderiv 2 g * h
  let d_H : ℕ := e + d_h
  have hH_hom : H.IsHomogeneous d_H := by
    have h1 : (MvPolynomial.X (3 : Fin 4) * MvPolynomial.pderiv 2 g).IsHomogeneous e := by
      have h' := (MvPolynomial.isHomogeneous_X K (3 : Fin 4)).mul
        (isHomogeneous_pderiv_of_hom hg_hom 2)
      rwa [show 1 + (e - 1) = e by omega] at h'
    exact h1.mul hh_hom
  have hd_H_le : d_H ≤ 11 * e := by omega
  have hprime : Prime g := UniqueFactorizationMonoid.irreducible_iff_prime.mp hg_irr
  have hndvd_H : ¬ g ∣ H := by
    intro hd
    rcases hprime.dvd_or_dvd hd with hd1 | hdh
    · rcases hprime.dvd_or_dvd hd1 with hdX3 | hdp2
      · exact not_dvd_of_hom_lt hg_hom (MvPolynomial.isHomogeneous_X K (3 : Fin 4))
          (MvPolynomial.X_ne_zero 3) (by omega) hdX3
      · exact not_dvd_of_hom_lt hg_hom (isHomogeneous_pderiv_of_hom hg_hom 2) hp2 (by omega) hdp2
    · exact hndvd_h hdh
  have hH_inter : ∀ L₁ L₂ : ProjLine K, L₁ ≠ L₂ → VanishesOnLine g L₁ → VanishesOnLine g L₂ →
      ∀ v : Fin 4 → K, v ∈ L₁.val → v ∈ L₂.val → MvPolynomial.eval v H = 0 := by
    intro L₁ L₂ hne hL₁ hL₂ v hv1 hv2
    simp only [H, map_mul, MvPolynomial.eval_X]
    by_cases hv3 : v 3 = 0
    · simp [hv3]
    · by_cases hgp2 : MvPolynomial.eval v (MvPolynomial.pderiv 2 g) = 0
      · simp [hgp2]
      · rw [hvan_h L₁ L₂ hne hL₁ hL₂ v hv1 hv2 hv3 hgp2, mul_zero]
  let 𝒜_bad := 𝒜.filter (fun L ↦ VanishesOnLine H L)
  let 𝒜_good := 𝒜.filter (fun L ↦ ¬ VanishesOnLine H L)
  let ℬ_bad := ℬ.filter (fun M ↦ VanishesOnLine H M)
  let ℬ_good := ℬ.filter (fun M ↦ ¬ VanishesOnLine H M)
  let I_all := (𝒜 ×ˢ ℬ).filter (fun x ↦ x.1.Meets x.2)
  let I_eq := (𝒜 ×ˢ ℬ).filter (fun x ↦ x.1.Meets x.2 ∧ x.1 = x.2)
  let I_goodA := (𝒜_good ×ˢ ℬ).filter (fun x ↦ x.1.Meets x.2 ∧ x.1 ≠ x.2)
  let I_goodB := (𝒜_bad ×ˢ ℬ_good).filter (fun x ↦ x.1.Meets x.2 ∧ x.1 ≠ x.2)
  let I_bad := (𝒜_bad ×ˢ ℬ_bad).filter (fun x ↦ x.1.Meets x.2)
  have hcover : I_all ⊆ I_eq ∪ I_goodA ∪ I_goodB ∪ I_bad := by
    intro ⟨L, M⟩ hx
    simp only [I_all, Finset.mem_filter, Finset.mem_product] at hx
    rcases hx with ⟨⟨hL, hM⟩, hmeet⟩
    by_cases heq : L = M
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hL, hM⟩, hmeet, heq⟩)))
    · by_cases hHL : VanishesOnLine H L
      · by_cases hHM : VanishesOnLine H M
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hL, hHL⟩,
              Finset.mem_filter.mpr ⟨hM, hHM⟩⟩, hmeet⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hL, hHL⟩,
              Finset.mem_filter.mpr ⟨hM, hHM⟩⟩, hmeet, heq⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hL, hHL⟩, hM⟩,
            hmeet, heq⟩)))
  have hcard_eq : #I_eq ≤ #𝒜 := by
    have hinj : Set.InjOn Prod.fst (I_eq : Set (ProjLine K × ProjLine K)) := by
      intro x hx y hy hfst
      simp only [Finset.mem_coe, I_eq, Finset.mem_filter] at hx hy
      exact Prod.ext hfst (hx.2.2.symm.trans (hfst.trans hy.2.2))
    have hsub : I_eq.image Prod.fst ⊆ 𝒜 := by
      intro L hL
      obtain ⟨⟨L', M'⟩, hx, rfl⟩ := Finset.mem_image.mp hL
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card hsub
  have hcard_goodA : #I_goodA ≤ d_H * #𝒜 := by
    have hsum : #I_goodA = ∑ L ∈ 𝒜_good, #{M ∈ ℬ.erase L | L.Meets M} := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun L _ ↦ ?_
      have hfilt : {M ∈ ℬ.erase L | L.Meets M} = {M ∈ ℬ | L.Meets M ∧ L ≠ M} := by
        ext M; simp only [Finset.mem_filter, Finset.mem_erase, ne_comm]; tauto
      rw [hfilt, Finset.card_eq_sum_ones, Finset.sum_filter]
      exact Finset.sum_congr rfl fun M _ ↦ by dsimp only; split_ifs <;> rfl
    rw [hsum]
    calc ∑ L ∈ 𝒜_good, #{M ∈ ℬ.erase L | L.Meets M}
        ≤ ∑ _L ∈ 𝒜_good, d_H := by
          refine Finset.sum_le_sum fun L hL ↦ ?_
          rw [Finset.mem_filter] at hL
          exact card_meets_of_not_vanishesOnLine_at_inter_le hH_hom hL.2 (ℬ.erase L)
            (fun M₁ hM₁ M₂ hM₂ ↦
              hℬ_skew M₁ (Finset.mem_of_mem_erase hM₁) M₂ (Finset.mem_of_mem_erase hM₂))
            (fun M hM w hwL hwM _ ↦
              hH_inter L M (Ne.symm (Finset.ne_of_mem_erase hM)) (h𝒜_sub L hL.1)
                (hℬ_sub M (Finset.mem_of_mem_erase hM)) w hwL hwM)
      _ = #𝒜_good * d_H := by simp
      _ ≤ #𝒜 * d_H := Nat.mul_le_mul_right d_H (Finset.card_filter_le _ _)
      _ = d_H * #𝒜 := Nat.mul_comm _ _
  have hcard_goodB : #I_goodB ≤ d_H * #ℬ := by
    have hsum : #I_goodB = ∑ M ∈ ℬ_good, #{L ∈ 𝒜_bad.erase M | M.Meets L} := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun M _ ↦ ?_
      have hfilt : {L ∈ 𝒜_bad.erase M | M.Meets L} = {L ∈ 𝒜_bad | L.Meets M ∧ L ≠ M} := by
        ext L
        simp only [Finset.mem_filter, Finset.mem_erase, ProjLine.meets_iff_exists_ne_zero]
        tauto
      rw [hfilt, Finset.card_eq_sum_ones]
      conv_rhs => rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun L _ ↦ by dsimp only; split_ifs <;> rfl
    rw [hsum]
    calc ∑ M ∈ ℬ_good, #{L ∈ 𝒜_bad.erase M | M.Meets L}
        ≤ ∑ _M ∈ ℬ_good, d_H := by
          refine Finset.sum_le_sum fun M hM ↦ ?_
          rw [Finset.mem_filter] at hM
          exact card_meets_of_not_vanishesOnLine_at_inter_le hH_hom hM.2 (𝒜_bad.erase M)
            (fun L₁ hL₁ L₂ hL₂ ↦
              h𝒜_skew L₁ (Finset.mem_filter.mp (Finset.mem_of_mem_erase hL₁)).1
                L₂ (Finset.mem_filter.mp (Finset.mem_of_mem_erase hL₂)).1)
            (fun L hL w hwM hwL _ ↦
              hH_inter M L (Ne.symm (Finset.ne_of_mem_erase hL)) (hℬ_sub M hM.1)
                (h𝒜_sub L (Finset.mem_filter.mp (Finset.mem_of_mem_erase hL)).1) w hwM hwL)
      _ = #ℬ_good * d_H := by simp
      _ ≤ #ℬ * d_H := Nat.mul_le_mul_right d_H (Finset.card_filter_le _ _)
      _ = d_H * #ℬ := Nat.mul_comm _ _
  have hA_bad_le : #𝒜_bad ≤ e * d_H :=
    card_lines_on_surface_inter_le (by omega) (hchar.imp id fun h ↦ by omega)
      hg_hom hg_irr hH_hom hndvd_H 𝒜_bad
      (fun L hL ↦ ⟨h𝒜_sub L (Finset.mem_filter.mp hL).1, (Finset.mem_filter.mp hL).2⟩)
  have hB_bad_le : #ℬ_bad ≤ e * d_H :=
    card_lines_on_surface_inter_le (by omega) (hchar.imp id fun h ↦ by omega)
      hg_hom hg_irr hH_hom hndvd_H ℬ_bad
      (fun M hM ↦ ⟨hℬ_sub M (Finset.mem_filter.mp hM).1, (Finset.mem_filter.mp hM).2⟩)
  have hcard_bad : #I_bad ≤ 339 * e ^ 3 := by
    have hhd := card_meets_hilbert_davis_le (by omega) (hchar.imp id fun h ↦ by omega)
      hg_hom hg_irr 𝒜_bad ℬ_bad
      (fun L₁ hL₁ L₂ hL₂ ↦
        h𝒜_skew L₁ (Finset.mem_filter.mp hL₁).1 L₂ (Finset.mem_filter.mp hL₂).1)
      (fun M₁ hM₁ M₂ hM₂ ↦
        hℬ_skew M₁ (Finset.mem_filter.mp hM₁).1 M₂ (Finset.mem_filter.mp hM₂).1)
      (fun L hL ↦ h𝒜_sub L (Finset.mem_filter.mp hL).1)
      (fun M hM ↦ hℬ_sub M (Finset.mem_filter.mp hM).1)
    have hsum_bad : #𝒜_bad + #ℬ_bad ≤ 22 * e ^ 2 := by
      have h1 : #𝒜_bad ≤ 11 * e ^ 2 := hA_bad_le.trans (by nlinarith)
      have h2 : #ℬ_bad ≤ 11 * e ^ 2 := hB_bad_le.trans (by nlinarith)
      omega
    have hmul : 2 * e * #I_bad ≤ 2 * e * (339 * e ^ 3) := by
      have hsq : (#𝒜_bad + #ℬ_bad) ^ 2 ≤ (22 * e ^ 2) ^ 2 := Nat.pow_le_pow_left hsum_bad 2
      have hlin : 8 * e ^ 2 * (#𝒜_bad + #ℬ_bad) ≤ 8 * e ^ 2 * (22 * e ^ 2) :=
        Nat.mul_le_mul_left _ hsum_bad
      calc 2 * e * #I_bad
          ≤ (#𝒜_bad + #ℬ_bad) ^ 2 + 8 * e ^ 2 * (#𝒜_bad + #ℬ_bad) + 18 * e ^ 4 := hhd
        _ ≤ (22 * e ^ 2) ^ 2 + 8 * e ^ 2 * (22 * e ^ 2) + 18 * e ^ 4 := by omega
        _ = 2 * e * (339 * e ^ 3) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by omega : 0 < 2 * e)
  have htotal : #I_all ≤ #I_eq + #I_goodA + #I_goodB + #I_bad := by
    calc #I_all ≤ #(I_eq ∪ I_goodA ∪ I_goodB ∪ I_bad) := Finset.card_le_card hcover
      _ ≤ #(I_eq ∪ I_goodA ∪ I_goodB) + #I_bad := Finset.card_union_le _ _
      _ ≤ #(I_eq ∪ I_goodA) + #I_goodB + #I_bad := by
        linarith [Finset.card_union_le (I_eq ∪ I_goodA) I_goodB]
      _ ≤ #I_eq + #I_goodA + #I_goodB + #I_bad := by linarith [Finset.card_union_le I_eq I_goodA]
  have hI_eq_le : #I_eq ≤ e * #𝒜 := hcard_eq.trans (Nat.le_mul_of_pos_left _ (by omega))
  have hI_gA_le : #I_goodA ≤ 11 * e * #𝒜 := hcard_goodA.trans (Nat.mul_le_mul_right _ hd_H_le)
  have hI_gB_le : #I_goodB ≤ 11 * e * #ℬ := hcard_goodB.trans (Nat.mul_le_mul_right _ hd_H_le)
  have hfin : #I_all ≤ 400 * (e * (#𝒜 + #ℬ) + e ^ 3) := by
    nlinarith [htotal, hI_eq_le, hI_gA_le, hI_gB_le, hcard_bad]
  exact hfin

/-- **Degree `≥ 3` line–line incidence bound on irreducible surfaces**: if `V(g) ⊂ ℙ³(K)` is an
irreducible homogeneous surface of degree `e ≥ 3` over an algebraically closed field `K` of
characteristic `p` with `p = 0 ∨ 10 * e < p`, then any two pairwise-skew finite families of lines
`𝒜, ℬ` contained in `V(g)` satisfy
`#((𝒜 ×ˢ ℬ).filter (fun x ↦ x.1.Meets x.2)) ≤ 400 * (e * (#𝒜 + #ℬ) + e ^ 3)`. -/
public theorem card_meets_deg_ge_three_le {K : Type*} [Field K] [IsAlgClosed K]
    {p : ℕ} [CharP K p] {e : ℕ} (he : 3 ≤ e) (hchar : p = 0 ∨ 10 * e < p)
    {g : MvPolynomial (Fin 4) K} (hg_hom : g.IsHomogeneous e) (hg_irr : Irreducible g)
    (𝒜 ℬ : Finset (ProjLine K))
    (h𝒜_skew : ∀ L₁ ∈ 𝒜, ∀ L₂ ∈ 𝒜, L₁ ≠ L₂ → ¬ L₁.Meets L₂)
    (hℬ_skew : ∀ M₁ ∈ ℬ, ∀ M₂ ∈ ℬ, M₁ ≠ M₂ → ¬ M₁.Meets M₂)
    (h𝒜_sub : ∀ L ∈ 𝒜, VanishesOnLine g L)
    (hℬ_sub : ∀ M ∈ ℬ, VanishesOnLine g M)
    [DecidablePred fun x : ProjLine K × ProjLine K ↦ x.1.Meets x.2] :
    #((𝒜 ×ˢ ℬ).filter fun x ↦ x.1.Meets x.2) ≤ 400 * (e * (#𝒜 + #ℬ) + e ^ 3) := by
  classical
  obtain ⟨i₀, hi₀⟩ := exists_pderiv_ne_zero (by omega) (hchar.imp id fun h ↦ by omega)
    hg_hom hg_irr.ne_zero
  let σ : Equiv.Perm (Fin 4) := Equiv.swap i₀ 2
  let eσ : (Fin 4 → K) ≃ₗ[K] (Fin 4 → K) := LinearEquiv.funCongrLeft K K σ
  let T : Matrix (Fin 4) (Fin 4) K := LinearMap.toMatrix' eσ.symm.toLinearMap
  have hT_unit : IsUnit T.det := by
    have hmul : T * LinearMap.toMatrix' eσ.toLinearMap = 1 := by
      rw [← LinearMap.toMatrix'_comp]
      have : eσ.symm.toLinearMap.comp eσ.toLinearMap = LinearMap.id := by
        ext v j; simp [eσ]
      rw [this, LinearMap.toMatrix'_id]
    have hdet := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    exact isUnit_iff_exists_inv.mpr ⟨_, hdet⟩
  let g' := MvPolynomial.linearSubst T g
  have hg'_eq_rename : g' = MvPolynomial.rename σ g := by
    have hh : (MvPolynomial.linearSubst T).toRingHom = (MvPolynomial.rename σ).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp
      · intro i
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X]
        rw [MvPolynomial.linearSubst_X]
        have hcol : ∀ j : Fin 4, T i j = if j = σ i then 1 else 0 := fun j ↦ by
          have hv := congrFun (LinearMap.toMatrix'_mulVec eσ.symm.toLinearMap (Pi.single j 1)) i
          simp only [Matrix.mulVec, dotProduct] at hv
          rw [Finset.sum_eq_single j] at hv
          · simp only [Pi.single_eq_same, mul_one] at hv
            change LinearMap.toMatrix' eσ.symm.toLinearMap i j = _
            rw [hv]
            have hσ : σ.symm = σ := Equiv.symm_swap i₀ 2
            change (Pi.single (M := fun _ : Fin 4 ↦ K) j 1) (σ.symm i) = _
            rw [hσ, Pi.single_apply]
            simp only [eq_comm]
          · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
          · intro h; exact (h (Finset.mem_univ j)).elim
        rw [Finset.sum_eq_single (σ i)]
        · simp [hcol (σ i)]
        · intro j _ hj; simp [hcol j, hj]
        · intro h; exact (h (Finset.mem_univ (σ i))).elim
    exact RingHom.congr_fun hh g
  have hp2' : MvPolynomial.pderiv 2 g' ≠ 0 := by
    rw [hg'_eq_rename]
    have hcomm : ∀ q : MvPolynomial (Fin 4) K,
        MvPolynomial.pderiv (2 : Fin 4) (MvPolynomial.rename σ q) =
          MvPolynomial.rename σ (MvPolynomial.pderiv i₀ q) := fun q ↦ by
      induction q using MvPolynomial.induction_on with
      | C a => simp
      | add p₁ p₂ hp₁ hp₂ => simp [map_add, hp₁, hp₂]
      | mul_X p₁ j hp₁ =>
        simp only [map_mul, MvPolynomial.rename_X, Derivation.leibniz, hp₁,
          MvPolynomial.pderiv_X, smul_eq_mul, map_add]
        by_cases hj : i₀ = j
        · subst hj
          have hσ2 : σ i₀ = 2 := Equiv.swap_apply_left i₀ 2
          simp [hσ2]
        · have hσne : (2 : Fin 4) ≠ σ j := fun h ↦ hj (by
            have h' := congrArg σ h
            have h2 : σ 2 = i₀ := Equiv.swap_apply_right i₀ 2
            simpa [h2, σ] using h')
          simp [hj, hσne]
    rw [hcomm g]
    intro h0
    apply hi₀
    have hinv := congrArg (MvPolynomial.rename σ.symm) h0
    rw [MvPolynomial.rename_rename, show σ.symm ∘ σ = id from funext σ.symm_apply_apply,
      MvPolynomial.rename_id, map_zero] at hinv
    exact hinv
  let 𝒜' := 𝒜.image (ProjLine.mapEquiv eσ)
  let ℬ' := ℬ.image (ProjLine.mapEquiv eσ)
  have h𝒜'_card : #𝒜' = #𝒜 := Finset.card_image_of_injective _ (ProjLine.mapEquiv_injective eσ)
  have hℬ'_card : #ℬ' = #ℬ := Finset.card_image_of_injective _ (ProjLine.mapEquiv_injective eσ)
  have hinc_eq : #((𝒜 ×ˢ ℬ).filter fun x ↦ x.1.Meets x.2) =
      #((𝒜' ×ˢ ℬ').filter fun x ↦ x.1.Meets x.2) := by
    let φ : ProjLine K × ProjLine K → ProjLine K × ProjLine K :=
      fun x ↦ (x.1.mapEquiv eσ, x.2.mapEquiv eσ)
    have hφ_inj : Function.Injective φ := fun x y h ↦
      Prod.ext (ProjLine.mapEquiv_injective eσ (congrArg Prod.fst h))
        (ProjLine.mapEquiv_injective eσ (congrArg Prod.snd h))
    have himg : ((𝒜 ×ˢ ℬ).filter fun x ↦ x.1.Meets x.2).image φ =
        (𝒜' ×ˢ ℬ').filter fun x ↦ x.1.Meets x.2 := by
      ext ⟨L', M'⟩
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, 𝒜', ℬ', φ, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨L, M⟩, ⟨⟨hL, hM⟩, hmeet⟩, rfl, rfl⟩
        exact ⟨⟨⟨L, hL, rfl⟩, ⟨M, hM, rfl⟩⟩, (ProjLine.meets_mapEquiv_iff eσ L M).mpr hmeet⟩
      · rintro ⟨⟨⟨L, hL, rfl⟩, ⟨M, hM, rfl⟩⟩, hmeet⟩
        exact ⟨⟨L, M⟩, ⟨⟨hL, hM⟩, (ProjLine.meets_mapEquiv_iff eσ L M).mp hmeet⟩, rfl, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ hφ_inj]
  rw [hinc_eq, ← h𝒜'_card, ← hℬ'_card]
  refine card_meets_deg_ge_three_of_pderiv2 he hchar
    (hg_hom.linearSubst T) (linearSubst_irreducible hT_unit hg_irr)
    hp2' 𝒜' ℬ' ?_ ?_ ?_ ?_
  · intro L₁' hL₁' L₂' hL₂' hne
    obtain ⟨L₁, hL₁, rfl⟩ := Finset.mem_image.mp hL₁'
    obtain ⟨L₂, hL₂, rfl⟩ := Finset.mem_image.mp hL₂'
    rw [ProjLine.meets_mapEquiv_iff]
    exact h𝒜_skew L₁ hL₁ L₂ hL₂ (fun h ↦ hne (congrArg _ h))
  · intro M₁' hM₁' M₂' hM₂' hne
    obtain ⟨M₁, hM₁, rfl⟩ := Finset.mem_image.mp hM₁'
    obtain ⟨M₂, hM₂, rfl⟩ := Finset.mem_image.mp hM₂'
    rw [ProjLine.meets_mapEquiv_iff]
    exact hℬ_skew M₁ hM₁ M₂ hM₂ (fun h ↦ hne (congrArg _ h))
  · intro L' hL'
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hL'
    exact (vanishesOnLine_linearSubst_symm_iff eσ g L).mpr (h𝒜_sub L hL)
  · intro M' hM'
    obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hM'
    exact (vanishesOnLine_linearSubst_symm_iff eσ g M).mpr (hℬ_sub M hM)

end Projectivization
