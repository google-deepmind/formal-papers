/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.PointPlaneIncidence.LineSurface
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import PaperLib.AlgebraicGeometry.LangWeilHypersurface.PlaneIntersection
import PaperLib.Combinatorics.PointPlaneIncidence.BertiniSlice
import PaperLib.Combinatorics.PointPlaneIncidence.HilbertDavis
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Hilbert Function Bound for Skew Line Families on an Irreducible Surface

This module proves the Hilbert-function and Davis's-lemma incidence bound
`Projectivization.card_meets_hilbert_davis_le` for two pairwise skew finite families `𝒜, ℬ` of
projective lines lying on an irreducible homogeneous surface `V(g) ⊂ ℙ³(K)` of degree `e ≥ 1`
(with `p = 0 ∨ e < p`):

  `2 * e * #((𝒜 ×ˢ ℬ).filter fun x ↦ x.1.Meets x.2) ≤`
  `  (#𝒜 + #ℬ) ^ 2 + 8 * e ^ 2 * (#𝒜 + #ℬ) + 18 * e ^ 4`.
-/

open scoped Finset LinearAlgebra.Projectivization

namespace Projectivization

section LineHilbertProof

open PaperLib.Projectivization

private lemma vanishesOnLine_of_card_roots {K : Type*} [Field K] [Infinite K] {d : ℕ}
    {f : MvPolynomial (Fin 4) K} (hf : f.IsHomogeneous d) {L : ProjLine K}
    {T : Finset (ℙ K (Fin 4 → K))} (hcard : d + 1 ≤ #T)
    (hTL : ∀ x ∈ T, x.rep ∈ L.val) (hTf : ∀ x ∈ T, MvPolynomial.eval x.rep f = 0) :
    VanishesOnLine f L := by
  classical
  obtain ⟨u, v, hli, rfl⟩ := L.exists_basis
  rw [vanishesOnLine_iff_linePoly_eq_zero hf hli]
  by_contra hne
  have hrep : ∀ x ∈ T, ∃ a b : K, a • u + b • v = x.rep := fun x hx ↦
    (ProjLine.mem_ofBasis_iff hli).mp (hTL x hx)
  choose a b hab using fun x : T ↦ hrep x.val x.property
  have hne_pair : ∀ x : T, a x ≠ 0 ∨ b x ≠ 0 := by
    intro x
    by_contra h0
    push Not at h0
    have := (hab x).symm
    rw [h0.1, h0.2, zero_smul, zero_smul, add_zero] at this
    exact x.val.rep_ne_zero this
  have hroot : ∀ x : T, a x ≠ 0 → (linePoly u v f).eval (b x / a x) = 0 := by
    intro x hax
    rw [eval_linePoly]
    have hsmul : u + (b x / a x) • v = (a x)⁻¹ • x.val.rep := by
      rw [← hab x, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hax, one_smul, div_eq_inv_mul]
    rw [hsmul, hf.eval_smul, hTf x.val x.property, mul_zero]
  have hinj : ∀ x y : T, a x ≠ 0 → a y ≠ 0 → b x / a x = b y / a y → x = y := by
    intro x y hax hay hdiv
    apply Subtype.ext
    rw [← Projectivization.mk_rep x.val, ← Projectivization.mk_rep y.val,
      Projectivization.mk_eq_mk_iff']
    refine ⟨a x * (a y)⁻¹, ?_⟩
    rw [← hab x, ← hab y, smul_add, smul_smul, smul_smul]
    have h1 : a x * (a y)⁻¹ * a y = a x := by
      rw [mul_assoc, inv_mul_cancel₀ hay, mul_one]
    have h2 : a x * (a y)⁻¹ * b y = b x := by
      have hmul : b x * a y = b y * a x := (div_eq_div_iff hax hay).mp hdiv
      calc a x * (a y)⁻¹ * b y = (b y * a x) * (a y)⁻¹ := by ring
        _ = (b x * a y) * (a y)⁻¹ := by rw [← hmul]
        _ = b x := by rw [mul_assoc, mul_inv_cancel₀ hay, mul_one]
    rw [h1, h2]
  let T₀ : Finset T := Finset.univ.filter fun x ↦ a x ≠ 0
  have hcard_roots : #T₀ ≤ (linePoly u v f).natDegree := by
    have himg : T₀.image (fun x ↦ b x / a x) ⊆ (linePoly u v f).roots.toFinset := by
      intro t ht
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
      exact hroot x (Finset.mem_filter.mp hx).2
    have hinj' : Set.InjOn (fun x : T ↦ b x / a x) T₀ := fun x hx y hy hxy ↦
      hinj x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 hxy
    calc #T₀ = #(T₀.image fun x ↦ b x / a x) := (Finset.card_image_of_injOn hinj').symm
      _ ≤ #(linePoly u v f).roots.toFinset := Finset.card_le_card himg
      _ ≤ (linePoly u v f).roots.card := Multiset.toFinset_card_le _
      _ ≤ (linePoly u v f).natDegree := Polynomial.card_roots' _
  have hdeg_le : (linePoly u v f).natDegree ≤ d := natDegree_linePoly_le hf u v
  by_cases hall : ∀ x : T, a x ≠ 0
  · have hT₀ : #T₀ = #T := by
      have : T₀ = Finset.univ := Finset.filter_true_of_mem fun x _ ↦ hall x
      rw [this, Finset.card_univ, Fintype.card_coe]
    omega
  · push Not at hall
    obtain ⟨x₀, hx₀⟩ := hall
    have hbx₀ : b x₀ ≠ 0 := (hne_pair x₀).resolve_left (not_not.mpr hx₀)
    have hv0 : MvPolynomial.eval v f = 0 := by
      have h1 : x₀.val.rep = b x₀ • v := by simpa [hx₀] using (hab x₀).symm
      have h2 := hTf x₀.val x₀.property
      rw [h1, hf.eval_smul] at h2
      exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero d hbx₀)
    have htop : (linePoly u v f).coeff d = 0 := by
      rw [coeff_linePoly_top hf u v, hv0]
    have hdeg_lt : (linePoly u v f).natDegree < d := by
      by_contra hge
      have heq : (linePoly u v f).natDegree = d := by omega
      exact Polynomial.leadingCoeff_ne_zero.mpr hne (by rw [Polynomial.leadingCoeff, heq, htop])
    have hother : ∀ x : T, x ≠ x₀ → a x ≠ 0 := by
      intro x hne_x hax
      apply hne_x
      apply Subtype.ext
      rw [← Projectivization.mk_rep x.val, ← Projectivization.mk_rep x₀.val,
        Projectivization.mk_eq_mk_iff']
      refine ⟨b x * (b x₀)⁻¹, ?_⟩
      rw [show x.val.rep = b x • v by simpa [hax] using (hab x).symm,
        show x₀.val.rep = b x₀ • v by simpa [hx₀] using (hab x₀).symm, smul_smul,
        mul_assoc, inv_mul_cancel₀ hbx₀, mul_one]
    have hsub : Finset.univ.erase x₀ ⊆ T₀ := fun x hx ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hother x (Finset.ne_of_mem_erase hx)⟩
    have hcard_ge : #T - 1 ≤ #T₀ := by
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ, Fintype.card_coe] at h1
      exact h1
    omega

/-- Homogeneous degree-`d` polynomials in `K[X₀, X₁, X₂, X₃]` vanishing on every line in `ℒ`. -/
private noncomputable def lineIdeal {K : Type*} [Field K]
    (ℒ : Finset (ProjLine K)) (d : ℕ) : Submodule K (homSub 4 K d) where
  carrier := { f | ∀ L ∈ ℒ, VanishesOnLine f.val L }
  add_mem' ha hb L hL := vanishesOnLine_iff.mpr fun v hv ↦ by
    change MvPolynomial.eval v (_ + _) = 0
    rw [map_add, (vanishesOnLine_iff.mp (ha L hL)) v hv,
      (vanishesOnLine_iff.mp (hb L hL)) v hv, add_zero]
  zero_mem' L _ := vanishesOnLine_zero L
  smul_mem' c _ hf L hL := vanishesOnLine_iff.mpr fun v hv ↦ by
    change MvPolynomial.eval v (c • _) = 0
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul,
      (vanishesOnLine_iff.mp (hf L hL)) v hv, mul_zero]

/-- Hilbert function of a finite set of projective lines `ℒ` in `ℙ³(K)`. -/
private noncomputable def hilbLine {K : Type*} [Field K]
    (ℒ : Finset (ProjLine K)) (d : ℕ) : ℕ :=
  Module.finrank K (homSub 4 K d) - Module.finrank K (lineIdeal ℒ d)

private lemma isHomogeneous_rename_castSucc_three {d : ℕ} {K : Type*} [Field K]
    {q : MvPolynomial (Fin 3) K} (hq : q.IsHomogeneous d) :
    (MvPolynomial.rename Fin.castSucc q).IsHomogeneous d := by
  classical
  rw [q.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
  rw [MvPolynomial.rename_monomial]
  refine MvPolynomial.isHomogeneous_monomial _ ?_
  have hdeg : s.degree = d := by
    by_contra hne
    exact MvPolynomial.mem_support_iff.mp hs
      (hq.coeff_eq_zero (by simpa [Finsupp.degree_eq_weight_one] using hne))
  change (s.mapDomain Fin.castSucc).sum (fun _ n ↦ n) = d
  rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
  exact hdeg

private lemma sum_hilbPt_le_hilbLine {K : Type*} [Field K] [Infinite K]
    (ℒ : Finset (ProjLine K)) (S : Finset (ℙ K (Fin 3 → K)))
    (hS : ∀ p ∈ S, ∃ L ∈ ℒ, Fin.snoc p.rep 0 ∈ L.val)
    (havoid : ∀ L ∈ ℒ, ¬ VanishesOnLine (MvPolynomial.X (Fin.last 3) : MvPolynomial (Fin 4) K) L)
    (d : ℕ) :
    ∑ r ∈ Finset.range (d + 1), hilbPt S r ≤ hilbLine ℒ d := by
  have hmap_le : ∀ r : ℕ, (lineIdeal ℒ r).map (dropLastHom 3 K r) ≤ ptIdeal S r := by
    rintro r _ ⟨f, hfℒ, rfl⟩
    rw [mem_ptIdeal_iff]
    intro p hp
    obtain ⟨L, hL, hpL⟩ := hS p hp
    rw [dropLastHom_apply, eval_dropLast]
    exact (vanishesOnLine_iff.mp (hfℒ L hL)) _ hpL
  induction d with
  | zero =>
    have hfin4 : Module.Finite K (homSub 4 K 0) := finite_homSub 4 K 0
    have hfin3 : Module.Finite K (homSub 3 K 0) := finite_homSub 3 K 0
    have hinj : Function.Injective (dropLastHom 3 K 0) := by
      intro a b hab
      apply Subtype.ext
      have hsub : dropLast (a.val - b.val) = 0 := by
        rw [map_sub, ← dropLastHom_apply, ← dropLastHom_apply, hab, sub_self]
      obtain ⟨q, hq⟩ := (dropLast_eq_zero_iff_X_dvd _).mp hsub
      by_cases hq0 : q = 0
      · rw [hq0, mul_zero] at hq; exact sub_eq_zero.mp hq
      · exfalso
        have hne : a.val - b.val ≠ 0 := by rw [hq]; exact mul_ne_zero (MvPolynomial.X_ne_zero _) hq0
        have hdeg := MvPolynomial.totalDegree_mul_of_isDomain
          (MvPolynomial.X_ne_zero (Fin.last 3)) hq0
        rw [← hq, (a.property.sub b.property).totalDegree hne, MvPolynomial.totalDegree_X] at hdeg
        omega
    have hsurj : Function.Surjective (dropLastHom 3 K 0) := fun q ↦
      ⟨⟨MvPolynomial.rename Fin.castSucc q.val, isHomogeneous_rename_castSucc_three q.property⟩,
        Subtype.ext (by rw [dropLastHom_apply, dropLast_rename_castSucc])⟩
    have hW : Module.finrank K (homSub 4 K 0) = Module.finrank K (homSub 3 K 0) :=
      (LinearEquiv.ofBijective (dropLastHom 3 K 0) ⟨hinj, hsurj⟩).finrank_eq
    have hI : Module.finrank K (lineIdeal ℒ 0) ≤ Module.finrank K (ptIdeal S 0) := by
      calc Module.finrank K (lineIdeal ℒ 0)
          = Module.finrank K ((lineIdeal ℒ 0).map (dropLastHom 3 K 0)) :=
              (finrank_map_of_inj hinj (lineIdeal ℒ 0)).symm
        _ ≤ Module.finrank K (ptIdeal S 0) := Submodule.finrank_mono (hmap_le 0)
    have h0 : hilbPt S 0 = Module.finrank K (homSub 3 K 0) - Module.finrank K (ptIdeal S 0) :=
      rfl
    rw [Finset.sum_range_one, h0, hilbLine]
    omega
  | succ d ih =>
    rw [Finset.sum_range_succ]
    have hfin4 : Module.Finite K (homSub 4 K (d + 1)) := finite_homSub 4 K (d + 1)
    have hfin4d : Module.Finite K (homSub 4 K d) := finite_homSub 4 K d
    have hfin3 : Module.Finite K (homSub 3 K (d + 1)) := finite_homSub 3 K (d + 1)
    let φ : lineIdeal ℒ (d + 1) →ₗ[K] homSub 3 K (d + 1) :=
      (dropLastHom 3 K (d + 1)).comp (lineIdeal ℒ (d + 1)).subtype
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    have hrange_le : LinearMap.range φ ≤ ptIdeal S (d + 1) := by
      rw [LinearMap.range_comp, Submodule.range_subtype]
      exact hmap_le (d + 1)
    let ψ : lineIdeal ℒ d →ₗ[K] LinearMap.ker φ :=
      { toFun := fun f ↦
          ⟨⟨mulLastHom 3 K d f.val, by
              change ∀ L ∈ ℒ, VanishesOnLine (mulLastHom 3 K d f.val).val L
              intro L hL
              rw [mulLastHom_apply]
              exact vanishesOnLine_of_dvd (dvd_mul_left f.val.val _) (f.property L hL)⟩,
            Subtype.ext (by
              change (dropLastHom 3 K (d + 1) (mulLastHom 3 K d f.val)).val = 0
              rw [dropLastHom_apply, mulLastHom_apply, map_mul, dropLast_X_last, zero_mul])⟩
        map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext (map_add _ _ _))
        map_smul' := fun c _ ↦ Subtype.ext (Subtype.ext (map_smul _ c _)) }
    have hψ_inj : Function.Injective ψ := fun a b hab ↦
      Subtype.ext (mulLastHom_injective 3 K d (congrArg (fun x ↦ x.val.val) hab))
    have hψ_surj : Function.Surjective ψ := by
      rintro ⟨⟨f, hfℒ⟩, hfker⟩
      have hfmem : f ∈ LinearMap.ker (dropLastHom 3 K (d + 1)) := hfker
      rw [← range_mulLastHom_eq_ker_dropLastHom] at hfmem
      obtain ⟨q, hqf⟩ := hfmem
      have hqℒ : q ∈ lineIdeal ℒ d := by
        change ∀ L ∈ ℒ, VanishesOnLine q.val L
        intro L hL
        have hmul : VanishesOnLine (MvPolynomial.X (Fin.last 3) * q.val) L := by
          rw [← mulLastHom_apply, hqf]; exact hfℒ L hL
        exact ((vanishesOnLine_mul_iff (MvPolynomial.isHomogeneous_X K
            (Fin.last 3)) q.property L).mp
          hmul).resolve_left (havoid L hL)
      exact ⟨⟨q, hqℒ⟩, Subtype.ext (Subtype.ext hqf)⟩
    have hker : Module.finrank K (LinearMap.ker φ) = Module.finrank K (lineIdeal ℒ d) :=
      (LinearEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩).finrank_eq.symm
    have hstep : Module.finrank K (homSub 4 K (d + 1)) =
        Module.finrank K (homSub 4 K d) + Module.finrank K (homSub 3 K (d + 1)) :=
      finrank_homSub_succ 3 K d
    have hle_pt : Module.finrank K (ptIdeal S (d + 1)) ≤ Module.finrank K (homSub 3 K (d + 1)) :=
      Submodule.finrank_le _
    have hle_d : Module.finrank K (lineIdeal ℒ d) ≤ Module.finrank K (homSub 4 K d) :=
      Submodule.finrank_le _
    have hle_r : Module.finrank K (LinearMap.range φ) ≤ Module.finrank K (ptIdeal S (d + 1)) :=
      Submodule.finrank_mono hrange_le
    have hdef : ∀ r,
        hilbPt S r = Module.finrank K (homSub 3 K r) - Module.finrank K (ptIdeal S r) :=
      fun _ ↦ rfl
    simp only [hdef, hilbLine] at ih ⊢
    omega

private lemma exists_extra_points_on_line {K : Type*} [Field K] [Infinite K]
    (L : ProjLine K) (P_bad : Finset (ℙ K (Fin 4 → K))) (m : ℕ) :
    ∃ E : Finset (ℙ K (Fin 4 → K)),
      #E = m ∧ Disjoint E P_bad ∧ ∀ x ∈ E, x.rep ∈ L.val := by
  obtain ⟨u, v, hli, rfl⟩ := L.exists_basis
  have hne : ∀ t : K, u + t • v ≠ 0 := fun t h0 ↦ by
    have hcomb : ∑ i : Fin 2, (![1, t] i) • (![u, v] i) = 0 := by
      simpa [Fin.sum_univ_two] using h0
    exact one_ne_zero ((Fintype.linearIndependent_iff.mp hli) ![1, t] hcomb 0)
  let γ : K → ℙ K (Fin 4 → K) := fun t ↦ Projectivization.mk K (u + t • v) (hne t)
  have hγ_inj : Function.Injective γ := by
    intro t₁ t₂ hEq
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp hEq
    have hcomb : ∑ i : Fin 2, (![c - 1, c * t₂ - t₁] i) • (![u, v] i) = 0 := by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h1 : (c - 1) • u + (c * t₂ - t₁) • v = c • (u + t₂ • v) - (u + t₁ • v) := by
        rw [sub_smul, sub_smul, one_smul, mul_smul, smul_add]; abel
      rw [h1, hc, sub_self]
    have h0 := (Fintype.linearIndependent_iff.mp hli) ![c - 1, c * t₂ - t₁] hcomb
    have hc1 : c = 1 := sub_eq_zero.mp (h0 0)
    have ht : c * t₂ - t₁ = 0 := h0 1
    rw [hc1, one_mul] at ht
    exact (sub_eq_zero.mp ht).symm
  have hγ_mem : ∀ t : K, (γ t).rep ∈ (ProjLine.ofBasis hli).val := fun t ↦ by
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp (Projectivization.mk_rep (γ t))
    rw [← ha]
    exact (ProjLine.mem_ofBasis_iff hli).mpr ⟨a, a * t, by rw [smul_add, smul_smul]⟩
  have hinf : (Set.range γ \ (P_bad : Set (ℙ K (Fin 4 → K)))).Infinite :=
    (Set.infinite_range_of_injective hγ_inj).sdiff P_bad.finite_toSet
  obtain ⟨E, hEsub, hEcard⟩ := hinf.exists_subset_card_eq m
  refine ⟨E, hEcard, Finset.disjoint_left.mpr fun x hxE hxP ↦ (hEsub hxE).2 hxP, fun x hxE ↦ ?_⟩
  obtain ⟨t, rfl⟩ := (hEsub hxE).1
  exact hγ_mem t

private lemma hilbLine_le_sub_incidences {K : Type*} [Field K] [Infinite K]
    [DecidableEq (ProjLine K)] (𝒜 ℬ : Finset (ProjLine K))
    [DecidablePred fun x : ProjLine K × ProjLine K ↦ x.1 ≠ x.2 ∧ x.1.Meets x.2]
    (h𝒜_skew : ∀ L₁ ∈ 𝒜, ∀ L₂ ∈ 𝒜, L₁ ≠ L₂ → ¬ L₁.Meets L₂)
    (hℬ_skew : ∀ M₁ ∈ ℬ, ∀ M₂ ∈ ℬ, M₁ ≠ M₂ → ¬ M₁.Meets M₂) :
    hilbLine (𝒜 ∪ ℬ) (#𝒜 + #ℬ) +
        #((𝒜 ×ˢ ℬ).filter fun x ↦ x.1 ≠ x.2 ∧ x.1.Meets x.2) ≤
      #(𝒜 ∪ ℬ) * (#𝒜 + #ℬ + 1) := by
  let Pairs := (𝒜 ×ˢ ℬ).filter fun x ↦ x.1 ≠ x.2 ∧ x.1.Meets x.2
  classical
  let ℒ := 𝒜 ∪ ℬ
  let d := #𝒜 + #ℬ
  have hex_pt : ∀ x ∈ Pairs, ∃ p : ℙ K (Fin 4 → K), p.rep ∈ x.1.val ∧ p.rep ∈ x.2.val := by
    intro x hx
    obtain ⟨v, hv0, hv1, hv2⟩ :=
      ProjLine.meets_iff_exists_ne_zero.mp (Finset.mem_filter.mp hx).2.2
    let p := Projectivization.mk K v hv0
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp (Projectivization.mk_rep p)
    exact ⟨p, hc ▸ Submodule.smul_mem _ c hv1, hc ▸ Submodule.smul_mem _ c hv2⟩
  let pt : ProjLine K × ProjLine K → ℙ K (Fin 4 → K) := fun x ↦
    if h : x ∈ Pairs then Classical.choose (hex_pt x h)
    else Projectivization.mk K ![1, 0, 0, 0] (fun h0 ↦ one_ne_zero (congrFun h0 0))
  have hpt_spec : ∀ x ∈ Pairs, (pt x).rep ∈ x.1.val ∧ (pt x).rep ∈ x.2.val := fun x hx ↦ by
    simpa [pt, hx] using Classical.choose_spec (hex_pt x hx)
  have hpt_inj : Set.InjOn pt Pairs := by
    intro x hx y hy hxy
    have hx' : x ∈ Pairs := Finset.mem_coe.mp hx
    have hy' : y ∈ Pairs := Finset.mem_coe.mp hy
    have hxA : x.1 ∈ 𝒜 := (Finset.mem_product.mp (Finset.mem_filter.mp hx').1).1
    have hxB : x.2 ∈ ℬ := (Finset.mem_product.mp (Finset.mem_filter.mp hx').1).2
    have hyA : y.1 ∈ 𝒜 := (Finset.mem_product.mp (Finset.mem_filter.mp hy').1).1
    have hyB : y.2 ∈ ℬ := (Finset.mem_product.mp (Finset.mem_filter.mp hy').1).2
    have h1 : x.1 = y.1 := by
      by_contra hne
      exact h𝒜_skew x.1 hxA y.1 hyA hne (ProjLine.meets_iff_exists_ne_zero.mpr
        ⟨(pt x).rep, (pt x).rep_ne_zero, (hpt_spec x hx').1, hxy ▸ (hpt_spec y hy').1⟩)
    have h2 : x.2 = y.2 := by
      by_contra hne
      exact hℬ_skew x.2 hxB y.2 hyB hne (ProjLine.meets_iff_exists_ne_zero.mpr
        ⟨(pt x).rep, (pt x).rep_ne_zero, (hpt_spec x hx').2, hxy ▸ (hpt_spec y hy').2⟩)
    exact Prod.ext h1 h2
  let P_inter : Finset (ℙ K (Fin 4 → K)) := Pairs.image pt
  have hP_card : #P_inter = #Pairs := Finset.card_image_of_injOn hpt_inj
  have hinc_pair : ∀ x ∈ Pairs,
      ℒ.filter (fun L ↦ (pt x).rep ∈ L.val) = {x.1, x.2} := by
    intro x hx
    have hxA : x.1 ∈ 𝒜 := (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1
    have hxB : x.2 ∈ ℬ := (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).2
    ext L
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hLℒ, hpxL⟩
      rcases Finset.mem_union.mp hLℒ with hLA | hLB
      · left
        by_contra hne
        exact h𝒜_skew L hLA x.1 hxA hne (ProjLine.meets_iff_exists_ne_zero.mpr
          ⟨(pt x).rep, (pt x).rep_ne_zero, hpxL, (hpt_spec x hx).1⟩)
      · right
        by_contra hne
        exact hℬ_skew L hLB x.2 hxB hne (ProjLine.meets_iff_exists_ne_zero.mpr
          ⟨(pt x).rep, (pt x).rep_ne_zero, hpxL, (hpt_spec x hx).2⟩)
    · rintro (rfl | rfl)
      · exact ⟨Finset.mem_union_left _ hxA, (hpt_spec x hx).1⟩
      · exact ⟨Finset.mem_union_right _ hxB, (hpt_spec x hx).2⟩
  let c : ProjLine K → ℕ := fun L ↦ #(P_inter.filter fun p ↦ p.rep ∈ L.val)
  have hc_sum : ∑ L ∈ ℒ, c L = 2 * #Pairs := by
    have hdouble : ∑ L ∈ ℒ, #(P_inter.filter fun p ↦ p.rep ∈ L.val) =
        ∑ p ∈ P_inter, #(ℒ.filter fun L ↦ p.rep ∈ L.val) := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [show ∑ L ∈ ℒ, c L = ∑ L ∈ ℒ, #(P_inter.filter fun p ↦ p.rep ∈ L.val) from rfl, hdouble,
      Finset.sum_image hpt_inj]
    have htwo : ∀ x ∈ Pairs, #(ℒ.filter fun L ↦ (pt x).rep ∈ L.val) = 2 := by
      intro x hx
      rw [hinc_pair x hx, Finset.card_pair (Finset.mem_filter.mp hx).2.1]
    rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, mul_comm]
  have hc_le : ∀ L ∈ ℒ, c L ≤ d := by
    intro L hL
    have hsub : P_inter.filter (fun p ↦ p.rep ∈ L.val) ⊆
        (Pairs.filter fun x ↦ x.1 = L ∨ x.2 = L).image pt := by
      intro p hp
      obtain ⟨hpP, hpL⟩ := Finset.mem_filter.mp hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hpP
      have hmem : L ∈ ℒ.filter (fun L' ↦ (pt x).rep ∈ L'.val) := Finset.mem_filter.mpr ⟨hL, hpL⟩
      rw [hinc_pair x hx, Finset.mem_insert, Finset.mem_singleton] at hmem
      exact Finset.mem_image_of_mem pt
        (Finset.mem_filter.mpr ⟨hx, hmem.imp Eq.symm Eq.symm⟩)
    have hcard1 : #(Pairs.filter fun x ↦ x.1 = L) ≤ #ℬ := by
      have hinj2 : Set.InjOn (Prod.snd : ProjLine K × ProjLine K → ProjLine K)
          ↑(Pairs.filter fun x ↦ x.1 = L) := fun x hx y hy h2 ↦
        Prod.ext ((Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2.trans
          (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2.symm) h2
      have hsubB : (Pairs.filter fun x ↦ x.1 = L).image Prod.snd ⊆ ℬ := fun M hM ↦ by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hM
        exact (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).2
      rw [← Finset.card_image_of_injOn hinj2]
      exact Finset.card_le_card hsubB
    have hcard2 : #(Pairs.filter fun x ↦ x.2 = L) ≤ #𝒜 := by
      have hinj1 : Set.InjOn (Prod.fst : ProjLine K × ProjLine K → ProjLine K)
          ↑(Pairs.filter fun x ↦ x.2 = L) := fun x hx y hy h1 ↦
        Prod.ext h1 ((Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2.trans
          (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2.symm)
      have hsubA : (Pairs.filter fun x ↦ x.2 = L).image Prod.fst ⊆ 𝒜 := fun L' hL' ↦ by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hL'
        exact (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1
      rw [← Finset.card_image_of_injOn hinj1]
      exact Finset.card_le_card hsubA
    have hun : (Pairs.filter fun x ↦ x.1 = L ∨ x.2 = L) ⊆
        (Pairs.filter fun x ↦ x.1 = L) ∪ (Pairs.filter fun x ↦ x.2 = L) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_union] at hx ⊢
      rcases hx.2 with h1 | h2
      · exact Or.inl ⟨hx.1, h1⟩
      · exact Or.inr ⟨hx.1, h2⟩
    calc c L ≤ #((Pairs.filter fun x ↦ x.1 = L ∨ x.2 = L).image pt) := Finset.card_le_card hsub
      _ ≤ #(Pairs.filter fun x ↦ x.1 = L ∨ x.2 = L) := Finset.card_image_le
      _ ≤ #((Pairs.filter fun x ↦ x.1 = L) ∪ (Pairs.filter fun x ↦ x.2 = L)) :=
          Finset.card_le_card hun
      _ ≤ #(Pairs.filter fun x ↦ x.1 = L) + #(Pairs.filter fun x ↦ x.2 = L) :=
          Finset.card_union_le _ _
      _ ≤ #ℬ + #𝒜 := Nat.add_le_add hcard1 hcard2
      _ = d := Nat.add_comm #ℬ #𝒜
  choose E hE_card hE_disj hE_mem using fun L : ProjLine K ↦
    exists_extra_points_on_line L P_inter (d + 1 - c L)
  let T : Finset (ℙ K (Fin 4 → K)) := P_inter ∪ ℒ.biUnion E
  have hT_card : #T + #Pairs ≤ #ℒ * (d + 1) := by
    have h1 : #T ≤ #P_inter + ∑ L ∈ ℒ, #(E L) :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
    have h2 : (∑ L ∈ ℒ, #(E L)) + ∑ L ∈ ℒ, c L = #ℒ * (d + 1) := by
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ L ∈ ℒ, #(E L) + c L = d + 1 := fun L hL ↦ by
        rw [hE_card L]; have := hc_le L hL; omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
    omega
  let evT : homSub 4 K d →ₗ[K] (T → K) :=
    { toFun := fun f x ↦ MvPolynomial.eval x.val.rep f.val
      map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _
      map_smul' := fun r f ↦ funext fun x ↦ by
        simp [Algebra.smul_def, MvPolynomial.algebraMap_eq] }
  have hker_le : LinearMap.ker evT ≤ lineIdeal ℒ d := by
    intro f hf L hL
    let TL := P_inter.filter (fun p ↦ p.rep ∈ L.val) ∪ E L
    have hdisj : Disjoint (P_inter.filter fun p ↦ p.rep ∈ L.val) (E L) :=
      (hE_disj L).symm.mono_left (Finset.filter_subset _ _)
    have hTL_card : d + 1 ≤ #TL := by
      rw [Finset.card_union_of_disjoint hdisj, hE_card L]
      change d + 1 ≤ c L + (d + 1 - c L)
      have := hc_le L hL; omega
    have hTL_L : ∀ x ∈ TL, x.rep ∈ L.val := fun x hx ↦ by
      rcases Finset.mem_union.mp hx with h1 | h2
      · exact (Finset.mem_filter.mp h1).2
      · exact hE_mem L x h2
    have hTL_T : TL ⊆ T := fun x hx ↦ by
      rcases Finset.mem_union.mp hx with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mp h1).1
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨L, hL, h2⟩)
    refine vanishesOnLine_of_card_roots f.property hTL_card hTL_L fun x hx ↦ ?_
    have := congrFun hf ⟨x, hTL_T hx⟩
    exact this
  have hfin4 : Module.Finite K (homSub 4 K d) := finite_homSub 4 K d
  have hrn := LinearMap.finrank_range_add_finrank_ker evT
  have hle_ker : Module.finrank K (LinearMap.ker evT) ≤ Module.finrank K (lineIdeal ℒ d) :=
    Submodule.finrank_mono hker_le
  have hle_rng : Module.finrank K (LinearMap.range evT) ≤ #T := by
    calc Module.finrank K (LinearMap.range evT)
        ≤ Module.finrank K (T → K) := Submodule.finrank_le _
      _ = #T := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  have hhilb_le : hilbLine ℒ d ≤ #T := by
    simp only [hilbLine]; omega
  change hilbLine ℒ d + #Pairs ≤ #ℒ * (d + 1)
  omega

private lemma abel_sum_hilbPt {K : Type*} [Field K]
    (S : Finset (ℙ K (Fin 3 → K))) {d : ℕ} (hd : #S ≤ d) :
    (∑ r ∈ Finset.range (d + 1), hilbPt S r) +
        (∑ j ∈ Finset.range (#S + 1), j * deltaPt S j) =
      #S * (d + 1) := by
  have hgen : ∀ n : ℕ,
      (∑ r ∈ Finset.range (n + 1), hilbPt S r) +
          (∑ j ∈ Finset.range (n + 1), j * deltaPt S j) =
        hilbPt S n * (n + 1) := by
    intro n
    induction n with
    | zero => simp [deltaPt_zero]
    | succ n ih =>
      rw [Finset.sum_range_succ (fun r ↦ hilbPt S r),
        Finset.sum_range_succ (fun j ↦ j * deltaPt S j), deltaPt_succ]
      have hmono : hilbPt S n ≤ hilbPt S (n + 1) := hilbPt_mono S (Nat.le_succ n)
      have hmul : (n + 1) * (hilbPt S (n + 1) - hilbPt S n) + hilbPt S n * (n + 1) =
          hilbPt S (n + 1) * (n + 1) := by
        rw [Nat.mul_sub_left_distrib, mul_comm (hilbPt S n) (n + 1),
          Nat.sub_add_cancel (Nat.mul_le_mul_left (n + 1) hmono), mul_comm]
      linarith
  have htail : ∑ j ∈ Finset.range (d + 1), j * deltaPt S j =
      ∑ j ∈ Finset.range (#S + 1), j * deltaPt S j := by
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj_not ↦ ?_
    rw [Finset.mem_range] at hj_not
    have hj_pos : 1 ≤ j := by omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj_pos
    rw [deltaPt_succ, hilbPt_eq_card_of_ge S (by omega), hilbPt_eq_card_of_ge S (by omega),
      Nat.sub_self, mul_zero]
  rw [← htail, hgen d, hilbPt_eq_card_of_ge S hd]

/-- Weighted Hilbert difference bound for `S ⊂ V(g₀) ⊂ ℙ²(K)` on an irreducible plane curve
of degree `e ≥ 1`. -/
private theorem sum_mul_deltaPt_le {K : Type*} [Field K] [IsAlgClosed K]
    {e : ℕ} (he : 1 ≤ e) {g₀ : MvPolynomial (Fin 3) K}
    (hg_hom : g₀.IsHomogeneous e) (hg_irr : Irreducible g₀)
    (S : Finset (ℙ K (Fin 3 → K))) (hS : ∀ p ∈ S, MvPolynomial.eval p.rep g₀ = 0) :
    2 * e * (∑ j ∈ Finset.range (#S + 1), j * deltaPt S j) ≤
      #S ^ 2 + 6 * e ^ 2 * #S + 18 * e ^ 4 := by
  classical
  have hle_e : ∀ r : ℕ, deltaPt S r ≤ e := deltaPt_le_of_vanishes_hom hg_irr.ne_zero hg_hom hS
  have hdecr_ge : ∀ j : ℕ, 2 * e ≤ j → deltaPt S (j + 1) ≤ deltaPt S j := fun j hj ↦
    deltaPt_succ_le_of_lt (by have := hle_e j; omega)
  have hstrict : ∀ j : ℕ, 2 * e ≤ j → 1 ≤ deltaPt S j → deltaPt S j < e →
      deltaPt S (j + 1) < deltaPt S j := by
    intro j hj hpos hlt
    have hle := hdecr_ge j hj
    by_contra hnot
    have heq : deltaPt S (j + 1) = deltaPt S j := by omega
    set a := deltaPt S j
    obtain ⟨F, hF0, hFhom, hFbound⟩ := davis_common_factor hpos (by omega) rfl heq
    have hndvd : ¬ g₀ ∣ F := by
      rintro ⟨q, hq⟩
      have hq0 : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hF0)
      have hmul := MvPolynomial.totalDegree_mul_of_isDomain hg_irr.ne_zero hq0
      rw [← hq, hFhom.totalDegree hF0, hg_hom.totalDegree hg_irr.ne_zero] at hmul
      omega
    have hrel : IsRelPrime g₀ F := hg_irr.dvd_or_isRelPrime.resolve_left hndvd
    have hfin_inter : (g₀.projectiveZeroSet K ∩ F.projectiveZeroSet K).Finite :=
      hg_hom.finite_inter_projectiveZeroSet K hFhom hrel
    have hcard_inter : Nat.card ↥(g₀.projectiveZeroSet K ∩ F.projectiveZeroSet K) ≤ e * a :=
      hg_hom.natCard_inter_projectiveZeroSet_le K hFhom hrel
    have hS₁_le : #(S.filter fun p ↦ MvPolynomial.eval p.rep F = 0) ≤ e * a := by
      let fMap : ↥(S.filter fun p ↦ MvPolynomial.eval p.rep F = 0) →
          ↥(g₀.projectiveZeroSet K ∩ F.projectiveZeroSet K) := fun p ↦
        ⟨p.val, ⟨(hg_hom.mem_projectiveZeroSet_iff_aeval_rep p.val).mpr
            (hS p.val (Finset.mem_filter.mp p.property).1),
          (hFhom.mem_projectiveZeroSet_iff_aeval_rep p.val).mpr
            (Finset.mem_filter.mp p.property).2⟩⟩
      have hcard := @Nat.card_le_card_of_injective _ _ hfin_inter.to_subtype fMap
        (fun a b h ↦ Subtype.ext (by simpa [fMap] using congrArg Subtype.val h))
      rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hcard
      exact hcard.trans hcard_inter
    have hgeom := finrank_homSub_three_sub_ge K (j := j) (a := a) (by omega)
    have hgt : e * a < a * (j + 1 - a) := by
      have h1 : e < j + 1 - a := by omega
      nlinarith
    omega
  have hex_lt : ∃ k : ℕ, deltaPt S (2 * e + k) < e := by
    refine ⟨#S + 1, ?_⟩
    have h1 := hilbPt_eq_card_of_ge S (r := 2 * e + #S + 1) (by omega)
    have h2 := hilbPt_eq_card_of_ge S (r := 2 * e + #S) (by omega)
    have hd0 : deltaPt S (2 * e + (#S + 1)) = 0 := by
      rw [show 2 * e + (#S + 1) = 2 * e + #S + 1 by omega, deltaPt_succ]; omega
    omega
  let k₀ := Nat.find hex_lt
  let m := 2 * e + k₀
  have hm_lt : deltaPt S m < e := Nat.find_spec hex_lt
  have hm_eq : ∀ j, 2 * e ≤ j → j < m → deltaPt S j = e := by
    intro j hj1 hj2
    have hnot : ¬ deltaPt S (2 * e + (j - 2 * e)) < e := Nat.find_min hex_lt (by omega)
    have hle := hle_e j
    rw [show 2 * e + (j - 2 * e) = j by omega] at hnot; omega
  have hme_le : m * e ≤ #S + 2 * e ^ 2 := by
    have h1 : (m - 2 * e) * e ≤ #S := by
      have hsum_ico : ∑ j ∈ Finset.Ico (2 * e) m, deltaPt S j = (m - 2 * e) * e := by
        rw [Finset.sum_congr rfl fun j hj ↦
          hm_eq j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2]; simp
      have hsub : Finset.Ico (2 * e) m ⊆ Finset.range m := fun x hx ↦
        Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2
      have hsum_m : ∑ j ∈ Finset.range m, deltaPt S j = hilbPt S (m - 1) := by
        have := sum_deltaPt_eq_hilbPt S (m - 1); rwa [Nat.sub_add_cancel (by omega)] at this
      calc (m - 2 * e) * e
          = ∑ j ∈ Finset.Ico (2 * e) m, deltaPt S j := hsum_ico.symm
        _ ≤ ∑ j ∈ Finset.range m, deltaPt S j := Finset.sum_le_sum_of_subset hsub
        _ = hilbPt S (m - 1) := hsum_m
        _ ≤ #S := hilbPt_le_card S (m - 1)
    have hmul : (m - 2 * e) * e + 2 * e * e = m * e := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    nlinarith
  have hzero_after : ∀ k : ℕ, deltaPt S (m + k) + k < e ∨ deltaPt S (m + k) = 0 := by
    intro k; induction k with
    | zero => left; simpa using hm_lt
    | succ k ih =>
      rw [show m + (k + 1) = m + k + 1 by omega]
      rcases ih with hle | h0
      · by_cases hpos : 1 ≤ deltaPt S (m + k)
        · have hlt := hstrict (m + k) (by omega) hpos (by omega); left; omega
        · have hdecr := hdecr_ge (m + k) (by omega); right; omega
      · have hdecr := hdecr_ge (m + k) (by omega); right; omega
  have hzero_ge : ∀ j : ℕ, m + e ≤ j → deltaPt S j = 0 := by
    intro j hj; have h := hzero_after (j - m)
    rw [show m + (j - m) = j by omega] at h
    rcases h with hle | h0 <;> omega
  have hsum_le_me : ∑ j ∈ Finset.range (#S + 1), j * deltaPt S j ≤
      ∑ j ∈ Finset.range (m + e), j * deltaPt S j := by
    by_cases hle : #S + 1 ≤ m + e
    · exact Finset.sum_le_sum_of_subset (Finset.range_mono hle)
    · have hsub : Finset.range (m + e) ⊆ Finset.range (#S + 1) := Finset.range_mono (by omega)
      have heq : ∑ j ∈ Finset.range (#S + 1), j * deltaPt S j =
          ∑ j ∈ Finset.range (m + e), j * deltaPt S j := by
        symm; refine Finset.sum_subset hsub fun j _ hj_not ↦ ?_
        rw [Finset.mem_range] at hj_not; rw [hzero_ge j (by omega), mul_zero]
      exact heq.le
  have hsplit : ∑ j ∈ Finset.range (m + e), j * deltaPt S j =
      (∑ j ∈ Finset.range (2 * e), j * deltaPt S j) +
      (∑ j ∈ Finset.Ico (2 * e) m, j * deltaPt S j) +
      (∑ j ∈ Finset.Ico m (m + e), j * deltaPt S j) := by
    rw [Finset.sum_range_add_sum_Ico _ (show 2 * e ≤ m by omega),
      Finset.sum_range_add_sum_Ico _ (show m ≤ m + e by omega)]
  have hpart1 : ∑ j ∈ Finset.range (2 * e), j * deltaPt S j ≤ 4 * e ^ 3 :=
    (Finset.sum_le_sum fun j hj ↦ Nat.mul_le_mul (Finset.mem_range.mp hj).le (hle_e j)).trans
      (by simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]; exact le_of_eq (by ring))
  have hpart2 : 2 * e * ∑ j ∈ Finset.Ico (2 * e) m, j * deltaPt S j ≤ (m * e) ^ 2 := by
    have h1 : ∑ j ∈ Finset.Ico (2 * e) m, j * deltaPt S j ≤
        (∑ j ∈ Finset.range m, j) * e := by
      calc ∑ j ∈ Finset.Ico (2 * e) m, j * deltaPt S j
          ≤ ∑ j ∈ Finset.Ico (2 * e) m, j * e := Finset.sum_le_sum fun j _ ↦
              Nat.mul_le_mul_left j (hle_e j)
        _ = (∑ j ∈ Finset.Ico (2 * e) m, j) * e := (Finset.sum_mul _ _ _).symm
        _ ≤ (∑ j ∈ Finset.range m, j) * e := Nat.mul_le_mul_right e
              (Finset.sum_le_sum_of_subset fun x hx ↦
                Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2)
    have htri : 2 * ∑ j ∈ Finset.range m, j ≤ m ^ 2 := by
      have h := Finset.sum_range_id_mul_two m
      have hle : m * (m - 1) ≤ m * m := Nat.mul_le_mul_left m (Nat.sub_le m 1)
      nlinarith
    calc 2 * e * ∑ j ∈ Finset.Ico (2 * e) m, j * deltaPt S j
        ≤ 2 * e * ((∑ j ∈ Finset.range m, j) * e) := Nat.mul_le_mul_left _ h1
      _ = (2 * ∑ j ∈ Finset.range m, j) * e ^ 2 := by ring
      _ ≤ m ^ 2 * e ^ 2 := Nat.mul_le_mul_right _ htri
      _ = (m * e) ^ 2 := by ring
  have hpart3 : ∑ j ∈ Finset.Ico m (m + e), j * deltaPt S j ≤ (m + e) * e ^ 2 :=
    (Finset.sum_le_sum fun j hj ↦ Nat.mul_le_mul (Finset.mem_Ico.mp hj).2.le (hle_e j)).trans
      (by simp only [Finset.sum_const, Nat.card_Ico, add_tsub_cancel_left, smul_eq_mul]
          exact le_of_eq (by ring))
  have hme_sq : (m * e) ^ 2 ≤ (#S + 2 * e ^ 2) ^ 2 := Nat.pow_le_pow_left hme_le 2
  have h3_scaled : 2 * e * ((m + e) * e ^ 2) ≤ 2 * e ^ 2 * (#S + 3 * e ^ 2) := by
    rw [show 2 * e * ((m + e) * e ^ 2) = 2 * e ^ 2 * (m * e + e ^ 2) by ring]
    exact Nat.mul_le_mul_left _ (by omega)
  nlinarith

/-- **Hilbert-function and Davis's-lemma incidence bound** for pairwise skew line families `𝒜, ℬ`
lying on an irreducible homogeneous surface `V(g) ⊂ ℙ³(K)` of degree `e ≥ 1` (`p = 0 ∨ e < p`). -/
public theorem card_meets_hilbert_davis_le {K : Type*} [Field K] [IsAlgClosed K]
    {p : ℕ} [CharP K p] {e : ℕ} (he : 1 ≤ e) (hchar : p = 0 ∨ e < p)
    {g : MvPolynomial (Fin 4) K} (hg_hom : g.IsHomogeneous e) (hg_irr : Irreducible g)
    (𝒜 ℬ : Finset (ProjLine K))
    (h𝒜_skew : ∀ L₁ ∈ 𝒜, ∀ L₂ ∈ 𝒜, L₁ ≠ L₂ → ¬ L₁.Meets L₂)
    (hℬ_skew : ∀ M₁ ∈ ℬ, ∀ M₂ ∈ ℬ, M₁ ≠ M₂ → ¬ M₁.Meets M₂)
    (h𝒜_sub : ∀ L ∈ 𝒜, VanishesOnLine g L)
    (hℬ_sub : ∀ M ∈ ℬ, VanishesOnLine g M)
    [DecidablePred fun x : ProjLine K × ProjLine K ↦ x.1.Meets x.2] :
    2 * e * #((𝒜 ×ˢ ℬ).filter fun x ↦ x.1.Meets x.2) ≤
      (#𝒜 + #ℬ) ^ 2 + 8 * e ^ 2 * (#𝒜 + #ℬ) + 18 * e ^ 4 := by
  classical
  let ℒ := 𝒜 ∪ ℬ
  have hℒ_sub : ∀ L ∈ ℒ, VanishesOnLine g L := fun L hL ↦ by
    rcases Finset.mem_union.mp hL with hA | hB
    · exact h𝒜_sub L hA
    · exact hℬ_sub L hB
  let repVec : ProjLine K → Fin 4 → K := fun L ↦ (L.exists_basis.choose : Fin 4 → K)
  have hrepVec_mem : ∀ L : ProjLine K, repVec L ∈ L.val := fun L ↦ by
    obtain ⟨v, hli, hEq⟩ := L.exists_basis.choose_spec
    have hL_eq : L.val = (ProjLine.ofBasis hli).val := congrArg Subtype.val hEq
    rw [hL_eq]
    exact (ProjLine.mem_ofBasis_iff hli).mpr ⟨1, 0, by simp [repVec]⟩
  have hrepVec_ne : ∀ L : ProjLine K, repVec L ≠ 0 := fun L ↦ by
    obtain ⟨v, hli, _⟩ := L.exists_basis.choose_spec
    exact hli.ne_zero (0 : Fin 2)
  let pairVec : ProjLine K × ProjLine K → Fin 4 → K := fun p ↦
    if h : ∃ v : Fin 4 → K, v ∈ p.1.val ∧ v ∈ p.2.val ∧ v ≠ 0 then Classical.choose h
    else ![1, 0, 0, 0]
  have hpairVec_ne : ∀ p : ProjLine K × ProjLine K, pairVec p ≠ 0 := fun p ↦ by
    by_cases h : ∃ v : Fin 4 → K, v ∈ p.1.val ∧ v ∈ p.2.val ∧ v ≠ 0
    · simpa [pairVec, h] using (Classical.choose_spec h).2.2
    · simp only [pairVec, h, ↓reduceDIte]
      intro h0; exact one_ne_zero (congrFun h0 0)
  let V_bad : Finset (Fin 4 → K) := ℒ.image repVec ∪ (ℒ ×ˢ ℒ).image pairVec
  have hV_bad : ∀ v ∈ V_bad, v ≠ 0 := fun v hv ↦ by
    rcases Finset.mem_union.mp hv with h1 | h2
    · obtain ⟨L, _, rfl⟩ := Finset.mem_image.mp h1; exact hrepVec_ne L
    · obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp h2; exact hpairVec_ne q
  have hndvd1 : ¬ g ∣ (1 : MvPolynomial (Fin 4) K) := fun hd ↦
    hg_irr.not_isUnit (isUnit_of_dvd_one hd)
  obtain ⟨N, hN_unit, hg0_irr, _, hN_bad⟩ :=
    exists_bertini_plane_section he hchar hg_hom hg_irr (MvPolynomial.isHomogeneous_one (Fin 4) K)
      hndvd1 V_bad hV_bad
  have hN_mul_inv : N * N⁻¹ = 1 := Matrix.mul_nonsing_inv N hN_unit
  have hNinv_mul : N⁻¹ * N = 1 := Matrix.nonsing_inv_mul N hN_unit
  let eqv : (Fin 4 → K) ≃ₗ[K] (Fin 4 → K) :=
    LinearEquiv.ofLinearMap (Matrix.mulVecLin N⁻¹) (Matrix.mulVecLin N)
      (LinearMap.ext fun v ↦ by simp [Matrix.mulVec_mulVec, hNinv_mul])
      (LinearMap.ext fun v ↦ by simp [Matrix.mulVec_mulVec, hN_mul_inv])
  let 𝒜' := 𝒜.image (ProjLine.mapEquiv eqv)
  let ℬ' := ℬ.image (ProjLine.mapEquiv eqv)
  let ℒ' := 𝒜' ∪ ℬ'
  have hℒ'_eq : ℒ' = ℒ.image (ProjLine.mapEquiv eqv) := by
    simp [ℒ', 𝒜', ℬ', ℒ, Finset.image_union]
  have h𝒜'_card : #𝒜' = #𝒜 := Finset.card_image_of_injective 𝒜 (ProjLine.mapEquiv_injective eqv)
  have hℬ'_card : #ℬ' = #ℬ := Finset.card_image_of_injective ℬ (ProjLine.mapEquiv_injective eqv)
  have hℒ'_card : #ℒ' = #ℒ := by
    rw [hℒ'_eq]; exact Finset.card_image_of_injective ℒ (ProjLine.mapEquiv_injective eqv)
  have h𝒜'_skew : ∀ L₁ ∈ 𝒜', ∀ L₂ ∈ 𝒜', L₁ ≠ L₂ → ¬ L₁.Meets L₂ := by
    intro L₁ h1 L₂ h2 hne
    obtain ⟨M₁, hM₁, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨M₂, hM₂, rfl⟩ := Finset.mem_image.mp h2
    rw [ProjLine.meets_mapEquiv_iff]
    exact h𝒜_skew M₁ hM₁ M₂ hM₂ (fun h ↦ hne (congrArg _ h))
  have hℬ'_skew : ∀ L₁ ∈ ℬ', ∀ L₂ ∈ ℬ', L₁ ≠ L₂ → ¬ L₁.Meets L₂ := by
    intro L₁ h1 L₂ h2 hne
    obtain ⟨M₁, hM₁, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨M₂, hM₂, rfl⟩ := Finset.mem_image.mp h2
    rw [ProjLine.meets_mapEquiv_iff]
    exact hℬ_skew M₁ hM₁ M₂ hM₂ (fun h ↦ hne (congrArg _ h))
  let g₁ := MvPolynomial.linearSubst N g
  let g₀ := planeRestrict g₁
  have hg₀_hom : g₀.IsHomogeneous e := isHomogeneous_planeRestrict (hg_hom.linearSubst N)
  have hℒ'_g₁ : ∀ L' ∈ ℒ', VanishesOnLine g₁ L' := by
    intro L' hL'
    rw [hℒ'_eq] at hL'
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hL'
    have hmat : LinearMap.toMatrix' eqv.symm.toLinearMap = N := by
      ext i j; simp [eqv, LinearMap.toMatrix'_apply, Matrix.mulVec_single]
    rw [show g₁ = MvPolynomial.linearSubst (LinearMap.toMatrix' eqv.symm.toLinearMap) g by
      rw [hmat]]
    exact (vanishesOnLine_linearSubst_symm_iff eqv g L).mpr (hℒ_sub L hL)
  have hℒ'_avoid : ∀ L' ∈ ℒ',
      ¬ VanishesOnLine (MvPolynomial.X (Fin.last 3) : MvPolynomial (Fin 4) K) L' := by
    intro L' hL' hvan
    rw [hℒ'_eq] at hL'
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hL'
    have hmem : eqv (repVec L) ∈ (L.mapEquiv eqv).val := by
      rw [ProjLine.mem_mapEquiv_iff, eqv.symm_apply_apply]; exact hrepVec_mem L
    have h0 := (vanishesOnLine_iff.mp hvan) _ hmem
    rw [MvPolynomial.eval_X] at h0
    exact hN_bad (repVec L) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hL)) h0
  have hhit : ∀ L' ∈ ℒ', ∃ w : Fin 3 → K, w ≠ 0 ∧ Fin.snoc w 0 ∈ L'.val := by
    intro L' _
    obtain ⟨u, v, hli, hEq⟩ := L'.exists_basis
    let a := u 3
    let b := v 3
    by_cases hab : a = 0 ∧ b = 0
    · refine ⟨fun i ↦ u i.castSucc, fun h0 ↦ hli.ne_zero (0 : Fin 2) ?_, ?_⟩
      · ext i; fin_cases i
        · exact congrFun h0 0
        · exact congrFun h0 1
        · exact congrFun h0 2
        · exact hab.1
      · have hu_eq : Fin.snoc (fun i : Fin 3 ↦ u i.castSucc) (0 : K) = u := by
          ext i; fin_cases i
          · rfl
          · rfl
          · rfl
          · exact hab.1.symm
        rw [hu_eq, hEq]; exact (ProjLine.mem_ofBasis_iff hli).mpr ⟨1, 0, by simp⟩
    · let z := b • u - a • v
      have hz_mem : z ∈ L'.val := by
        rw [hEq]; exact (ProjLine.mem_ofBasis_iff hli).mpr ⟨b, -a, by simp [z, sub_eq_add_neg]⟩
      have hz_ne : z ≠ 0 := by
        intro hz0
        have hcomb : ∑ i : Fin 2, (![b, -a] i) • (![u, v] i) = 0 := by
          simpa [Fin.sum_univ_two, z, sub_eq_add_neg, neg_smul] using hz0
        have hzero := (Fintype.linearIndependent_iff.mp hli) ![b, -a] hcomb
        exact hab ⟨neg_eq_zero.mp (hzero 1), hzero 0⟩
      have hz3 : z 3 = 0 := by simp [z, a, b]; ring
      let w : Fin 3 → K := fun i ↦ z i.castSucc
      have hsnoc : Fin.snoc w (0 : K) = z := by
        ext i; fin_cases i
        · rfl
        · rfl
        · rfl
        · exact hz3.symm
      refine ⟨w, fun hw0 ↦ hz_ne (by rw [← hsnoc, hw0]; ext i; fin_cases i <;> rfl), hsnoc ▸ hz_mem⟩
  choose wL hwL_ne hwL_mem using hhit
  let fMap : ProjLine K → ℙ K (Fin 3 → K) := fun L' ↦
    if h : L' ∈ ℒ' then Projectivization.mk K (wL L' h) (hwL_ne L' h)
    else Projectivization.mk K ![1, 0, 0] (fun h0 ↦ one_ne_zero (congrFun h0 0))
  have hfMap_inj : Set.InjOn fMap ℒ' := by
    intro L₁' h1 L₂' h2 hEq
    by_contra hne
    have h1' : L₁' ∈ ℒ' := Finset.mem_coe.mp h1
    have h2' : L₂' ∈ ℒ' := Finset.mem_coe.mp h2
    simp only [fMap, h1', h2', ↓reduceDIte] at hEq
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp hEq
    have hsnoc_eq : Fin.snoc (wL L₁' h1') (0 : K) = c • Fin.snoc (wL L₂' h2') (0 : K) := by
      ext i; fin_cases i
      · exact congrFun hc.symm 0
      · exact congrFun hc.symm 1
      · exact congrFun hc.symm 2
      · change (0 : K) = c * 0; simp
    let y₁ : Fin 4 → K := Fin.snoc (wL L₁' h1') (0 : K)
    have hy₁_ne : y₁ ≠ 0 := fun h0 ↦ hwL_ne L₁' h1' (funext fun i ↦ by
      have := congrFun h0 i.castSucc; simpa [y₁] using this)
    have hy₁_L₂ : y₁ ∈ L₂'.val := by
      change Fin.snoc (wL L₁' h1') (0 : K) ∈ L₂'.val
      rw [hsnoc_eq]; exact Submodule.smul_mem _ c (hwL_mem L₂' h2')
    rw [hℒ'_eq] at h1' h2'
    obtain ⟨L₁, hL₁, rfl⟩ := Finset.mem_image.mp h1'
    obtain ⟨L₂, hL₂, rfl⟩ := Finset.mem_image.mp h2'
    have hLne : L₁ ≠ L₂ := fun h ↦ hne (congrArg _ h)
    let z₁ := N.mulVec y₁
    have hz₁_ne : z₁ ≠ 0 := fun h0 ↦ hy₁_ne (by
      calc y₁ = (N⁻¹ * N).mulVec y₁ := by rw [hNinv_mul, Matrix.one_mulVec]
        _ = N⁻¹.mulVec z₁ := by rw [← Matrix.mulVec_mulVec]
        _ = 0 := by rw [h0, Matrix.mulVec_zero])
    have hz₁_1 : z₁ ∈ L₁.val := (ProjLine.mem_mapEquiv_iff eqv L₁).mp (hwL_mem _ _)
    have hz₁_2 : z₁ ∈ L₂.val := (ProjLine.mem_mapEquiv_iff eqv L₂).mp hy₁_L₂
    have hex_i : ∃ v : Fin 4 → K, v ∈ L₁.val ∧ v ∈ L₂.val ∧ v ≠ 0 := ⟨z₁, hz₁_1, hz₁_2, hz₁_ne⟩
    have hpv_spec : pairVec (L₁, L₂) ∈ L₁.val ∧ pairVec (L₁, L₂) ∈ L₂.val ∧
        pairVec (L₁, L₂) ≠ 0 := by
      simpa [pairVec, hex_i] using Classical.choose_spec hex_i
    have hdim_i : Module.finrank K ↥(L₁.val ⊓ L₂.val) = 1 := by
      have hlt : L₁.val ⊓ L₂.val < L₁.val := lt_of_le_of_ne inf_le_left fun hEq ↦ hLne
        (Subtype.ext (Submodule.eq_of_le_of_finrank_eq (hEq ▸ inf_le_right)
            (by rw [L₁.property, L₂.property])))
      have hle1 : Module.finrank K ↥(L₁.val ⊓ L₂.val) < 2 := by
        have := Submodule.finrank_lt_finrank_of_lt hlt; rwa [L₁.property] at this
      have hpos : 0 < Module.finrank K ↥(L₁.val ⊓ L₂.val) :=
        Module.finrank_pos_iff_exists_ne_zero.mpr
          ⟨⟨z₁, hz₁_1, hz₁_2⟩, fun h0 ↦ hz₁_ne (congrArg Subtype.val h0)⟩
      omega
    have hspan_top : Submodule.span K ({⟨z₁, hz₁_1, hz₁_2⟩} : Set ↥(L₁.val ⊓ L₂.val)) = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [hdim_i, finrank_span_singleton (fun h0 ↦ hz₁_ne (congrArg Subtype.val h0))]
    have hpv_span : (⟨pairVec (L₁, L₂), hpv_spec.1, hpv_spec.2.1⟩ : ↥(L₁.val ⊓ L₂.val)) ∈
        Submodule.span K ({⟨z₁, hz₁_1, hz₁_2⟩} : Set ↥(L₁.val ⊓ L₂.val)) := by
            rw [hspan_top]; trivial
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hpv_span
    have hpv_eq : pairVec (L₁, L₂) = t • z₁ := (congrArg Subtype.val ht).symm
    have hbad := hN_bad (pairVec (L₁, L₂)) (Finset.mem_union_right _
      (Finset.mem_image_of_mem pairVec (Finset.mem_product.mpr ⟨hL₁, hL₂⟩)))
    rw [hpv_eq, Matrix.mulVec_smul] at hbad
    have hz1_y : N⁻¹.mulVec z₁ = y₁ := by simp [z₁, Matrix.mulVec_mulVec, hNinv_mul]
    rw [hz1_y] at hbad
    have hy₁_3 : y₁ 3 = 0 := by
      dsimp only [y₁]
      exact Fin.snoc_last (α := fun _ ↦ K) (0 : K) _
    simp only [Pi.smul_apply, smul_eq_mul, hy₁_3, mul_zero] at hbad
    exact hbad rfl
  let S : Finset (ℙ K (Fin 3 → K)) := ℒ'.image fMap
  have hS_card : #S = #ℒ' := Finset.card_image_of_injOn hfMap_inj
  have hS_hit : ∀ p ∈ S, ∃ L' ∈ ℒ', Fin.snoc p.rep 0 ∈ L'.val := by
    intro p hp
    obtain ⟨L', hL', rfl⟩ := Finset.mem_image.mp hp
    refine ⟨L', hL', ?_⟩
    simp only [fMap, hL', ↓reduceDIte]
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp
      (Projectivization.mk_rep (Projectivization.mk K (wL L' hL') (hwL_ne L' hL')))
    have hsn : Fin.snoc (Projectivization.mk K (wL L' hL') (hwL_ne L' hL')).rep (0 : K) =
        c • Fin.snoc (wL L' hL') (0 : K) := by
      ext i; fin_cases i
      · exact congrFun hc.symm 0
      · exact congrFun hc.symm 1
      · exact congrFun hc.symm 2
      · change (0 : K) = c * 0; simp
    rw [hsn]
    exact Submodule.smul_mem _ c (hwL_mem L' hL')
  have hS_g₀ : ∀ p ∈ S, MvPolynomial.eval p.rep g₀ = 0 := by
    intro p hp
    obtain ⟨L', hL', hpL'⟩ := hS_hit p hp
    change MvPolynomial.eval p.rep (planeRestrict g₁) = 0
    rw [← dropLast_three_eq_planeRestrict, eval_dropLast]
    exact (vanishesOnLine_iff.mp (hℒ'_g₁ L' hL')) _ hpL'
  let d := #𝒜' + #ℬ'
  have hS_le_d : #S ≤ d := by
    rw [hS_card]; exact Finset.card_union_le 𝒜' ℬ'
  have hstepA := sum_hilbPt_le_hilbLine ℒ' S hS_hit hℒ'_avoid d
  have hstepB := hilbLine_le_sub_incidences 𝒜' ℬ' h𝒜'_skew hℬ'_skew
  have habel := abel_sum_hilbPt S hS_le_d
  let I₀' := #((𝒜' ×ˢ ℬ').filter fun x ↦ x.1 ≠ x.2 ∧ x.1.Meets x.2)
  have hI₀_le : I₀' ≤ ∑ j ∈ Finset.range (#S + 1), j * deltaPt S j := by
    have hB : hilbLine ℒ' d + I₀' ≤ #S * (d + 1) := by
      rw [hS_card]; exact hstepB
    omega
  have hdavis := sum_mul_deltaPt_le he hg₀_hom hg0_irr S hS_g₀
  have hI₀_eq : I₀' = #((𝒜 ×ˢ ℬ).filter fun x ↦ x.1 ≠ x.2 ∧ x.1.Meets x.2) := by
    let φ : ProjLine K × ProjLine K → ProjLine K × ProjLine K :=
      fun x ↦ (x.1.mapEquiv eqv, x.2.mapEquiv eqv)
    have hφ_inj : Function.Injective φ := fun x y h ↦ Prod.ext
      (ProjLine.mapEquiv_injective eqv (congrArg Prod.fst h))
      (ProjLine.mapEquiv_injective eqv (congrArg Prod.snd h))
    have himg : ((𝒜 ×ˢ ℬ).filter fun x ↦ x.1 ≠ x.2 ∧ x.1.Meets x.2).image φ =
        (𝒜' ×ˢ ℬ').filter fun x ↦ x.1 ≠ x.2 ∧ x.1.Meets x.2 := by
      ext ⟨L', M'⟩
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, φ, 𝒜', ℬ']
      constructor
      · rintro ⟨⟨L, M⟩, ⟨⟨hL, hM⟩, hne, hmt⟩, hEq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        exact ⟨⟨⟨L, hL, rfl⟩, ⟨M, hM, rfl⟩⟩, fun h ↦ hne (ProjLine.mapEquiv_injective eqv h),
          (ProjLine.meets_mapEquiv_iff eqv L M).mpr hmt⟩
      · rintro ⟨⟨⟨L, hL, rfl⟩, ⟨M, hM, rfl⟩⟩, hne, hmt⟩
        exact ⟨(L, M), ⟨⟨hL, hM⟩, fun h ↦ hne (congrArg _ h),
          (ProjLine.meets_mapEquiv_iff eqv L M).mp hmt⟩, rfl⟩
    change #((𝒜' ×ˢ ℬ').filter fun x ↦ x.1 ≠ x.2 ∧ x.1.Meets x.2) = _
    rw [← himg, Finset.card_image_of_injective _ hφ_inj]
  have hdiag : #((𝒜 ×ˢ ℬ).filter fun x ↦ x.1.Meets x.2) ≤
      #((𝒜 ×ˢ ℬ).filter fun x ↦ x.1 ≠ x.2 ∧ x.1.Meets x.2) + #𝒜 := by
    have hsub : ((𝒜 ×ˢ ℬ).filter fun x ↦ x.1.Meets x.2) ⊆
        ((𝒜 ×ˢ ℬ).filter fun x ↦ x.1 ≠ x.2 ∧ x.1.Meets x.2) ∪
          𝒜.image (fun L ↦ (L, L)) := by
      intro x hx
      obtain ⟨hxAB, hmt⟩ := Finset.mem_filter.mp hx
      by_cases hEq : x.1 = x.2
      · exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨x.1, (Finset.mem_product.mp hxAB).1, Prod.ext rfl hEq⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxAB, hEq, hmt⟩)
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _))
  have hS_le_AB : #S ≤ #𝒜 + #ℬ := by
    rw [hS_card, hℒ'_card]; exact Finset.card_union_le 𝒜 ℬ
  have h2e_le : 2 * e * I₀' ≤ (#𝒜 + #ℬ) ^ 2 + 6 * e ^ 2 * (#𝒜 + #ℬ) + 18 * e ^ 4 := by
    have h1 : 2 * e * I₀' ≤ 2 * e * ∑ j ∈ Finset.range (#S + 1), j * deltaPt S j :=
      Nat.mul_le_mul_left _ hI₀_le
    have h2 : #S ^ 2 ≤ (#𝒜 + #ℬ) ^ 2 := Nat.pow_le_pow_left hS_le_AB 2
    have h3 : 6 * e ^ 2 * #S ≤ 6 * e ^ 2 * (#𝒜 + #ℬ) := Nat.mul_le_mul_left _ hS_le_AB
    omega
  have hdiag_mul : 2 * e * #𝒜 ≤ 2 * e ^ 2 * (#𝒜 + #ℬ) := by
    have he1 : e ≤ e ^ 2 := by nlinarith
    nlinarith
  have hdiag' := Nat.mul_le_mul_left (2 * e) hdiag
  rw [mul_add, ← hI₀_eq] at hdiag'
  calc 2 * e * #((𝒜 ×ˢ ℬ).filter fun x ↦ x.1.Meets x.2)
      ≤ 2 * e * I₀' + 2 * e * #𝒜 := hdiag'
    _ ≤ ((#𝒜 + #ℬ) ^ 2 + 6 * e ^ 2 * (#𝒜 + #ℬ) + 18 * e ^ 4) +
          2 * e ^ 2 * (#𝒜 + #ℬ) := Nat.add_le_add h2e_le hdiag_mul
    _ = (#𝒜 + #ℬ) ^ 2 + 8 * e ^ 2 * (#𝒜 + #ℬ) + 18 * e ^ 4 := by ring

end LineHilbertProof

end Projectivization
