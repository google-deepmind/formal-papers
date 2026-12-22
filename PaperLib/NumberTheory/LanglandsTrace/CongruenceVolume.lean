module

public import PaperLib.NumberTheory.LanglandsTrace.CongruenceBottomRow

import Mathlib.Data.Nat.Totient
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Count
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Index

/-!
# Congruence Projective Index Ratio and Hyperbolic One-Cusp Signature

For every cofinite one-cusp Fuchsian group $\Gamma \le \mathrm{GL}_2(\mathbb{R})$ lying between
$\Gamma_0(N)$ ($N = h^2 Q$, $h \mid 24$, $Q$ squarefree) and its normalizer:

- Stabilizer inclusion $\mathrm{Stab}_\Gamma(\infty) \le \Gamma_0(N)$ and cusp-label bijection
  identifying $[\Gamma : \Gamma_0(N)] = \sum_{g \mid N} \varphi(\gcd(g, N/g))$.
- Exact projective index ratio via prime-power factorization.
- Explicit genus-zero signature $(0; m_1, \dots, m_\ell)$ with $m_i \in \{2, 3, 4\}$ realizing
  the Gauss–Bonnet volume.
- Master theorem `AutomorphicForm.congruence_oneCusp_structure` packaging all structural data.
-/

@[expose] public section

namespace AutomorphicForm

open PaperLib.AutomorphicForm

section CongruenceVolumeHelpers

open Complex Filter Matrix Matrix.SpecialLinearGroup OnePoint Real Set Subgroup
open scoped MatrixGroups

private abbrev gamma0Sub (N : ℕ) : Subgroup (GL (Fin 2) ℝ) :=
  (↑(CongruenceSubgroup.Gamma0 N) : Subgroup (GL (Fin 2) ℝ))

private lemma neg_one_mem_gamma0Sub (N : ℕ) : (-1 : GL (Fin 2) ℝ) ∈ gamma0Sub N := by
  change (-1 : GL (Fin 2) ℝ) ∈ Subgroup.map (mapGL ℝ) (CongruenceSubgroup.Gamma0 N)
  rw [Subgroup.mem_map]
  refine ⟨-1, ?_, ?_⟩
  · simp [CongruenceSubgroup.Gamma0_mem]
  · ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma upperRightHom_int_mem_gamma0Sub (N : ℕ) (k : ℤ) :
    Matrix.GeneralLinearGroup.upperRightHom (k : ℝ) ∈ gamma0Sub N := by
  change Matrix.GeneralLinearGroup.upperRightHom (k : ℝ) ∈
    Subgroup.map (mapGL ℝ) (CongruenceSubgroup.Gamma0 N)
  rw [Subgroup.mem_map]
  refine ⟨ModularGroup.T ^ k, ?_, ?_⟩
  · simp [CongruenceSubgroup.Gamma0_mem, ModularGroup.coe_T_zpow]
  · ext i j
    simp only [mapGL_coe_matrix, algebraMap_int_eq, map_apply_coe, Int.coe_castRingHom,
      Matrix.map_apply, ModularGroup.coe_T_zpow]
    fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.upperRightHom]

private lemma isCusp_mono {H K : Subgroup (GL (Fin 2) ℝ)} (hHK : H ≤ K) {c : OnePoint ℝ}
    (hc : IsCusp c H) : IsCusp c K := by
  obtain ⟨g, hg, hpar, hfix⟩ := hc
  exact ⟨g, hHK hg, hpar, hfix⟩

private lemma stab_infty_le_gamma0Sub {N h Q : ℕ} {Γ : Subgroup (GL (Fin 2) ℝ)}
    (hΓ : IsCofiniteOneCuspGroup Γ) (hcong : IsBetweenGamma0AndNormalizer N Γ)
    (hh : 0 < h) (hh24 : h ∣ 24) (hQ : 0 < Q) (hQsq : Squarefree Q) (hN : N = h ^ 2 * Q)
    {p : GL (Fin 2) ℝ} (hp : p ∈ Γ) (hp10 : (p : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0) :
    p ∈ gamma0Sub N := by
  have hp_norm : p ∈ normSL (h ^ 2 * Q) := hN ▸ le_normSL hΓ hcong hp
  have hdisc : DiscreteTopology Γ.strictPeriods := by
    by_contra hnot
    have h0 : Γ.strictWidthInfty = 0 := by simp [Subgroup.strictWidthInfty, hnot]
    linarith [hΓ.strictWidthInfty_eq_one]
  have hper : Γ.strictPeriods = AddSubgroup.zmultiples 1 := by
    rw [@Subgroup.strictPeriods_eq_zmultiples_strictWidthInfty Γ hdisc,
      hΓ.strictWidthInfty_eq_one]
  rcases normSL_fix_infty_entries hh hh24 hQ hQsq hp_norm hp10 with ⟨h00, h11⟩ | ⟨h00, h11⟩
  · have hup : p = Matrix.GeneralLinearGroup.upperRightHom (p 0 1) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.GeneralLinearGroup.upperRightHom, h00, h11, hp10]
    have hmem : p 0 1 ∈ Γ.strictPeriods := by
      rw [Subgroup.mem_strictPeriods_iff, ← hup]; exact hp
    rw [hper, AddSubgroup.mem_zmultiples_iff] at hmem
    obtain ⟨k, hk⟩ := hmem
    rw [hup, ← hk, zsmul_eq_mul, mul_one]
    exact upperRightHom_int_mem_gamma0Sub N k
  · let q : GL (Fin 2) ℝ := (-1 : GL (Fin 2) ℝ) * p
    have hq_mem : q ∈ Γ := Γ.mul_mem (hcong.gamma0_le (neg_one_mem_gamma0Sub N)) hp
    have hq_ent (i j : Fin 2) : q i j = -p i j := by
      change (((-1 : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
        (p : Matrix (Fin 2) (Fin 2) ℝ)) i j = -p i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hup : q = Matrix.GeneralLinearGroup.upperRightHom (q 0 1) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.GeneralLinearGroup.upperRightHom, hq_ent, h00, h11, hp10]
    have hmem : q 0 1 ∈ Γ.strictPeriods := by
      rw [Subgroup.mem_strictPeriods_iff, ← hup]; exact hq_mem
    rw [hper, AddSubgroup.mem_zmultiples_iff] at hmem
    obtain ⟨k, hk⟩ := hmem
    have hq0 : q ∈ gamma0Sub N := by
      rw [hup, ← hk, zsmul_eq_mul, mul_one]
      exact upperRightHom_int_mem_gamma0Sub N k
    have hp_eq : p = (-1 : GL (Fin 2) ℝ) * q := by simp [q]
    rw [hp_eq]
    exact Subgroup.mul_mem _ (neg_one_mem_gamma0Sub N) hq0

private lemma index_gamma0Sub_in_group {N h Q : ℕ} {Γ : Subgroup (GL (Fin 2) ℝ)}
    (hΓ : IsCofiniteOneCuspGroup Γ) (hcong : IsBetweenGamma0AndNormalizer N Γ)
    (hh : 0 < h) (hh24 : h ∣ 24) (hQ : 0 < Q) (hQsq : Squarefree Q) (hN : N = h ^ 2 * Q) :
    (gamma0Sub N).relIndex Γ = ∑ g ∈ N.divisors, (Nat.gcd g (N / g)).totient := by
  have hN_pos : 0 < N := by rw [hN]; positivity
  have : NeZero N := ⟨hN_pos.ne'⟩
  have hchoose (g : Γ) : ∃ γ : SL(2, ℤ), mapGL ℝ γ • (∞ : OnePoint ℝ) = g.val⁻¹ • ∞ := by
    have hcusp : IsCusp (g.val⁻¹ • (∞ : OnePoint ℝ)) 𝒮ℒ :=
      isCusp_SL2Z_of_mem_normSL hh hh24 hQ hQsq (hN ▸ le_normSL hΓ hcong (Γ.inv_mem g.property))
    obtain ⟨γ, hγ⟩ := isCusp_SL2Z_iff'.mp hcusp
    exact ⟨γ, hγ.symm⟩
  let pick : Γ → SL(2, ℤ) := fun g ↦ (hchoose g).choose
  have hpick (g : Γ) : mapGL ℝ (pick g) • (∞ : OnePoint ℝ) = g.val⁻¹ • ∞ := (hchoose g).choose_spec
  let H : Subgroup Γ := (gamma0Sub N).subgroupOf Γ
  have hlabel_iff (g₁ g₂ : Γ) :
      TauCeti.gamma0CuspLabel N (pick g₁) = TauCeti.gamma0CuspLabel N (pick g₂) ↔
        g₁⁻¹ * g₂ ∈ H := by
    rw [TauCeti.gamma0CuspLabel_eq_iff, Subgroup.cuspOrbitOfSL2Z_eq_iff]
    constructor
    · rintro ⟨m, hm, h10⟩
      let w : SL(2, ℤ) := (pick g₁)⁻¹ * m * pick g₂
      have hw10 : ((mapGL ℝ w : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := by
        simp only [mapGL_coe_matrix, algebraMap_int_eq, map_apply_coe, Int.coe_castRingHom,
          Matrix.map_apply]
        change ((w 1 0 : ℤ) : ℝ) = 0
        rw [show w 1 0 = 0 from h10, Int.cast_zero]
      have hfix : mapGL ℝ ((pick g₁)⁻¹ * m * pick g₂) • (∞ : OnePoint ℝ) = ∞ :=
        smul_infty_eq_self_iff.mpr hw10
      rw [map_mul, map_mul, map_inv, mul_smul, mul_smul, hpick g₂] at hfix
      have hsmul : (g₁.val * mapGL ℝ m * g₂.val⁻¹) • (∞ : OnePoint ℝ) = ∞ := by
        have h1 : mapGL ℝ (pick g₁) •
            ((mapGL ℝ (pick g₁))⁻¹ • (mapGL ℝ m • (g₂.val⁻¹ • ∞))) =
            mapGL ℝ (pick g₁) • ∞ := congrArg (mapGL ℝ (pick g₁) • ·) hfix
        rw [smul_inv_smul, hpick g₁] at h1
        rw [mul_smul, mul_smul, h1, smul_inv_smul]
      have hm_mem : mapGL ℝ m ∈ gamma0Sub N := Subgroup.mem_map.mpr ⟨m, hm, rfl⟩
      have hu_mem : g₁.val * mapGL ℝ m * g₂.val⁻¹ ∈ Γ :=
        Γ.mul_mem (Γ.mul_mem g₁.property (hcong.gamma0_le hm_mem)) (Γ.inv_mem g₂.property)
      have hu0 : g₁.val * mapGL ℝ m * g₂.val⁻¹ ∈ gamma0Sub N :=
        stab_infty_le_gamma0Sub hΓ hcong hh hh24 hQ hQsq hN hu_mem
          (smul_infty_eq_self_iff.mp hsmul)
      have hconj : g₁.val⁻¹ * (g₁.val * mapGL ℝ m * g₂.val⁻¹) * g₁.val ∈ gamma0Sub N := by
        have hnorm := Subgroup.mem_normalizer_iff.mp (hcong.le_normalizer (Γ.inv_mem g₁.property))
          (g₁.val * mapGL ℝ m * g₂.val⁻¹)
        simpa [inv_inv] using hnorm.mp hu0
      have hsimp : g₁.val⁻¹ * (g₁.val * mapGL ℝ m * g₂.val⁻¹) * g₁.val =
          mapGL ℝ m * (g₂.val⁻¹ * g₁.val) := by
        group
      rw [hsimp] at hconj
      have h21 : g₂.val⁻¹ * g₁.val ∈ gamma0Sub N := by
        have := Subgroup.mul_mem _ (Subgroup.inv_mem _ hm_mem) hconj
        simpa [mul_assoc] using this
      have h12 : g₁.val⁻¹ * g₂.val ∈ gamma0Sub N := by
        have := Subgroup.inv_mem _ h21
        simpa [_root_.mul_inv_rev] using this
      exact h12
    · intro hmem
      have h12 : g₁.val⁻¹ * g₂.val ∈ gamma0Sub N := hmem
      obtain ⟨m, hm, hm_eq⟩ := Subgroup.mem_map.mp h12
      refine ⟨m, hm, ?_⟩
      have hfix : mapGL ℝ ((pick g₁)⁻¹ * m * pick g₂) • (∞ : OnePoint ℝ) = ∞ := by
        calc mapGL ℝ ((pick g₁)⁻¹ * m * pick g₂) • (∞ : OnePoint ℝ)
            = (mapGL ℝ (pick g₁))⁻¹ • (mapGL ℝ m • (mapGL ℝ (pick g₂) • ∞)) := by
              rw [map_mul, map_mul, map_inv, mul_smul, mul_smul]
          _ = (mapGL ℝ (pick g₁))⁻¹ • ((g₁.val⁻¹ * g₂.val) • (g₂.val⁻¹ • ∞)) := by
              rw [hpick g₂, hm_eq]
          _ = (mapGL ℝ (pick g₁))⁻¹ • (g₁.val⁻¹ • ∞) := by
              congr 1; rw [← mul_smul, mul_assoc, mul_inv_cancel, mul_one]
          _ = (mapGL ℝ (pick g₁))⁻¹ • (mapGL ℝ (pick g₁) • ∞) := by rw [← hpick g₁]
          _ = ∞ := inv_smul_smul _ _
      have h10R : ((mapGL ℝ ((pick g₁)⁻¹ * m * pick g₂) : GL (Fin 2) ℝ) :
          Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := smul_infty_eq_self_iff.mp hfix
      simp only [mapGL_coe_matrix, algebraMap_int_eq, map_apply_coe, Int.coe_castRingHom,
        Matrix.map_apply] at h10R
      exact_mod_cast h10R
  let f : Γ ⧸ H → Σ g : N.divisors, (ZMod (Nat.gcd g (N / g)))ˣ :=
    Quotient.lift (fun g : Γ ↦ TauCeti.gamma0CuspLabel N (pick g)) (fun g₁ g₂ hr ↦ by
      have hmem : g₁⁻¹ * g₂ ∈ H := (QuotientGroup.leftRel_apply).mp hr
      exact (hlabel_iff g₁ g₂).mpr hmem)
  have hf_bij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      rcases Quotient.exists_rep x with ⟨g₁, rfl⟩
      rcases Quotient.exists_rep y with ⟨g₂, rfl⟩
      exact QuotientGroup.eq.mpr ((hlabel_iff g₁ g₂).mp hxy)
    · intro lbl
      obtain ⟨γ, rfl⟩ := TauCeti.gamma0CuspLabel_surjective lbl
      have hcusp_Γ : IsCusp (mapGL ℝ γ • (∞ : OnePoint ℝ)) Γ :=
        isCusp_mono hcong.gamma0_le
          (isCusp_of_rat_gamma0GL hcong.one_le _ (isCusp_SL2Z_iff'.mpr ⟨γ, rfl⟩))
      obtain ⟨g, hg, hg_fix⟩ := hΓ.isSingleCuspAtInfty.exists_smul_eq_infty hcusp_Γ
      refine ⟨(⟨g, hg⟩ : Γ), ?_⟩
      change TauCeti.gamma0CuspLabel N (pick ⟨g, hg⟩) = TauCeti.gamma0CuspLabel N γ
      rw [TauCeti.gamma0CuspLabel_eq_iff, Subgroup.cuspOrbitOfSL2Z_eq_iff]
      refine ⟨1, Subgroup.one_mem _, ?_⟩
      have hfix : mapGL ℝ ((pick ⟨g, hg⟩)⁻¹ * 1 * γ) • (∞ : OnePoint ℝ) = ∞ := by
        rw [mul_one, map_mul, map_inv, mul_smul]
        have heq : mapGL ℝ γ • (∞ : OnePoint ℝ) = g⁻¹ • ∞ := by
          calc mapGL ℝ γ • (∞ : OnePoint ℝ) = g⁻¹ • (g • (mapGL ℝ γ • ∞)) :=
                (inv_smul_smul g _).symm
            _ = g⁻¹ • ∞ := by rw [hg_fix]
        rw [heq, ← hpick ⟨g, hg⟩, inv_smul_smul]
      have h10R : ((mapGL ℝ ((pick ⟨g, hg⟩)⁻¹ * 1 * γ) : GL (Fin 2) ℝ) :
          Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := smul_infty_eq_self_iff.mp hfix
      simp only [mapGL_coe_matrix, algebraMap_int_eq, map_apply_coe, Int.coe_castRingHom,
        Matrix.map_apply] at h10R
      exact_mod_cast h10R
  have hrel : (gamma0Sub N).relIndex Γ = Nat.card (Γ ⧸ H) := rfl
  rw [hrel, Nat.card_congr (Equiv.ofBijective f hf_bij), Nat.card_sigma,
    ← Finset.sum_coe_sort N.divisors]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have : NeZero (Nat.gcd g (N / g)) :=
    ⟨Nat.gcd_ne_zero_left (Nat.ne_of_gt (Nat.pos_of_mem_divisors g.property))⟩
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

private def cuspCountFn (n : ℕ) : ℕ :=
  ∑ g ∈ n.divisors, (Nat.gcd g (n / g)).totient

private lemma cuspCountFn_mul_of_coprime {a b : ℕ} (hab : Nat.Coprime a b) :
    cuspCountFn (a * b) = cuspCountFn a * cuspCountFn b := by
  by_cases ha : a = 0
  · subst ha; simp [cuspCountFn]
  by_cases hb : b = 0
  · subst hb; simp [cuspCountFn]
  dsimp [cuspCountFn]
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine (Finset.sum_bij (fun p _ ↦ p.1 * p.2) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
    (fun d hd ↦ ?_) (fun p hp ↦ ?_)).symm
  · rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    exact Nat.mem_divisors.mpr ⟨mul_dvd_mul (Nat.dvd_of_mem_divisors h1)
      (Nat.dvd_of_mem_divisors h2), mul_ne_zero ha hb⟩
  · rcases Finset.mem_product.mp hp₁ with ⟨h11, h12⟩
    rcases Finset.mem_product.mp hp₂ with ⟨h21, h22⟩
    have hd1 : p₁.1 ∣ a := Nat.dvd_of_mem_divisors h11
    have hd2 : p₁.2 ∣ b := Nat.dvd_of_mem_divisors h12
    have hd1' : p₂.1 ∣ a := Nat.dvd_of_mem_divisors h21
    have hd2' : p₂.2 ∣ b := Nat.dvd_of_mem_divisors h22
    have hc12 : Nat.Coprime p₁.1 p₂.2 := hab.coprime_dvd_left hd1 |>.coprime_dvd_right hd2'
    have hc21 : Nat.Coprime p₂.1 p₁.2 := hab.coprime_dvd_left hd1' |>.coprime_dvd_right hd2
    have h_a : p₁.1 = p₂.1 := Nat.dvd_antisymm
      (hc12.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right p₁.1 p₁.2))
      (hc21.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right p₂.1 p₂.2))
    have hp1_pos : 0 < p₁.1 := Nat.pos_of_mem_divisors h11
    exact Prod.ext h_a (Nat.eq_of_mul_eq_mul_left hp1_pos (h_a ▸ heq))
  · have hd_dvd : d ∣ a * b := Nat.dvd_of_mem_divisors hd
    let d1 := Nat.gcd d a
    let d2 := Nat.gcd d b
    have hmul : d1 * d2 = d := by
      have hcop_d : Nat.Coprime d1 d2 :=
        hab.coprime_dvd_left (Nat.gcd_dvd_right d a) |>.coprime_dvd_right (Nat.gcd_dvd_right d b)
      have hdvd1 : d1 * d2 ∣ d := hcop_d.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left d a)
        (Nat.gcd_dvd_left d b)
      have hdd : d ∣ d1 * d2 := by
        have h2 : d ∣ d1 * b := by
          have : Nat.gcd d a * b = Nat.gcd (d * b) (a * b) := (Nat.gcd_mul_right d b a).symm
          rw [this]
          exact Nat.dvd_gcd (dvd_mul_right d b) hd_dvd
        have h3 : d / d1 ∣ b := by
          have h1' : d1 * (d / d1) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d a)
          have h4 : d1 * (d / d1) ∣ d1 * b := h1'.symm ▸ h2
          exact (Nat.mul_dvd_mul_iff_left
            (Nat.gcd_pos_of_pos_right d (Nat.pos_of_ne_zero ha))).mp h4
        have h4 : d / d1 ∣ d2 := Nat.dvd_gcd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d a)) h3
        have := mul_dvd_mul_left d1 h4
        rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left d a)] at this
      exact Nat.dvd_antisymm hdvd1 hdd
    refine ⟨(d1, d2), Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d a, ha⟩,
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d b, hb⟩⟩, hmul⟩
  · rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    have hd1 : p.1 ∣ a := Nat.dvd_of_mem_divisors h1
    have hd2 : p.2 ∣ b := Nat.dvd_of_mem_divisors h2
    have hdiv : (a * b) / (p.1 * p.2) = (a / p.1) * (b / p.2) := by
      have hp_pos : 0 < p.1 * p.2 :=
        Nat.mul_pos (Nat.pos_of_mem_divisors h1) (Nat.pos_of_mem_divisors h2)
      apply Nat.eq_of_mul_eq_mul_left hp_pos
      calc p.1 * p.2 * (a * b / (p.1 * p.2)) = a * b :=
            Nat.mul_div_cancel' (mul_dvd_mul hd1 hd2)
        _ = (p.1 * (a / p.1)) * (p.2 * (b / p.2)) := by
            rw [Nat.mul_div_cancel' hd1, Nat.mul_div_cancel' hd2]
        _ = p.1 * p.2 * (a / p.1 * (b / p.2)) := by ring
    rw [hdiv]
    have hc1 : Nat.Coprime p.1 (b / p.2) :=
      hab.coprime_dvd_left hd1 |>.coprime_dvd_right (Nat.div_dvd_of_dvd hd2)
    have hc2 : Nat.Coprime p.2 (a / p.1) :=
      hab.symm.coprime_dvd_left hd2 |>.coprime_dvd_right (Nat.div_dvd_of_dvd hd1)
    have hgcd : Nat.gcd (p.1 * p.2) ((a / p.1) * (b / p.2)) =
        Nat.gcd p.1 (a / p.1) * Nat.gcd p.2 (b / p.2) := by
      have hc12 : Nat.Coprime p.1 p.2 := hab.coprime_dvd_left hd1 |>.coprime_dvd_right hd2
      rw [Nat.gcd_comm, hc12.gcd_mul, hc1.symm.gcd_mul_right_cancel, hc2.symm.gcd_mul_left_cancel,
        Nat.gcd_comm _ p.1, Nat.gcd_comm _ p.2]
    have hcop_g : Nat.Coprime (Nat.gcd p.1 (a / p.1)) (Nat.gcd p.2 (b / p.2)) :=
      hab.coprime_dvd_left (dvd_trans (Nat.gcd_dvd_left _ _) hd1) |>.coprime_dvd_right
        (dvd_trans (Nat.gcd_dvd_left _ _) hd2)
    rw [hgcd, Nat.totient_mul hcop_g]

private lemma sum_range_totient_prime_pow {p : ℕ} (hp : p.Prime) (m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), (p ^ i).totient = p ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.totient_prime_pow hp (Nat.succ_pos k)]
    have hp1 : 1 ≤ p := hp.one_lt.le
    calc p ^ k + p ^ k * (p - 1) = p ^ k * (1 + (p - 1)) := by ring
      _ = p ^ k * p := by rw [Nat.add_sub_cancel' hp1]
      _ = p ^ (k + 1) := by rw [pow_succ]

private lemma cuspCountFn_prime_pow_odd {p : ℕ} (hp : p.Prime) (m : ℕ) :
    cuspCountFn (p ^ (2 * m + 1)) = 2 * p ^ m := by
  dsimp [cuspCountFn]
  rw [Nat.sum_divisors_prime_pow hp]
  have hgcd (i : ℕ) (hi : i ∈ Finset.range (2 * m + 2)) :
      Nat.gcd (p ^ i) (p ^ (2 * m + 1) / p ^ i) = p ^ min i (2 * m + 1 - i) := by
    have hle : i ≤ 2 * m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Nat.pow_div hle hp.pos]
    rcases le_total i (2 * m + 1 - i) with h | h
    · rw [min_eq_left h, Nat.gcd_eq_left (Nat.pow_dvd_pow p h)]
    · rw [min_eq_right h, Nat.gcd_eq_right (Nat.pow_dvd_pow p h)]
  rw [Finset.sum_congr rfl fun i hi ↦ by rw [hgcd i hi]]
  have hsplit : Finset.range (2 * m + 2) =
      Finset.range (m + 1) ∪ (Finset.range (m + 1)).image (fun j ↦ 2 * m + 1 - j) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
    constructor
    · intro hx
      by_cases hle : x < m + 1
      · exact Or.inl hle
      · exact Or.inr ⟨2 * m + 1 - x, by omega, by omega⟩
    · rintro (h | ⟨j, hj, rfl⟩) <;> omega
  have hdisj : Disjoint (Finset.range (m + 1))
      ((Finset.range (m + 1)).image (fun j ↦ 2 * m + 1 - j)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_range, Finset.mem_image] at hx1 hx2
    rcases hx2 with ⟨j, hj, rfl⟩
    omega
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_image (fun a ha b hb hab ↦ by
    simp only [Finset.mem_coe, Finset.mem_range] at ha hb; omega)]
  have hs1 : ∑ x ∈ Finset.range (m + 1), (p ^ min x (2 * m + 1 - x)).totient = p ^ m := by
    rw [← sum_range_totient_prime_pow hp m]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hlt : x < m + 1 := Finset.mem_range.mp hx
    rw [min_eq_left (by omega)]
  have hs2 : ∑ x ∈ Finset.range (m + 1),
      (p ^ min (2 * m + 1 - x) (2 * m + 1 - (2 * m + 1 - x))).totient = p ^ m := by
    rw [← sum_range_totient_prime_pow hp m]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hlt : x < m + 1 := Finset.mem_range.mp hx
    have hsub : 2 * m + 1 - (2 * m + 1 - x) = x := by omega
    rw [hsub, min_eq_right (by omega)]
  rw [hs1, hs2, two_mul]

private lemma cuspCountFn_prime_pow_even {p : ℕ} (hp : p.Prime) {m : ℕ} (hm : 1 ≤ m) :
    cuspCountFn (p ^ (2 * m)) = p ^ (m - 1) * (p + 1) := by
  dsimp [cuspCountFn]
  rw [Nat.sum_divisors_prime_pow hp]
  have hgcd (i : ℕ) (hi : i ∈ Finset.range (2 * m + 1)) :
      Nat.gcd (p ^ i) (p ^ (2 * m) / p ^ i) = p ^ min i (2 * m - i) := by
    have hle : i ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Nat.pow_div hle hp.pos]
    rcases le_total i (2 * m - i) with h | h
    · rw [min_eq_left h, Nat.gcd_eq_left (Nat.pow_dvd_pow p h)]
    · rw [min_eq_right h, Nat.gcd_eq_right (Nat.pow_dvd_pow p h)]
  rw [Finset.sum_congr rfl fun i hi ↦ by rw [hgcd i hi]]
  have hsplit : Finset.range (2 * m + 1) =
      insert m (Finset.range m ∪ (Finset.range m).image (fun j ↦ 2 * m - j)) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    constructor
    · intro hx
      rcases lt_trichotomy x m with hlt | rfl | hgt
      · exact Or.inr (Or.inl hlt)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨2 * m - x, by omega, by omega⟩)
    · rintro (rfl | h | ⟨j, hj, rfl⟩) <;> omega
  have hnotmem : m ∉ Finset.range m ∪ (Finset.range m).image (fun j ↦ 2 * m - j) := by
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_image, not_or, not_exists, not_and]
    exact ⟨lt_irrefl m, fun j hj hEq ↦ by omega⟩
  have hdisj : Disjoint (Finset.range m) ((Finset.range m).image (fun j ↦ 2 * m - j)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_range, Finset.mem_image] at hx1 hx2
    rcases hx2 with ⟨j, hj, rfl⟩
    omega
  rw [hsplit, Finset.sum_insert hnotmem, Finset.sum_union hdisj,
    Finset.sum_image (fun a ha b hb hab ↦ by
      simp only [Finset.mem_coe, Finset.mem_range] at ha hb; omega)]
  have hmid : min m (2 * m - m) = m := by omega
  have hs1 : ∑ x ∈ Finset.range m, (p ^ min x (2 * m - x)).totient = p ^ (m - 1) := by
    have hrm : Finset.range m = Finset.range (m - 1 + 1) := by congr 1; omega
    rw [hrm, ← sum_range_totient_prime_pow hp (m - 1)]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hlt : x < m := by have := Finset.mem_range.mp hx; omega
    rw [min_eq_left (by omega)]
  have hs2 : ∑ x ∈ Finset.range m,
      (p ^ min (2 * m - x) (2 * m - (2 * m - x))).totient = p ^ (m - 1) := by
    have hrm : Finset.range m = Finset.range (m - 1 + 1) := by congr 1; omega
    rw [hrm, ← sum_range_totient_prime_pow hp (m - 1)]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hlt : x < m := by have := Finset.mem_range.mp hx; omega
    have hsub : 2 * m - (2 * m - x) = x := by omega
    rw [hsub, min_eq_right (by omega)]
  rw [hmid, Nat.totient_prime_pow hp (by omega), hs1, hs2]
  have hp1 : 1 ≤ p := hp.one_lt.le
  calc p ^ (m - 1) * (p - 1) + (p ^ (m - 1) + p ^ (m - 1))
      = p ^ (m - 1) * ((p - 1) + 2) := by ring
    _ = p ^ (m - 1) * (p + 1) := by congr 1; omega

/-- Exact projective index ratio for a cofinite one-cusp congruence group of level $N = h^2 Q$. -/
theorem index_ratio_congruence_oneCusp {N h Q : ℕ} {Γ : Subgroup (GL (Fin 2) ℝ)}
    (hΓ : IsCofiniteOneCuspGroup Γ) (hcong : IsBetweenGamma0AndNormalizer N Γ)
    (hh : 0 < h) (hh24 : h ∣ 24) (hQ : 0 < Q) (hQsq : Squarefree Q) (hN : N = h ^ 2 * Q) :
    (((Γ ⊓ 𝒮ℒ).subgroupOf 𝒮ℒ).index : ℝ) / (((Γ ⊓ 𝒮ℒ).subgroupOf Γ).index : ℝ) =
      (h : ℝ) * ∏ p ∈ Q.primeFactors, ((p : ℝ) + 1) / 2 := by
  have hN_pos : 0 < N := by rw [hN]; positivity
  have hN_ne : N ≠ 0 := hN_pos.ne'
  have hSL_idx : (gamma0Sub N).relIndex 𝒮ℒ = (CongruenceSubgroup.Gamma0 N).index := by
    have hinj : Function.Injective (mapGL ℝ : SL(2, ℤ) →* GL (Fin 2) ℝ) := by
      intro g₁ g₂ hEq
      ext i j
      have hmat : ((mapGL ℝ g₁ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j =
          ((mapGL ℝ g₂ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j := by rw [hEq]
      simp only [mapGL_coe_matrix, algebraMap_int_eq, map_apply_coe, Int.coe_castRingHom,
        Matrix.map_apply] at hmat
      exact_mod_cast hmat
    change ((CongruenceSubgroup.Gamma0 N).map (mapGL ℝ)).relIndex (mapGL ℝ).range = _
    rw [MonoidHom.range_eq_map, Subgroup.relIndex_map_map_of_injective _ _ hinj,
      Subgroup.relIndex_top_right]
  have hΓ_idx : (gamma0Sub N).relIndex Γ = cuspCountFn N :=
    index_gamma0Sub_in_group hΓ hcong hh hh24 hQ hQsq hN
  have hle_SL : gamma0Sub N ≤ 𝒮ℒ := fun g hg ↦ by
    obtain ⟨γ, _, rfl⟩ := Subgroup.mem_map.mp hg
    exact ⟨γ, rfl⟩
  have hle_inf : gamma0Sub N ≤ Γ ⊓ 𝒮ℒ := le_inf hcong.gamma0_le hle_SL
  have htower_SL :=
    Subgroup.relIndex_mul_relIndex (gamma0Sub N) (Γ ⊓ 𝒮ℒ) 𝒮ℒ hle_inf inf_le_right
  have htower_Γ :=
    Subgroup.relIndex_mul_relIndex (gamma0Sub N) (Γ ⊓ 𝒮ℒ) Γ hle_inf inf_le_left
  have hmid_ne : (gamma0Sub N).relIndex (Γ ⊓ 𝒮ℒ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul, hSL_idx] at htower_SL
    have hfac := CongruenceSubgroup.Gamma0_index_eq_prod_factorization hN_ne
    rw [← htower_SL] at hfac
    have hpos : 0 < N.factorization.prod (fun p k ↦ p ^ (k - 1) * (p + 1)) := by
      rw [Finsupp.prod]
      exact Finset.prod_pos fun p hp ↦
        Nat.mul_pos (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _) (Nat.succ_pos p)
    omega
  have hratio_eq :
      (((Γ ⊓ 𝒮ℒ).subgroupOf 𝒮ℒ).index : ℝ) / (((Γ ⊓ 𝒮ℒ).subgroupOf Γ).index : ℝ) =
        ((CongruenceSubgroup.Gamma0 N).index : ℝ) / (cuspCountFn N : ℝ) := by
    have h1 : (((gamma0Sub N).relIndex (Γ ⊓ 𝒮ℒ) : ℝ) * (((Γ ⊓ 𝒮ℒ).subgroupOf 𝒮ℒ).index : ℝ)) =
        ((CongruenceSubgroup.Gamma0 N).index : ℝ) := by
      rw [← hSL_idx, ← htower_SL]; push_cast; rfl
    have h2 : (((gamma0Sub N).relIndex (Γ ⊓ 𝒮ℒ) : ℝ) * (((Γ ⊓ 𝒮ℒ).subgroupOf Γ).index : ℝ)) =
        (cuspCountFn N : ℝ) := by
      rw [← hΓ_idx, ← htower_Γ]; push_cast; rfl
    have hmidR : ((gamma0Sub N).relIndex (Γ ⊓ 𝒮ℒ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmid_ne
    rw [← h1, ← h2, mul_div_mul_left _ _ hmidR]
  rw [hratio_eq]
  have hnum : ((CongruenceSubgroup.Gamma0 N).index : ℝ) =
      ∏ p ∈ N.primeFactors,
        ((p : ℝ) ^ (N.factorization p - 1) * ((p : ℝ) + 1)) := by
    rw [CongruenceSubgroup.Gamma0_index_eq_prod_factorization hN_ne, Finsupp.prod,
      Nat.support_factorization]
    push_cast
    rfl
  have hden : (cuspCountFn N : ℝ) =
      ∏ p ∈ N.primeFactors, (cuspCountFn (p ^ (N.factorization p)) : ℝ) := by
    have hmult : cuspCountFn N = N.factorization.prod (fun p k ↦ cuspCountFn (p ^ k)) :=
      Nat.multiplicative_factorization cuspCountFn (fun _ _ ↦ cuspCountFn_mul_of_coprime)
        (by simp [cuspCountFn]) hN_ne
    rw [hmult, Finsupp.prod, Nat.support_factorization]
    push_cast
    rfl
  rw [hnum, hden, ← Finset.prod_div_distrib]
  have hN_fac (p : ℕ) : N.factorization p = 2 * h.factorization p + Q.factorization p := by
    rw [hN, Nat.factorization_mul (pow_ne_zero 2 hh.ne') hQ.ne', add_apply,
      Nat.factorization_pow, smul_apply, smul_eq_mul]
  have hN_pf_eq : N.primeFactors = h.primeFactors ∪ Q.primeFactors := by
    rw [hN, Nat.primeFactors_mul (pow_ne_zero 2 hh.ne') hQ.ne',
      Nat.primeFactors_pow h (by norm_num : 2 ≠ 0)]
  have hprod_split :
      (∏ p ∈ N.primeFactors,
          ((p : ℝ) ^ (N.factorization p - 1) * ((p : ℝ) + 1)) /
            (cuspCountFn (p ^ N.factorization p) : ℝ)) =
      (∏ p ∈ N.primeFactors, (p : ℝ) ^ (h.factorization p)) *
        (∏ p ∈ N.primeFactors, if p ∈ Q.primeFactors then ((p : ℝ) + 1) / 2 else 1) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpR_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hprime.ne_zero
    have hp1_ne : (p : ℝ) + 1 ≠ 0 := by positivity
    by_cases hpQ : p ∈ Q.primeFactors
    · have hQ1 : Q.factorization p = 1 := by
        have hpos : 0 < Q.factorization p :=
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization Q ▸ hpQ))
        have hle := squarefree_factorization_le_one hQsq p
        omega
      simp only [hpQ, ↓reduceIte]
      rw [hN_fac p, hQ1, cuspCountFn_prime_pow_odd hprime (h.factorization p)]
      have hexp : 2 * h.factorization p + 1 - 1 = 2 * h.factorization p := by omega
      rw [hexp, pow_mul', pow_two]
      push_cast
      field_simp [hpR_ne]
    · have hQ0 : Q.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (Nat.support_factorization Q ▸ hpQ)
      have hp_h : p ∈ h.primeFactors := by
        rw [hN_pf_eq, Finset.mem_union] at hp
        exact hp.resolve_right hpQ
      have hh_pos : 1 ≤ h.factorization p :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization h ▸ hp_h))
      simp only [hpQ, ↓reduceIte, mul_one]
      rw [hN_fac p, hQ0, add_zero, cuspCountFn_prime_pow_even hprime hh_pos]
      push_cast
      have hexp : (p : ℝ) ^ (2 * h.factorization p - 1) =
          (p : ℝ) ^ (h.factorization p) * (p : ℝ) ^ (h.factorization p - 1) := by
        rw [← pow_add]
        congr 1; omega
      rw [hexp]
      field_simp [hpR_ne, hp1_ne]
  rw [hprod_split]
  have h1 : ∏ p ∈ N.primeFactors, (p : ℝ) ^ (h.factorization p) = (h : ℝ) := by
    have hsub : h.primeFactors ⊆ N.primeFactors := by
      rw [hN_pf_eq]; exact Finset.subset_union_left
    rw [← Finset.prod_subset hsub (fun p _ hp_not ↦ by
      have : h.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (Nat.support_factorization h ▸ hp_not)
      rw [this, pow_zero])]
    have hprod_nat : ∏ p ∈ h.primeFactors, p ^ (h.factorization p) = h := by
      simpa [Finsupp.prod, Nat.support_factorization] using
        Nat.prod_factorization_pow_eq_self hh.ne'
    exact_mod_cast hprod_nat
  have h2 : (∏ p ∈ N.primeFactors, if p ∈ Q.primeFactors then ((p : ℝ) + 1) / 2 else 1) =
      ∏ p ∈ Q.primeFactors, ((p : ℝ) + 1) / 2 := by
    have hsub : Q.primeFactors ⊆ N.primeFactors := by
      rw [hN_pf_eq]; exact Finset.subset_union_right
    rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
  rw [h1, h2]

/-! ### Genus-zero `{2, 3, 4}` hyperbolic signature realizing the Gauss–Bonnet volume -/

private lemma sum_map_replicate (n a : ℕ) :
    ((List.replicate n a).map (fun m : ℕ ↦ (1 : ℝ) - 1 / (m : ℝ))).sum =
      (n : ℝ) * (1 - 1 / (a : ℝ)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.map_cons, List.sum_cons, ih]
    push_cast; ring

/-- Explicit genus-zero hyperbolic one-cusp signature $(0; m_1, \dots, m_\ell)$ with all
elliptic orders in $\{2, 3, 4\}$ realizing the exact Gauss–Bonnet volume for level $N = h^2 Q$. -/
theorem exists_oneCuspSignature_of_congruence_volume {h Q : ℕ} (hh : 0 < h) :
    ∃ ell : List ℕ,
      (∀ m ∈ ell, m = 2 ∨ m = 3 ∨ m = 4) ∧
      IsOneCuspSignature 0 ell ∧
      oneCuspGaussBonnetVolume 0 ell =
        (Real.pi / 3) * ((h : ℝ) * ∏ p ∈ Q.primeFactors, ((p : ℝ) + 1) / 2) := by
  let P_odd : ℕ := ∏ p ∈ Q.primeFactors.erase 2, ((p + 1) / 2)
  have hP_odd_cast : (∏ p ∈ Q.primeFactors.erase 2, ((p : ℝ) + 1) / 2) = (P_odd : ℝ) := by
    dsimp [P_odd]
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hne2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
    obtain ⟨k, hk⟩ := hprime.odd_of_ne_two hne2
    have hdiv : (p + 1) / 2 = k + 1 := by omega
    rw [hdiv, hk]
    push_cast; ring
  have hvol_pos : 0 < (Real.pi / 3) * ((h : ℝ) * ∏ p ∈ Q.primeFactors, ((p : ℝ) + 1) / 2) := by
    have hprod_pos : 0 < ∏ p ∈ Q.primeFactors, ((p : ℝ) + 1) / 2 :=
      Finset.prod_pos fun p _ ↦ by positivity
    positivity
  have hmk (ell : List ℕ) (h234 : ∀ m ∈ ell, m = 2 ∨ m = 3 ∨ m = 4)
      (hvol : oneCuspGaussBonnetVolume 0 ell =
        (Real.pi / 3) * ((h : ℝ) * ∏ p ∈ Q.primeFactors, ((p : ℝ) + 1) / 2)) :
      ∃ ell' : List ℕ, (∀ m ∈ ell', m = 2 ∨ m = 3 ∨ m = 4) ∧
        IsOneCuspSignature 0 ell' ∧
        oneCuspGaussBonnetVolume 0 ell' =
          (Real.pi / 3) * ((h : ℝ) * ∏ p ∈ Q.primeFactors, ((p : ℝ) + 1) / 2) :=
    ⟨ell, h234, (isOneCuspSignature_iff 0 ell).mpr
      ⟨fun m hm ↦ by rcases h234 m hm with rfl | rfl | rfl <;> omega,
        hvol.symm ▸ hvol_pos⟩, hvol⟩
  by_cases h2Q : 2 ∈ Q.primeFactors
  · let m : ℕ := h * P_odd
    have hV : (h : ℝ) * ∏ p ∈ Q.primeFactors, ((p : ℝ) + 1) / 2 = (3 / 2 : ℝ) * (m : ℝ) := by
      rw [← Finset.mul_prod_erase Q.primeFactors _ h2Q, hP_odd_cast]
      dsimp [m]; push_cast; ring
    set q := m / 2
    rcases Nat.mod_two_eq_zero_or_one m with hmod | hmod
    · have hm : m = 2 * q := by omega
      refine hmk (List.replicate (q + 2) 2) (fun x hx ↦ Or.inl (List.eq_of_mem_replicate hx)) ?_
      rw [oneCuspGaussBonnetVolume_def, sum_map_replicate, hV, hm]
      push_cast; ring
    · have hm : m = 2 * q + 1 := by omega
      refine hmk (List.replicate (q + 1) 2 ++ [4]) (fun x hx ↦ ?_) ?_
      · simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hx
        rcases hx with ⟨_, rfl⟩ | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr rfl)
      · rw [oneCuspGaussBonnetVolume_def, List.map_append, List.sum_append, sum_map_replicate,
          hV, hm]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        push_cast; ring
  · let n : ℕ := h * P_odd
    have hV : (h : ℝ) * ∏ p ∈ Q.primeFactors, ((p : ℝ) + 1) / 2 = (n : ℝ) := by
      rw [← Finset.erase_eq_of_notMem h2Q, hP_odd_cast]
      dsimp [n]; push_cast; rfl
    set q := n / 3
    have hmod_lt : n % 3 < 3 := Nat.mod_lt n (by norm_num)
    interval_cases hmod : n % 3
    · have hn : n = 3 * q := by omega
      refine hmk (List.replicate (q + 2) 2) (fun x hx ↦ Or.inl (List.eq_of_mem_replicate hx)) ?_
      rw [oneCuspGaussBonnetVolume_def, sum_map_replicate, hV, hn]
      push_cast; ring
    · have hn : n = 3 * q + 1 := by omega
      refine hmk (List.replicate (q + 1) 2 ++ [3]) (fun x hx ↦ ?_) ?_
      · simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hx
        rcases hx with ⟨_, rfl⟩ | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · rw [oneCuspGaussBonnetVolume_def, List.map_append, List.sum_append, sum_map_replicate,
          hV, hn]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        push_cast; ring
    · have hn : n = 3 * q + 2 := by omega
      refine hmk (List.replicate q 2 ++ [3, 3]) (fun x hx ↦ ?_) ?_
      · simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil,
          or_false] at hx
        rcases hx with ⟨_, rfl⟩ | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inl rfl)
      · rw [oneCuspGaussBonnetVolume_def, List.map_append, List.sum_append, sum_map_replicate,
          hV, hn]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        push_cast; ring

/-- Master congruence structure theorem packaging level decomposition, `{2, 3, 4}` genus-zero
signature, Gauss–Bonnet covolume, index ratio, and exact bottom-row Dirichlet series. -/
theorem congruence_oneCusp_structure {N : ℕ} {Γ : Subgroup (GL (Fin 2) ℝ)}
    (hΓ : IsCofiniteOneCuspGroup Γ) (hcong : IsBetweenGamma0AndNormalizer N Γ) :
    ∃ (h Q : ℕ) (ell : List ℕ),
      0 < h ∧ h ∣ 24 ∧ 0 < Q ∧ Squarefree Q ∧ N = h ^ 2 * Q ∧
      (∀ m ∈ ell, m = 2 ∨ m = 3 ∨ m = 4) ∧
      IsOneCuspSignature 0 ell ∧
      oneCuspGaussBonnetVolume 0 ell =
        (Real.pi / 3) * ((h : ℝ) * ∏ p ∈ Q.primeFactors, ((p : ℝ) + 1) / 2) ∧
      oneCuspGaussBonnetVolume 0 ell =
        (Real.pi / 3) * (((Γ ⊓ 𝒮ℒ).subgroupOf 𝒮ℒ).index : ℝ) /
          (((Γ ⊓ 𝒮ℒ).subgroupOf Γ).index : ℝ) ∧
      (∀ s : ℂ, 1 < s.re →
        Summable (fun c : {x : ℝ // 0 < x ∧ bottomRowCount Γ x ≠ 0} ↦
          ‖bottomRowDirichletTerm Γ s c‖) ∧
        bottomRowDirichletSeries Γ s =
          (h : ℂ) ^ (1 - 2 * s) *
            (∏ p ∈ Q.primeFactors, ((p : ℂ) ^ (1 - s) + 1) / ((p : ℂ) ^ s + 1)) *
            (riemannZeta (2 * s - 1) / riemannZeta (2 * s))) := by
  obtain ⟨h, Q, hh, hh24, hQ, hQsq, hN⟩ := level_decomp_of_oneCusp hΓ hcong
  obtain ⟨ell, h234, hsig, hvol⟩ := exists_oneCuspSignature_of_congruence_volume hh
  have hidx := index_ratio_congruence_oneCusp hΓ hcong hh hh24 hQ hQsq hN
  refine ⟨h, Q, ell, hh, hh24, hQ, hQsq, hN, h234, hsig, hvol, ?_, ?_⟩
  · rw [hvol, ← hidx, mul_div_assoc]
  · intro s hs
    exact bottomRowDirichletSeries_congruence_oneCusp hΓ hcong hh hh24 hQ hQsq hN hs

end CongruenceVolumeHelpers

end AutomorphicForm
