module

public import PaperLib.NumberTheory.Pseudoprime.CarmichaelNumber.QuadraticResidueSubgroup
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Matomäki Quadratic-Residue Carmichael Number Assembly

This module completes the asymptotic parameter selection and combinatorial assembly of
Alford–Granville–Pomerance and Matomäki's lower bound on Carmichael numbers in quadratic-residue
arithmetic progressions, building on `QuadraticResidueSubgroup`.

## Main results

- `PaperLib.Nat.matomaki_carmichaelCountMod_of_smooth_and_exceptional`: the complete AGP–Matomäki
  assembly
  yielding $C(X; M, a) \ge X^{1/5}$ for all coprime quadratic residues $a \pmod M$ and all
  sufficiently large $X$, given the shifted-smooth prime lower bound and the exceptional-modulus
  Bombieri–Vinogradov bound.

All results are proved under standard Lean axioms.

## References

* Carl Pomerance, *A note on Carmichael numbers in residue classes*, arXiv:2101.09906 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Real Nat PaperLib
open scoped Topology

namespace PaperLib.Nat

/-! ### Asymptotic Thresholds and Complete AGP–Matomäki Assembly -/

private noncomputable abbrev qraY (u : ℝ) : ℝ := u ^ (50 / 23 : ℝ)

private noncomputable abbrev qraZ (u : ℝ) : ℝ := qraY u / (Real.log (qraY u)) ^ 2

private noncomputable abbrev qraLx (u : ℝ) : ℝ := u ^ (1001 / 1000 : ℝ)

private noncomputable abbrev qraR (M : ℕ) (u : ℝ) : ℕ :=
  ⌊((373 / 1000 : ℝ) * qraLx u - Real.log M) / Real.log (qraY u)⌋₊

private noncomputable abbrev qraT (u : ℝ) : ℕ := ⌊Real.exp (50 * u) / qraLx u⌋₊

private lemma eventually_log_le_rpow {α : ℝ} (hα : 0 < α) :
    ∀ᶠ u : ℝ in atTop, Real.log u ≤ u ^ α := by
  filter_upwards [(isLittleO_log_rpow_atTop hα).bound (by norm_num : (0 : ℝ) < 1),
    eventually_ge_atTop (1 : ℝ)] with u hu h1
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_nonneg (Real.log_nonneg h1),
    abs_of_nonneg (by positivity)] at hu

private lemma eventually_mul_rpow_le_rpow {C a b : ℝ} (hab : a < b) :
    ∀ᶠ u : ℝ in atTop, C * u ^ a ≤ u ^ b := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr hab)).eventually_ge_atTop (max C 0),
    eventually_gt_atTop (0 : ℝ)] with u hu hpos
  calc C * u ^ a ≤ max C 0 * u ^ a := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ u ^ (b - a) * u ^ a := mul_le_mul_of_nonneg_right hu (by positivity)
    _ = u ^ b := by rw [← Real.rpow_add hpos]; ring_nf

private lemma eventually_mul_rpow_le_exp_rpow {C a c e : ℝ} (hc : 0 < c) (he : 1 ≤ e) :
    ∀ᶠ u : ℝ in atTop, C * u ^ a ≤ Real.exp (c * u ^ e) := by
  have hexp : ∀ᶠ u : ℝ in atTop, u ^ (a + 1) ≤ Real.exp (c * u) := by
    filter_upwards [(isLittleO_rpow_exp_pos_mul_atTop (a + 1) hc).bound (by norm_num : (0 : ℝ) < 1),
      eventually_ge_atTop (1 : ℝ)] with u hu h1
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_nonneg (by positivity),
      abs_of_nonneg (Real.exp_pos _).le] at hu
  filter_upwards [eventually_mul_rpow_le_rpow (C := C) (a := a) (b := a + 1) (by linarith),
    hexp, eventually_ge_atTop (1 : ℝ)] with u h1 h2 hu
  have hue : u ≤ u ^ e := by simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hu he
  exact h1.trans (h2.trans (Real.exp_le_exp.mpr (by nlinarith)))

private lemma prime_dvd_finset_prod {p : ℕ} (hp : p.Prime) {S : Finset ℕ}
    (hd : p ∣ ∏ q ∈ S, q) : ∃ q ∈ S, p ∣ q := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty] at hd; exact absurd hd hp.not_dvd_one
  | @insert q s hqs ih =>
    rw [Finset.prod_insert hqs] at hd
    rcases hp.dvd_mul.mp hd with hq | hs
    · exact ⟨q, Finset.mem_insert_self q s, hq⟩
    · obtain ⟨r, hrs, hpr⟩ := ih hs; exact ⟨r, Finset.mem_insert_of_mem hrs, hpr⟩

private lemma squarefree_prod_primes {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) :
    Squarefree (∏ q ∈ S, q) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q s hqs ih =>
    rw [Finset.prod_insert hqs]
    have hqp := hS q (Finset.mem_insert_self q s)
    have hcop : q.Coprime (∏ r ∈ s, r) := Nat.Coprime.prod_right fun r hr ↦
      (Nat.coprime_primes hqp (hS r (Finset.mem_insert_of_mem hr))).mpr fun heq ↦ hqs (heq ▸ hr)
    exact (Nat.squarefree_mul hcop).mpr
      ⟨hqp.squarefree, ih fun r hr ↦ hS r (Finset.mem_insert_of_mem hr)⟩

private lemma goodSubsets_card_ge {M r s : ℕ} {calQ calE : Finset ℕ} {Y logx K₁ : ℝ}
    (hM : 1 ≤ M) (hY : 1 < Y) (hsr : s ≤ r) (hrQ : r ≤ calQ.card) (hr_pos : 1 ≤ r)
    (hQ : ∀ q ∈ calQ, q.Prime ∧ (q : ℝ) ≤ Y ∧ M < q)
    (hE_lb : ∀ e ∈ calE, logx ^ K₁ < (e : ℝ))
    (hE_thresh : Y ^ s * (M : ℝ) ≤ logx ^ K₁)
    (hE_small : (calE.card : ℝ) * ((r : ℝ) / (calQ.card : ℝ)) ^ s ≤ 1 / 2) :
    (1 / 2 : ℝ) * ((calQ.card : ℝ) / (r : ℝ)) ^ r ≤
      (((calQ.powersetCard r).filter fun S ↦ ∀ e ∈ calE, ¬ e ∣ M * ∏ q ∈ S, q).card : ℝ) := by
  classical
  let good := (calQ.powersetCard r).filter fun S ↦ ∀ e ∈ calE, ¬ e ∣ M * ∏ q ∈ S, q
  let bad := (calQ.powersetCard r).filter fun S ↦ ∃ e ∈ calE, e ∣ M * ∏ q ∈ S, q
  have hsum_card : good.card + bad.card = calQ.card.choose r := by
    have hdisj : Disjoint good bad :=
      Finset.disjoint_filter.mpr fun _ _ h1 ⟨e, he, hd⟩ ↦ h1 e he hd
    have hunion : good ∪ bad = calQ.powersetCard r := by
      ext S; simp only [good, bad, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h ↦ h.elim And.left And.left, fun hS ↦ by
        by_cases h : ∀ e ∈ calE, ¬ e ∣ M * ∏ q ∈ S, q
        · exact Or.inl ⟨hS, h⟩
        · push Not at h; exact Or.inr ⟨hS, h⟩⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_powersetCard]
  have hbad_le : (bad.card : ℝ) ≤ (1 / 2 : ℝ) * (calQ.card.choose r : ℝ) := by
    have hcov : bad ⊆ calE.biUnion fun e ↦
        (calQ.powersetCard r).filter fun S ↦ e ∣ M * ∏ q ∈ S, q := fun S hS ↦ by
      rcases Finset.mem_filter.mp hS with ⟨hSpow, e, he, hd⟩
      exact Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_filter.mpr ⟨hSpow, hd⟩⟩
    have h1 : (bad.card : ℝ) ≤
        ∑ e ∈ calE, (((calQ.powersetCard r).filter fun S ↦ e ∣ M * ∏ q ∈ S, q).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    have heach : ∀ e ∈ calE,
        (((calQ.powersetCard r).filter fun S ↦ e ∣ M * ∏ q ∈ S, q).card : ℝ) ≤
          ((r : ℝ) / (calQ.card : ℝ)) ^ s * (calQ.card.choose r : ℝ) := by
      intro e he
      set F := (calQ.powersetCard r).filter fun S ↦ e ∣ M * ∏ q ∈ S, q
      by_cases hFne : F.Nonempty
      · rcases hFne with ⟨S₀, hS₀F⟩
        rcases Finset.mem_filter.mp hS₀F with ⟨hS₀pow, heS₀⟩
        rcases Finset.mem_powersetCard.mp hS₀pow with ⟨hS₀Q, -⟩
        let g := Nat.gcd e M; let e' := e / g
        have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right e (by omega)
        have he'_dvd : ∀ S ∈ calQ.powersetCard r, e ∣ M * ∏ q ∈ S, q → e' ∣ ∏ q ∈ S, q := by
          intro S _ hd
          have hd' : g * e' ∣ g * ((M / g) * ∏ q ∈ S, q) := by
            rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left e M), ← mul_assoc,
              Nat.mul_div_cancel' (Nat.gcd_dvd_right e M)]
          exact (Nat.coprime_div_gcd_div_gcd hg_pos).dvd_of_dvd_mul_left
            ((Nat.mul_dvd_mul_iff_left hg_pos).mp hd')
        have he'_sq : Squarefree e' :=
          (squarefree_prod_primes fun q hq ↦ (hQ q (hS₀Q hq)).1).squarefree_of_dvd
            (he'_dvd S₀ hS₀pow heS₀)
        have hT_sub : ∀ S ∈ calQ.powersetCard r, e ∣ M * ∏ q ∈ S, q → e'.primeFactors ⊆ S := by
          intro S hSpow hd p hp
          have hpp := Nat.prime_of_mem_primeFactors hp
          obtain ⟨q, hqS, hpq⟩ := prime_dvd_finset_prod hpp
            ((Nat.dvd_of_mem_primeFactors hp).trans (he'_dvd S hSpow hd))
          rwa [(Nat.prime_dvd_prime_iff_eq hpp
            (hQ q ((Finset.mem_powersetCard.mp hSpow).1 hqS)).1).mp hpq]
        have hTe' : e'.primeFactors ⊆ S₀ := hT_sub S₀ hS₀pow heS₀
        have hge_s : s ≤ e'.primeFactors.card := by
          have he'_gt : Y ^ s < (e' : ℝ) := by
            have hg_le : (g : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.gcd_le_right e (by omega)
            have he_eq : (e' : ℝ) * (g : ℝ) = (e : ℝ) := by
              exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left e M)
            have hmul : Y ^ s * (M : ℝ) < (e' : ℝ) * (M : ℝ) :=
              (hE_thresh.trans_lt (hE_lb e he)).trans_le
                (he_eq ▸ mul_le_mul_of_nonneg_left hg_le (by positivity))
            exact lt_of_mul_lt_mul_right hmul (by positivity)
          have he'_le : (e' : ℝ) ≤ Y ^ e'.primeFactors.card := by
            conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree he'_sq]
            rw [Nat.cast_prod]
            calc _ ≤ ∏ _p ∈ e'.primeFactors, Y := Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
                  fun p hp ↦ (hQ p (hS₀Q (hTe' hp))).2.1
              _ = Y ^ e'.primeFactors.card := by simp
          by_contra hlt; push Not at hlt
          linarith [he'_gt.trans_le he'_le, pow_le_pow_right₀ hY.le hlt.le]
        obtain ⟨T', hT'T, hT'card⟩ := Finset.exists_subset_card_eq hge_s
        have hF_le : F.card ≤ (calQ.card - s).choose (r - s) := by
          have hsub : F ⊆ (calQ.powersetCard r).filter fun S ↦ T' ⊆ S := fun S hS ↦ by
            rcases Finset.mem_filter.mp hS with ⟨hSpow, hd⟩
            exact Finset.mem_filter.mpr ⟨hSpow, hT'T.trans (hT_sub S hSpow hd)⟩
          calc F.card ≤ ((calQ.powersetCard r).filter fun S ↦ T' ⊆ S).card :=
                Finset.card_le_card hsub
            _ = (calQ.card - s).choose (r - s) := by
                rw [Finset.card_filter_powersetCard_subset T' calQ r
                  (hT'T.trans (hTe'.trans hS₀Q)) (hT'card ▸ hsr), hT'card]
        have hbin : (calQ.card : ℝ) ^ s * ((calQ.card - s).choose (r - s) : ℝ) ≤
            (r : ℝ) ^ s * (calQ.card.choose r : ℝ) := by
          exact_mod_cast pow_mul_choose_sub_le hsr hrQ
        have hQpos : (0 : ℝ) < (calQ.card : ℝ) ^ s := by
          have : (0 : ℝ) < (calQ.card : ℝ) := by exact_mod_cast (hr_pos.trans hrQ)
          positivity
        calc (F.card : ℝ) ≤ ((calQ.card - s).choose (r - s) : ℝ) := by exact_mod_cast hF_le
          _ ≤ ((r : ℝ) ^ s * (calQ.card.choose r : ℝ)) / (calQ.card : ℝ) ^ s :=
              (le_div_iff₀ hQpos).mpr (by linarith)
          _ = ((r : ℝ) / (calQ.card : ℝ)) ^ s * (calQ.card.choose r : ℝ) := by rw [div_pow]; ring
      · rw [Finset.not_nonempty_iff_eq_empty.mp hFne, Finset.card_empty, Nat.cast_zero]; positivity
    calc (bad.card : ℝ)
      _ ≤ ∑ _e ∈ calE, (((r : ℝ) / (calQ.card : ℝ)) ^ s * (calQ.card.choose r : ℝ)) :=
          h1.trans (Finset.sum_le_sum heach)
      _ = ((calE.card : ℝ) * ((r : ℝ) / (calQ.card : ℝ)) ^ s) * (calQ.card.choose r : ℝ) := by
          simp [mul_assoc]
      _ ≤ (1 / 2 : ℝ) * (calQ.card.choose r : ℝ) :=
          mul_le_mul_of_nonneg_right hE_small (by positivity)
  have hsum_real : (good.card : ℝ) + (bad.card : ℝ) = (calQ.card.choose r : ℝ) := by
    exact_mod_cast hsum_card
  have hchoose_ge : ((calQ.card : ℝ) / (r : ℝ)) ^ r ≤ (calQ.card.choose r : ℝ) := by
    have hnat : calQ.card ^ r ≤ calQ.card.choose r * r ^ r := by
      rw [mul_comm]; simpa using pow_mul_choose_sub_le (s := r) le_rfl hrQ
    rw [div_pow, div_le_iff₀ (by positivity)]
    exact_mod_cast hnat
  linarith

private lemma tendsto_qraR_mul_logY_div_lx (M : ℕ) :
    Tendsto (fun u ↦ (qraR M u : ℝ) * Real.log (qraY u) / qraLx u) atTop
      (𝓝 (373 / 1000 : ℝ)) := by
  let B : ℝ := 373 / 1000
  have hlx : Tendsto qraLx atTop atTop := tendsto_rpow_atTop (by norm_num)
  have hM0 : Tendsto (fun u ↦ Real.log M / qraLx u) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlx
  have hY0 : Tendsto (fun u ↦ Real.log (qraY u) / qraLx u) atTop (𝓝 0) := by
    have h0 := (isLittleO_log_rpow_atTop
      (by norm_num : (0 : ℝ) < 1001 / 1000)).tendsto_div_nhds_zero
    have h0' : Tendsto (fun u ↦ (50 / 23 : ℝ) * (Real.log u / qraLx u)) atTop (𝓝 0) := by
      simpa using h0.const_mul (50 / 23 : ℝ)
    refine h0'.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu; rw [Real.log_rpow hu]; ring
  have hlo : Tendsto (fun u ↦ B - Real.log M / qraLx u - Real.log (qraY u) / qraLx u)
      atTop (𝓝 B) := by simpa using (tendsto_const_nhds.sub hM0).sub hY0
  have hhi : Tendsto (fun u ↦ B - Real.log M / qraLx u) atTop (𝓝 B) := by
    simpa using tendsto_const_nhds.sub hM0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with u hu
    have hlogY : 0 < Real.log (qraY u) := Real.log_pos (Real.one_lt_rpow hu (by norm_num))
    have h2 := mul_le_mul_of_nonneg_right
      (Nat.sub_one_lt_floor ((B * qraLx u - Real.log M) / Real.log (qraY u))).le hlogY.le
    rw [sub_mul, div_mul_cancel₀ _ hlogY.ne', one_mul] at h2
    have h3 := div_le_div_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ qraLx u)
    have hlx_ne : qraLx u ≠ 0 := by positivity
    exact (le_of_eq (by field_simp)).trans h3
  · filter_upwards [hlx.eventually_ge_atTop (|Real.log M| / B + 1),
      eventually_gt_atTop (1 : ℝ)] with u hu h1u
    have hlogY : 0 < Real.log (qraY u) := Real.log_pos (Real.one_lt_rpow h1u (by norm_num))
    have hnn : 0 ≤ B * qraLx u - Real.log M := by
      have hB : (0 : ℝ) < B := by norm_num [B]
      have := mul_le_mul_of_nonneg_left hu hB.le
      rw [mul_add, mul_div_cancel₀ _ hB.ne'] at this; linarith [le_abs_self (Real.log M)]
    have h1 := mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg hnn hlogY.le)) hlogY.le
    rw [div_mul_cancel₀ _ hlogY.ne'] at h1
    have hlx_ne : qraLx u ≠ 0 := by positivity
    exact (div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ qraLx u)).trans_eq
      (by field_simp)

private lemma eventually_params_r_and_subsets {M C₂ : ℕ} (hM : 1 ≤ M) {c₀ Y₀ C_E x₀ : ℝ}
    (hc₀ : 0 < c₀) (hCE : 0 < C_E) :
    ∀ᶠ u : ℝ in atTop,
      (2 ≤ u ∧ max Y₀ (Real.exp 2) ≤ qraY u ∧ x₀ ≤ Real.exp (qraLx u) ∧
        max 2 ((M : ℝ) + 2) ≤ qraZ u) ∧
      (1 ≤ qraR M u ∧ 40 * C₂ + 4 ≤ qraR M u ∧
        (qraR M u : ℝ) ≤ (c₀ * (qraY u / Real.log (qraY u))) / u) ∧
      ((qraR M u : ℝ) * (qraZ u) ^ (-(1 / 2 : ℝ)) ≤ Real.log 2 ∧
        ((373 / 1000 : ℝ) - 1 / 10000) * qraLx u ≤ (qraR M u : ℝ) * Real.log (qraZ u) ∧
        (qraY u) ^ (40 * C₂ + 4) * (M : ℝ) ≤ (qraLx u) ^ (100 * (C₂ : ℝ) + 10) ∧
        C_E * (qraLx u) ^ C₂ * (1 / u) ^ (40 * C₂ + 4) ≤ 1 / 2 ∧
        Real.exp ((2011 / 10000 : ℝ) * qraLx u) ≤
          (1 / 2 : ℝ) * ((c₀ * (qraY u / Real.log (qraY u))) / (qraR M u : ℝ)) ^ qraR M u) := by
  let B : ℝ := 373 / 1000; let K₁ : ℝ := 100 * (C₂ : ℝ) + 10; let s : ℕ := 40 * C₂ + 4
  have hBpos : (0 : ℝ) < B := by norm_num [B]
  have hY_top : Tendsto qraY atTop atTop := tendsto_rpow_atTop (by norm_num)
  have hlogY_top : Tendsto (fun u ↦ Real.log (qraY u)) atTop atTop :=
    Real.tendsto_log_atTop.comp hY_top
  have hlogZ_div : Tendsto (fun u ↦ Real.log (qraZ u) / Real.log (qraY u)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun t : ℝ ↦ Real.log t / t) atTop (𝓝 0) := by
      simpa [Real.rpow_one] using
        (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
    have hlt : Tendsto (fun t : ℝ ↦ 1 - 2 * (Real.log t / t)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (h0.const_mul (2 : ℝ))
    refine (hlt.comp hlogY_top).congr' ?_
    filter_upwards [hlogY_top.eventually_gt_atTop (0 : ℝ), eventually_gt_atTop (0 : ℝ)] with u hl hu
    have hYpos : 0 < qraY u := by positivity
    rw [Function.comp_apply, Real.log_div hYpos.ne' (by positivity), Real.log_pow]
    field_simp [hl.ne']; ring
  have hr_lim := tendsto_qraR_mul_logY_div_lx M
  have hr_logZ_ev : ∀ᶠ u : ℝ in atTop,
      (B - 1 / 10000 : ℝ) * qraLx u ≤ (qraR M u : ℝ) * Real.log (qraZ u) := by
    have hmul0 : Tendsto (fun u ↦ ((qraR M u : ℝ) * Real.log (qraY u) / qraLx u) *
        (Real.log (qraZ u) / Real.log (qraY u))) atTop (𝓝 B) := by
      simpa using hr_lim.mul hlogZ_div
    have hmul : Tendsto (fun u ↦ (qraR M u : ℝ) * Real.log (qraZ u) / qraLx u) atTop (𝓝 B) := by
      refine hmul0.congr' ?_
      filter_upwards [hlogY_top.eventually_gt_atTop (0 : ℝ)] with u hl; field_simp [hl.ne']
    filter_upwards [hmul.eventually (eventually_ge_nhds (by norm_num [B] : B - 1 / 10000 < B)),
      eventually_gt_atTop (0 : ℝ)] with u hu hpos
    exact (le_div_iff₀ (by positivity)).mp hu
  have hZ_pow_ev : ∀ᶠ u : ℝ in atTop, u ^ (208 / 100 : ℝ) ≤ qraZ u := by
    filter_upwards [eventually_log_le_rpow (α := 1 / 100) (by norm_num),
      eventually_mul_rpow_le_rpow (C := (50 / 23 : ℝ) ^ 2) (a := 2 / 100) (b := 2 / 23)
        (by norm_num), eventually_ge_atTop (2 : ℝ)] with u hl h17 hu
    have hu_pos : 0 < u := by linarith
    have hlogY : 0 < Real.log (qraY u) :=
      Real.log_pos (Real.one_lt_rpow (by linarith) (by norm_num))
    have hsq : (Real.log (qraY u)) ^ 2 ≤ u ^ (2 / 23 : ℝ) := by
      rw [Real.log_rpow hu_pos, mul_pow]
      have hp2 : (u ^ (1 / 100 : ℝ)) ^ 2 = u ^ (2 / 100 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le]; norm_num
      exact (mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hl 2).trans_eq hp2)
        (by positivity)).trans h17
    have hdiv : u ^ (48 / 23 : ℝ) ≤ qraZ u := by
      rw [le_div_iff₀ (pow_pos hlogY 2)]
      calc _ ≤ u ^ (48 / 23 : ℝ) * u ^ (2 / 23 : ℝ) := mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = qraY u := by rw [← Real.rpow_add hu_pos]; norm_num
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans hdiv
  have hr_top : Tendsto (fun u ↦ (qraR M u : ℝ)) atTop atTop := by
    have hratio : Tendsto (fun u ↦ qraLx u / Real.log (qraY u)) atTop atTop := by
      have h0 : Tendsto (fun u ↦ Real.log (qraY u) / qraLx u) atTop (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]; refine ⟨?_, ?_⟩
        · have h1 := (isLittleO_log_rpow_atTop
            (by norm_num : (0 : ℝ) < 1001 / 1000)).tendsto_div_nhds_zero
          have h1' : Tendsto (fun u ↦ (50 / 23 : ℝ) * (Real.log u / qraLx u)) atTop (𝓝 0) := by
            simpa using h1.const_mul (50 / 23 : ℝ)
          refine h1'.congr' ?_
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu; rw [Real.log_rpow hu]; ring
        · filter_upwards [eventually_gt_atTop (1 : ℝ)] with u hu
          have := Real.log_pos (Real.one_lt_rpow hu (by norm_num : (0 : ℝ) < 50 / 23))
          change 0 < Real.log (qraY u) / qraLx u; positivity
      simpa only [Function.comp_def, inv_div] using tendsto_inv_nhdsGT_zero.comp h0
    refine (Tendsto.pos_mul_atTop hBpos hr_lim hratio).congr' ?_
    filter_upwards [hlogY_top.eventually_gt_atTop (0 : ℝ), eventually_gt_atTop (0 : ℝ)] with u hl hu
    have hne : qraLx u ≠ 0 := by positivity
    field_simp [hl.ne']
  have hgood_exp_ev : ∀ᶠ u : ℝ in atTop,
      Real.exp ((2011 / 10000 : ℝ) * qraLx u) ≤
        (1 / 2 : ℝ) * ((c₀ * (qraY u / Real.log (qraY u))) / (qraR M u : ℝ)) ^ qraR M u := by
    have hlog_lim : Tendsto (fun u ↦
        (Real.log (c₀ / B) + (26977 / 23000 : ℝ) * Real.log u) / Real.log (qraY u))
        atTop (𝓝 (26977 / 50000 : ℝ)) := by
      have h0 : Tendsto (fun u ↦ Real.log (c₀ / B) / ((50 / 23 : ℝ) * Real.log u) + 26977 / 50000)
          atTop (𝓝 (26977 / 50000 : ℝ)) := by
        simpa using (tendsto_const_nhds.div_atTop
          (Real.tendsto_log_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 50 / 23))).add
            tendsto_const_nhds
      refine h0.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with u hu
      rw [Real.log_rpow (by linarith)]; field_simp [(Real.log_pos hu).ne']; ring
    have hprod_lim : Tendsto (fun u ↦
        ((qraR M u : ℝ) * Real.log (qraY u) / qraLx u) *
          ((Real.log (c₀ / B) + (26977 / 23000 : ℝ) * Real.log u) / Real.log (qraY u)) -
          Real.log 2 / qraLx u) atTop (𝓝 (B * (26977 / 50000 : ℝ))) := by
      simpa using (hr_lim.mul hlog_lim).sub
        (tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num)))
    filter_upwards [hprod_lim.eventually
        (eventually_ge_nhds (by norm_num [B] : (2011 / 10000 : ℝ) < B * (26977 / 50000))),
      hr_top.eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (Real.exp 2),
      eventually_ge_atTop (|Real.log M| / B + 2)] with u hprod hr1 he2 hMge
    have hu_pos : 0 < u := (Real.exp_pos 2).trans_le he2
    have hu1 : 1 < u := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have hlogY : 0 < Real.log (qraY u) := Real.log_pos (Real.one_lt_rpow hu1 (by norm_num))
    have hlogM0 : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
    have hr_le_raw : (qraR M u : ℝ) ≤ B * qraLx u / Real.log (qraY u) := by
      have h1 : (qraR M u : ℝ) ≤ (B * qraLx u - Real.log M) / Real.log (qraY u) :=
        Nat.floor_le (div_nonneg (by
          have : u ≤ qraLx u := by
            simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hu1.le
              (by norm_num : (1 : ℝ) ≤ 1001 / 1000)
          have hmul := mul_le_mul_of_nonneg_left (hMge.trans this) hBpos.le
          rw [mul_add, mul_div_cancel₀ _ hBpos.ne'] at hmul
          dsimp only [B] at hmul ⊢; linarith [le_abs_self (Real.log M)]) hlogY.le)
      exact h1.trans (div_le_div_of_nonneg_right (by linarith) hlogY.le)
    have hbase : (c₀ / B) * u ^ (26977 / 23000 : ℝ) ≤
        (c₀ * (qraY u / Real.log (qraY u))) / (qraR M u : ℝ) := by
      have hsub : qraY u / qraLx u = u ^ (26977 / 23000 : ℝ) := by
        rw [← Real.rpow_sub hu_pos]; norm_num
      have heq : (c₀ / B) * u ^ (26977 / 23000 : ℝ) =
          (c₀ * (qraY u / Real.log (qraY u))) / (B * qraLx u / Real.log (qraY u)) := by
        rw [← hsub, mul_div_assoc, div_div_div_cancel_right₀ hlogY.ne']; field_simp [hBpos.ne']
      exact heq ▸ div_le_div_of_nonneg_left (by positivity) (by linarith) hr_le_raw
    have hlog_base : Real.log (c₀ / B) + (26977 / 23000 : ℝ) * Real.log u ≤
        Real.log ((c₀ * (qraY u / Real.log (qraY u))) / (qraR M u : ℝ)) := by
      have h1 := Real.log_le_log (by positivity) hbase
      rwa [Real.log_mul (by positivity) (by positivity), Real.log_rpow hu_pos] at h1
    have hlead : (2011 / 10000 : ℝ) * qraLx u + Real.log 2 ≤
        (qraR M u : ℝ) * Real.log ((c₀ * (qraY u / Real.log (qraY u))) / (qraR M u : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_right hprod (by positivity : (0 : ℝ) ≤ qraLx u)
      have hne : qraLx u ≠ 0 := by positivity
      have hsimp : (((qraR M u : ℝ) * Real.log (qraY u) / qraLx u) *
            ((Real.log (c₀ / B) + (26977 / 23000 : ℝ) * Real.log u) / Real.log (qraY u)) -
            Real.log 2 / qraLx u) * qraLx u =
          (qraR M u : ℝ) * (Real.log (c₀ / B) + (26977 / 23000 : ℝ) * Real.log u) -
            Real.log 2 := by
        field_simp [hlogY.ne']
      rw [hsimp] at h1
      linarith [mul_le_mul_of_nonneg_left hlog_base (by linarith : (0 : ℝ) ≤ (qraR M u : ℝ))]
    have hexp := Real.exp_le_exp.mpr hlead
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2), mul_comm (qraR M u : ℝ),
      ← Real.rpow_def_of_pos (by positivity), Real.rpow_natCast] at hexp
    linarith
  filter_upwards [hY_top.eventually_ge_atTop (max Y₀ (Real.exp 2)),
    (Real.tendsto_exp_atTop.comp
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1001 / 1000))).eventually_ge_atTop x₀,
    hZ_pow_ev, (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 208 / 100)).eventually_ge_atTop
      (max 2 ((M : ℝ) + 2)), hr_top.eventually_ge_atTop (s : ℝ),
    hr_lim.eventually (eventually_le_nhds (by norm_num [B] : B < 1)),
    eventually_mul_rpow_le_rpow (C := 1 / c₀) (a := 1001 / 1000) (b := 27 / 23) (by norm_num),
    eventually_mul_rpow_le_rpow (C := (Real.log 2)⁻¹) (a := 1001 / 1000) (b := 104 / 100)
      (by norm_num), hr_logZ_ev, hgood_exp_ev,
    eventually_ge_atTop (max (Real.exp 2) (max ((M : ℝ) + 4) (2 * C_E + 2)))]
    with u hYge hxge hZpow hZge hrs hrle1 hrc0 hinv2 hrlogZ hgood hge
  have hu2 : 2 ≤ u :=
    le_trans (by linarith [Real.add_one_le_exp (2 : ℝ)]) ((le_max_left _ _).trans hge)
  have hu_pos : 0 < u := by linarith
  have hlogY : 1 ≤ Real.log (qraY u) := by
    have := Real.log_le_log (Real.exp_pos 2) ((le_max_right Y₀ (Real.exp 2)).trans hYge)
    rw [Real.log_exp] at this; linarith
  have hr_ge_s : s ≤ qraR M u := by exact_mod_cast hrs
  have hr1 : (qraR M u : ℝ) * Real.log (qraY u) ≤ qraLx u := by
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < qraLx u)).mp hrle1; linarith
  have hr_le_c0' : (qraR M u : ℝ) ≤ (c₀ * (qraY u / Real.log (qraY u))) / u := by
    have hY_div_u : qraY u / u = u ^ (27 / 23 : ℝ) := by
      dsimp only [qraY]
      rw [div_eq_iff hu_pos.ne', ← Real.rpow_add_one hu_pos.ne']; norm_num
    have h2 : qraLx u ≤ c₀ * (qraY u / u) := by
      rw [hY_div_u]; have := mul_le_mul_of_nonneg_left hrc0 hc₀.le
      rwa [← mul_assoc, mul_one_div_cancel hc₀.ne', one_mul] at this
    calc (qraR M u : ℝ) ≤ qraLx u / Real.log (qraY u) := (le_div_iff₀ (by linarith)).mpr hr1
      _ ≤ (c₀ * (qraY u / u)) / Real.log (qraY u) := div_le_div_of_nonneg_right h2 (by linarith)
      _ = (c₀ * (qraY u / Real.log (qraY u))) / u := by ring
  have hr_Z_inv : (qraR M u : ℝ) * (qraZ u) ^ (-(1 / 2 : ℝ)) ≤ Real.log 2 := by
    have hr_lx : (qraR M u : ℝ) ≤ qraLx u := by
      nlinarith [show (0 : ℝ) ≤ (qraR M u : ℝ) by positivity]
    have hZ_inv : (qraZ u) ^ (-(1 / 2 : ℝ)) ≤ u ^ (-(104 / 100 : ℝ)) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hZpow
        (by norm_num : (-(1 / 2 : ℝ)) ≤ 0)
      rw [← Real.rpow_mul hu_pos.le] at h1; convert h1 using 2; norm_num
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlx_le : qraLx u ≤ Real.log 2 * u ^ (104 / 100 : ℝ) := by
      have := mul_le_mul_of_nonneg_left hinv2 hlog2_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hlog2_pos.ne', one_mul] at this
    calc _ ≤ qraLx u * u ^ (-(104 / 100 : ℝ)) :=
          mul_le_mul hr_lx hZ_inv (by positivity) (by positivity)
      _ ≤ (Real.log 2 * u ^ (104 / 100 : ℝ)) * u ^ (-(104 / 100 : ℝ)) :=
          mul_le_mul_of_nonneg_right hlx_le (by positivity)
      _ = Real.log 2 := by
          rw [mul_assoc, ← Real.rpow_add hu_pos, add_neg_cancel, Real.rpow_zero, mul_one]
  have hE_thresh : (qraY u) ^ s * (M : ℝ) ≤ (qraLx u) ^ K₁ := by
    have hM_le : (M : ℝ) ≤ u := by
      linarith [(le_max_left ((M : ℝ) + 4) _).trans ((le_max_right _ _).trans hge)]
    have hYs : (qraY u) ^ s = u ^ ((50 / 23 : ℝ) * (s : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le]
    have hlxK : (qraLx u) ^ K₁ = u ^ ((1001 / 1000 : ℝ) * K₁) := (Real.rpow_mul hu_pos.le _ _).symm
    have hexp : (50 / 23 : ℝ) * (s : ℝ) + 1 ≤ (1001 / 1000 : ℝ) * K₁ := by
      dsimp only [s, K₁]; push_cast; linarith
    calc _ ≤ u ^ ((50 / 23 : ℝ) * (s : ℝ)) * u ^ (1 : ℝ) := by
          rw [hYs, Real.rpow_one]; exact mul_le_mul_of_nonneg_left hM_le (by positivity)
      _ = u ^ ((50 / 23 : ℝ) * (s : ℝ) + 1) := (Real.rpow_add hu_pos _ _).symm
      _ ≤ (qraLx u) ^ K₁ := hlxK ▸ Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
  have hE_small : C_E * (qraLx u) ^ C₂ * (1 / u) ^ s ≤ 1 / 2 := by
    have hCE_le : 2 * C_E ≤ u := by
      linarith [(le_max_right ((M : ℝ) + 4) _).trans ((le_max_right _ _).trans hge)]
    have hpow : (qraLx u) ^ C₂ * (1 / u) ^ s = u ^ ((1001 / 1000 : ℝ) * (C₂ : ℝ) - (s : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le, one_div, inv_pow,
        ← Real.rpow_natCast, ← Real.rpow_neg hu_pos.le, ← Real.rpow_add hu_pos, sub_eq_add_neg]
    have hexp : (1001 / 1000 : ℝ) * (C₂ : ℝ) - (s : ℝ) ≤ -1 := by
      dsimp only [s]; push_cast; linarith
    calc _ = C_E * u ^ ((1001 / 1000 : ℝ) * (C₂ : ℝ) - (s : ℝ)) := by rw [mul_assoc, hpow]
      _ ≤ C_E * u ^ (-1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) hexp) hCE.le
      _ = C_E / u := by rw [Real.rpow_neg_one, div_eq_mul_inv]
      _ ≤ 1 / 2 := by rw [div_le_iff₀ hu_pos]; linarith
  exact ⟨⟨hu2, hYge, hxge, hZge.trans hZpow⟩, ⟨le_trans (by omega) hr_ge_s, hr_ge_s, hr_le_c0'⟩,
    ⟨hr_Z_inv, hrlogZ, hE_thresh, hE_small, hgood⟩⟩

private lemma eventually_params_sieve_and_group {M : ℕ} (hM : 1 ≤ M) :
    ∀ᶠ u : ℝ in atTop,
      let x := Real.exp (qraLx u)
      (qraY u ≤ x / (8 * x ^ (373 / 1000 : ℝ) * qraLx u) ∧
        x ^ (373 / 1000 : ℝ) * qraY u ≤ x ^ (4 / 10 : ℝ) ∧
        15 * (2 * (Real.log (Real.log (qraY u) / Real.log (qraZ u)) +
          15 / Real.log (qraY u) + 15 / Real.log (qraZ u))) ≤ 1 / 8 ∧
        Real.exp ((2009 / 10000 : ℝ) * qraLx u) ≤
          Real.exp ((2011 / 10000 : ℝ) * qraLx u) / (4 * qraLx u * x ^ (1 / 10000 : ℝ))) ∧
      ((((M : ℝ) * Real.exp (20 * u)) ^ 2 + 8) *
          (Real.log (2 * (M : ℝ)) + qraY u * Real.log (qraY u) + 4) ^ 2 ≤ Real.exp (42 * u) ∧
        2 * Real.exp (42 * u) + 1 ≤ (1 / 1000 : ℝ) * (qraT u : ℝ) ∧
        (999 / 1000 : ℝ) * (Real.exp (50 * u) / qraLx u) ≤ (qraT u : ℝ) ∧
        Real.exp (50 * u) ≤ (1 / 2 : ℝ) * Real.exp ((2009 / 10000 : ℝ) * qraLx u) ∧
        Real.exp ((2008 / 10000 : ℝ) * qraLx u) ≤
          ((1 / 2 : ℝ) * Real.exp ((2009 / 10000 : ℝ) * qraLx u)) / Real.exp (50 * u)) := by
  let B : ℝ := 373 / 1000
  have hlog2M : 0 ≤ Real.log (2 * (M : ℝ)) := by
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    exact Real.log_nonneg (by linarith)
  have hmert_ev : ∀ᶠ u : ℝ in atTop,
      15 * (2 * (Real.log ((50 / 23 : ℝ) * Real.log u /
          ((50 / 23 : ℝ) * Real.log u - 2 * Real.log ((50 / 23 : ℝ) * Real.log u))) +
        15 / ((50 / 23 : ℝ) * Real.log u) +
        15 / ((50 / 23 : ℝ) * Real.log u - 2 * Real.log ((50 / 23 : ℝ) * Real.log u)))) ≤
      1 / 8 := by
    have ht : Tendsto (fun t : ℝ ↦
        15 * (2 * (Real.log (t / (t - 2 * Real.log t)) + 15 / t + 15 / (t - 2 * Real.log t))))
        atTop (𝓝 0) := by
      have hlt : Tendsto (fun t : ℝ ↦ 2 * Real.log t / t) atTop (𝓝 0) := by
        simpa [Real.rpow_one, mul_div_assoc] using
          ((isLittleO_log_rpow_atTop
            (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero).const_mul (2 : ℝ)
      have hratio : Tendsto (fun t : ℝ ↦ t / (t - 2 * Real.log t)) atTop (𝓝 1) := by
        have h0 : Tendsto (fun t : ℝ ↦ (1 - 2 * Real.log t / t)⁻¹) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ)).sub hlt).inv₀ (by norm_num)
        refine h0.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; field_simp [ht.ne']
      have hlogr : Tendsto (fun t : ℝ ↦ Real.log (t / (t - 2 * Real.log t))) atTop (𝓝 0) := by
        simpa [Function.comp_def, Real.log_one] using
          (Real.continuousAt_log (by norm_num)).tendsto.comp hratio
      have h15t : Tendsto (fun t : ℝ ↦ 15 / t) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have h15s : Tendsto (fun t : ℝ ↦ 15 / (t - 2 * Real.log t)) atTop (𝓝 0) := by
        have hmul := h15t.mul hratio; rw [zero_mul] at hmul
        refine hmul.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht; field_simp
      simpa using (((hlogr.add h15t).add h15s).const_mul (2 : ℝ)).const_mul (15 : ℝ)
    exact (ht.comp
      (Real.tendsto_log_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 50 / 23))).eventually
      (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 8))
  have h11 : ∀ᶠ u : ℝ in atTop,
      ((M : ℝ) ^ 2 + 8) * (Real.log (2 * (M : ℝ)) + (50 / 23 : ℝ) * u ^ (3 : ℝ) + 4) ^ 2 ≤
        Real.exp (2 * u) := by
    filter_upwards [eventually_mul_rpow_le_exp_rpow
      (C := ((M : ℝ) ^ 2 + 8) * (Real.log (2 * (M : ℝ)) + 10) ^ 2)
      (a := 6) (c := 2) (e := 1) (by norm_num) le_rfl, eventually_ge_atTop (1 : ℝ)] with u hu h1u
    have hu3 : 1 ≤ u ^ (3 : ℝ) := Real.one_le_rpow h1u (by norm_num)
    have hsq : (Real.log (2 * (M : ℝ)) + (50 / 23 : ℝ) * u ^ (3 : ℝ) + 4) ^ 2 ≤
        (Real.log (2 * (M : ℝ)) + 10) ^ 2 * u ^ (6 : ℝ) := by
      have h6eq : (u ^ (3 : ℝ)) ^ 2 = u ^ (6 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      rw [← h6eq, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith [hlog2M, hu3]) 2
    calc _ ≤ (((M : ℝ) ^ 2 + 8) * (Real.log (2 * (M : ℝ)) + 10) ^ 2) * u ^ (6 : ℝ) := by
          have := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ (M : ℝ) ^ 2 + 8)
          linarith
      _ ≤ Real.exp (2 * u) := by simpa [Real.rpow_one] using hu
  have hu13_ev : ∀ᶠ u : ℝ in atTop, 1000 * qraLx u ≤ Real.exp (50 * u) := by
    simpa [Real.rpow_one] using eventually_mul_rpow_le_exp_rpow (C := 1000)
      (a := 1001 / 1000) (c := 50) (e := 1) (by norm_num) le_rfl
  have hu14_ev : ∀ᶠ u : ℝ in atTop, qraLx u ≤ Real.exp u := by
    simpa [Real.rpow_one, one_mul] using eventually_mul_rpow_le_exp_rpow (C := 1)
      (a := 1001 / 1000) (c := 1) (e := 1) (by norm_num) le_rfl
  filter_upwards [eventually_mul_rpow_le_exp_rpow (C := 8) (a := 1001 / 1000 + 50 / 23)
      (c := 1 - B) (e := 1001 / 1000) (by norm_num [B]) (by norm_num),
    eventually_mul_rpow_le_exp_rpow (C := 1) (a := 50 / 23)
      (c := 4 / 10 - B) (e := 1001 / 1000) (by norm_num [B]) (by norm_num),
    hmert_ev, eventually_mul_rpow_le_exp_rpow (C := 4) (a := 1001 / 1000)
      (c := 1 / 10000) (e := 1001 / 1000) (by norm_num) (by norm_num),
    eventually_log_le_rpow (α := 1 / 100) (by norm_num), h11, hu13_ev, hu14_ev,
    eventually_mul_rpow_le_rpow (C := 510000) (a := 1) (b := 1001 / 1000) (by norm_num),
    eventually_ge_atTop (10 : ℝ)] with u hu7 hu8 hu9 hu10 hl1 hu11 hu13 hu14 hu15 hu10g
  dsimp only
  have hu_pos : 0 < u := by linarith
  have hlogY_eq : Real.log (qraY u) = (50 / 23 : ℝ) * Real.log u := Real.log_rpow hu_pos _
  have hlogY_pos : 0 < Real.log (qraY u) := by
    rw [hlogY_eq]; linarith [Real.log_pos (by linarith : 1 < u)]
  have hlogZ_eq : Real.log (qraZ u) = Real.log (qraY u) - 2 * Real.log (Real.log (qraY u)) := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow]; ring
  have hY_small : qraY u ≤ Real.exp (qraLx u) / (8 * (Real.exp (qraLx u)) ^ B * qraLx u) := by
    rw [le_div_iff₀ (by positivity), ← Real.exp_mul, mul_comm (qraY u)]
    rw [show 8 * Real.exp (qraLx u * B) * qraLx u * qraY u =
      Real.exp (B * qraLx u) * (8 * u ^ (1001 / 1000 + 50 / 23 : ℝ)) by
        rw [Real.rpow_add hu_pos, mul_comm (qraLx u) B]; ring]
    exact (mul_le_mul_of_nonneg_left hu7 (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add]; ring_nf)
  have hxBY : (Real.exp (qraLx u)) ^ B * qraY u ≤ (Real.exp (qraLx u)) ^ (4 / 10 : ℝ) := by
    rw [← Real.exp_mul, ← Real.exp_mul]
    exact (mul_le_mul_of_nonneg_left (by simpa using hu8) (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add]; ring_nf)
  have hcalP : Real.exp ((2009 / 10000 : ℝ) * qraLx u) ≤
      Real.exp ((2011 / 10000 : ℝ) * qraLx u) /
        (4 * qraLx u * (Real.exp (qraLx u)) ^ (1 / 10000 : ℝ)) := by
    rw [le_div_iff₀ (by positivity), ← Real.exp_mul]
    calc _ = Real.exp ((2010 / 10000 : ℝ) * qraLx u) * (4 * qraLx u) := by
          rw [show (2010 / 10000 : ℝ) * qraLx u =
            (2009 / 10000 : ℝ) * qraLx u + qraLx u * (1 / 10000 : ℝ) by ring, Real.exp_add]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hu10 (Real.exp_pos _).le).trans_eq
          (by rw [← Real.exp_add]; ring_nf)
  have hBS_bound : (((M : ℝ) * Real.exp (20 * u)) ^ 2 + 8) *
      (Real.log (2 * (M : ℝ)) + qraY u * Real.log (qraY u) + 4) ^ 2 ≤ Real.exp (42 * u) := by
    have h1 : ((M : ℝ) * Real.exp (20 * u)) ^ 2 + 8 ≤ ((M : ℝ) ^ 2 + 8) * Real.exp (40 * u) := by
      have he40 : (Real.exp (20 * u)) ^ 2 = Real.exp (40 * u) := by
        rw [← Real.exp_natCast_mul]; ring_nf
      rw [mul_pow, he40]; nlinarith [Real.one_le_exp (by linarith : (0 : ℝ) ≤ 40 * u)]
    have h2 : qraY u * Real.log (qraY u) ≤ (50 / 23 : ℝ) * u ^ (3 : ℝ) := by
      rw [hlogY_eq]
      calc _ ≤ qraY u * ((50 / 23 : ℝ) * u ^ (1 / 100 : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl1 (by positivity))
              (by positivity)
        _ = (50 / 23 : ℝ) * u ^ (50 / 23 + 1 / 100 : ℝ) := by rw [Real.rpow_add hu_pos]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) (by positivity)
    have hYlog : 0 ≤ qraY u * Real.log (qraY u) := mul_nonneg (by positivity) hlogY_pos.le
    have hsq_le : (Real.log (2 * (M : ℝ)) + qraY u * Real.log (qraY u) + 4) ^ 2 ≤
        (Real.log (2 * (M : ℝ)) + (50 / 23 : ℝ) * u ^ (3 : ℝ) + 4) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    calc _ ≤ Real.exp (40 * u) * (((M : ℝ) ^ 2 + 8) *
          (Real.log (2 * (M : ℝ)) + (50 / 23 : ℝ) * u ^ (3 : ℝ) + 4) ^ 2) := by
          have := mul_le_mul h1 hsq_le (by positivity) (by positivity)
          linarith
      _ ≤ Real.exp (42 * u) := (mul_le_mul_of_nonneg_left hu11 (Real.exp_pos _).le).trans_eq
          (by rw [← Real.exp_add]; ring_nf)
  have ht_lb1 : (999 / 1000 : ℝ) * (Real.exp (50 * u) / qraLx u) ≤ (qraT u : ℝ) := by
    have h1 := (Nat.sub_one_lt_floor (Real.exp (50 * u) / qraLx u)).le
    have h2 : 1 ≤ (1 / 1000 : ℝ) * (Real.exp (50 * u) / qraLx u) := by
      rw [show (1 / 1000 : ℝ) * (Real.exp (50 * u) / qraLx u) =
        Real.exp (50 * u) / (1000 * qraLx u) by ring, one_le_div (by positivity)]
      exact hu13
    linarith
  have hBS_t : 2 * Real.exp (42 * u) + 1 ≤ (1 / 1000 : ℝ) * (qraT u : ℝ) := by
    have hdiv : Real.exp (49 * u) ≤ Real.exp (50 * u) / qraLx u := by
      rw [le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_left (by simpa using hu14) (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add]; ring_nf)
    have h7 : (6000 : ℝ) ≤ Real.exp (7 * u) := by
      have h10 : (10 : ℝ) ≤ Real.exp 10 := by linarith [Real.add_one_le_exp (10 : ℝ)]
      calc (6000 : ℝ) ≤ 10 ^ 7 := by norm_num
        _ ≤ (Real.exp 10) ^ 7 := pow_le_pow_left₀ (by norm_num) h10 7
        _ = Real.exp 70 := by rw [← Real.exp_natCast_mul]; norm_num
        _ ≤ Real.exp (7 * u) := Real.exp_le_exp.mpr (by linarith)
    have h42 : (1 : ℝ) ≤ Real.exp (42 * u) := Real.one_le_exp (by linarith)
    have hsp : Real.exp (49 * u) = Real.exp (42 * u) * Real.exp (7 * u) := by
      rw [← Real.exp_add]; ring_nf
    nlinarith [ht_lb1, hdiv, h7, h42, hsp]
  have h50u : Real.log 2 + 50 * u ≤ (1 / 10000 : ℝ) * qraLx u := by
    rw [Real.rpow_one] at hu15; linarith [Real.log_two_le_one]
  have hlx_nn : 0 ≤ qraLx u := by positivity
  have he50_le : Real.exp (50 * u) ≤ (1 / 2 : ℝ) * Real.exp ((2009 / 10000 : ℝ) * qraLx u) := by
    have h2 := Real.exp_le_exp.mpr (by linarith only [h50u, hlx_nn] :
      Real.log 2 + 50 * u ≤ (2009 / 10000 : ℝ) * qraLx u)
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h2; linarith
  have hbase_final : Real.exp ((2008 / 10000 : ℝ) * qraLx u) ≤
      ((1 / 2 : ℝ) * Real.exp ((2009 / 10000 : ℝ) * qraLx u)) / Real.exp (50 * u) := by
    rw [le_div_iff₀ (Real.exp_pos _)]
    have h2 := Real.exp_le_exp.mpr (by linarith [h50u] :
      (2008 / 10000 : ℝ) * qraLx u + 50 * u + Real.log 2 ≤ (2009 / 10000 : ℝ) * qraLx u)
    rw [Real.exp_add, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h2; linarith
  exact ⟨⟨hY_small, hxBY, by rwa [hlogZ_eq, hlogY_eq], hcalP⟩,
    ⟨hBS_bound, hBS_t, ht_lb1, he50_le, hbase_final⟩⟩

private lemma bakerSchmidtBound_zmod_prod_le {M : ℕ} {calQ : Finset ℕ} {u : ℝ}
    [NeZero (∏ q ∈ calQ, q)] [NeZero M]
    (hM : 1 ≤ M) (hu : 2 ≤ u) (hY_gt1 : 1 < qraY u)
    (hQ : ∀ q ∈ calQ, q.Prime ∧ (q : ℝ) ≤ qraY u ∧
      ∀ p ∈ (q - 1).primeFactors, (p : ℝ) ≤ u)
    (hQ_card : (calQ.card : ℝ) ≤ qraY u)
    (hBS_bound : (((M : ℝ) * Real.exp (20 * u)) ^ 2 + 8) *
      (Real.log (2 * (M : ℝ)) + qraY u * Real.log (qraY u) + 4) ^ 2 ≤ Real.exp (42 * u)) :
    (CommGroup.bakerSchmidtBound ((ZMod (∏ q ∈ calQ, q))ˣ × (ZMod M)ˣ) : ℝ) ≤
      Real.exp (42 * u) := by
  let G := (ZMod (∏ q ∈ calQ, q))ˣ × (ZMod M)ˣ
  let lam := calQ.lcm fun q ↦ q - 1
  have hlam_pos : 0 < lam := Nat.pos_of_ne_zero fun h0 ↦ by
    rcases Finset.lcm_eq_zero_iff.mp h0 with ⟨q, hq, hq0⟩
    have := (hQ q hq).1.two_le; omega
  have hexp_dvd : Monoid.exponent G ∣ lam * M.totient :=
    Monoid.exponent_dvd_of_forall_pow_eq_one fun g ↦ Prod.ext
      (by change g.1 ^ (lam * M.totient) = 1
          rw [pow_mul, zmod_units_pow_lcm_eq_one (fun q hq ↦ (hQ q hq).1), one_pow])
      (by change g.2 ^ (lam * M.totient) = 1
          rw [mul_comm, pow_mul, ← ZMod.card_units_eq_totient, pow_card_eq_one, one_pow])
  have hlam_le : (lam : ℝ) ≤ Real.exp (20 * u) := by
    have h1 := lcm_sub_one_le_exp hY_gt1.le (by linarith : 1 < u) hQ
    have hlu : Real.log u ≠ 0 := (Real.log_pos (by linarith : (1 : ℝ) < u)).ne'
    have hcalc : 9 * (u / Real.log u) * Real.log (qraY u) = (450 / 23 : ℝ) * u := by
      rw [Real.log_rpow (by linarith : (0 : ℝ) < u)]; field_simp [hlu]; ring
    rw [hcalc] at h1; exact h1.trans (Real.exp_le_exp.mpr (by linarith))
  have hexp_le : (Monoid.exponent G : ℝ) ≤ (M : ℝ) * Real.exp (20 * u) := by
    have hle : Monoid.exponent G ≤ lam * M.totient :=
      Nat.le_of_dvd (Nat.mul_pos hlam_pos (Nat.totient_pos.mpr (by omega))) hexp_dvd
    calc (Monoid.exponent G : ℝ) ≤ (lam : ℝ) * (M.totient : ℝ) := by exact_mod_cast hle
      _ ≤ Real.exp (20 * u) * (M : ℝ) :=
          mul_le_mul hlam_le (by exact_mod_cast Nat.totient_le M) (by positivity) (by positivity)
      _ = _ := mul_comm _ _
  have hcardG_le : Real.log (2 * (Fintype.card G : ℝ)) + 4 ≤
      Real.log (2 * (M : ℝ)) + qraY u * Real.log (qraY u) + 4 := by
    have hcard_le : (Fintype.card G : ℝ) ≤ (M : ℝ) * (qraY u) ^ calQ.card := by
      have h1 : Fintype.card G = (∏ q ∈ calQ, q).totient * M.totient := by
        rw [Fintype.card_prod, ZMod.card_units_eq_totient, ZMod.card_units_eq_totient]
      have hL_le : ((∏ q ∈ calQ, q : ℕ) : ℝ) ≤ (qraY u) ^ calQ.card := by
        rw [Nat.cast_prod]
        exact (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
          fun q hq ↦ (hQ q hq).2.1).trans_eq (by simp)
      calc (Fintype.card G : ℝ) = ((∏ q ∈ calQ, q).totient : ℝ) * (M.totient : ℝ) := by
            exact_mod_cast h1
        _ ≤ ((∏ q ∈ calQ, q : ℕ) : ℝ) * (M : ℝ) := mul_le_mul
            (by exact_mod_cast Nat.totient_le _) (by exact_mod_cast Nat.totient_le M)
            (by positivity) (by positivity)
        _ ≤ (M : ℝ) * (qraY u) ^ calQ.card := by
            rw [mul_comm (M : ℝ)]; exact mul_le_mul_of_nonneg_right hL_le (by positivity)
    have hposG : (0 : ℝ) < 2 * (Fintype.card G : ℝ) := by
      have := Fintype.card_pos (α := G); positivity
    have hlog_le := Real.log_le_log hposG
      (mul_le_mul_of_nonneg_left hcard_le (by norm_num : (0 : ℝ) ≤ 2))
    have hlog_rhs : Real.log (2 * ((M : ℝ) * (qraY u) ^ calQ.card)) =
        Real.log (2 * (M : ℝ)) + (calQ.card : ℝ) * Real.log (qraY u) := by
      rw [← mul_assoc, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    rw [hlog_rhs] at hlog_le
    linarith [mul_le_mul_of_nonneg_right hQ_card (Real.log_nonneg hY_gt1.le)]
  have hnn1 : 0 ≤ Real.log (2 * (Fintype.card G : ℝ)) + 4 := by
    have : (1 : ℝ) ≤ (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos (α := G)
    linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * (Fintype.card G : ℝ))]
  have hfirst : (Monoid.exponent G : ℝ) ^ 2 + 8 ≤ ((M : ℝ) * Real.exp (20 * u)) ^ 2 + 8 :=
    _root_.add_le_add (pow_le_pow_left₀ (by positivity) hexp_le 2) le_rfl
  exact (CommGroup.bakerSchmidtBound_le_real G).trans <|
    (mul_le_mul hfirst
      (pow_le_pow_left₀ hnn1 hcardG_le 2) (by positivity) (by positivity)).trans hBS_bound

private lemma euler_product_mul_primes_le {M r : ℕ} {S : Finset ℕ} {Z : ℝ}
    (hM : 1 ≤ M) (hZ : 0 < Z) (hScard : S.card = r)
    (hS : ∀ q ∈ S, q.Prime ∧ Z < (q : ℝ) ∧ M < q)
    (hrZ : (r : ℝ) * Z ^ (-(1 / 2 : ℝ)) ≤ Real.log 2) :
    (∏ p ∈ (M * ∏ q ∈ S, q).primeFactors, (1 + (p : ℝ) ^ (-(1 / 2 : ℝ)))) ≤
      2 * ∏ p ∈ M.primeFactors, (1 + (p : ℝ) ^ (-(1 / 2 : ℝ))) := by
  have hpf_sub : (M * ∏ q ∈ S, q).primeFactors ⊆ M.primeFactors ∪ S := fun p hp ↦ by
    rw [Nat.mem_primeFactors] at hp; rw [Finset.mem_union]
    rcases hp.1.dvd_mul.mp hp.2.1 with hpM | hpS
    · exact Or.inl (Nat.mem_primeFactors.mpr ⟨hp.1, hpM, by omega⟩)
    · right; obtain ⟨q, hqS, hpq⟩ := prime_dvd_finset_prod hp.1 hpS
      rwa [(Nat.prime_dvd_prime_iff_eq hp.1 (hS q hqS).1).mp hpq]
  have hdisj : Disjoint M.primeFactors S := Finset.disjoint_left.mpr fun p hpM hpS ↦ by
    have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hpM)
    have := (hS p hpS).2.2; omega
  have hS_prod : (∏ q ∈ S, (1 + (q : ℝ) ^ (-(1 / 2 : ℝ)))) ≤ 2 := by
    calc _ ≤ ∏ q ∈ S, Real.exp ((q : ℝ) ^ (-(1 / 2 : ℝ))) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun q _ ↦ by
            linarith [Real.add_one_le_exp ((q : ℝ) ^ (-(1 / 2 : ℝ)))]
      _ = Real.exp (∑ q ∈ S, (q : ℝ) ^ (-(1 / 2 : ℝ))) := (Real.exp_sum S _).symm
      _ ≤ Real.exp ((r : ℝ) * Z ^ (-(1 / 2 : ℝ))) := Real.exp_le_exp.mpr <| by
          calc _ ≤ ∑ _q ∈ S, Z ^ (-(1 / 2 : ℝ)) := Finset.sum_le_sum fun q hq ↦
                Real.rpow_le_rpow_of_nonpos hZ (hS q hq).2.1.le (by norm_num)
            _ = _ := by simp [hScard]
      _ ≤ 2 := (Real.exp_le_exp.mpr hrZ).trans_eq (Real.exp_log (by norm_num))
  calc _ ≤ ∏ p ∈ M.primeFactors ∪ S, (1 + (p : ℝ) ^ (-(1 / 2 : ℝ))) :=
        Finset.prod_le_prod_of_subset_of_one_le₀ hpf_sub (fun _ _ ↦ by positivity)
          fun p _ _ ↦ by linarith [Real.rpow_nonneg (Nat.cast_nonneg p) (-(1 / 2 : ℝ))]
    _ = (∏ p ∈ M.primeFactors, (1 + (p : ℝ) ^ (-(1 / 2 : ℝ)))) *
        (∏ q ∈ S, (1 + (q : ℝ) ^ (-(1 / 2 : ℝ)))) := Finset.prod_union hdisj
    _ ≤ _ := by
        rw [mul_comm (2 : ℝ)]
        exact mul_le_mul_of_nonneg_left hS_prod (Finset.prod_nonneg fun _ _ ↦ by positivity)

private lemma qra_prod_upper_le_rpow {M : ℕ} {S : Finset ℕ} {u : ℝ}
    (hM : 1 ≤ M) (hY_gt1 : 1 < qraY u) (hr_pos : 1 ≤ qraR M u)
    (hScard : S.card = qraR M u) (hS_le : ∀ q ∈ S, (q : ℝ) ≤ qraY u) :
    ((M * ∏ q ∈ S, q : ℕ) : ℝ) ≤ (Real.exp (qraLx u)) ^ (373 / 1000 : ℝ) := by
  have hlogY_pos : 0 < Real.log (qraY u) := Real.log_pos hY_gt1
  have hprod_le : ((∏ q ∈ S, q : ℕ) : ℝ) ≤ (qraY u) ^ qraR M u := by
    rw [Nat.cast_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) hS_le).trans_eq (by simp [hScard])
  have hr_le : (qraR M u : ℝ) * Real.log (qraY u) + Real.log M ≤
      (373 / 1000 : ℝ) * qraLx u := by
    have hfl : (qraR M u : ℝ) ≤
        ((373 / 1000 : ℝ) * qraLx u - Real.log M) / Real.log (qraY u) :=
      Nat.floor_le <| by
        by_contra hlt; push Not at hlt
        have : qraR M u = 0 := Nat.floor_eq_zero.mpr (by linarith); omega
    linarith [(le_div_iff₀ hlogY_pos).mp hfl]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hY_pos : (0 : ℝ) < qraY u := zero_lt_one.trans hY_gt1
  have hY_pow : (qraY u) ^ qraR M u = Real.exp ((qraR M u : ℝ) * Real.log (qraY u)) := by
    rw [← Real.rpow_natCast (qraY u) (qraR M u), Real.rpow_def_of_pos hY_pos, mul_comm]
  have hM_exp : (M : ℝ) = Real.exp (Real.log M) := (Real.exp_log hM_pos).symm
  have hstep1 : ((M * ∏ q ∈ S, q : ℕ) : ℝ) ≤ (M : ℝ) * (qraY u) ^ qraR M u := by
    rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg _)
  have hstep2 : (M : ℝ) * (qraY u) ^ qraR M u =
      Real.exp (Real.log M + (qraR M u : ℝ) * Real.log (qraY u)) := by
    conv_lhs => rw [hM_exp, hY_pow]
    rw [← Real.exp_add]
  have hstep3 : Real.exp (Real.log M + (qraR M u : ℝ) * Real.log (qraY u)) ≤
      (Real.exp (qraLx u)) ^ (373 / 1000 : ℝ) := by
    rw [← Real.exp_mul]; exact Real.exp_le_exp.mpr (by linarith)
  exact (hstep1.trans_eq hstep2).trans hstep3

private lemma qra_prod_lower_ge_rpow {M : ℕ} {S : Finset ℕ} {u : ℝ}
    (hZ_pos : 0 < qraZ u)
    (hr_logZ : ((373 / 1000 : ℝ) - 1 / 10000) * qraLx u ≤ (qraR M u : ℝ) * Real.log (qraZ u))
    (hScard : S.card = qraR M u) (hS_ge : ∀ q ∈ S, qraZ u ≤ (q : ℝ)) :
    (Real.exp (qraLx u)) ^ ((373 / 1000 : ℝ) - 1 / 10000) ≤ ((∏ q ∈ S, q : ℕ) : ℝ) := by
  have hprod_ge : (qraZ u) ^ qraR M u ≤ ((∏ q ∈ S, q : ℕ) : ℝ) := by
    rw [Nat.cast_prod]
    have hconst : (qraZ u) ^ qraR M u = ∏ _q ∈ S, qraZ u := by rw [Finset.prod_const, hScard]
    exact hconst.trans_le (Finset.prod_le_prod₀ (fun _ _ ↦ hZ_pos.le) hS_ge)
  have hZ_pow : Real.exp ((qraR M u : ℝ) * Real.log (qraZ u)) = (qraZ u) ^ qraR M u := by
    rw [mul_comm, ← Real.rpow_def_of_pos hZ_pos, Real.rpow_natCast]
  have hstep1 : (Real.exp (qraLx u)) ^ ((373 / 1000 : ℝ) - 1 / 10000) =
      Real.exp (((373 / 1000 : ℝ) - 1 / 10000) * qraLx u) := by
    rw [← Real.exp_mul, mul_comm]
  exact hstep1.le.trans (((Real.exp_le_exp.mpr hr_logZ).trans_eq hZ_pow).trans hprod_ge)

private lemma qra_final_rpow_le {Pcard t s0 D : ℕ} {u X : ℝ}
    (hX_pos : 0 < X) (hlogX_pos : 0 < Real.log X) (hlogX_eq : Real.log X = Real.exp (50 * u))
    (hu_pos : 0 < u) (hlx_pos : 0 < qraLx u)
    (hs0_e42 : (s0 : ℝ) ≤ Real.exp (42 * u)) (hD_e42 : (D : ℝ) ≤ Real.exp (42 * u) + 1)
    (hsub_le : s0 + D ≤ t) (hs0_P : s0 ≤ Pcard) (hs0_lt_t : s0 < t)
    (hP_card_ge : Real.exp ((2009 / 10000 : ℝ) * qraLx u) ≤ (Pcard : ℝ))
    (he50_le : Real.exp (50 * u) ≤ (1 / 2 : ℝ) * Real.exp ((2009 / 10000 : ℝ) * qraLx u))
    (ht_lb1 : (999 / 1000 : ℝ) * (Real.exp (50 * u) / qraLx u) ≤ (t : ℝ))
    (ht_le_e50 : (t : ℝ) ≤ Real.exp (50 * u))
    (hBS_t : 2 * Real.exp (42 * u) + 1 ≤ (1 / 1000 : ℝ) * (t : ℝ))
    (hbase_final : Real.exp ((2008 / 10000 : ℝ) * qraLx u) ≤
      ((1 / 2 : ℝ) * Real.exp ((2009 / 10000 : ℝ) * qraLx u)) / Real.exp (50 * u)) :
    X ^ (1 / 5 : ℝ) ≤ (((Pcard - s0 : ℕ) : ℝ) / ((t - s0 : ℕ) : ℝ)) ^ (t - s0 - D) := by
  have hexp_ge : (998 / 1000 : ℝ) * (Real.log X / qraLx u) ≤ ((t - s0 - D : ℕ) : ℝ) := by
    rw [Nat.sub_sub, Nat.cast_sub hsub_le, Nat.cast_add, hlogX_eq]
    nlinarith [ht_lb1, hs0_e42, hD_e42, hBS_t, div_nonneg (Real.exp_pos (50 * u)).le hlx_pos.le]
  have hbase_ge : Real.exp ((2008 / 10000 : ℝ) * qraLx u) ≤
      ((Pcard - s0 : ℕ) : ℝ) / ((t - s0 : ℕ) : ℝ) := by
    have hnum : (1 / 2 : ℝ) * Real.exp ((2009 / 10000 : ℝ) * qraLx u) ≤
        ((Pcard - s0 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hs0_P]
      have h42_50 : Real.exp (42 * u) ≤ Real.exp (50 * u) :=
        Real.exp_le_exp.mpr (by linarith only [hu_pos])
      linarith only [hP_card_ge, hs0_e42, h42_50, he50_le]
    have hden_pos : (0 : ℝ) < ((t - s0 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < t - s0)
    exact hbase_final.trans (div_le_div₀ (by positivity) hnum hden_pos
      ((Nat.cast_le.mpr (Nat.sub_le t s0)).trans ht_le_e50))
  set m := t - s0 - D
  calc X ^ (1 / 5 : ℝ) = Real.exp ((1 / 5 : ℝ) * Real.log X) := by
        rw [Real.rpow_def_of_pos hX_pos, mul_comm]
    _ ≤ Real.exp ((m : ℝ) * ((2008 / 10000 : ℝ) * qraLx u)) := Real.exp_le_exp.mpr <| by
        have hmul := mul_le_mul_of_nonneg_right hexp_ge
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2008 / 10000) hlx_pos.le)
        have hsimp : (998 / 1000 : ℝ) * (Real.log X / qraLx u) * ((2008 / 10000 : ℝ) * qraLx u) =
            (2003984 / 10000000 : ℝ) * Real.log X := by field_simp [hlx_pos.ne']; ring
        linarith only [hsimp ▸ hmul, hlogX_pos]
    _ = (Real.exp ((2008 / 10000 : ℝ) * qraLx u)) ^ m := by rw [← Real.exp_natCast_mul]
    _ ≤ (((Pcard - s0 : ℕ) : ℝ) / ((t - s0 : ℕ) : ℝ)) ^ m :=
        pow_le_pow_left₀ (Real.exp_pos _).le hbase_ge m

/-- **AGP–Matomäki Quadratic-Residue Carmichael Assembly**: assuming a lower bound of order
$Y / \log Y$ on shifted-smooth primes $q \in (Y / (\log Y)^2, Y]$ in coprime arithmetic
progressions (with all prime factors of $q - 1$ at most $Y^{23/50}$) and an exceptional-modulus
Bombieri–Vinogradov bound at level $x^{373/1000}$ for moduli with bounded Euler product
$\prod_{p \mid n}(1 + p^{-1/2})$, there exists $X_0$ such that for every $a$ coprime to $M$ that
is a square modulo $M$ and every $X \ge X_0$, the count of Carmichael numbers up to $X$ congruent
to $a \pmod M$ satisfies $C(X; M, a) \ge X^{1/5}$. -/
theorem matomaki_carmichaelCountMod_of_smooth_and_exceptional
    {M : ℕ} (hM : 1 ≤ M)
    (hSmooth : ∀ W c : ℕ, 1 ≤ W → c.Coprime W →
      ∃ c₀ > (0 : ℝ), ∃ Y₀ : ℝ, 4 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y →
        c₀ * (Y / Real.log Y) ≤
          (((Finset.Icc 1 ⌊Y⌋₊).filter fun q : ℕ ↦
            q.Prime ∧ Y / (Real.log Y) ^ 2 < (q : ℝ) ∧ q ≡ c [MOD W] ∧
              ∀ r ∈ (q - 1).primeFactors, (r : ℝ) ≤ Y ^ (23 / 50 : ℝ)).card : ℝ))
    (hExc : ∀ E₀ : ℝ, 1 ≤ E₀ →
      ∃ C₂ : ℕ, ∃ C_E > (0 : ℝ), ∀ K₁ : ℝ, 0 < K₁ →
        ∃ x₀ : ℝ, Real.exp 2 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
          ∃ calE : Finset ℕ, (calE.card : ℝ) ≤ C_E * (Real.log x) ^ C₂ ∧
            (∀ e ∈ calE, (Real.log x) ^ K₁ < (e : ℝ)) ∧
            ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ (373 / 1000 : ℝ) →
              (∏ p ∈ n.primeFactors, (1 + (p : ℝ) ^ (-(1 / 2 : ℝ)))) ≤ E₀ →
              (∀ e ∈ calE, ¬ e ∣ n) →
              ∀ c : ℕ, c.Coprime n →
                x / (2 * (n.totient : ℝ) * Real.log x) ≤
                  (Nat.primeCountingMod x n c : ℝ)) :
    ∃ X₀ : ℝ, ∀ a : ℕ, a.Coprime M → IsSquare (a : ZMod M) →
      ∀ X : ℝ, X₀ ≤ X → X ^ (1 / 5 : ℝ) ≤ (carmichaelCountMod a M X : ℝ) := by
  let S_M := M.totient.primeFactors.erase 2
  let W_M := 4 * ∏ r ∈ S_M, r
  have hS_M : ∀ r ∈ S_M, r.Prime ∧ r ≠ 2 := fun r hr ↦ by
    rcases Finset.mem_erase.mp hr with ⟨hr2, hrp⟩; exact ⟨Nat.prime_of_mem_primeFactors hrp, hr2⟩
  obtain ⟨c_M, hc_M_cop, hc_M4, hc_Mr⟩ :=
    exists_coprime_modEq_three_four_and_two_odd_primeFactors S_M hS_M
  obtain ⟨c₀, hc₀, Y₀, _, hQ_lb⟩ := hSmooth W_M c_M
    (by have := Finset.prod_pos fun r hr ↦ (hS_M r hr).1.pos; dsimp only [W_M]; omega) hc_M_cop
  let E₀ : ℝ := 2 * ∏ p ∈ M.primeFactors, (1 + (p : ℝ) ^ (-(1 / 2 : ℝ)))
  have hE₀ : 1 ≤ E₀ := by
    have hprod : (1 : ℝ) ≤ ∏ p ∈ M.primeFactors, (1 + (p : ℝ) ^ (-(1 / 2 : ℝ))) := by
      simpa using Finset.prod_le_prod₀ (s := M.primeFactors) (f := fun _ ↦ (1 : ℝ))
        (fun _ _ ↦ by norm_num) fun p _ ↦ by
          linarith [Real.rpow_nonneg (Nat.cast_nonneg p) (-(1 / 2 : ℝ))]
    dsimp only [E₀]; linarith only [hprod]
  obtain ⟨C₂, C_E, hCE, hExc'⟩ := hExc E₀ hE₀
  obtain ⟨x₀, hx₀, hExc''⟩ := hExc' (100 * (C₂ : ℝ) + 10) (by positivity)
  have hy_t : Tendsto (fun X : ℝ ↦ Real.log (Real.log X) / 50) atTop atTop :=
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).atTop_div_const (by norm_num)
  have hev := (hy_t.eventually (eventually_params_r_and_subsets hM hc₀ hCE (C₂ := C₂) (Y₀ := Y₀)
    (x₀ := x₀))).and ((hy_t.eventually (eventually_params_sieve_and_group hM)).and
      (eventually_gt_atTop (Real.exp (Real.exp 2))))
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨X₀, fun a ha hsq X hX ↦ ?_⟩
  obtain ⟨b, -, hb, hba⟩ := lift_isSquare_zmod hM ha hsq
  rcases hX₀ X hX with ⟨⟨⟨hu2, hY_ge, hx_ge, hZ_ge⟩, ⟨hr_pos, hr_ge_s, hr_le_c0⟩,
    ⟨hr_Z_inv, hr_logZ, hE_thresh, hE_small, hgood_exp⟩⟩,
    ⟨⟨hY_small, hxBY, hmert, hcalP_exp⟩,
      ⟨hBS_bound, hBS_t, ht_lb1, he50_le, hbase_final⟩⟩, hX_gt⟩
  set u := Real.log (Real.log X) / 50
  have hu_pos : 0 < u := lt_of_lt_of_le (by norm_num) hu2
  have hX_pos : 0 < X := (Real.exp_pos _).trans hX_gt
  have hlogX_pos : 0 < Real.log X := by
    have := Real.log_lt_log (Real.exp_pos _) hX_gt; rw [Real.log_exp] at this
    exact (Real.exp_pos 2).trans this
  have hlogX_eq : Real.log X = Real.exp (50 * u) := by
    rw [show 50 * u = Real.log (Real.log X) by dsimp only [u]; ring, Real.exp_log hlogX_pos]
  have hY_rpow : (qraY u) ^ (23 / 50 : ℝ) = u := by rw [← Real.rpow_mul hu_pos.le]; norm_num
  have hY_e2 : Real.exp 2 ≤ qraY u := (le_max_right Y₀ (Real.exp 2)).trans hY_ge
  have hY_gt1 : 1 < qraY u := by linarith only [Real.add_one_le_exp (2 : ℝ), hY_e2]
  have hY_pos : 0 < qraY u := zero_lt_one.trans hY_gt1
  have hlogY_pos : 0 < Real.log (qraY u) := Real.log_pos hY_gt1
  have hZ_ge2 : 2 ≤ qraZ u := (le_max_left 2 ((M : ℝ) + 2)).trans hZ_ge
  have hZ_pos : 0 < qraZ u := lt_of_lt_of_le (by norm_num) hZ_ge2
  have hlx_pos : 0 < qraLx u := Real.rpow_pos_of_pos hu_pos _
  set calQ : Finset ℕ := (Finset.Icc 1 ⌊qraY u⌋₊).filter fun q : ℕ ↦
    q.Prime ∧ qraY u / (Real.log (qraY u)) ^ 2 < (q : ℝ) ∧ q ≡ c_M [MOD W_M] ∧
      ∀ p ∈ (q - 1).primeFactors, (p : ℝ) ≤ (qraY u) ^ (23 / 50 : ℝ)
  have hQ_card_lb : c₀ * (qraY u / Real.log (qraY u)) ≤ (calQ.card : ℝ) := by
    convert hQ_lb (qraY u) ((le_max_left Y₀ (Real.exp 2)).trans hY_ge)
  have hQ_prop : ∀ q ∈ calQ, q.Prime ∧ qraZ u < (q : ℝ) ∧ (q : ℝ) ≤ qraY u ∧ M < q ∧
      q ≡ c_M [MOD W_M] ∧ ∀ p ∈ (q - 1).primeFactors, (p : ℝ) ≤ u := fun q hq ↦ by
    simp only [calQ, Finset.mem_filter, Finset.mem_Icc] at hq
    have hMq : M < q := by
      have hM_le_Z : (M : ℝ) + 2 ≤ qraZ u := (le_max_right 2 ((M : ℝ) + 2)).trans hZ_ge
      have hlt : (M : ℝ) < (q : ℝ) := by linarith only [hM_le_Z, hq.2.2.1]
      exact_mod_cast hlt
    exact ⟨hq.2.1, hq.2.2.1, (Nat.cast_le.mpr hq.1.2).trans (Nat.floor_le hY_pos.le),
      hMq, hq.2.2.2.1, fun p hp ↦ hY_rpow ▸ hq.2.2.2.2 p hp⟩
  have hr_le_Q : qraR M u ≤ calQ.card := by
    have hYnn : 0 ≤ c₀ * (qraY u / Real.log (qraY u)) :=
      mul_nonneg hc₀.le (div_nonneg hY_pos.le hlogY_pos.le)
    have hdiv_le : c₀ * (qraY u / Real.log (qraY u)) / u ≤ c₀ * (qraY u / Real.log (qraY u)) :=
      _root_.div_le_self hYnn (by linarith only [hu2] : (1 : ℝ) ≤ u)
    have hreal : (qraR M u : ℝ) ≤ (calQ.card : ℝ) := (hr_le_c0.trans hdiv_le).trans hQ_card_lb
    exact_mod_cast hreal
  have hQ_nontriv : ∃ q ∈ calQ, 2 < q := by
    obtain ⟨q, hq⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by omega) hr_le_Q)
    exact ⟨q, hq, by exact_mod_cast lt_of_le_of_lt hZ_ge2 (hQ_prop q hq).2.1⟩
  obtain ⟨calE, hE_card, hE_lb, hE_bv⟩ := hExc'' (Real.exp (qraLx u)) hx_ge
  rw [Real.log_exp] at hE_card hE_lb
  classical
  set goodSubsets := (calQ.powersetCard (qraR M u)).filter fun S ↦
    ∀ e ∈ calE, ¬ e ∣ M * ∏ q ∈ S, q
  have hgood_card : Real.exp ((2011 / 10000 : ℝ) * qraLx u) ≤ (goodSubsets.card : ℝ) := by
    have hE_small' : (calE.card : ℝ) * ((qraR M u : ℝ) / (calQ.card : ℝ)) ^ (40 * C₂ + 4) ≤
        1 / 2 := by
      have hrat : (qraR M u : ℝ) / (calQ.card : ℝ) ≤ 1 / u := by
        have hQpos : (0 : ℝ) < (calQ.card : ℝ) := by exact_mod_cast (hr_pos.trans hr_le_Q)
        rw [div_le_div_iff₀ hQpos hu_pos, one_mul]
        have hru := (le_div_iff₀ hu_pos).mp hr_le_c0
        exact hru.trans hQ_card_lb
      refine (mul_le_mul hE_card (pow_le_pow_left₀
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hrat _)
        (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _)
        (mul_nonneg hCE.le (pow_nonneg hlx_pos.le _))).trans hE_small
    have h1 := goodSubsets_card_ge hM hY_gt1 hr_ge_s hr_le_Q hr_pos
      (fun q hq ↦ ⟨(hQ_prop q hq).1, (hQ_prop q hq).2.2.1, (hQ_prop q hq).2.2.2.1⟩)
      hE_lb hE_thresh hE_small'
    have h2 : (1 / 2 : ℝ) * ((c₀ * (qraY u / Real.log (qraY u))) / (qraR M u : ℝ)) ^ qraR M u ≤
        (1 / 2 : ℝ) * ((calQ.card : ℝ) / (qraR M u : ℝ)) ^ qraR M u :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (div_nonneg (mul_nonneg hc₀.le (div_nonneg hY_pos.le hlogY_pos.le))
          (Nat.cast_nonneg _))
        (div_le_div_of_nonneg_right hQ_card_lb (Nat.cast_nonneg _)) _) (by norm_num)
    exact hgood_exp.trans (h2.trans h1)
  have hgood_sub : ∀ S ∈ goodSubsets, S ⊆ calQ := fun S hS ↦
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).1
  have hd_upper : ∀ S ∈ goodSubsets,
      ((M * ∏ q ∈ S, q : ℕ) : ℝ) ≤ (Real.exp (qraLx u)) ^ (373 / 1000 : ℝ) := fun S hS ↦
    qra_prod_upper_le_rpow hM hY_gt1 hr_pos
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
      fun q hq ↦ (hQ_prop q (hgood_sub S hS hq)).2.2.1
  have hd_lower : ∀ S ∈ goodSubsets,
      (Real.exp (qraLx u)) ^ ((373 / 1000 : ℝ) - 1 / 10000) ≤ ((∏ q ∈ S, q : ℕ) : ℝ) :=
    fun S hS ↦ qra_prod_lower_ge_rpow hZ_pos hr_logZ
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
      fun q hq ↦ (hQ_prop q (hgood_sub S hS hq)).2.1.le
  have hprim_lb : ∀ S ∈ goodSubsets, ∀ c : ℕ, c.Coprime (M * ∏ q ∈ S, q) →
      Real.exp (qraLx u) /
        (2 * ((M * ∏ q ∈ S, q).totient : ℝ) * Real.log (Real.exp (qraLx u))) ≤
          (Nat.primeCountingMod (Real.exp (qraLx u)) (M * ∏ q ∈ S, q) c : ℝ) := fun S hS c hc ↦
    hE_bv (M * ∏ q ∈ S, q)
      (Nat.mul_pos (by omega) (Finset.prod_pos fun q hq ↦ (hQ_prop q (hgood_sub S hS hq)).1.pos))
      (hd_upper S hS)
      (euler_product_mul_primes_le hM hZ_pos
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
        (fun q hq ↦ ⟨(hQ_prop q (hgood_sub S hS hq)).1, (hQ_prop q (hgood_sub S hS hq)).2.1,
          (hQ_prop q (hgood_sub S hS hq)).2.2.2.1⟩) hr_Z_inv)
      (Finset.mem_filter.mp hS).2 c hc
  obtain ⟨k, _, hkL, calP, hP_prop, hP_lb⟩ :=
    exists_coprime_prime_subset_of_good_subsets hM hb hY_e2 hZ_ge2 (hx₀.trans hx_ge)
      (by norm_num) (fun q hq ↦ ⟨(hQ_prop q hq).1, (hQ_prop q hq).2.1,
        (hQ_prop q hq).2.2.1, (hQ_prop q hq).2.2.2.1⟩) hgood_sub hd_upper hd_lower hprim_lb
      (by simpa [Real.log_exp] using hY_small) hxBY hmert
  have hP_card_ge : Real.exp ((2009 / 10000 : ℝ) * qraLx u) ≤ (calP.card : ℝ) := by
    rw [Real.log_exp] at hP_lb
    exact hcalP_exp.trans ((div_le_div_of_nonneg_right hgood_card (by positivity)).trans hP_lb)
  have hL_pos : 0 < ∏ q ∈ calQ, q := Finset.prod_pos fun q hq ↦ (hQ_prop q hq).1.pos
  have : NeZero (∏ q ∈ calQ, q) := ⟨by omega⟩
  have : NeZero M := ⟨by omega⟩
  let G := (ZMod (∏ q ∈ calQ, q))ˣ × (ZMod M)ˣ
  have hQ_le_Y : (calQ.card : ℝ) ≤ qraY u :=
    (Nat.cast_le.mpr ((Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp))).trans
      (Nat.floor_le hY_pos.le)
  have hBS_le_e42 : (CommGroup.bakerSchmidtBound G : ℝ) ≤ Real.exp (42 * u) :=
    bakerSchmidtBound_zmod_prod_le hM hu2 hY_gt1
      (fun q hq ↦ ⟨(hQ_prop q hq).1, (hQ_prop q hq).2.2.1, (hQ_prop q hq).2.2.2.2.2⟩)
      hQ_le_Y hBS_bound
  have ht_le_e50 : (qraT u : ℝ) ≤ Real.exp (50 * u) :=
    (Nat.floor_le (div_nonneg (Real.exp_pos _).le hlx_pos.le)).trans
      (_root_.div_le_self (Real.exp_pos _).le
        (Real.one_le_rpow (by linarith only [hu2] : (1 : ℝ) ≤ u) (by norm_num)))
  have hBS_t_nat : 2 * CommGroup.bakerSchmidtBound G + 1 ≤ qraT u := by
    have hreal : (2 * CommGroup.bakerSchmidtBound G + 1 : ℝ) ≤ (qraT u : ℝ) := by
      linarith only [hBS_le_e42, hBS_t, Nat.cast_nonneg (α := ℝ) (qraT u)]
    exact_mod_cast hreal
  have ht_le_P : qraT u ≤ calP.card := by
    have hreal : (qraT u : ℝ) ≤ (calP.card : ℝ) :=
      ht_le_e50.trans (he50_le.trans (by
        linarith only [hP_card_ge, Real.exp_pos ((2009 / 10000 : ℝ) * qraLx u)]))
    exact_mod_cast hreal
  have hBS_le_P : CommGroup.bakerSchmidtBound G ≤ calP.card := by omega
  have hxt : (Real.exp (qraLx u)) ^ qraT u ≤ X := by
    have hmul : (qraT u : ℝ) * qraLx u ≤ Real.log X :=
      (le_div_iff₀ hlx_pos).mp (hlogX_eq ▸ Nat.floor_le (div_nonneg (Real.exp_pos _).le hlx_pos.le))
    rw [← Real.exp_natCast_mul]; exact (Real.exp_le_exp.mpr hmul).trans_eq (Real.exp_log hX_pos)
  obtain ⟨S₀, hS₀_card, hcount⟩ := carmichaelCountMod_ge_of_prime_set hM hb hba
    (fun q hq ↦ ⟨(hQ_prop q hq).1, (hQ_prop q hq).2.2.1⟩) hQ_nontriv
    (gcd_lcm_sub_one_totient_dvd_two hM hc_M4 hc_Mr
      fun q hq ↦ ⟨(hQ_prop q hq).1, (hQ_prop q hq).2.2.2.2.1⟩)
    hkL hP_prop hxt hBS_le_P hBS_t_nat ht_le_P
  change S₀.card ≤ CommGroup.bakerSchmidtBound G at hS₀_card
  have hS₀_e42 : (S₀.card : ℝ) ≤ Real.exp (42 * u) := (Nat.cast_le.mpr hS₀_card).trans hBS_le_e42
  have hD_bs_nat : CommGroup.davenportConstant G ≤ CommGroup.bakerSchmidtBound G + 1 :=
    CommGroup.davenportConstant_le_bakerSchmidtBound_add_one G
  have hD_e42 : (CommGroup.davenportConstant G : ℝ) ≤ Real.exp (42 * u) + 1 := by
    have h1 : (CommGroup.davenportConstant G : ℝ) ≤ (CommGroup.bakerSchmidtBound G : ℝ) + 1 := by
      exact_mod_cast hD_bs_nat
    linarith only [h1, hBS_le_e42]
  exact (qra_final_rpow_le hX_pos hlogX_pos hlogX_eq hu_pos hlx_pos hS₀_e42 hD_e42
    (by omega) (hS₀_card.trans hBS_le_P) (by omega) hP_card_ge he50_le ht_lb1 ht_le_e50
    hBS_t hbase_final).trans hcount

end PaperLib.Nat
