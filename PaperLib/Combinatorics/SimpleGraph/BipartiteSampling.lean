module

public import PaperLib.Probability.ProbabilityMassFunction.ProductChain
public import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Unclustered Bipartite Edge-Sampling Lemma

This module proves the probabilistic bipartite edge-sampling lemma of
Alon–Bucić–Sauermann–Zakharov–Zamir for star-injectively colored boundary cuts on finite graphs:
given a set `F` of boundary edges between `U` and `V \ U` of size `#F ≥ ε d #U` with right degrees
at most `d` on `V \ U` and an edge-to-coordinate assignment `col: Sym2 V → ι` injective on every
vertex star, if each coordinate event holds with probability at least `ℓ / d` under a product
distribution `piWeight w`, then with probability at least `1 - 15 exp(-ε ℓ / 16)` there exists an
active subset `F' ⊆ F` of size at least `(ε / 12) ℓ #U` whose right degrees on `V \ U` are at most
`2 ℓ`.

## Main declarations

* `SimpleGraph.le_distProb_exists_unclustered_bipartite_subset`

## Source correspondence

* `SimpleGraph.le_distProb_exists_unclustered_bipartite_subset`
  (Alon, Bucić, Sauermann, Zakharov, and Zamir, *Proc. London Math. Soc.* (3) 130 (2025), e70010,
  Lemma 4.6).
-/

open scoped Finset

namespace SimpleGraph

open ProbabilityTheory PaperLib.ProbabilityTheory

private lemma sum_left_star_card_eq {V : Type*} [DecidableEq V] {U : Finset V}
    {F : Finset (Sym2 V)} (hbdry : ∀ e ∈ F, ∃ u ∈ U, ∃ w ∉ U, e = s(u, w)) :
    (∑ u ∈ U, #(F.filter fun e ↦ u ∈ e)) = #F := by
  have hdisj : (U : Set V).PairwiseDisjoint (fun u ↦ F.filter fun e ↦ u ∈ e) := by
    intro u₁ hu₁ u₂ hu₂ hne
    change Disjoint (F.filter fun e ↦ u₁ ∈ e) (F.filter fun e ↦ u₂ ∈ e)
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    have he₁' := Finset.mem_filter.mp he₁
    have he₂' := Finset.mem_filter.mp he₂
    obtain ⟨a, _, b, hbU, rfl⟩ := hbdry e he₁'.1
    have h1 : u₁ = a := by
      rcases Sym2.mem_iff.mp he₁'.2 with rfl | rfl
      · rfl
      · exact (hbU hu₁).elim
    have h2 : u₂ = a := by
      rcases Sym2.mem_iff.mp he₂'.2 with rfl | rfl
      · rfl
      · exact (hbU hu₂).elim
    exact hne (h1.trans h2.symm)
  have hbi : U.biUnion (fun u ↦ F.filter fun e ↦ u ∈ e) = F := by
    ext e
    rw [Finset.mem_biUnion]
    refine ⟨fun ⟨u, _, he⟩ ↦ (Finset.mem_filter.mp he).1, fun he ↦ ?_⟩
    obtain ⟨u, huU, w, _, rfl⟩ := hbdry e he
    exact ⟨u, huU, Finset.mem_filter.mpr ⟨he, Sym2.mem_mk_left u w⟩⟩
  rw [← Finset.card_biUnion hdisj, hbi]

private lemma exact_bipartite_sampling {V ι S : Type*} [DecidableEq V] [Fintype ι] [DecidableEq ι]
    [Fintype S] {w : ι → S → ℝ} (hw : ∀ i, IsProbDist (w i))
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {ℓ d : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓd : ℓ ≤ d)
    (U : Finset V) (F : Finset (Sym2 V))
    (hbdry : ∀ e ∈ F, ∃ u ∈ U, ∃ w ∉ U, e = s(u, w))
    (hF_card : ε * (d : ℝ) * (#U : ℝ) ≤ (#F : ℝ))
    (hdeg_right : ∀ v ∉ U, #(F.filter fun e ↦ v ∈ e) ≤ d)
    (col : Sym2 V → ι)
    (hinj : ∀ v : V, Set.InjOn col ((F.filter fun e ↦ v ∈ e) : Set (Sym2 V)))
    (A : ι → S → Prop)
    (hexact : ∀ e ∈ F, distProb (w (col e)) (A (col e)) = (ℓ : ℝ) / (d : ℝ)) :
    1 - 15 * Real.exp (-ε * (ℓ : ℝ) / 16) ≤
      distProb (piWeight w) (fun ω ↦
        ∃ F' ⊆ F,
          (ε / 12) * (ℓ : ℝ) * (#U : ℝ) ≤ (#F' : ℝ) ∧
          (∀ e ∈ F', A (col e) (ω (col e))) ∧
          ∀ v ∉ U, #(F'.filter fun e ↦ v ∈ e) ≤ 2 * ℓ) := by
  classical
  by_cases htriv : ε = 0 ∨ U = ∅
  · have hprob_one : distProb (piWeight w) (fun ω ↦
        ∃ F' ⊆ F,
          (ε / 12) * (ℓ : ℝ) * (#U : ℝ) ≤ (#F' : ℝ) ∧
          (∀ e ∈ F', A (col e) (ω (col e))) ∧
          ∀ v ∉ U, #(F'.filter fun e ↦ v ∈ e) ≤ 2 * ℓ) = 1 := by
      rw [← (isProbDist_piWeight hw).sum_eq_one, distProb_def]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      have hex : ∃ F' ⊆ F,
          (ε / 12) * (ℓ : ℝ) * (#U : ℝ) ≤ (#F' : ℝ) ∧
          (∀ e ∈ F', A (col e) (ω (col e))) ∧
          ∀ v ∉ U, #(F'.filter fun e ↦ v ∈ e) ≤ 2 * ℓ := by
        refine ⟨∅, Finset.empty_subset _, ?_, by simp, by simp⟩
        rcases htriv with rfl | rfl <;> simp
      simp [hex]
    rw [hprob_one]
    have : 0 ≤ 15 * Real.exp (-ε * (ℓ : ℝ) / 16) := by positivity
    linarith
  push Not at htriv
  obtain ⟨hε_ne, hU_ne⟩ := htriv
  have hε_pos : 0 < ε := lt_of_le_of_ne hε0 hε_ne.symm
  have hd_pos : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hℓ_pos : 0 < (ℓ : ℝ) := by exact_mod_cast hℓ1
  have hU_pos : 0 < (#U : ℝ) := by exact_mod_cast Finset.card_pos.mpr hU_ne
  have hF_pos : 0 < (#F : ℝ) := lt_of_lt_of_le (by positivity) hF_card
  let starF : V → Finset (Sym2 V) := fun v ↦ F.filter fun e ↦ v ∈ e
  let U' : Finset V := U.filter fun u ↦ ε * (d : ℝ) / 2 ≤ (#(starF u) : ℝ)
  have hsum_U : (∑ u ∈ U, (#(starF u) : ℝ)) = (#F : ℝ) := by
    exact_mod_cast sum_left_star_card_eq hbdry
  have hsum_U' : (#F : ℝ) / 2 ≤ ∑ u ∈ U', (#(starF u) : ℝ) := by
    have hsplit := Finset.sum_sdiff (s₁ := U') (s₂ := U) (Finset.filter_subset _ _)
      (f := fun u ↦ (#(starF u) : ℝ))
    have hlow : ∑ u ∈ U \ U', (#(starF u) : ℝ) ≤ (#F : ℝ) / 2 := by
      have h1 : ∑ u ∈ U \ U', (#(starF u) : ℝ) ≤ ∑ _ ∈ U \ U', (ε * (d : ℝ) / 2) := by
        refine Finset.sum_le_sum fun u hu ↦ ?_
        have ⟨huU, huU'⟩ := Finset.mem_sdiff.mp hu
        have hnot : ¬ ε * (d : ℝ) / 2 ≤ (#(starF u) : ℝ) :=
          fun hle ↦ huU' (Finset.mem_filter.mpr ⟨huU, hle⟩)
        exact (not_le.mp hnot).le
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      have hcard_le : (#(U \ U') : ℝ) ≤ (#U : ℝ) := by
        exact_mod_cast Finset.card_le_card Finset.sdiff_subset
      have h2 : (#(U \ U') : ℝ) * (ε * (d : ℝ) / 2) ≤ (#U : ℝ) * (ε * (d : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right hcard_le (by positivity)
      linarith
    linarith
  have hS_pos : 0 < ∑ u ∈ U', (#(starF u) : ℝ) := by linarith
  -- Bad left vertices: active incident count `< (ℓ / (2 d)) * deg(u)`.
  let activeAt : V → (ι → S) → ℕ :=
    fun v ω ↦ #((starF v).filter fun e ↦ A (col e) (ω (col e)))
  let isBad : V → (ι → S) → Prop :=
    fun u ω ↦ (activeAt u ω : ℝ) < (ℓ : ℝ) * (#(starF u) : ℝ) / (2 * (d : ℝ))
  have hbad_prob : ∀ u ∈ U',
      distProb (piWeight w) (isBad u) ≤ Real.exp (-ε * (ℓ : ℝ) / 16) := by
    intro u huU'
    have ⟨huU, hdeg_u⟩ := Finset.mem_filter.mp huU'
    let Ju : Finset ι := (starF u).image col
    have hinj_u : Set.InjOn col (starF u : Set (Sym2 V)) := hinj u
    have hμ_u : (∑ i ∈ Ju, distProb (w i) (A i)) =
        (ℓ : ℝ) * (#(starF u) : ℝ) / (d : ℝ) := by
      rw [Finset.sum_image hinj_u]
      have hcongr : (∑ e ∈ starF u, distProb (w (col e)) (A (col e))) =
          ∑ _ ∈ starF u, ((ℓ : ℝ) / (d : ℝ)) :=
        Finset.sum_congr rfl fun e he ↦ hexact e (Finset.mem_filter.mp he).1
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      ring
    have hact_eq : ∀ ω : ι → S,
        (activeAt u ω : ℝ) = ∑ i ∈ Ju, if A i (ω i) then (1 : ℝ) else 0 := by
      intro ω
      rw [Finset.sum_image hinj_u]
      simp only [activeAt, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero]
    have hmono : distProb (piWeight w) (isBad u) ≤
        distProb (piWeight w)
          (fun ω ↦ (∑ i ∈ Ju, if A i (ω i) then (1 : ℝ) else 0) ≤
            (∑ i ∈ Ju, distProb (w i) (A i)) / 2) := by
      refine IsProbDist.distProb_mono (isProbDist_piWeight hw) fun ω hlt ↦ ?_
      change (activeAt u ω : ℝ) < _ at hlt
      rw [hact_eq ω] at hlt
      rw [hμ_u, div_div, mul_comm (d : ℝ) 2]
      exact hlt.le
    have hchern := IsProbDist.distProb_sum_le_half_of_piWeight hw Ju A
    have hexp_le : Real.exp (-(∑ i ∈ Ju, distProb (w i) (A i)) / 8) ≤
        Real.exp (-ε * (ℓ : ℝ) / 16) := by
      rw [hμ_u]
      apply Real.exp_le_exp.mpr
      have h1 : ε * (d : ℝ) * (ℓ : ℝ) ≤ 2 * ((ℓ : ℝ) * (#(starF u) : ℝ)) := by nlinarith
      have h2 : ε * (ℓ : ℝ) / 16 ≤ ((ℓ : ℝ) * (#(starF u) : ℝ) / (d : ℝ)) / 8 := by
        rw [div_div, le_div_iff₀ (by positivity)]
        linarith
      linarith
    exact hmono.trans (hchern.trans hexp_le)
  let badSum : (ι → S) → ℝ :=
    fun ω ↦ ∑ u ∈ U', if isBad u ω then (#(starF u) : ℝ) else 0
  have hexpect_badSum : distExpect (piWeight w) badSum ≤
      Real.exp (-ε * (ℓ : ℝ) / 16) * ∑ u ∈ U', (#(starF u) : ℝ) := by
    have hswap : distExpect (piWeight w) badSum =
        ∑ u ∈ U', (#(starF u) : ℝ) * distProb (piWeight w) (isBad u) := by
      simp only [distExpect_def, badSum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [distProb_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      by_cases hb : isBad u ω <;> simp [hb]; ring
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu ↦ ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hbad_prob u hu) (Nat.cast_nonneg _)
  let Ev₁ : (ι → S) → Prop :=
    fun ω ↦ (1 / 3) * (∑ u ∈ U', (#(starF u) : ℝ)) ≤ badSum ω
  have hEv₁_prob : distProb (piWeight w) Ev₁ ≤ 3 * Real.exp (-ε * (ℓ : ℝ) / 16) := by
    have hmark := IsProbDist.distProb_ge_le_div (isProbDist_piWeight hw)
      (X := badSum)
      (fun ω ↦ Finset.sum_nonneg fun u _ ↦ by split_ifs <;> positivity)
      (by positivity : 0 < (1 / 3) * ∑ u ∈ U', (#(starF u) : ℝ))
    calc distProb (piWeight w) Ev₁
        ≤ distExpect (piWeight w) badSum / ((1 / 3) * ∑ u ∈ U', (#(starF u) : ℝ)) := hmark
      _ ≤ (Real.exp (-ε * (ℓ : ℝ) / 16) * ∑ u ∈ U', (#(starF u) : ℝ)) /
            ((1 / 3) * ∑ u ∈ U', (#(starF u) : ℝ)) :=
        div_le_div_of_nonneg_right hexpect_badSum (by positivity)
      _ = 3 * Real.exp (-ε * (ℓ : ℝ) / 16) := by
        have hne : (∑ u ∈ U', (#(starF u) : ℝ)) ≠ 0 := hS_pos.ne'
        field_simp [hne]
  -- Crowded edges: active and `≥ 2 ℓ` other active edges at its right endpoint `v ∉ U`.
  let rightEnd : (e : Sym2 V) → e ∈ F → V :=
    fun e he ↦ (hbdry e he).choose_spec.2.choose
  have hrightEnd_spec : ∀ (e : Sym2 V) (he : e ∈ F),
      rightEnd e he ∉ U ∧ e ∈ starF (rightEnd e he) := by
    intro e he
    have hsp := (hbdry e he).choose_spec.2.choose_spec
    refine ⟨hsp.1, Finset.mem_filter.mpr ⟨he, ?_⟩⟩
    exact Eq.ndrec (motive := fun x ↦ rightEnd e he ∈ x) (Sym2.mem_mk_right _ _) hsp.2.symm
  let isCrowded : Sym2 V → (ι → S) → Prop := fun e ω ↦
    ∃ he : e ∈ F,
      A (col e) (ω (col e)) ∧
        2 * ℓ ≤ #(((starF (rightEnd e he)).erase e).filter fun e' ↦ A (col e') (ω (col e')))
  have hcrowded_prob : ∀ e ∈ F,
      distProb (piWeight w) (isCrowded e) ≤
        ((ℓ : ℝ) / (d : ℝ)) * Real.exp (-(ℓ : ℝ) / 3) := by
    intro e he
    let v := rightEnd e he
    have ⟨hv_notU, he_star⟩ := hrightEnd_spec e he
    let other := (starF v).erase e
    let Jv : Finset ι := other.image col
    have hinj_v : Set.InjOn col (starF v : Set (Sym2 V)) := hinj v
    have hinj_other : Set.InjOn col (other : Set (Sym2 V)) :=
      hinj_v.mono (Finset.erase_subset e (starF v))
    have hnotMem_Jv : col e ∉ Jv := by
      intro hmem
      obtain ⟨e', he', hcol_eq⟩ := Finset.mem_image.mp hmem
      have ⟨he'_ne, he'_star⟩ := Finset.mem_erase.mp he'
      exact he'_ne (hinj_v he'_star he_star hcol_eq)
    have hact_other : ∀ ω : ι → S,
        (#(other.filter fun e' ↦ A (col e') (ω (col e'))) : ℝ) =
          ∑ i ∈ Jv, if A i (ω i) then (1 : ℝ) else 0 := by
      intro ω
      rw [Finset.sum_image hinj_other]
      simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    let Q : (ι → S) → Prop :=
      fun ω ↦ (2 * (ℓ : ℝ)) ≤ ∑ i ∈ Jv, if A i (ω i) then (1 : ℝ) else 0
    have hQ_inv : ∀ (ω : ι → S) (s : S), Q (Function.update ω (col e) s) ↔ Q ω := by
      intro ω s
      simp only [Q]
      have hsum_eq :
          (∑ i ∈ Jv, if A i (Function.update ω (col e) s i) then (1 : ℝ) else 0) =
            ∑ i ∈ Jv, if A i (ω i) then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hne : i ≠ col e := fun h ↦ hnotMem_Jv (h ▸ hi)
        rw [Function.update_of_ne hne]
      rw [hsum_eq]
    have heq_cr : distProb (piWeight w) (isCrowded e) =
        distProb (piWeight w) (fun ω ↦ A (col e) (ω (col e)) ∧ Q ω) := by
      simp only [distProb_def]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      have hiff : isCrowded e ω ↔ A (col e) (ω (col e)) ∧ Q ω := by
        simp only [isCrowded, he, exists_true_left, Q, ← hact_other ω]
        refine and_congr_right fun _ ↦ ?_
        exact_mod_cast Iff.rfl
      by_cases h1 : isCrowded e ω
      · have h2 := hiff.mp h1
        simp [h1, h2]
      · have h2 : ¬ (A (col e) (ω (col e)) ∧ Q ω) := mt hiff.mpr h1
        simp [h1, h2]
    rw [heq_cr, distProb_coord_and_inv_piWeight hw (col e) (A (col e)) hQ_inv, hexact e he]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hμ_Jv : 2 * (∑ i ∈ Jv, distProb (w i) (A i)) ≤ 2 * (ℓ : ℝ) := by
      rw [Finset.sum_image hinj_other]
      have hcongr : (∑ e' ∈ other, distProb (w (col e')) (A (col e'))) =
          ∑ _ ∈ other, ((ℓ : ℝ) / (d : ℝ)) :=
        Finset.sum_congr rfl fun e' he' ↦
          hexact e' (Finset.mem_filter.mp (Finset.mem_erase.mp he').2).1
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      have hcard_other : (#other : ℝ) ≤ (d : ℝ) := by
        have : #other ≤ d :=
          (Finset.card_le_card (Finset.erase_subset e (starF v))).trans (hdeg_right v hv_notU)
        exact_mod_cast this
      have hprod : (#other : ℝ) * ((ℓ : ℝ) / (d : ℝ)) ≤ (ℓ : ℝ) := by
        calc (#other : ℝ) * ((ℓ : ℝ) / (d : ℝ))
            ≤ (d : ℝ) * ((ℓ : ℝ) / (d : ℝ)) :=
              mul_le_mul_of_nonneg_right hcard_other (by positivity)
          _ = (ℓ : ℝ) := mul_div_cancel₀ _ hd_pos.ne'
      linarith
    have hchern := IsProbDist.distProb_le_sum_of_piWeight hw Jv A hμ_Jv
    have hexp_eq : -(2 * (ℓ : ℝ)) / 6 = -(ℓ : ℝ) / 3 := by ring
    rwa [hexp_eq] at hchern
  let crowdedCount : (ι → S) → ℝ :=
    fun ω ↦ (#(F.filter fun e ↦ isCrowded e ω) : ℝ)
  have hexpect_cr : distExpect (piWeight w) crowdedCount ≤
      ((ℓ : ℝ) / (d : ℝ)) * Real.exp (-(ℓ : ℝ) / 3) * (#F : ℝ) := by
    have hswap : distExpect (piWeight w) crowdedCount =
        ∑ e ∈ F, distProb (piWeight w) (isCrowded e) := by
      simp only [distExpect_def, crowdedCount, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
        Nat.cast_one, Nat.cast_zero, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [distProb_def]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      by_cases hc : isCrowded e ω <;> simp [hc]
    rw [hswap]
    have hsum_le : (∑ e ∈ F, distProb (piWeight w) (isCrowded e)) ≤
        ∑ _ ∈ F, ((ℓ : ℝ) / (d : ℝ)) * Real.exp (-(ℓ : ℝ) / 3) :=
      Finset.sum_le_sum fun e he ↦ hcrowded_prob e he
    rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
    linarith
  let Ev₂ : (ι → S) → Prop :=
    fun ω ↦ ((ℓ : ℝ) / (d : ℝ)) * ((#F : ℝ) / 12) ≤ crowdedCount ω
  have hEv₂_prob : distProb (piWeight w) Ev₂ ≤ 12 * Real.exp (-ε * (ℓ : ℝ) / 16) := by
    have hmark := IsProbDist.distProb_ge_le_div (isProbDist_piWeight hw)
      (X := crowdedCount) (fun _ ↦ Nat.cast_nonneg _)
      (by positivity : 0 < ((ℓ : ℝ) / (d : ℝ)) * ((#F : ℝ) / 12))
    have h1 : distProb (piWeight w) Ev₂ ≤ 12 * Real.exp (-(ℓ : ℝ) / 3) := by
      calc distProb (piWeight w) Ev₂
          ≤ distExpect (piWeight w) crowdedCount /
              (((ℓ : ℝ) / (d : ℝ)) * ((#F : ℝ) / 12)) := hmark
        _ ≤ (((ℓ : ℝ) / (d : ℝ)) * Real.exp (-(ℓ : ℝ) / 3) * (#F : ℝ)) /
              (((ℓ : ℝ) / (d : ℝ)) * ((#F : ℝ) / 12)) :=
          div_le_div_of_nonneg_right hexpect_cr (by positivity)
        _ = 12 * Real.exp (-(ℓ : ℝ) / 3) := by
          field_simp [hℓ_pos.ne', hd_pos.ne', hF_pos.ne']
    have hexp_le : Real.exp (-(ℓ : ℝ) / 3) ≤ Real.exp (-ε * (ℓ : ℝ) / 16) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact h1.trans (mul_le_mul_of_nonneg_left hexp_le (by norm_num))
  -- Combine `¬ Ev₁ ∧ ¬ Ev₂` and extract `F' = {e ∈ F | active e ∧ ¬ isCrowded e}`.
  have hor_prob : distProb (piWeight w) (fun ω ↦ Ev₁ ω ∨ Ev₂ ω) ≤
      15 * Real.exp (-ε * (ℓ : ℝ) / 16) := by
    have h := IsProbDist.distProb_or_le (isProbDist_piWeight hw) Ev₁ Ev₂
    linarith
  have hgood_prob : 1 - 15 * Real.exp (-ε * (ℓ : ℝ) / 16) ≤
      distProb (piWeight w) (fun ω ↦ ¬ (Ev₁ ω ∨ Ev₂ ω)) := by
    rw [IsProbDist.distProb_not (isProbDist_piWeight hw)]
    linarith
  refine hgood_prob.trans (IsProbDist.distProb_mono (isProbDist_piWeight hw) fun ω hnot ↦ ?_)
  push Not at hnot
  obtain ⟨hnot₁, hnot₂⟩ := hnot
  let activeSet : Finset (Sym2 V) := F.filter fun e ↦ A (col e) (ω (col e))
  let F' : Finset (Sym2 V) := activeSet.filter fun e ↦ ¬ isCrowded e ω
  refine ⟨F', (Finset.filter_subset _ _).trans (Finset.filter_subset _ _), ?_, ?_, ?_⟩
  · -- Lower-bound `#F'`.
    have hnot_bad_sum : (#F : ℝ) / 3 ≤
        ∑ u ∈ U'.filter (fun u ↦ ¬ isBad u ω), (#(starF u) : ℝ) := by
      have hpart : (∑ u ∈ U'.filter (fun u ↦ ¬ isBad u ω), (#(starF u) : ℝ)) + badSum ω =
          ∑ u ∈ U', (#(starF u) : ℝ) := by
        simp only [badSum]
        rw [Finset.sum_filter]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        by_cases hb : isBad u ω <;> simp [hb]
      linarith
    have hactive_lb : ((ℓ : ℝ) / (d : ℝ)) * ((#F : ℝ) / 6) ≤ (#activeSet : ℝ) := by
      have hbdry_act : ∀ e ∈ activeSet, ∃ u ∈ U, ∃ w ∉ U, e = s(u, w) :=
        fun e he ↦ hbdry e (Finset.mem_filter.mp he).1
      have hsum_act : (#activeSet : ℝ) =
          ∑ u ∈ U, (#(activeSet.filter fun e ↦ u ∈ e) : ℝ) := by
        exact_mod_cast (sum_left_star_card_eq hbdry_act).symm
      have hfilt_eq : ∀ u : V,
          activeSet.filter (fun e ↦ u ∈ e) = (starF u).filter fun e ↦ A (col e) (ω (col e)) := by
        intro u
        ext e
        simp only [activeSet, starF, Finset.mem_filter]
        tauto
      have hsub_good : U'.filter (fun u ↦ ¬ isBad u ω) ⊆ U :=
        (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      have hge_good :
          ∑ u ∈ U'.filter (fun u ↦ ¬ isBad u ω), ((ℓ : ℝ) * (#(starF u) : ℝ) / (2 * (d : ℝ))) ≤
            ∑ u ∈ U, (#(activeSet.filter fun e ↦ u ∈ e) : ℝ) := by
        calc ∑ u ∈ U'.filter (fun u ↦ ¬ isBad u ω),
              ((ℓ : ℝ) * (#(starF u) : ℝ) / (2 * (d : ℝ)))
            ≤ ∑ u ∈ U'.filter (fun u ↦ ¬ isBad u ω),
                (#(activeSet.filter fun e ↦ u ∈ e) : ℝ) := by
              refine Finset.sum_le_sum fun u hu ↦ ?_
              have hnb : ¬ isBad u ω := (Finset.mem_filter.mp hu).2
              simp only [isBad, activeAt, not_lt] at hnb
              rwa [hfilt_eq u]
          _ ≤ ∑ u ∈ U, (#(activeSet.filter fun e ↦ u ∈ e) : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_good fun _ _ _ ↦ Nat.cast_nonneg _
      have hfactor : ∑ u ∈ U'.filter (fun u ↦ ¬ isBad u ω),
            ((ℓ : ℝ) * (#(starF u) : ℝ) / (2 * (d : ℝ))) =
          ((ℓ : ℝ) / (2 * (d : ℝ))) *
            ∑ u ∈ U'.filter (fun u ↦ ¬ isBad u ω), (#(starF u) : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        ring
      have hstep : ((ℓ : ℝ) / (2 * (d : ℝ))) * ((#F : ℝ) / 3) ≤
          ((ℓ : ℝ) / (2 * (d : ℝ))) *
            ∑ u ∈ U'.filter (fun u ↦ ¬ isBad u ω), (#(starF u) : ℝ) :=
        mul_le_mul_of_nonneg_left hnot_bad_sum (by positivity)
      have heq6 : ((ℓ : ℝ) / (2 * (d : ℝ))) * ((#F : ℝ) / 3) =
          ((ℓ : ℝ) / (d : ℝ)) * ((#F : ℝ) / 6) := by ring
      rw [hsum_act]
      linarith
    have hpart_act : (#F' : ℝ) + (#(activeSet.filter fun e ↦ isCrowded e ω) : ℝ) =
        (#activeSet : ℝ) := by
      have hp := Finset.card_filter_add_card_filter_not (s := activeSet)
        (p := fun e ↦ isCrowded e ω)
      rw [add_comm] at hp
      exact_mod_cast hp
    have hcr_sub : activeSet.filter (fun e ↦ isCrowded e ω) ⊆ F.filter fun e ↦ isCrowded e ω :=
      Finset.filter_subset_filter _ (Finset.filter_subset _ _)
    have hcr_le : (#(activeSet.filter fun e ↦ isCrowded e ω) : ℝ) ≤ crowdedCount ω := by
      dsimp [crowdedCount]
      exact_mod_cast Finset.card_le_card hcr_sub
    have hF'_ge_F : ((ℓ : ℝ) / (d : ℝ)) * ((#F : ℝ) / 12) ≤ (#F' : ℝ) := by
      have hnot₂' : crowdedCount ω < ((ℓ : ℝ) / (d : ℝ)) * ((#F : ℝ) / 12) := not_le.mp hnot₂
      linarith
    have hmul_F : (ε / 12) * (ℓ : ℝ) * (#U : ℝ) ≤ ((ℓ : ℝ) / (d : ℝ)) * ((#F : ℝ) / 12) := by
      calc (ε / 12) * (ℓ : ℝ) * (#U : ℝ)
          = ((ℓ : ℝ) / (d : ℝ)) * ((ε * (d : ℝ) * (#U : ℝ)) / 12) := by
            field_simp [hd_pos.ne']
        _ ≤ ((ℓ : ℝ) / (d : ℝ)) * ((#F : ℝ) / 12) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact hmul_F.trans hF'_ge_F
  · -- Active property on `F'`.
    intro e he
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
  · -- Maximum right degree `≤ 2 ℓ`.
    intro v hv_notU
    by_contra hgt
    have hge : 2 * ℓ + 1 ≤ #(F'.filter fun e ↦ v ∈ e) := by omega
    obtain ⟨e, he_star'⟩ := Finset.card_pos.mp (by omega : 0 < #(F'.filter fun e ↦ v ∈ e))
    have ⟨heF', hve⟩ := Finset.mem_filter.mp he_star'
    have ⟨he_act, hnot_cr⟩ := Finset.mem_filter.mp heF'
    have ⟨heF, heA⟩ := Finset.mem_filter.mp he_act
    have hv_eq : rightEnd e heF = v := by
      obtain ⟨u, huU, w, hwU, he_eq⟩ := hbdry e heF
      have ⟨hr_notU, hr_mem⟩ := hrightEnd_spec e heF
      have hr_in_e : rightEnd e heF ∈ e := (Finset.mem_filter.mp hr_mem).2
      generalize hr_def : rightEnd e heF = r at hr_notU hr_in_e ⊢
      rw [he_eq] at hve hr_in_e
      have hv_w : v = w := by
        rcases Sym2.mem_iff.mp hve with rfl | rfl
        · exact (hv_notU huU).elim
        · rfl
      have hr_w : r = w := by
        rcases Sym2.mem_iff.mp hr_in_e with rfl | rfl
        · exact (hr_notU huU).elim
        · rfl
      exact hr_w.trans hv_w.symm
    have hsub_other : ((F'.filter fun e' ↦ v ∈ e').erase e) ⊆
        ((starF (rightEnd e heF)).erase e).filter fun e' ↦ A (col e') (ω (col e')) := by
      intro e' he'
      have ⟨he'_ne, he'_Fv⟩ := Finset.mem_erase.mp he'
      have ⟨he'_F', hve'⟩ := Finset.mem_filter.mp he'_Fv
      have ⟨he'_act, _⟩ := Finset.mem_filter.mp he'_F'
      have ⟨he'_F, he'_A⟩ := Finset.mem_filter.mp he'_act
      rw [Finset.mem_filter, Finset.mem_erase]
      exact ⟨⟨he'_ne, Finset.mem_filter.mpr ⟨he'_F, hv_eq ▸ hve'⟩⟩, he'_A⟩
    have hcard_erase : 2 * ℓ ≤ #((F'.filter fun e' ↦ v ∈ e').erase e) := by
      rw [Finset.card_erase_of_mem he_star']
      omega
    exact hnot_cr ⟨heF, heA, hcard_erase.trans (Finset.card_le_card hsub_other)⟩

/-- **Unclustered bipartite edge-sampling lemma**
(Alon–Bucić–Sauermann–Zakharov–Zamir, 2025, Lemma 4.6): let `0 ≤ ε ≤ 1`, let `1 ≤ ℓ ≤ d`, let
`F : Finset (Sym2 V)` be a set of boundary edges between `U : Finset V` and `V \ U` with
`ε * d * #U ≤ #F` and degree at most `d` at every `v ∉ U`, and let `col : Sym2 V → ι` be injective
on every incident star `{e ∈ F | v ∈ e}`. If each coordinate event `A (col e)` (`e ∈ F`) holds
with probability at least `ℓ / d` under a product distribution `piWeight w`, then with probability
at least `1 - 15 * exp(-ε * ℓ / 16)` there exists `F' ⊆ F` of size at least `(ε / 12) * ℓ * #U`
whose edges all satisfy `A (col e) (ω (col e))` and have degree at most `2 * ℓ` at every
`v ∉ U`. -/
public theorem le_distProb_exists_unclustered_bipartite_subset {V ι S : Type*} [DecidableEq V]
    [Fintype ι] [DecidableEq ι] [Fintype S] {w : ι → S → ℝ} (hw : ∀ i, IsProbDist (w i))
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {ℓ d : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓd : ℓ ≤ d)
    (U : Finset V) (F : Finset (Sym2 V))
    (hbdry : ∀ e ∈ F, ∃ u ∈ U, ∃ w ∉ U, e = s(u, w))
    (hF_card : ε * (d : ℝ) * (#U : ℝ) ≤ (#F : ℝ))
    (hdeg_right : ∀ v ∉ U, #(F.filter fun e ↦ v ∈ e) ≤ d)
    (col : Sym2 V → ι)
    (hinj : ∀ v : V, Set.InjOn col ((F.filter fun e ↦ v ∈ e) : Set (Sym2 V)))
    (A : ι → S → Prop)
    (hprob : ∀ e ∈ F, (ℓ : ℝ) / (d : ℝ) ≤ distProb (w (col e)) (A (col e))) :
    1 - 15 * Real.exp (-ε * (ℓ : ℝ) / 16) ≤
      distProb (piWeight w) (fun ω ↦
        ∃ F' ⊆ F,
          (ε / 12) * (ℓ : ℝ) * (#U : ℝ) ≤ (#F' : ℝ) ∧
          (∀ e ∈ F', A (col e) (ω (col e))) ∧
          ∀ v ∉ U, #(F'.filter fun e ↦ v ∈ e) ≤ 2 * ℓ) := by
  classical
  -- Coordinatewise independent thinning from `distProb (w i) (A i)` down to `ℓ / d`.
  have hd_pos : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hℓ_pos : 0 < (ℓ : ℝ) := by exact_mod_cast hℓ1
  let r : ι → ℝ := fun i ↦
    if (ℓ : ℝ) / (d : ℝ) ≤ distProb (w i) (A i) then
      ((ℓ : ℝ) / (d : ℝ)) / distProb (w i) (A i)
    else 0
  have hr_bounds : ∀ i, 0 ≤ r i ∧ r i ≤ 1 := by
    intro i
    simp only [r]
    split_ifs with hi
    · have hqi_pos : 0 < distProb (w i) (A i) := lt_of_lt_of_le (by positivity) hi
      exact ⟨by positivity, (div_le_one hqi_pos).mpr hi⟩
    · exact ⟨le_rfl, zero_le_one⟩
  let w' : ι → S × Bool → ℝ :=
    fun i sb ↦ w i sb.1 * (if sb.2 = true then r i else 1 - r i)
  have hw' : ∀ i, IsProbDist (w' i) := by
    intro i
    rw [isProbDist_iff]
    refine ⟨fun sb ↦ ?_, ?_⟩
    · refine mul_nonneg ((hw i).nonneg sb.1) ?_
      rcases sb.2 with _ | _ <;> simp <;> linarith [(hr_bounds i).1, (hr_bounds i).2]
    · rw [Fintype.sum_prod_type]
      have hinner : ∀ s : S, (∑ b : Bool, w' i (s, b)) = w i s := by
        intro s
        simp [w']
        ring
      simp_rw [hinner]
      exact (hw i).sum_eq_one
  let A' : ι → S × Bool → Prop := fun i sb ↦ A i sb.1 ∧ sb.2 = true
  have hexact' : ∀ e ∈ F, distProb (w' (col e)) (A' (col e)) = (ℓ : ℝ) / (d : ℝ) := by
    intro e he
    have hge := hprob e he
    have hqi_pos : 0 < distProb (w (col e)) (A (col e)) := lt_of_lt_of_le (by positivity) hge
    have hsum_eq : distProb (w' (col e)) (A' (col e)) =
        distProb (w (col e)) (A (col e)) * r (col e) := by
      rw [distProb_def, Fintype.sum_prod_type, distProb_def, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      by_cases hAs : A (col e) s <;> simp [A', w', hAs]
    rw [hsum_eq]
    simp only [r, ite_eq_left hge]
    exact mul_div_cancel₀ _ hqi_pos.ne'
  have hex := exact_bipartite_sampling hw' hε0 hε1 hℓ1 hℓd U F hbdry hF_card hdeg_right col hinj
    A' hexact'
  -- Project `ι → S × Bool` onto `(ι → S) × (ι → Bool)` to compare probabilities.
  let Good : (ι → S) → Prop := fun ω ↦
    ∃ F' ⊆ F,
      (ε / 12) * (ℓ : ℝ) * (#U : ℝ) ≤ (#F' : ℝ) ∧
      (∀ e ∈ F', A (col e) (ω (col e))) ∧
      ∀ v ∉ U, #(F'.filter fun e ↦ v ∈ e) ≤ 2 * ℓ
  let Good' : (ι → S × Bool) → Prop := fun ω' ↦
    ∃ F' ⊆ F,
      (ε / 12) * (ℓ : ℝ) * (#U : ℝ) ≤ (#F' : ℝ) ∧
      (∀ e ∈ F', A' (col e) (ω' (col e))) ∧
      ∀ v ∉ U, #(F'.filter fun e ↦ v ∈ e) ≤ 2 * ℓ
  have himp : ∀ ω' : ι → S × Bool, Good' ω' → Good (fun i ↦ (ω' i).1) := by
    rintro ω' ⟨F', hsub, hcard, hact, hdeg⟩
    exact ⟨F', hsub, hcard, fun e he ↦ (hact e he).1, hdeg⟩
  have hproj_eq : distProb (piWeight w') (fun ω' ↦ Good (fun i ↦ (ω' i).1)) =
      distProb (piWeight w) Good := by
    let coin : ι → Bool → ℝ := fun i b ↦ if b = true then r i else 1 - r i
    have hcoin : ∀ i, IsProbDist (coin i) := by
      intro i
      rw [isProbDist_iff]
      refine ⟨fun b ↦ ?_, by simp [coin]⟩
      cases b <;> simp [coin] <;> linarith [(hr_bounds i).1, (hr_bounds i).2]
    let eqv : ((ι → S) × (ι → Bool)) ≃ (ι → S × Bool) :=
      { toFun := fun p i ↦ (p.1 i, p.2 i)
        invFun := fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [distProb_def, ← Equiv.sum_comp eqv, Fintype.sum_prod_type, distProb_def]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    have hwt : ∀ β : ι → Bool, piWeight w' (eqv (ω, β)) = piWeight w ω * piWeight coin β := by
      intro β
      simp only [piWeight_def, w', coin, eqv]
      rw [← Finset.prod_mul_distrib]
      rfl
    by_cases hG : Good ω
    · have hG' : ∀ β : ι → Bool, Good (fun i ↦ (eqv (ω, β) i).1) := fun _ ↦ hG
      rw [ite_eq_left hG]
      calc (∑ β : ι → Bool,
              @ite ℝ (Good fun i ↦ (eqv (ω, β) i).1) (Classical.propDecidable _)
                (piWeight w' (eqv (ω, β))) 0)
          = ∑ β : ι → Bool, piWeight w ω * piWeight coin β := by
            refine Finset.sum_congr rfl fun β _ ↦ ?_
            rw [ite_eq_left (hG' β), hwt β]
        _ = piWeight w ω := by
            rw [← Finset.mul_sum, (isProbDist_piWeight hcoin).sum_eq_one, mul_one]
    · have hG' : ∀ β : ι → Bool, ¬ Good (fun i ↦ (eqv (ω, β) i).1) := fun _ ↦ hG
      rw [ite_eq_right hG]
      exact Finset.sum_eq_zero fun β _ ↦ ite_eq_right (hG' β)
  have hle_good : distProb (piWeight w') Good' ≤
      distProb (piWeight w') (fun ω' ↦ Good (fun i ↦ (ω' i).1)) :=
    IsProbDist.distProb_mono (isProbDist_piWeight hw') himp
  exact hex.trans (hproj_eq ▸ hle_good)

end SimpleGraph
