/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.DmmDefCalc

/-!
# The Valuation Property for $\mathbb{R}_{\mathrm{an}}^*$

Proves the Valuation Property of van den Dries–Macintyre–Marker (1994, §2) for ordered-field
models `M ⊨ realExpansionTheory anStarFamily`:

1. O-minimal frontier finiteness and substructure-bounded open intervals around points `x ∉ A`,
   yielding the valuation-jump interval lemma (`Ioo_subset_of_not_hasValIn_anStar`) and constancy
   at zero derivative (`mem_substructure_of_hasDerivAtM_zero`).
2. Step 1 (`exists_valAsymp_rpowM_of_not_hasValIn_anStar`): if `0 < x`, `¬ HasValIn A x`, and
   `g = graphFun φ a` satisfies `g x ≠ 0` and `¬ HasValIn A (g x)`, then
   `ValAsymp (g x) (c * rpowM ... x q)` for some `c ∈ A`, `c ≠ 0`, and `q ∈ ℚ`, `q ≠ 0`.
3. Step 2 (`exists_sub_not_hasValIn_of_val_jump_anStar`): if `b ∉ A`, `f b ≠ 0`, and
   `¬ HasValIn A (f b)`, then `∃ d ∈ A, ¬ HasValIn A (b - d)`.
4. Step 3 (`valuationProperty_anStar`): for any `y ∈ Substructure.closure L_anStar (↑A ∪ {b})`
   with `y ≠ 0` and `¬ HasValIn A y`, there exist `d, c ∈ A` (`c ≠ 0`) and `q : ℚ` (`q ≠ 0`)
   such that `¬ HasValIn A (b - d)` and `ValAsymp y (c * rpowM ... |b - d| q)`.
-/

public section

open FirstOrder FirstOrder.Language

universe w

namespace Real

private noncomputable abbrev L_anStar : Language := realExpansion anStarFamily

private lemma fin_snoc1_0 {α : Type*} (x a : α) :
    @Fin.snoc 1 (fun _ ↦ α) ![x] a 0 = x := rfl

private lemma fin_snoc1_1 {α : Type*} (x a : α) :
    @Fin.snoc 1 (fun _ ↦ α) ![x] a 1 = a := rfl

private lemma fin_snoc12_0 {α : Type*} (x a b : α) :
    @Fin.snoc 2 (fun _ ↦ α) (@Fin.snoc 1 (fun _ ↦ α) ![x] a) b 0 = x := rfl

private lemma fin_snoc12_1 {α : Type*} (x a b : α) :
    @Fin.snoc 2 (fun _ ↦ α) (@Fin.snoc 1 (fun _ ↦ α) ![x] a) b 1 = a := rfl

private lemma fin_snoc12_2 {α : Type*} (x a b : α) :
    @Fin.snoc 2 (fun _ ↦ α) (@Fin.snoc 1 (fun _ ↦ α) ![x] a) b 2 = b := rfl

/-! ### 1. O-Minimal Frontier Finiteness and Valuation-Jump Intervals -/

private lemma valLt_of_mem_lt_not_hasValIn {M : Type w}
    [LinearOrder M] [Field M] [IsStrictOrderedRing M]
    {A : Set M} {a x : M} (haA : a ∈ A) (ha0 : 0 ≤ a) (hax : a < x)
    (hnot : ¬ HasValIn A x) : ValLt a x := by
  have hx : 0 < x := ha0.trans_lt hax
  by_cases ha_eq : a = 0
  · subst ha_eq
    exact ⟨hx.ne', fun n ↦ by simp [abs_nonneg]⟩
  · have hapos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha_eq)
    rcases valEquiv_or_valLt a x with heq | hlt | hgt
    · exact absurd ⟨a, haA, ha_eq, valEquiv_symm heq⟩ hnot
    · exact hlt
    · exfalso
      have h1 := hgt.2 1
      rw [Nat.cast_one, one_mul, abs_of_pos hx, abs_of_pos hapos] at h1
      linarith

private lemma valLt_of_mem_gt_not_hasValIn {M : Type w}
    [LinearOrder M] [Field M] [IsStrictOrderedRing M]
    {A : Set M} {x b : M} (hbA : b ∈ A) (hx : 0 < x) (hxb : x < b)
    (hnot : ¬ HasValIn A x) : ValLt x b := by
  have hb : 0 < b := hx.trans hxb
  rcases valEquiv_or_valLt x b with heq | hlt | hgt
  · exact absurd ⟨b, hbA, hb.ne', heq⟩ hnot
  · exact hlt
  · exfalso
    have h1 := hgt.2 1
    rw [Nat.cast_one, one_mul, abs_of_pos hx, abs_of_pos hb] at h1
    linarith

private lemma not_mem_of_not_hasValIn {M : Type w}
    [LinearOrder M] [Field M]
    {A : Set M} {x : M} (hx0 : x ≠ 0) (hnot : ¬ HasValIn A x) : x ∉ A :=
  fun hxA ↦ hnot ⟨x, hxA, hx0, valEquiv_refl x⟩

private lemma valEquiv_neg_left {M : Type w}
    [LinearOrder M] [Field M] (x : M) :
    ValEquiv (-x) x :=
  ⟨⟨1, by simp⟩, ⟨1, by simp⟩⟩

private noncomputable def frontierFormula {m : ℕ}
    (ψ : L_anStar.BoundedFormula (Fin m) 1) : L_anStar.BoundedFormula (Fin m) 1 :=
  (anStarLt (anStarConst 0) (anStarVar 1) ⟹
    ((anStarAbsLt (anStarSub (anStarVar 2) (anStarVar 0)) (anStarVar 1) ⊓
        subst1 ψ (anStarVar 2)).ex ⊓
      (anStarAbsLt (anStarSub (anStarVar 2) (anStarVar 0)) (anStarVar 1) ⊓
        ∼(subst1 ψ (anStarVar 2))).ex)).all

private lemma realize_frontierFormula {m : ℕ} (ψ : L_anStar.BoundedFormula (Fin m) 1)
    {M : Type w} [LinearOrder M] [Field M] [IsStrictOrderedRing M]
    [(realExpansion anStarFamily).Structure M] [(realExpansion anStarFamily).OrderedStructure M]
    [RealExpansionField anStarFamily M]
    (a : Fin m → M) (z : M) :
    (frontierFormula ψ).Realize a ![z] ↔
      ∀ ε : M, 0 < ε →
        (∃ t : M, |t - z| < ε ∧ ψ.Realize a ![t]) ∧
        (∃ t : M, |t - z| < ε ∧ ¬ ψ.Realize a ![t]) := by
  simp only [frontierFormula, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_inf, BoundedFormula.realize_ex, BoundedFormula.realize_not,
    realize_anStarLt, realize_anStarAbsLt, realize_anStarSub, realize_anStarConst,
    realize_subst1, realize_anStarVar, realEmbed_zero, fin_snoc1_1,
    fin_snoc12_0, fin_snoc12_1, fin_snoc12_2]

private lemma exists_finset_endpoints_of_openIntervalOrRay {M : Type w} [LinearOrder M]
    {I : Set M} (hI : I.IsOpenIntervalOrRay) :
    ∃ E : Finset M, ∀ a b : M, a < b →
      (∀ e ∈ E, ¬ (a < e ∧ e < b)) → (∃ w ∈ Set.Ioo a b, w ∈ I) → Set.Ioo a b ⊆ I := by
  rcases Set.isOpenIntervalOrRay_iff.mp hI with rfl | rfl | ⟨v, rfl⟩ | ⟨u, rfl⟩ | ⟨u, v, rfl⟩
  · exact ⟨∅, fun _ _ _ _ ⟨_, _, hw⟩ ↦ hw.elim⟩
  · exact ⟨∅, fun _ _ _ _ _ _ _ ↦ Set.mem_univ _⟩
  · refine ⟨{v}, fun a b _ hdisj ⟨w, hw, hwv⟩ t ht ↦ ?_⟩
    have hv : ¬ (a < v ∧ v < b) := hdisj v (Finset.mem_singleton_self v)
    have hbv : b ≤ v := by
      by_contra hlt
      push Not at hlt
      have hva : v ≤ a := by
        by_contra hav
        push Not at hav
        exact hv ⟨hav, hlt⟩
      exact absurd (hva.trans_lt hw.1) (not_lt_of_gt hwv)
    exact ht.2.trans_le hbv
  · refine ⟨{u}, fun a b _ hdisj ⟨w, hw, hwu⟩ t ht ↦ ?_⟩
    have hu : ¬ (a < u ∧ u < b) := hdisj u (Finset.mem_singleton_self u)
    have hua : u ≤ a := by
      by_contra hlt
      push Not at hlt
      have hbu : b ≤ u := by
        by_contra hub
        push Not at hub
        exact hu ⟨hlt, hub⟩
      exact absurd (hw.2.trans_le hbu) (not_lt_of_gt hwu)
    exact hua.trans_lt ht.1
  · refine ⟨{u, v}, fun a b _ hdisj ⟨w, hw, hwu, hwv⟩ t ht ↦ ?_⟩
    have hu : ¬ (a < u ∧ u < b) := hdisj u (by simp)
    have hv : ¬ (a < v ∧ v < b) := hdisj v (by simp)
    have hua : u ≤ a := by
      by_contra hlt
      push Not at hlt
      have hbu : b ≤ u := by
        by_contra hub; push Not at hub; exact hu ⟨hlt, hub⟩
      exact absurd (hw.2.trans_le hbu) (not_lt_of_gt hwu)
    have hbv : b ≤ v := by
      by_contra hlt
      push Not at hlt
      have hva : v ≤ a := by
        by_contra hav; push Not at hav; exact hv ⟨hav, hlt⟩
      exact absurd (hva.trans_lt hw.1) (not_lt_of_gt hwv)
    exact ⟨hua.trans_lt ht.1, ht.2.trans_le hbv⟩

private lemma exists_finset_endpoints_of_finset {M : Type w} [LinearOrder M]
    (s : Finset (Set M)) (hs : ∀ I ∈ s, I.IsOpenIntervalOrRay) :
    ∃ E : Finset M, ∀ I ∈ s, ∀ a b : M, a < b →
      (∀ e ∈ E, ¬ (a < e ∧ e < b)) → (∃ w ∈ Set.Ioo a b, w ∈ I) → Set.Ioo a b ⊆ I := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨∅, fun _ hI ↦ (Finset.notMem_empty _ hI).elim⟩
  | cons I s hIs ih =>
    obtain ⟨EI, hEI⟩ := exists_finset_endpoints_of_openIntervalOrRay
      (hs I (Finset.mem_cons_self I s))
    obtain ⟨Es, hEs⟩ := ih fun J hJ ↦ hs J (Finset.mem_cons_of_mem hJ)
    refine ⟨EI ∪ Es, fun J hJ a b hab hdisj hw ↦ ?_⟩
    rcases Finset.mem_cons.mp hJ with rfl | hJs
    · exact hEI a b hab (fun e he ↦ hdisj e (Finset.mem_union_left _ he)) hw
    · exact hEs J hJs a b hab (fun e he ↦ hdisj e (Finset.mem_union_right _ he)) hw

private lemma exists_frontier_between {M : Type w}
    [LinearOrder M] [Field M] [IsStrictOrderedRing M]
    {S : Set M} {E : Finset M}
    (hconst : ∀ p q : M, p < q → (∀ e ∈ E, ¬ (p < e ∧ e < q)) →
      (∃ w ∈ Set.Ioo p q, w ∈ S) → Set.Ioo p q ⊆ S) :
    ∀ (n : ℕ) (a b : M), a < b → (E.filter (fun e ↦ a < e ∧ e < b)).card ≤ n →
      ((a ∈ S ∧ b ∉ S) ∨ (a ∉ S ∧ b ∈ S)) →
      ∃ z : M, a ≤ z ∧ z ≤ b ∧
        ∀ ε : M, 0 < ε → (∃ t : M, |t - z| < ε ∧ t ∈ S) ∧ (∃ t : M, |t - z| < ε ∧ t ∉ S) := by
  intro n
  induction n with
  | zero =>
    intro a b hab hcard hdiff
    have hempty : ∀ e ∈ E, ¬ (a < e ∧ e < b) := fun e he hmem ↦ by
      have hpos : 0 < (E.filter (fun e ↦ a < e ∧ e < b)).card :=
        Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hmem⟩⟩
      omega
    by_cases hhit : ∃ w ∈ Set.Ioo a b, w ∈ S
    · have hsub : Set.Ioo a b ⊆ S := hconst a b hab hempty hhit
      rcases hdiff with ⟨_, hbS⟩ | ⟨haS, _⟩
      · refine ⟨b, hab.le, le_rfl, fun ε hε ↦ ⟨?_, ⟨b, by simpa using hε, hbS⟩⟩⟩
        let δ : M := min (ε / 2) ((b - a) / 2)
        have hδ : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hab))
        have hδe : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
        have hδab : δ < b - a := (min_le_right _ _).trans_lt (half_lt_self (sub_pos.mpr hab))
        refine ⟨b - δ, ?_, hsub ⟨by linarith, by linarith⟩⟩
        rw [show b - δ - b = -δ by ring, abs_neg, abs_of_pos hδ]
        exact hδe
      · refine ⟨a, le_rfl, hab.le, fun ε hε ↦ ⟨?_, ⟨a, by simpa using hε, haS⟩⟩⟩
        let δ : M := min (ε / 2) ((b - a) / 2)
        have hδ : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hab))
        have hδe : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
        have hδab : δ < b - a := (min_le_right _ _).trans_lt (half_lt_self (sub_pos.mpr hab))
        refine ⟨a + δ, ?_, hsub ⟨by linarith, by linarith⟩⟩
        rw [show a + δ - a = δ by ring, abs_of_pos hδ]
        exact hδe
    · have hdisj : ∀ t ∈ Set.Ioo a b, t ∉ S := fun t ht htS ↦ hhit ⟨t, ht, htS⟩
      rcases hdiff with ⟨haS, _⟩ | ⟨_, hbS⟩
      · refine ⟨a, le_rfl, hab.le, fun ε hε ↦ ⟨⟨a, by simpa using hε, haS⟩, ?_⟩⟩
        let δ : M := min (ε / 2) ((b - a) / 2)
        have hδ : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hab))
        have hδe : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
        have hδab : δ < b - a := (min_le_right _ _).trans_lt (half_lt_self (sub_pos.mpr hab))
        refine ⟨a + δ, ?_, hdisj (a + δ) ⟨by linarith, by linarith⟩⟩
        rw [show a + δ - a = δ by ring, abs_of_pos hδ]
        exact hδe
      · refine ⟨b, hab.le, le_rfl, fun ε hε ↦ ⟨⟨b, by simpa using hε, hbS⟩, ?_⟩⟩
        let δ : M := min (ε / 2) ((b - a) / 2)
        have hδ : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hab))
        have hδe : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
        have hδab : δ < b - a := (min_le_right _ _).trans_lt (half_lt_self (sub_pos.mpr hab))
        refine ⟨b - δ, ?_, hdisj (b - δ) ⟨by linarith, by linarith⟩⟩
        rw [show b - δ - b = -δ by ring, abs_neg, abs_of_pos hδ]
        exact hδe
  | succ n ih =>
    intro a b hab hcard hdiff
    by_cases hne : (E.filter (fun e ↦ a < e ∧ e < b)).Nonempty
    · obtain ⟨e, hemem⟩ := hne
      obtain ⟨heE, hae, heb⟩ := Finset.mem_filter.mp hemem
      have hcardL : (E.filter (fun x ↦ a < x ∧ x < e)).card ≤ n := by
        have hss : E.filter (fun x ↦ a < x ∧ x < e) ⊂ E.filter (fun x ↦ a < x ∧ x < b) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩
          · obtain ⟨hxE, hax, hxe⟩ := Finset.mem_filter.mp hx
            exact Finset.mem_filter.mpr ⟨hxE, hax, hxe.trans heb⟩
          · have : e ∈ E.filter (fun x ↦ a < x ∧ x < e) := heq ▸ hemem
            exact lt_irrefl e (Finset.mem_filter.mp this).2.2
        have hlt := Finset.card_lt_card hss
        omega
      have hcardR : (E.filter (fun x ↦ e < x ∧ x < b)).card ≤ n := by
        have hss : E.filter (fun x ↦ e < x ∧ x < b) ⊂ E.filter (fun x ↦ a < x ∧ x < b) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩
          · obtain ⟨hxE, hex, hxb⟩ := Finset.mem_filter.mp hx
            exact Finset.mem_filter.mpr ⟨hxE, hae.trans hex, hxb⟩
          · have : e ∈ E.filter (fun x ↦ e < x ∧ x < b) := heq ▸ hemem
            exact lt_irrefl e (Finset.mem_filter.mp this).2.1
        have hlt := Finset.card_lt_card hss
        omega
      by_cases heS : e ∈ S
      · rcases hdiff with ⟨_, hbS⟩ | ⟨haS, _⟩
        · obtain ⟨z, hz1, hz2, hzFr⟩ := ih e b heb hcardR (Or.inl ⟨heS, hbS⟩)
          exact ⟨z, hae.le.trans hz1, hz2, hzFr⟩
        · obtain ⟨z, hz1, hz2, hzFr⟩ := ih a e hae hcardL (Or.inr ⟨haS, heS⟩)
          exact ⟨z, hz1, hz2.trans heb.le, hzFr⟩
      · rcases hdiff with ⟨haS, _⟩ | ⟨_, hbS⟩
        · obtain ⟨z, hz1, hz2, hzFr⟩ := ih a e hae hcardL (Or.inl ⟨haS, heS⟩)
          exact ⟨z, hz1, hz2.trans heb.le, hzFr⟩
        · obtain ⟨z, hz1, hz2, hzFr⟩ := ih e b heb hcardR (Or.inr ⟨heS, hbS⟩)
          exact ⟨z, hae.le.trans hz1, hz2, hzFr⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have h0 : (E.filter (fun e ↦ a < e ∧ e < b)).card ≤ n := by rw [hne]; simp
      exact ih a b hab h0 hdiff

/-- If an `A`-definable unary set `S` in `M ⊨ T_an^*` contains `x ∉ A`, then `S` contains an open
interval around `x` whose endpoints (if any) lie in `A`. -/
theorem exists_open_interval_in_substructure_of_mem {m : ℕ}
    (ψ : (realExpansion anStarFamily).BoundedFormula (Fin m) 1)
    {M : Type w} [LinearOrder M] [Field M] [IsStrictOrderedRing M]
    [(realExpansion anStarFamily).Structure M] [(realExpansion anStarFamily).OrderedStructure M]
    [RealExpansionField anStarFamily M] [M ⊨ realExpansionTheory anStarFamily]
    (A : (realExpansion anStarFamily).Substructure M) (a : Fin m → A)
    {x : M} (hxA : x ∉ A) (hxψ : ψ.Realize (fun i ↦ (a i : M)) ![x]) :
    ∃ (lo hi : Bool) (u v : M),
      u ∈ A ∧ v ∈ A ∧ (lo = true → u < x) ∧ (hi = true → x < v) ∧
      ∀ t : M, (lo = true → u < t) → (hi = true → t < v) →
        ψ.Realize (fun i ↦ (a i : M)) ![t] := by
  let aM : Fin m → M := fun i ↦ (a i : M)
  let S : Set M := {t : M | ψ.Realize aM ![t]}
  let Fr : Set M := {z : M | ∀ ε : M, 0 < ε →
    (∃ t : M, |t - z| < ε ∧ t ∈ S) ∧ (∃ t : M, |t - z| < ε ∧ t ∉ S)}
  have hSdef : (A : Set M).Definable₁ L_anStar S := definable₁_of_boundedFormula_fin A ψ a
  have hOmin := isOMinimal_of_models_anStar (M := M)
  obtain ⟨F, ℐ, hFfin, hℐfin, hIopen, hS_eq⟩ :=
    hOmin.isFiniteUnionOfPointsAndIntervals_of_definable₁ (hSdef.mono (Set.subset_univ _))
  obtain ⟨Eℐ, hEℐ⟩ := exists_finset_endpoints_of_finset hℐfin.toFinset
    fun I hI ↦ hIopen I (hℐfin.mem_toFinset.mp hI)
  let E : Finset M := hFfin.toFinset ∪ Eℐ
  have hconst : ∀ p q : M, p < q → (∀ e ∈ E, ¬ (p < e ∧ e < q)) →
      (∃ w ∈ Set.Ioo p q, w ∈ S) → Set.Ioo p q ⊆ S := by
    intro p q hpq hdisj ⟨w, hw, hwS⟩
    rw [hS_eq] at hwS
    rcases hwS with hwF | ⟨I, hI, hwI⟩
    · exfalso
      exact hdisj w (Finset.mem_union_left _ (hFfin.mem_toFinset.mpr hwF)) hw
    · have hsubI : Set.Ioo p q ⊆ I :=
        hEℐ I (hℐfin.mem_toFinset.mpr hI) p q hpq
          (fun e he ↦ hdisj e (Finset.mem_union_right _ he)) ⟨w, hw, hwI⟩
      rw [hS_eq]
      exact hsubI.trans ((Set.subset_sUnion_of_mem hI).trans Set.subset_union_right)
  have hFr_sub_E : Fr ⊆ (E : Set M) := by
    intro z hzFr
    by_contra hzE
    let Elt : Finset M := E.filter (· < z)
    let Egt : Finset M := E.filter (z < ·)
    let p : M := if h : Elt.Nonempty then Elt.max' h else z - 1
    let q : M := if h : Egt.Nonempty then Egt.min' h else z + 1
    have hpz : p < z := by
      dsimp only [p]
      split_ifs with h
      · exact (Finset.mem_filter.mp (Finset.max'_mem Elt h)).2
      · exact sub_one_lt z
    have hzq : z < q := by
      dsimp only [q]
      split_ifs with h
      · exact (Finset.mem_filter.mp (Finset.min'_mem Egt h)).2
      · exact lt_add_one z
    have hdisj : ∀ e ∈ E, ¬ (p < e ∧ e < q) := by
      intro e he ⟨hpe, heq⟩
      rcases lt_trichotomy e z with hlt | rfl | hgt
      · have hne : Elt.Nonempty := ⟨e, Finset.mem_filter.mpr ⟨he, hlt⟩⟩
        have hle : e ≤ p := by
          simp only [p, hne, ↓reduceDIte]
          exact Finset.le_max' Elt e (Finset.mem_filter.mpr ⟨he, hlt⟩)
        exact not_lt_of_ge hle hpe
      · exact hzE (Finset.mem_coe.mpr he)
      · have hne : Egt.Nonempty := ⟨e, Finset.mem_filter.mpr ⟨he, hgt⟩⟩
        have hle : q ≤ e := by
          simp only [q, hne, ↓reduceDIte]
          exact Finset.min'_le Egt e (Finset.mem_filter.mpr ⟨he, hgt⟩)
        exact not_lt_of_ge hle heq
    let ε : M := min (z - p) (q - z)
    have hε : 0 < ε := lt_min (sub_pos.mpr hpz) (sub_pos.mpr hzq)
    obtain ⟨⟨t₁, ht₁, ht₁S⟩, ⟨t₂, ht₂, ht₂S⟩⟩ := hzFr ε hε
    have ht₁Ioo : t₁ ∈ Set.Ioo p q := by
      rw [abs_lt] at ht₁
      have h1 : ε ≤ z - p := min_le_left _ _
      have h2 : ε ≤ q - z := min_le_right _ _
      exact ⟨by linarith, by linarith⟩
    have ht₂Ioo : t₂ ∈ Set.Ioo p q := by
      rw [abs_lt] at ht₂
      have h1 : ε ≤ z - p := min_le_left _ _
      have h2 : ε ≤ q - z := min_le_right _ _
      exact ⟨by linarith, by linarith⟩
    exact ht₂S (hconst p q (hpz.trans hzq) hdisj ⟨t₁, ht₁Ioo, ht₁S⟩ ht₂Ioo)
  have hFrFin : Fr.Finite := E.finite_toSet.subset hFr_sub_E
  have hFrDef : (A : Set M).Definable₁ L_anStar Fr := by
    have hEq : {z : M | (frontierFormula ψ).Realize aM ![z]} = Fr := by
      ext z
      exact realize_frontierFormula ψ aM z
    rw [← hEq]
    exact definable₁_of_boundedFormula_fin A (frontierFormula ψ) a
  have hFrSubA : Fr ⊆ (A : Set M) := finite_definable_subset_substructure_anStar A hFrDef hFrFin
  let FrLt : Finset M := hFrFin.toFinset.filter (· < x)
  let FrGt : Finset M := hFrFin.toFinset.filter (x < ·)
  let lo : Bool := decide FrLt.Nonempty
  let hi : Bool := decide FrGt.Nonempty
  let u : M := if h : FrLt.Nonempty then FrLt.max' h else 0
  let v : M := if h : FrGt.Nonempty then FrGt.min' h else 0
  have huA : u ∈ A := by
    dsimp only [u]
    split_ifs with h
    · exact hFrSubA (hFrFin.mem_toFinset.mp (Finset.mem_filter.mp (Finset.max'_mem FrLt h)).1)
    · exact substructure_zero_mem A
  have hvA : v ∈ A := by
    dsimp only [v]
    split_ifs with h
    · exact hFrSubA (hFrFin.mem_toFinset.mp (Finset.mem_filter.mp (Finset.min'_mem FrGt h)).1)
    · exact substructure_zero_mem A
  have hux : lo = true → u < x := by
    intro hlo
    have hne : FrLt.Nonempty := of_decide_eq_true hlo
    simp only [u, hne, ↓reduceDIte]
    exact (Finset.mem_filter.mp (Finset.max'_mem FrLt hne)).2
  have hxv : hi = true → x < v := by
    intro hhi
    have hne : FrGt.Nonempty := of_decide_eq_true hhi
    simp only [v, hne, ↓reduceDIte]
    exact (Finset.mem_filter.mp (Finset.min'_mem FrGt hne)).2
  refine ⟨lo, hi, u, v, huA, hvA, hux, hxv, fun t htlo hthi ↦ ?_⟩
  by_contra htS
  have hne_tx : t ≠ x := fun h ↦ htS (h ▸ hxψ)
  have hnoFr : ∀ z : M, (lo = true → u < z) → (hi = true → z < v) → z ∉ Fr := by
    intro z hzlo hzhi hzFr
    rcases lt_trichotomy z x with hlt | rfl | hgt
    · have hmem : z ∈ FrLt := Finset.mem_filter.mpr ⟨hFrFin.mem_toFinset.mpr hzFr, hlt⟩
      have hne : FrLt.Nonempty := ⟨z, hmem⟩
      have hlo : lo = true := decide_eq_true hne
      have hle : z ≤ u := by
        simp only [u, hne, ↓reduceDIte]
        exact Finset.le_max' FrLt z hmem
      exact not_lt_of_ge hle (hzlo hlo)
    · exact hxA (hFrSubA hzFr)
    · have hmem : z ∈ FrGt := Finset.mem_filter.mpr ⟨hFrFin.mem_toFinset.mpr hzFr, hgt⟩
      have hne : FrGt.Nonempty := ⟨z, hmem⟩
      have hhi : hi = true := decide_eq_true hne
      have hle : v ≤ z := by
        simp only [v, hne, ↓reduceDIte]
        exact Finset.min'_le FrGt z hmem
      exact not_lt_of_ge hle (hzhi hhi)
  rcases lt_or_gt_of_ne hne_tx with htx | hxt
  · obtain ⟨z, hz1, hz2, hzFr⟩ := exists_frontier_between hconst
      (E.filter (fun e ↦ t < e ∧ e < x)).card t x htx le_rfl (Or.inr ⟨htS, hxψ⟩)
    exact hnoFr z (fun h ↦ (htlo h).trans_le hz1) (fun h ↦ hz2.trans_lt (hxv h)) hzFr
  · obtain ⟨z, hz1, hz2, hzFr⟩ := exists_frontier_between hconst
      (E.filter (fun e ↦ x < e ∧ e < t)).card x t hxt le_rfl (Or.inl ⟨hxψ, htS⟩)
    exact hnoFr z (fun h ↦ (hux h).trans_le hz1) (fun h ↦ hz2.trans_lt (hthi h)) hzFr

/-- If `0 < x`, `¬ HasValIn A x`, and an `A`-definable unary formula holds at `x`, then for any
real constant `K > 1` there exists `d₁ > 0` with `d₁ < x < K * d₁` such that the formula holds on
the entire open interval `(d₁, K * d₁)`. -/
theorem Ioo_subset_of_not_hasValIn_anStar {m : ℕ}
    (ψ : (realExpansion anStarFamily).BoundedFormula (Fin m) 1)
    {M : Type w} [LinearOrder M] [Field M] [IsStrictOrderedRing M]
    [(realExpansion anStarFamily).Structure M] [(realExpansion anStarFamily).OrderedStructure M]
    [RealExpansionField anStarFamily M] [M ⊨ realExpansionTheory anStarFamily]
    (A : (realExpansion anStarFamily).Substructure M) (a : Fin m → A)
    {x : M} (hx : 0 < x) (hnot : ¬ HasValIn (A : Set M) x)
    (hxψ : ψ.Realize (fun i ↦ (a i : M)) ![x])
    {K : ℝ} (hK : 1 < K) :
    ∃ d₁ : M, 0 < d₁ ∧ d₁ < x ∧ x < dmmEmbed anStarFamily M K * d₁ ∧
      ∀ t : M, d₁ < t → t < dmmEmbed anStarFamily M K * d₁ →
        ψ.Realize (fun i ↦ (a i : M)) ![t] := by
  have hxA : x ∉ A := not_mem_of_not_hasValIn hx.ne' hnot
  obtain ⟨lo, hi, u, v, huA, hvA, hux, hxv, hI⟩ :=
    exists_open_interval_in_substructure_of_mem ψ A a hxA hxψ
  have huc : M ⊨ (realExpansionTheory anStarFamily).universalConsequences :=
    models_universalConsequences_of_realExpansionTheory
  let cR : ℝ := (K + 1) / 2
  have hcR1 : 1 < cR := by dsimp only [cR]; linarith
  have hcRK : cR < K := by dsimp only [cR]; linarith
  let c : M := dmmEmbed anStarFamily M cR
  let k : M := dmmEmbed anStarFamily M K
  have hc1 : (1 : M) < c := by
    rw [← realEmbed_one (F := anStarFamily) (M := M)]
    exact (@realEmbed_lt_iff anStarFamily M _ _ _ _ _ _ huc _ _).mpr hcR1
  have hck : c < k := (@realEmbed_lt_iff anStarFamily M _ _ _ _ _ _ huc _ _).mpr hcRK
  have hcpos : 0 < c := zero_lt_one.trans hc1
  let d₁ : M := x / c
  have hd₁pos : 0 < d₁ := div_pos hx hcpos
  have hd₁lt : d₁ < x := (div_lt_iff₀ hcpos).mpr (lt_mul_of_one_lt_right hx hc1)
  have hxlt : x < k * d₁ := by
    rw [show k * d₁ = (k / c) * x by dsimp only [d₁]; ring]
    exact lt_mul_of_one_lt_left hx ((one_lt_div hcpos).mpr hck)
  refine ⟨d₁, hd₁pos, hd₁lt, hxlt, fun t ht1 ht2 ↦ hI t ?_ ?_⟩
  · intro hlo
    rcases le_or_gt u 0 with hu0 | hu_pos
    · exact hu0.trans_lt (hd₁pos.trans ht1)
    · have hval : ValLt u x := valLt_of_mem_lt_not_hasValIn huA hu_pos.le (hux hlo) hnot
      obtain ⟨N, hN⟩ := exists_nat_gt cR
      have hcN : c < (N : M) := by
        rw [← @realEmbed_natCast anStarFamily M _ _ _ _ _ _ huc N]
        exact (@realEmbed_lt_iff anStarFamily M _ _ _ _ _ _ huc _ _).mpr hN
      have hNx : (N : M) * u ≤ x := by
        have h := hval.2 N
        rwa [abs_of_pos hu_pos, abs_of_pos hx] at h
      have hcu : c * u < x := (mul_lt_mul_of_pos_right hcN hu_pos).trans_le hNx
      have hu_lt_d₁ : u < d₁ := by
        dsimp only [d₁]
        rw [lt_div_iff₀ hcpos, mul_comm]
        exact hcu
      exact hu_lt_d₁.trans ht1
  · intro hhi
    have hval : ValLt x v := valLt_of_mem_gt_not_hasValIn hvA hx (hxv hhi) hnot
    obtain ⟨N, hN⟩ := exists_nat_gt K
    have hkN : k < (N : M) := by
      rw [← @realEmbed_natCast anStarFamily M _ _ _ _ _ _ huc N]
      exact (@realEmbed_lt_iff anStarFamily M _ _ _ _ _ _ huc _ _).mpr hN
    have hvpos : 0 < v := hx.trans (hxv hhi)
    have hNv : (N : M) * x ≤ v := by
      have h := hval.2 N
      rwa [abs_of_pos hx, abs_of_pos hvpos] at h
    have hkd₁ : k * d₁ < k * x := mul_lt_mul_of_pos_left hd₁lt (hcpos.trans hck)
    exact (ht2.trans hkd₁).trans ((mul_lt_mul_of_pos_right hkN hx).trans_le hNv)

/-- If `graphFun φ a` (`a : Fin m → A`) has derivative `0` at `x ∉ A`, then `graphFun φ a x ∈ A`. -/
theorem mem_substructure_of_hasDerivAtM_zero {m : ℕ}
    (φ : (realExpansion anStarFamily).Formula (Fin m ⊕ Fin 2))
    {M : Type w} [LinearOrder M] [Field M] [IsStrictOrderedRing M]
    [(realExpansion anStarFamily).Structure M] [(realExpansion anStarFamily).OrderedStructure M]
    [RealExpansionField anStarFamily M] [M ⊨ realExpansionTheory anStarFamily]
    (A : (realExpansion anStarFamily).Substructure M) (a : Fin m → A)
    {x : M} (hxA : x ∉ A)
    (hd : HasDerivAtM (graphFun φ (fun i ↦ (a i : M))) 0 x) :
    graphFun φ (fun i ↦ (a i : M)) x ∈ A := by
  let aM : Fin m → M := fun i ↦ (a i : M)
  let ψ : L_anStar.BoundedFormula (Fin m) 1 :=
    subst2 (hasDerivFormula φ) (anStarVar 0) (anStarConst 0)
  have hxψ : ψ.Realize aM ![x] := by
    simp only [ψ, realize_subst2, realize_hasDerivFormula, realize_anStarVar, realize_anStarConst,
      realEmbed_zero, Matrix.cons_val_zero]
    exact hd
  obtain ⟨lo, hi, u, v, huA, hvA, hux, hxv, hI⟩ :=
    exists_open_interval_in_substructure_of_mem ψ A a hxA hxψ
  have hI0 : ∀ t : M, (lo = true → u < t) → (hi = true → t < v) →
      HasDerivAtM (graphFun φ aM) 0 t := fun t h1 h2 ↦ by
    have ht := hI t h1 h2
    simp only [ψ, realize_subst2, realize_hasDerivFormula, realize_anStarVar, realize_anStarConst,
      realEmbed_zero, Matrix.cons_val_zero] at ht
    exact ht
  have huc : M ⊨ (realExpansionTheory anStarFamily).universalConsequences :=
    models_universalConsequences_of_realExpansionTheory
  have hw_ex : ∃ w : M, w ∈ A ∧ (lo = true → u < w) ∧ (hi = true → w < v) := by
    cases lo <;> cases hi
    · exact ⟨0, substructure_zero_mem A, by simp, by simp⟩
    · exact ⟨v - 1, substructure_sub_mem A hvA (substructure_one_mem A),
        by simp, fun _ ↦ sub_one_lt v⟩
    · exact ⟨u + 1, substructure_add_mem A huA (substructure_one_mem A),
        fun _ ↦ lt_add_one u, by simp⟩
    · have huv : u < v := (hux rfl).trans (hxv rfl)
      have h2 : (2 : M) ∈ A := by
        simpa only [one_add_one_eq_two] using
          substructure_add_mem A (substructure_one_mem A) (substructure_one_mem A)
      refine ⟨(u + v) / 2,
        substructure_div_mem anStarFamily_inv_mem A (substructure_add_mem A huA hvA) h2,
        fun _ ↦ by linarith, fun _ ↦ by linarith⟩
  obtain ⟨w, hwA, hwlo, hwhi⟩ := hw_ex
  have hfx_eq : graphFun φ aM x = graphFun φ aM w := by
    rcases le_total w x with hwx | hxw
    · exact (isConst_of_hasDerivAtM_zero_graphFun φ hwx fun t ht1 ht2 ↦
        hI0 t (fun h ↦ (hwlo h).trans_le ht1) (fun h ↦ ht2.trans_lt (hxv h))).symm
    · exact isConst_of_hasDerivAtM_zero_graphFun φ hxw fun t ht1 ht2 ↦
        hI0 t (fun h ↦ (hux h).trans_le ht1) (fun h ↦ ht2.trans_lt (hwhi h))
  rw [hfx_eq]
  exact graphFun_mem_substructure φ A a hwA

/-! ### 2. Local Inverse Derivative Helper and Step 1 of the Valuation Property -/

private lemma hasDerivAtM_localInv_graphFun {m : ℕ}
    (φ : L_anStar.Formula (Fin m ⊕ Fin 2))
    {M : Type w} [LinearOrder M] [Field M] [IsStrictOrderedRing M]
    [(realExpansion anStarFamily).Structure M] [(realExpansion anStarFamily).OrderedStructure M]
    [RealExpansionField anStarFamily M] [M ⊨ realExpansionTheory anStarFamily]
    (A : L_anStar.Substructure M) (a : Fin m → A)
    {x df : M} (hxA : x ∉ A)
    (hdf : HasDerivAtM (graphFun φ (fun i ↦ (a i : M))) df x) (hdf_pos : 0 < df) :
    ∃ (lo hi : Bool) (u v : M),
      u ∈ A ∧ v ∈ A ∧ (lo = true → u < x) ∧ (hi = true → x < v) ∧
      graphFun (localInvGraphFormula φ lo hi)
        (Fin.snoc (Fin.snoc (fun i ↦ (a i : M)) u) v)
        (graphFun φ (fun i ↦ (a i : M)) x) = x ∧
      HasDerivAtM
        (graphFun (localInvGraphFormula φ lo hi)
          (Fin.snoc (Fin.snoc (fun i ↦ (a i : M)) u) v))
        df⁻¹ (graphFun φ (fun i ↦ (a i : M)) x) := by
  let aM : Fin m → M := fun i ↦ (a i : M)
  let f : M → M := graphFun φ aM
  let ψ : L_anStar.BoundedFormula (Fin m) 1 :=
    (subst2 (hasDerivFormula φ) (anStarVar 0) (anStarVar 1) ⊓
      anStarLt (anStarConst 0) (anStarVar 1)).ex
  have hxψ : ψ.Realize aM ![x] := by
    simp only [ψ, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_subst2,
      realize_hasDerivFormula, realize_anStarLt, realize_anStarConst, realize_anStarVar,
      realEmbed_zero, fin_snoc1_0, fin_snoc1_1]
    exact ⟨df, hdf, hdf_pos⟩
  obtain ⟨lo, hi, u, v, huA, hvA, hux, hxv, hI⟩ :=
    exists_open_interval_in_substructure_of_mem ψ A a hxA hxψ
  have hpos : ∀ t : M, (lo = true → u < t) → (hi = true → t < v) →
      ∃ d : M, HasDerivAtM f d t ∧ 0 < d := fun t h1 h2 ↦ by
    have ht := hI t h1 h2
    simp only [ψ, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_subst2,
      realize_hasDerivFormula, realize_anStarLt, realize_anStarConst, realize_anStarVar,
      realEmbed_zero, fin_snoc1_0, fin_snoc1_1] at ht
    exact ht
  let k : M → M := graphFun (localInvGraphFormula φ lo hi) (Fin.snoc (Fin.snoc aM u) v)
  have hstrict : ∀ t₁ t₂ : M, (lo = true → u < t₁) → (hi = true → t₂ < v) → t₁ < t₂ →
      f t₁ < f t₂ := fun t₁ t₂ h1 h2 hlt ↦
    strictMonoOn_of_hasDerivAtM_pos_graphFun φ hlt fun t ht1 ht2 ↦
      hpos t (fun h ↦ (h1 h).trans_le ht1) (fun h ↦ ht2.trans_lt (h2 h))
  have hkf : ∀ t : M, (lo = true → u < t) → (hi = true → t < v) → k (f t) = t := fun t h1 h2 ↦
    graphFun_localInvGraphFormula_apply φ lo hi h1 h2 fun t' h1' h2' heq ↦ by
      rcases lt_trichotomy t' t with hlt | rfl | hgt
      · exact absurd heq (hstrict t' t h1' h2 hlt).ne
      · rfl
      · exact absurd heq.symm (hstrict t t' h1 h2' hgt).ne
  have hnear : ∀ ε : M, 0 < ε → ∃ η : M, 0 < η ∧ ∀ s : M, |s - f x| < η →
      f (k s) = s ∧ |k s - x| < ε := by
    intro ε hε
    let dLo : M := if lo then (x - u) / 2 else 1
    let dHi : M := if hi then (v - x) / 2 else 1
    have hdLo : 0 < dLo := by
      dsimp only [dLo]
      cases h : lo
      · simp
      · simp only [↓reduceIte]; exact half_pos (sub_pos.mpr (hux h))
    have hdHi : 0 < dHi := by
      dsimp only [dHi]
      cases h : hi
      · simp
      · simp only [↓reduceIte]; exact half_pos (sub_pos.mpr (hxv h))
    let δ : M := min (ε / 2) (min dLo dHi)
    have hδ : 0 < δ := lt_min (half_pos hε) (lt_min hdLo hdHi)
    have hδe : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    have ht1_lo : lo = true → u < x - δ := fun h ↦ by
      have hle : δ ≤ dLo := (min_le_right _ _).trans (min_le_left _ _)
      simp only [dLo, h, ↓reduceIte] at hle
      linarith [hux h]
    have ht2_hi : hi = true → x + δ < v := fun h ↦ by
      have hle : δ ≤ dHi := (min_le_right _ _).trans (min_le_right _ _)
      simp only [dHi, h, ↓reduceIte] at hle
      linarith [hxv h]
    have hft1 : f (x - δ) < f x := hstrict (x - δ) x ht1_lo hxv (by linarith)
    have hft2 : f x < f (x + δ) := hstrict x (x + δ) hux ht2_hi (by linarith)
    let η : M := min (f x - f (x - δ)) (f (x + δ) - f x)
    have hη : 0 < η := lt_min (sub_pos.mpr hft1) (sub_pos.mpr hft2)
    refine ⟨η, hη, fun s hs ↦ ?_⟩
    rw [abs_lt] at hs
    have hs1 : f (x - δ) < s := by linarith [min_le_left (f x - f (x - δ)) (f (x + δ) - f x)]
    have hs2 : s < f (x + δ) := by linarith [min_le_right (f x - f (x - δ)) (f (x + δ) - f x)]
    obtain ⟨t, ht1, ht2, hfts⟩ := ivt_graphFun φ (u := x - δ) (v := x + δ) (by linarith)
      (fun t ht1 ht2 ↦ by
        obtain ⟨d, hd, _⟩ := hpos t (fun h ↦ (ht1_lo h).trans_le ht1)
          (fun h ↦ ht2.trans_lt (ht2_hi h))
        exact isContAtM_of_hasDerivAtM hd)
      (Or.inl ⟨hs1.le, hs2.le⟩)
    have hks : k s = t := by
      rw [← hfts]
      exact hkf t (fun h ↦ (ht1_lo h).trans_le ht1) (fun h ↦ ht2.trans_lt (ht2_hi h))
    rw [hks]
    refine ⟨hfts, ?_⟩
    rw [abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hkfx : k (f x) = x := hkf x hux hxv
  have hkcont : IsContAtM k (f x) := fun ε hε ↦ by
    obtain ⟨η, hη, H⟩ := hnear ε hε
    exact ⟨η, hη, fun s hs ↦ by rw [hkfx]; exact (H s hs).2⟩
  have hright : ∃ η : M, 0 < η ∧ ∀ s : M, |s - f x| < η → f (k s) = s := by
    obtain ⟨η, hη, H⟩ := hnear 1 zero_lt_one
    exact ⟨η, hη, fun s hs ↦ (H s hs).1⟩
  exact ⟨lo, hi, u, v, huA, hvA, hux, hxv, hkfx,
    hasDerivAtM_localInv hdf hdf_pos.ne' hkfx hkcont hright⟩

private lemma isBoundedVal_logDeriv_of_not_hasValIn {m : ℕ}
    (φ : L_anStar.Formula (Fin m ⊕ Fin 2))
    {M : Type w} [LinearOrder M] [Field M] [IsStrictOrderedRing M]
    [(realExpansion anStarFamily).Structure M] [(realExpansion anStarFamily).OrderedStructure M]
    [RealExpansionField anStarFamily M] [M ⊨ realExpansionTheory anStarFamily]
    (A : L_anStar.Substructure M) (a : Fin m → A)
    {x dg : M} (hx : 0 < x) (hxNot : ¬ HasValIn (A : Set M) x)
    (hgx0 : graphFun φ (fun i ↦ (a i : M)) x ≠ 0)
    (hdg : HasDerivAtM (graphFun φ (fun i ↦ (a i : M))) dg x) :
    IsBoundedVal (x * dg / graphFun φ (fun i ↦ (a i : M)) x) := by
  by_contra hnb
  have hinf : IsInfiniteVal (x * dg / graphFun φ (fun i ↦ (a i : M)) x) :=
    not_isBoundedVal_iff_isInfiniteVal.mp hnb
  obtain ⟨N, hN⟩ := transfer_schemaA_graphFun φ (M := M)
  have huc : M ⊨ (realExpansionTheory anStarFamily).universalConsequences :=
    models_universalConsequences_of_realExpansionTheory
  let ψ : L_anStar.BoundedFormula (Fin m) 1 :=
    (substGraph φ (anStarVar 0) (anStarVar 1) ⊓ ∼(anStarVar 1 =' anStarConst 0) ⊓
      subst2 (hasDerivFormula φ) (anStarVar 0) (anStarVar 2) ⊓
      (anStarLt (anStarConst (N : ℝ))
          (anStarDiv (anStarMul (anStarVar 0) (anStarVar 2)) (anStarVar 1)) ⊔
        anStarLt (anStarConst (N : ℝ))
          (anStarNeg (anStarDiv (anStarMul (anStarVar 0) (anStarVar 2)) (anStarVar 1))))).ex.ex
  let aM : Fin m → M := fun i ↦ (a i : M)
  have hψ_iff : ∀ t : M, ψ.Realize aM ![t] ↔
      graphFun φ aM t ≠ 0 ∧
      ∃ d : M, HasDerivAtM (graphFun φ aM) d t ∧ (N : M) < |t * d / graphFun φ aM t| := fun t ↦ by
    simp only [ψ, BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
      BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, realize_substGraph,
      realize_subst2, realize_hasDerivFormula, realize_anStarLt, realize_anStarConst,
      realize_anStarMul, @realize_anStarDiv M _ _ _ _ _ _ huc, realize_anStarNeg,
      realize_anStarVar, realEmbed_zero, @realEmbed_natCast anStarFamily M _ _ _ _ _ _ huc,
      fin_snoc12_0, fin_snoc12_1, fin_snoc12_2]
    constructor
    · rintro ⟨y, d, ⟨⟨⟨hy, hne⟩, hd⟩, hlt⟩⟩
      have hy' : y = graphFun φ aM t := hy
      rw [hy'] at hne hlt
      refine ⟨hne, d, hd, ?_⟩
      rcases hlt with hpos | hneg
      · exact hpos.trans_le (le_abs_self _)
      · exact hneg.trans_le (neg_le_abs _)
    · rintro ⟨hne, d, hd, hlt⟩
      refine ⟨graphFun φ aM t, d, ⟨⟨⟨rfl, hne⟩, hd⟩, ?_⟩⟩
      rcases lt_or_ge (t * d / graphFun φ aM t) 0 with hneg | hpos
      · right; rwa [abs_of_neg hneg] at hlt
      · left; rwa [abs_of_nonneg hpos] at hlt
  have hxψ : ψ.Realize aM ![x] := (hψ_iff x).mpr ⟨hgx0, dg, hdg, hinf N⟩
  obtain ⟨d₁, hd₁, _, _, hall⟩ :=
    Ioo_subset_of_not_hasValIn_anStar ψ A a hx hxNot hxψ (K := 3) (by norm_num)
  exact hN ⟨aM, d₁, hd₁, fun t h1 h2 ↦ (hψ_iff t).mp (hall t h1 h2)⟩

/-- **Step 1 of the Valuation Property**: if `0 < x`, `¬ HasValIn A x`, and `g = graphFun φ a`
satisfies `g x ≠ 0` and `¬ HasValIn A (g x)`, then `ValAsymp (g x) (c * rpowM ... x q)` for some
`c ∈ A` (`c ≠ 0`) and `q : ℚ` (`q ≠ 0`). -/
theorem exists_valAsymp_rpowM_of_not_hasValIn_anStar {m : ℕ}
    (φ : (realExpansion anStarFamily).Formula (Fin m ⊕ Fin 2))
    {M : Type w} [LinearOrder M] [Field M] [IsStrictOrderedRing M]
    [(realExpansion anStarFamily).Structure M] [(realExpansion anStarFamily).OrderedStructure M]
    [RealExpansionField anStarFamily M] [M ⊨ realExpansionTheory anStarFamily]
    (A : (realExpansion anStarFamily).Substructure M) (a : Fin m → A)
    {x : M} (hx : 0 < x) (hxNot : ¬ HasValIn (A : Set M) x)
    (hgx0 : graphFun φ (fun i ↦ (a i : M)) x ≠ 0)
    (hgNot : ¬ HasValIn (A : Set M) (graphFun φ (fun i ↦ (a i : M)) x)) :
    ∃ c ∈ A, c ≠ 0 ∧ ∃ q : ℚ, q ≠ 0 ∧
      ValAsymp (graphFun φ (fun i ↦ (a i : M)) x)
        (c * rpowM anStarFamily anStarFamily_root_mem x q) := by
  let aM : Fin m → M := fun i ↦ (a i : M)
  let g : M → M := graphFun φ aM
  have hxA : x ∉ A := not_mem_of_not_hasValIn hx.ne' hxNot
  have huc : M ⊨ (realExpansionTheory anStarFamily).universalConsequences :=
    models_universalConsequences_of_realExpansionTheory
  have hdg_ex : ∃ dg : M, HasDerivAtM g dg x := by
    by_contra hnot
    exact hxA (finite_not_hasDerivAtM_graphFun φ A a hnot)
  obtain ⟨dg, hdg⟩ := hdg_ex
  let ρ : M := x * dg / g x
  have hρ_bdd : IsBoundedVal ρ :=
    isBoundedVal_logDeriv_of_not_hasValIn φ A a hx hxNot hgx0 hdg
  let r : ℝ := dmmStd anStarFamily ρ
  have hρ_inf : IsInfinitesimal (ρ - dmmEmbed anStarFamily M r) :=
    @isInfinitesimal_sub_realEmbed_stdPart anStarFamily M _ _ _ _ _ _ huc ρ hρ_bdd
  have hr_rat : ∃ q : ℚ, (q : ℝ) = r := by
    by_contra hirr
    push Not at hirr
    obtain ⟨ε, K, hε, hK, hno⟩ := transfer_schemaB_graphFun φ hirr (M := M)
    let ψ : L_anStar.BoundedFormula (Fin m) 1 :=
      (substGraph φ (anStarVar 0) (anStarVar 1) ⊓ ∼(anStarVar 1 =' anStarConst 0) ⊓
        subst2 (hasDerivFormula φ) (anStarVar 0) (anStarVar 2) ⊓
        anStarAbsLt (anStarSub (anStarDiv (anStarMul (anStarVar 0) (anStarVar 2)) (anStarVar 1))
          (anStarConst r)) (anStarConst ε)).ex.ex
    have hψ_iff : ∀ t : M, ψ.Realize aM ![t] ↔
        g t ≠ 0 ∧ ∃ d : M, HasDerivAtM g d t ∧
          |t * d / g t - dmmEmbed anStarFamily M r| < dmmEmbed anStarFamily M ε := fun t ↦ by
      simp only [ψ, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
        BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, realize_substGraph,
        realize_subst2, realize_hasDerivFormula, realize_anStarAbsLt, realize_anStarSub,
        realize_anStarConst, realize_anStarMul, @realize_anStarDiv M _ _ _ _ _ _ huc,
        realize_anStarVar, realEmbed_zero,
        fin_snoc12_0, fin_snoc12_1, fin_snoc12_2]
      constructor
      · rintro ⟨y, d, ⟨⟨⟨hy, hne⟩, hd⟩, hlt⟩⟩
        have hy' : y = g t := hy
        rw [hy'] at hne hlt
        exact ⟨hne, d, hd, hlt⟩
      · rintro ⟨hne, d, hd, hlt⟩
        exact ⟨g t, d, ⟨⟨⟨rfl, hne⟩, hd⟩, hlt⟩⟩
    have hlt_ε : |ρ - dmmEmbed anStarFamily M r| < dmmEmbed anStarFamily M ε :=
      (@isInfinitesimal_iff_lt_realEmbed anStarFamily M _ _ _ _ _ _ huc _).mp hρ_inf ε hε
    have hxψ : ψ.Realize aM ![x] := (hψ_iff x).mpr ⟨hgx0, dg, hdg, hlt_ε⟩
    obtain ⟨d₁, hd₁, _, _, hall⟩ := Ioo_subset_of_not_hasValIn_anStar ψ A a hx hxNot hxψ hK
    exact hno ⟨aM, d₁, hd₁, fun t h1 h2 ↦ (hψ_iff t).mp (hall t h1 h2)⟩
  obtain ⟨q, hq⟩ := hr_rat
  have hqM : dmmEmbed anStarFamily M r = (q : M) := by
    rw [← hq]; exact @realEmbed_ratCast anStarFamily M _ _ _ _ _ _ huc q
  rw [hqM] at hρ_inf
  let φ₁ : L_anStar.Formula (Fin m ⊕ Fin 2) := divRpowGraphFormula φ q
  let h₁ : M → M := graphFun φ₁ aM
  have hh₁_eq : ∀ t : M, h₁ t = g t / rpowM anStarFamily anStarFamily_root_mem t q := fun t ↦
    @graphFun_divRpowGraphFormula m φ q M _ _ _ _ _ _ huc aM t
  let p : M := rpowM anStarFamily anStarFamily_root_mem x q
  have hp_pos : 0 < p := rpowM_pos anStarFamily_root_mem hx q
  have hh₁x_ne : h₁ x ≠ 0 := by rw [hh₁_eq x]; exact div_ne_zero hgx0 hp_pos.ne'
  have hp_sub : rpowM anStarFamily anStarFamily_root_mem x (q - 1) = p / x := by
    rw [rpowM_sub anStarFamily_root_mem hx q 1, rpowM_one anStarFamily_root_mem hx]
  have hderiv_p : HasDerivAtM (fun t ↦ rpowM anStarFamily anStarFamily_root_mem t q)
      ((q : M) * (p / x)) x := by
    have h := hasDerivAtM_rpowM (M := M) hx q
    rwa [@realEmbed_ratCast anStarFamily M _ _ _ _ _ _ huc q, hp_sub] at h
  let dh₁ : M := (dg * p - g x * ((q : M) * (p / x))) / p ^ 2
  have hdh₁ : HasDerivAtM h₁ dh₁ x :=
    hasDerivAtM_congr_eventually ⟨1, zero_lt_one, fun t _ ↦ (hh₁_eq t).symm⟩
      (hasDerivAtM_div hdg hderiv_p hp_pos.ne')
  have hlog_h₁ : x * dh₁ / h₁ x = ρ - (q : M) := by
    have hgx0' : g x ≠ 0 := hgx0
    rw [hh₁_eq x]
    change x * dh₁ / (g x / p) = ρ - (q : M)
    dsimp only [dh₁, ρ]
    field_simp [hx.ne', hgx0', hp_pos.ne']
  have hh₁_hasVal : HasValIn (A : Set M) (h₁ x) := by
    by_contra hh₁Not
    have hdh₁_ne : dh₁ ≠ 0 := by
      intro h0
      rw [h0] at hdh₁
      have hmem : h₁ x ∈ A := mem_substructure_of_hasDerivAtM_zero φ₁ A a hxA hdh₁
      exact hh₁Not ⟨h₁ x, hmem, hh₁x_ne, valEquiv_refl _⟩
    have hpos_step : ∃ (φ₂ : L_anStar.Formula (Fin m ⊕ Fin 2)) (dh₂ : M),
        0 < dh₂ ∧ HasDerivAtM (graphFun φ₂ aM) dh₂ x ∧
        graphFun φ₂ aM x ≠ 0 ∧ ¬ HasValIn (A : Set M) (graphFun φ₂ aM x) ∧
        x * dh₂ / graphFun φ₂ aM x = x * dh₁ / h₁ x := by
      rcases lt_or_gt_of_ne hdh₁_ne with hneg | hpos
      · refine ⟨negGraphFormula φ₁, -dh₁, neg_pos.mpr hneg, ?_, ?_, ?_, ?_⟩
        · exact hasDerivAtM_congr_eventually
            ⟨1, zero_lt_one, fun t _ ↦ (graphFun_negGraphFormula φ₁ aM t).symm⟩
            (hasDerivAtM_neg hdh₁)
        · rw [graphFun_negGraphFormula]; exact neg_ne_zero.mpr hh₁x_ne
        · rw [graphFun_negGraphFormula]
          intro ⟨c, hcA, hc0, hveq⟩
          exact hh₁Not ⟨c, hcA, hc0, valEquiv_trans (valEquiv_symm (valEquiv_neg_left _)) hveq⟩
        · rw [graphFun_negGraphFormula]; dsimp only [h₁]; field_simp [hh₁x_ne]
      · exact ⟨φ₁, dh₁, hpos, hdh₁, hh₁x_ne, hh₁Not, rfl⟩
    obtain ⟨φ₂, dh₂, hdh₂_pos, hdh₂, hh₂x_ne, hh₂Not, hlog_eq⟩ := hpos_step
    obtain ⟨lo, hi, u, v, huA, hvA, _, _, hkfx, hdk⟩ :=
      hasDerivAtM_localInv_graphFun φ₂ A a hxA hdh₂ hdh₂_pos
    let a2 : Fin (m + 2) → A := Fin.snoc (Fin.snoc a ⟨u, huA⟩) ⟨v, hvA⟩
    have ha2M : (fun i ↦ (a2 i : M)) = Fin.snoc (Fin.snoc aM u) v := by
      ext i
      refine Fin.lastCases ?_ (fun j ↦ Fin.lastCases ?_ (fun k ↦ ?_) j) i
      · simp [a2]
      · simp [a2]
      · simp [a2, aM]
    let φ_inv : L_anStar.Formula (Fin (m + 2) ⊕ Fin 2) := localInvGraphFormula φ₂ lo hi
    rw [← ha2M] at hkfx hdk
    let y : M := graphFun φ₂ aM x
    have hinv_inf : IsInfiniteVal (y * dh₂⁻¹ / x) := by
      have hne0 : x * dh₂ / y ≠ 0 := div_ne_zero (mul_ne_zero hx.ne' hdh₂_pos.ne') hh₂x_ne
      have hinf0 : IsInfinitesimal (x * dh₂ / y) := by rwa [hlog_eq, hlog_h₁]
      have hinv := (isInfinitesimal_iff_inv_isInfiniteVal hne0).mp hinf0
      have heq : (x * dh₂ / y)⁻¹ = y * dh₂⁻¹ / x := by field_simp [hx.ne', hdh₂_pos.ne', hh₂x_ne]
      rwa [heq] at hinv
    rcases lt_or_gt_of_ne hh₂x_ne with hy_neg | hy_pos
    · let φ_k : L_anStar.Formula (Fin (m + 2) ⊕ Fin 2) := compNegGraphFormula φ_inv
      have hy'_pos : 0 < -y := neg_pos.mpr hy_neg
      have hy'_not : ¬ HasValIn (A : Set M) (-y) := by
        intro ⟨c, hcA, hc0, hveq⟩
        exact hh₂Not ⟨c, hcA, hc0, valEquiv_trans (valEquiv_symm (valEquiv_neg_left _)) hveq⟩
      have hky' : graphFun φ_k (fun i ↦ (a2 i : M)) (-y) = x := by
        rw [graphFun_compNegGraphFormula, neg_neg]; exact hkfx
      have hd_neg : HasDerivAtM (fun t ↦ -t) (-1) (-y) := by
        simpa only [neg_one_mul] using hasDerivAtM_neg (hasDerivAtM_id (-y))
      have hdk' : HasDerivAtM (graphFun φ_k (fun i ↦ (a2 i : M))) (-dh₂⁻¹) (-y) := by
        have hcomp := hasDerivAtM_comp (by rwa [neg_neg] : HasDerivAtM _ dh₂⁻¹ (-(-y))) hd_neg
        rw [mul_neg_one] at hcomp
        exact hasDerivAtM_congr_eventually
          ⟨1, zero_lt_one, fun t _ ↦ (graphFun_compNegGraphFormula φ_inv _ t).symm⟩ hcomp
      have hbdd := isBoundedVal_logDeriv_of_not_hasValIn φ_k A a2 hy'_pos hy'_not
        (by rw [hky']; exact hx.ne') hdk'
      rw [hky', mul_neg, neg_mul, neg_neg] at hbdd
      exact not_isBoundedVal_iff_isInfiniteVal.mpr hinv_inf hbdd
    · have hbdd := isBoundedVal_logDeriv_of_not_hasValIn φ_inv A a2 hy_pos hh₂Not
        (by rw [hkfx]; exact hx.ne') hdk
      rw [hkfx] at hbdd
      exact not_isBoundedVal_iff_isInfiniteVal.mpr hinv_inf hbdd
  obtain ⟨c, hcA, hc0, hvas⟩ :=
    (@hasValIn_iff_exists_valAsymp anStarFamily M _ _ _ _ _ _ huc A (h₁ x)).mp hh₁_hasVal
  have hasymp : ValAsymp (g x) (c * p) := by
    have hmul := valAsymp_mul hvas (valAsymp_refl hp_pos.ne')
    rwa [hh₁_eq x, div_mul_cancel₀ _ hp_pos.ne'] at hmul
  have hq0 : q ≠ 0 := by
    intro hq_eq
    subst hq_eq
    have hp1 : p = 1 := rpowM_zero anStarFamily_root_mem hx
    rw [hp1, mul_one] at hasymp
    exact hgNot ⟨c, hcA, hc0, valAsymp_valEquiv hasymp⟩
  exact ⟨c, hcA, hc0, q, hq0, hasymp⟩

/-! ### 3. Step 2 and Step 3: Full Valuation Property for $\mathbb{R}_{\mathrm{an}}^*$ -/

private lemma exists_sub_not_hasValIn_of_pos_exp {m' : ℕ}
    (φ_k : L_anStar.Formula (Fin m' ⊕ Fin 2))
    {M : Type w} [LinearOrder M] [Field M] [IsStrictOrderedRing M]
    [(realExpansion anStarFamily).Structure M] [(realExpansion anStarFamily).OrderedStructure M]
    [RealExpansionField anStarFamily M] [M ⊨ realExpansionTheory anStarFamily]
    (A : L_anStar.Substructure M) (a' : Fin m' → A)
    {y dk a₀ : M} (hy : 0 < y) (hyNot : ¬ HasValIn (A : Set M) y)
    (hdk : HasDerivAtM (graphFun φ_k (fun i ↦ (a' i : M))) dk y)
    (ha₀A : a₀ ∈ A) (ha₀_pos : 0 < a₀)
    {q : ℚ} (hq_pos : 0 < q)
    (hasymp : ValAsymp (y * dk) (a₀ * rpowM anStarFamily anStarFamily_root_mem y q)) :
    ∃ d ∈ A, ¬ HasValIn (A : Set M) (graphFun φ_k (fun i ↦ (a' i : M)) y - d) := by
  let a'M : Fin m' → M := fun i ↦ (a' i : M)
  let k : M → M := graphFun φ_k a'M
  have hyA : y ∉ A := not_mem_of_not_hasValIn hy.ne' hyNot
  have huc : M ⊨ (realExpansionTheory anStarFamily).universalConsequences :=
    models_universalConsequences_of_realExpansionTheory
  let a1 : Fin (m' + 1) → A := Fin.snoc a' ⟨a₀, ha₀A⟩
  let a1M : Fin (m' + 1) → M := fun i ↦ (a1 i : M)
  let φ_k' : L_anStar.Formula (Fin (m' + 1) ⊕ Fin 2) := φ_k.relabel (Sum.map Fin.castSucc id)
  have hgf' : ∀ t : M, graphFun φ_k' a1M t = k t := fun t ↦ by
    have hiff : ∀ z : M, φ_k'.Realize (Sum.elim a1M ![t, z]) ↔
        φ_k.Realize (Sum.elim a'M ![t, z]) := fun z ↦ by
      simp only [φ_k', Formula.realize_relabel]
      refine iff_of_eq (congrArg φ_k.Realize ?_)
      ext (i | j)
      · simp [a1M, a1, a'M]
      · rfl
    by_cases h : ∃! z : M, φ_k.Realize (Sum.elim a'M ![t, z])
    · obtain ⟨z, hz, hu⟩ := h
      dsimp only [k]
      rw [graphFun_eq_of_unique hz hu]
      exact graphFun_eq_of_unique ((hiff z).mpr hz) fun z' hz' ↦ hu z' ((hiff z').mp hz')
    · dsimp only [k]
      rw [graphFun_eq_zero_of_not_unique h, graphFun_eq_zero_of_not_unique]
      intro h'; exact h (by simpa only [hiff] using h')
  let ψ_est : L_anStar.BoundedFormula (Fin (m' + 1)) 1 :=
    anStarLt (anStarConst 0) (anStarVar 0) ⊓
    (subst2 (hasDerivFormula φ_k') (anStarVar 0) (anStarVar 1) ⊓
      anStarLt (anStarMul (anStarConst (1 / 2 : ℝ))
          (anStarMul (anStarFree (Fin.last m')) (rpowTerm q (anStarVar 0))))
        (anStarMul (anStarVar 0) (anStarVar 1)) ⊓
      anStarLt (anStarMul (anStarVar 0) (anStarVar 1))
        (anStarMul (anStarConst (3 / 2 : ℝ))
          (anStarMul (anStarFree (Fin.last m')) (rpowTerm q (anStarVar 0))))).ex
  have h12 : dmmEmbed anStarFamily M (1 / 2 : ℝ) = (1 / 2 : M) := by
    have h := @realEmbed_ratCast anStarFamily M _ _ _ _ _ _ huc (1 / 2 : ℚ)
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h
  have h32 : dmmEmbed anStarFamily M (3 / 2 : ℝ) = (3 / 2 : M) := by
    have h := @realEmbed_ratCast anStarFamily M _ _ _ _ _ _ huc (3 / 2 : ℚ)
    simpa only [Rat.cast_div, Rat.cast_ofNat] using h
  have hcongr : graphFun φ_k' a1M = k := funext hgf'
  have hlast : a1M (Fin.last m') = a₀ := by simp [a1M, a1]
  have hψ_iff : ∀ t : M, ψ_est.Realize a1M ![t] ↔
      0 < t ∧ ∃ d : M, HasDerivAtM k d t ∧
        (1 / 2 : M) * (a₀ * rpowM anStarFamily anStarFamily_root_mem t q) < t * d ∧
        t * d < (3 / 2 : M) * (a₀ * rpowM anStarFamily anStarFamily_root_mem t q) := fun t ↦ by
    simp only [ψ_est, BoundedFormula.realize_inf, BoundedFormula.realize_ex,
      realize_anStarLt, realize_subst2, realize_hasDerivFormula, realize_anStarMul,
      realize_anStarConst, realize_anStarFree, realize_rpowTerm,
      realize_anStarVar, realEmbed_zero, h12, h32, fin_snoc1_0, fin_snoc1_1,
      Matrix.cons_val_zero, hcongr, hlast, and_assoc]
  have hy_est : ψ_est.Realize a1M ![y] := by
    rw [hψ_iff]
    refine ⟨hy, dk, hdk, ?_⟩
    let W0 : M := a₀ * rpowM anStarFamily anStarFamily_root_mem y q
    have hW0 : 0 < W0 := mul_pos ha₀_pos (rpowM_pos anStarFamily_root_mem hy q)
    have hinf3 := hasymp.2.2 3 (by norm_num)
    rw [Nat.cast_ofNat] at hinf3
    have habs : |y * dk / W0 - 1| < (1 / 2 : M) := by linarith
    rw [abs_lt] at habs
    have h1 : (1 / 2 : M) < y * dk / W0 := by linarith
    have h2 : y * dk / W0 < (3 / 2 : M) := by linarith
    exact ⟨(lt_div_iff₀ hW0).mp h1, (div_lt_iff₀ hW0).mp h2⟩
  obtain ⟨lo, hi, u, v, huA, _, hux, hxv, hI⟩ :=
    exists_open_interval_in_substructure_of_mem ψ_est A a1 hyA hy_est
  let c₁ : M := if lo then max 0 u else 0
  have hc₁A : c₁ ∈ A := by
    dsimp only [c₁]
    cases lo
    · simpa using substructure_zero_mem A
    · simp only [↓reduceIte]
      rcases max_choice 0 u with h | h <;> rw [h]
      · exact substructure_zero_mem A
      · exact huA
  have hc₁_nn : 0 ≤ c₁ := by
    dsimp only [c₁]; cases lo <;> simp
  have hc₁_lt : c₁ < y := by
    dsimp only [c₁]
    cases h : lo
    · simpa using hy
    · simp only [↓reduceIte]; exact max_lt hy (hux h)
  have hc₁_valLt : ValLt c₁ y := valLt_of_mem_lt_not_hasValIn hc₁A hc₁_nn hc₁_lt hyNot
  have hInterval : ∀ t : M, c₁ < t → t ≤ y →
      0 < t ∧ ∃ d : M, HasDerivAtM k d t ∧
        (1 / 2 : M) * (a₀ * rpowM anStarFamily anStarFamily_root_mem t q) < t * d ∧
        t * d < (3 / 2 : M) * (a₀ * rpowM anStarFamily anStarFamily_root_mem t q) := by
    intro t h1 h2
    refine (hψ_iff t).mp (hI t ?_ ?_)
    · intro hlo
      have hule : u ≤ c₁ := by simp only [c₁, hlo, ↓reduceIte]; exact le_max_right 0 u
      exact hule.trans_lt h1
    · intro hhi
      exact h2.trans_lt (hxv hhi)
  have hqM_pos : (0 : M) < (q : M) := Rat.cast_pos.mpr hq_pos
  have hmono_lo : ∀ s t : M, c₁ < s → s ≤ t → t ≤ y →
      (1 / 2 : M) * (a₀ / (q : M)) *
          (rpowM anStarFamily anStarFamily_root_mem t q -
            rpowM anStarFamily anStarFamily_root_mem s q) ≤ k t - k s := by
    intro s t hcs hst hty
    let c_lo : M := -(1 / 2 : M) * (a₀ / (q : M))
    have hmon := monotoneOn_of_hasDerivAtM_nonneg_graphFun (addRpowGraphFormula φ_k q)
      (a := Fin.snoc a'M c_lo) hst fun z hz1 hz2 ↦ by
        obtain ⟨hzpos, d, hdz, hdz_lo, _⟩ := hInterval z (hcs.trans_le hz1) (hz2.trans hty)
        have hrp_d := hasDerivAtM_rpowM (M := M) hzpos q
        rw [@realEmbed_ratCast anStarFamily M _ _ _ _ _ _ huc q,
          rpowM_sub anStarFamily_root_mem hzpos q 1,
          rpowM_one anStarFamily_root_mem hzpos] at hrp_d
        have hsum := hasDerivAtM_add hdz (hasDerivAtM_const_mul c_lo hrp_d)
        refine ⟨d + c_lo * ((q : M) * (rpowM anStarFamily anStarFamily_root_mem z q / z)),
          hasDerivAtM_congr_eventually
            ⟨1, zero_lt_one, fun w _ ↦
              (@graphFun_addRpowGraphFormula m' φ_k q M _ _ _ _ _ _ huc a'M c_lo w).symm⟩ hsum, ?_⟩
        have heq : d + c_lo * ((q : M) * (rpowM anStarFamily anStarFamily_root_mem z q / z)) =
            (z * d - (1 / 2 : M) * (a₀ * rpowM anStarFamily anStarFamily_root_mem z q)) / z := by
          dsimp only [c_lo]; field_simp [hqM_pos.ne', hzpos.ne']; ring
        rw [heq]
        exact (div_pos (sub_pos.mpr hdz_lo) hzpos).le
    rw [@graphFun_addRpowGraphFormula m' φ_k q M _ _ _ _ _ _ huc,
      @graphFun_addRpowGraphFormula m' φ_k q M _ _ _ _ _ _ huc] at hmon
    dsimp only [c_lo] at hmon
    change k s + -(1 / 2 : M) * (a₀ / (q : M)) * rpowM anStarFamily anStarFamily_root_mem s q ≤
      k t + -(1 / 2 : M) * (a₀ / (q : M)) * rpowM anStarFamily anStarFamily_root_mem t q at hmon
    linarith
  have hmono_hi : ∀ s t : M, c₁ < s → s ≤ t → t ≤ y →
      k t - k s ≤ (3 / 2 : M) * (a₀ / (q : M)) *
        (rpowM anStarFamily anStarFamily_root_mem t q -
          rpowM anStarFamily anStarFamily_root_mem s q) := by
    intro s t hcs hst hty
    let c_hi : M := -(3 / 2 : M) * (a₀ / (q : M))
    have hmon := monotoneOn_of_hasDerivAtM_nonneg_graphFun
      (negGraphFormula (addRpowGraphFormula φ_k q)) (a := Fin.snoc a'M c_hi) hst fun z hz1 hz2 ↦ by
        obtain ⟨hzpos, d, hdz, _, hdz_hi⟩ := hInterval z (hcs.trans_le hz1) (hz2.trans hty)
        have hrp_d := hasDerivAtM_rpowM (M := M) hzpos q
        rw [@realEmbed_ratCast anStarFamily M _ _ _ _ _ _ huc q,
          rpowM_sub anStarFamily_root_mem hzpos q 1,
          rpowM_one anStarFamily_root_mem hzpos] at hrp_d
        have hneg := hasDerivAtM_neg (hasDerivAtM_add hdz (hasDerivAtM_const_mul c_hi hrp_d))
        refine ⟨-(d + c_hi * ((q : M) * (rpowM anStarFamily anStarFamily_root_mem z q / z))),
          hasDerivAtM_congr_eventually
            ⟨1, zero_lt_one, fun w _ ↦ by
              rw [graphFun_negGraphFormula,
                @graphFun_addRpowGraphFormula m' φ_k q M _ _ _ _ _ _ huc]⟩ hneg, ?_⟩
        have heq : -(d + c_hi * ((q : M) * (rpowM anStarFamily anStarFamily_root_mem z q / z))) =
            ((3 / 2 : M) * (a₀ * rpowM anStarFamily anStarFamily_root_mem z q) - z * d) / z := by
          dsimp only [c_hi]; field_simp [hqM_pos.ne', hzpos.ne']; ring
        rw [heq]
        exact (div_pos (sub_pos.mpr hdz_hi) hzpos).le
    rw [graphFun_negGraphFormula, graphFun_negGraphFormula,
      @graphFun_addRpowGraphFormula m' φ_k q M _ _ _ _ _ _ huc,
      @graphFun_addRpowGraphFormula m' φ_k q M _ _ _ _ _ _ huc] at hmon
    dsimp only [c_hi] at hmon
    change -(k s + -(3 / 2 : M) * (a₀ / (q : M)) * rpowM anStarFamily anStarFamily_root_mem s q) ≤
      -(k t + -(3 / 2 : M) * (a₀ / (q : M)) * rpowM anStarFamily anStarFamily_root_mem t q) at hmon
    linarith
  let W : M := (a₀ / (q : M)) * rpowM anStarFamily anStarFamily_root_mem y q
  have hW_pos : 0 < W := mul_pos (div_pos ha₀_pos hqM_pos) (rpowM_pos anStarFamily_root_mem hy q)
  have hmono_k : ∀ s t : M, c₁ < s → s ≤ t → t < y → k s ≤ k t := fun s t hcs hst hty ↦ by
    have hspos : 0 < s := hc₁_nn.trans_lt hcs
    have hrp_le := rpowM_le_rpowM_of_nonneg anStarFamily_root_mem hspos hst hq_pos.le
    have hdiff := hmono_lo s t hcs hst hty.le
    have hnn : 0 ≤ (1 / 2 : M) * (a₀ / (q : M)) *
        (rpowM anStarFamily anStarFamily_root_mem t q -
          rpowM anStarFamily anStarFamily_root_mem s q) :=
      mul_nonneg (mul_nonneg (by positivity) (div_pos ha₀_pos hqM_pos).le) (sub_nonneg.mpr hrp_le)
    linarith
  have hbdd_k : ∀ t : M, c₁ < t → t < y → k y - (3 / 2 : M) * W ≤ k t := fun t hct hty ↦ by
    have htpos : 0 < t := hc₁_nn.trans_lt hct
    have htp := rpowM_pos anStarFamily_root_mem htpos q
    have hdiff := hmono_hi t y hct hty.le le_rfl
    have hle : (3 / 2 : M) * (a₀ / (q : M)) *
        (rpowM anStarFamily anStarFamily_root_mem y q -
          rpowM anStarFamily anStarFamily_root_mem t q) ≤ (3 / 2 : M) * W := by
      dsimp only [W]
      have hpos_coeff : 0 ≤ (3 / 2 : M) * (a₀ / (q : M)) := by positivity
      nlinarith
    linarith
  obtain ⟨d, hdA, hlim⟩ := exists_rightLim_in_substructure_graphFun φ_k A a' hc₁A hc₁_lt
    hmono_k hbdd_k
  obtain ⟨δ, hδ, Hδ⟩ := hlim ((1 / 8 : M) * W) (by positivity)
  let c_q : M := ((4 : M)⁻¹) ^ q.den
  have hc_q_pos : 0 < c_q := by positivity
  have hc_q_lt_one : c_q < 1 := by
    dsimp only [c_q]
    exact pow_lt_one₀ (by positivity) (by norm_num) q.pos.ne'
  have hc_q_rpow : rpowM anStarFamily anStarFamily_root_mem c_q q ≤ (1 / 4 : M) := by
    have hroot : rootM anStarFamily anStarFamily_root_mem (q.den - 1) c_q = (4 : M)⁻¹ := by
      refine rootM_eq_of_pow anStarFamily_root_mem hc_q_pos (by positivity) ?_
      have hden : q.den - 1 + 1 = q.den := Nat.sub_add_cancel q.pos
      rw [hden]
    rw [rpowM_def, hroot]
    have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
    have hnum_nat : q.num = ((q.num.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg hnum_pos.le).symm
    have hnum_ge1 : 1 ≤ q.num.toNat := by omega
    rw [hnum_nat, zpow_natCast]
    calc ((4 : M)⁻¹) ^ q.num.toNat
        ≤ ((4 : M)⁻¹) ^ 1 := pow_le_pow_of_le_one (by positivity) (by norm_num) hnum_ge1
      _ = (1 / 4 : M) := by norm_num
  have hc₁_lt_cqy : c₁ < c_q * y := by
    by_cases hc₁0 : c₁ = 0
    · rw [hc₁0]; exact mul_pos hc_q_pos hy
    · have hc₁_pos : 0 < c₁ := lt_of_le_of_ne hc₁_nn (Ne.symm hc₁0)
      have hN := hc₁_valLt.2 (4 ^ q.den + 1)
      rw [abs_of_pos hc₁_pos, abs_of_pos hy] at hN
      have h4lt : ((4 : M) ^ q.den) < ((4 ^ q.den + 1 : ℕ) : M) := by
        rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        linarith
      have h4mul : (4 : M) ^ q.den * c₁ < y :=
        (mul_lt_mul_of_pos_right h4lt hc₁_pos).trans_le hN
      have hc_q_eq : c_q = ((4 : M) ^ q.den)⁻¹ := by simp [c_q, inv_pow]
      rw [hc_q_eq, ← div_eq_inv_mul, lt_div_iff₀ (by positivity), mul_comm]
      exact h4mul
  let t : M := c₁ + min (δ / 2) ((c_q * y - c₁) / 2)
  have ht_gt : c₁ < t := by
    have : 0 < min (δ / 2) ((c_q * y - c₁) / 2) :=
      lt_min (half_pos hδ) (half_pos (sub_pos.mpr hc₁_lt_cqy))
    linarith
  have ht_lt_δ : t < c₁ + δ := by
    have : min (δ / 2) ((c_q * y - c₁) / 2) < δ :=
      (min_le_left _ _).trans_lt (half_lt_self hδ)
    linarith
  have ht_lt_cqy : t < c_q * y := by
    have : min (δ / 2) ((c_q * y - c₁) / 2) < c_q * y - c₁ :=
      (min_le_right _ _).trans_lt (half_lt_self (sub_pos.mpr hc₁_lt_cqy))
    linarith
  have ht_lt_y : t < y := ht_lt_cqy.trans (mul_lt_of_lt_one_left hy hc_q_lt_one)
  have ht_pos : 0 < t := hc₁_nn.trans_lt ht_gt
  have hkt_near : |k t - d| < (1 / 8 : M) * W := Hδ t ht_gt ht_lt_δ
  rw [abs_lt] at hkt_near
  have htrp_le : rpowM anStarFamily anStarFamily_root_mem t q ≤
      (1 / 4 : M) * rpowM anStarFamily anStarFamily_root_mem y q := by
    calc rpowM anStarFamily anStarFamily_root_mem t q
        ≤ rpowM anStarFamily anStarFamily_root_mem (c_q * y) q :=
          rpowM_le_rpowM_of_nonneg anStarFamily_root_mem ht_pos ht_lt_cqy.le hq_pos.le
      _ = rpowM anStarFamily anStarFamily_root_mem c_q q *
            rpowM anStarFamily anStarFamily_root_mem y q :=
          rpowM_mul anStarFamily_root_mem hc_q_pos hy q
      _ ≤ (1 / 4 : M) * rpowM anStarFamily anStarFamily_root_mem y q :=
          mul_le_mul_of_nonneg_right hc_q_rpow (rpowM_pos anStarFamily_root_mem hy q).le
  have hlo_diff := hmono_lo t y ht_gt ht_lt_y.le le_rfl
  have hhi_diff := hmono_hi t y ht_gt ht_lt_y.le le_rfl
  have hcoeff_pos : 0 < a₀ / (q : M) := div_pos ha₀_pos hqM_pos
  have htrp_pos : 0 < rpowM anStarFamily anStarFamily_root_mem t q :=
    rpowM_pos anStarFamily_root_mem ht_pos q
  have hlb_ky : (3 / 8 : M) * W ≤ k y - k t := by
    have h1 : (3 / 4 : M) * rpowM anStarFamily anStarFamily_root_mem y q ≤
        rpowM anStarFamily anStarFamily_root_mem y q -
          rpowM anStarFamily anStarFamily_root_mem t q := by linarith
    have h2 : (1 / 2 : M) * (a₀ / (q : M)) *
        ((3 / 4 : M) * rpowM anStarFamily anStarFamily_root_mem y q) ≤
        (1 / 2 : M) * (a₀ / (q : M)) *
          (rpowM anStarFamily anStarFamily_root_mem y q -
            rpowM anStarFamily anStarFamily_root_mem t q) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : (1 / 2 : M) * (a₀ / (q : M)) *
        ((3 / 4 : M) * rpowM anStarFamily anStarFamily_root_mem y q) = (3 / 8 : M) * W := by
      dsimp only [W]; ring
    linarith
  have hub_ky : k y - k t ≤ (3 / 2 : M) * W := by
    have h1 : rpowM anStarFamily anStarFamily_root_mem y q -
        rpowM anStarFamily anStarFamily_root_mem t q ≤
        rpowM anStarFamily anStarFamily_root_mem y q := by linarith
    have h2 : (3 / 2 : M) * (a₀ / (q : M)) *
        (rpowM anStarFamily anStarFamily_root_mem y q -
          rpowM anStarFamily anStarFamily_root_mem t q) ≤ (3 / 2 : M) * W := by
      dsimp only [W]
      nlinarith
    linarith
  have hbd_lb : (1 / 4 : M) * W < k y - d := by linarith
  have hbd_ub : k y - d < (13 / 8 : M) * W := by linarith
  have hbd_pos : 0 < k y - d := (mul_pos (by norm_num) hW_pos).trans hbd_lb
  have hveq : ValEquiv (k y - d) W := by
    refine ⟨⟨2, ?_⟩, ⟨4, ?_⟩⟩
    · rw [abs_of_pos hbd_pos, abs_of_pos hW_pos, Nat.cast_ofNat]; linarith
    · rw [abs_of_pos hbd_pos, abs_of_pos hW_pos, Nat.cast_ofNat]; linarith
  refine ⟨d, hdA, ?_⟩
  rintro ⟨a₁, ha₁A, ha₁0, ha₁_veq⟩
  have hW_veq : ValEquiv W a₁ := valEquiv_trans (valEquiv_symm hveq) ha₁_veq
  let a₂ : M := |a₁ / (a₀ / (q : M))|
  have ha₂A : a₂ ∈ A := substructure_abs_mem A
    (substructure_div_mem anStarFamily_inv_mem A ha₁A
      (substructure_div_mem anStarFamily_inv_mem A ha₀A (substructure_ratCast_mem A q)))
  have ha₂_pos : 0 < a₂ := abs_pos.mpr (div_ne_zero ha₁0 hcoeff_pos.ne')
  have hrp_veq : ValEquiv (rpowM anStarFamily anStarFamily_root_mem y q) a₂ := by
    have hdiv := valEquiv_div hcoeff_pos.ne' hcoeff_pos.ne' hW_veq (valEquiv_refl (a₀ / (q : M)))
    have hWdiv : W / (a₀ / (q : M)) = rpowM anStarFamily anStarFamily_root_mem y q := by
      dsimp only [W]; field_simp [hcoeff_pos.ne']
    rw [hWdiv] at hdiv
    exact valEquiv_trans hdiv (valEquiv_symm (valEquiv_abs_left _))
  have hy_veq := valEquiv_rpowM anStarFamily_root_mem
    (rpowM_pos anStarFamily_root_mem hy q) ha₂_pos hrp_veq q⁻¹
  rw [rpowM_rpowM anStarFamily_root_mem hy q q⁻¹, mul_inv_cancel₀ hq_pos.ne',
    rpowM_one anStarFamily_root_mem hy] at hy_veq
  exact hyNot ⟨rpowM anStarFamily anStarFamily_root_mem a₂ q⁻¹,
    substructure_rpowM_mem anStarFamily_root_mem anStarFamily_inv_mem A ha₂A q⁻¹,
    (rpowM_pos anStarFamily_root_mem ha₂_pos q⁻¹).ne', hy_veq⟩

/-- **Step 2 of the Valuation Property**: if `b ∉ A` and `f = graphFun φ a` (`a : Fin m → A`)
jumps out of the value group of `A` at `b` (`f b ≠ 0` and `¬ HasValIn A (f b)`), then there
exists `d ∈ A` such that `¬ HasValIn A (b - d)`. -/
theorem exists_sub_not_hasValIn_of_val_jump_anStar {m : ℕ}
    (φ : (realExpansion anStarFamily).Formula (Fin m ⊕ Fin 2))
    {M : Type w} [LinearOrder M] [Field M] [IsStrictOrderedRing M]
    [(realExpansion anStarFamily).Structure M] [(realExpansion anStarFamily).OrderedStructure M]
    [RealExpansionField anStarFamily M] [M ⊨ realExpansionTheory anStarFamily]
    (A : (realExpansion anStarFamily).Substructure M) (a : Fin m → A)
    {b : M} (hbA : b ∉ A)
    (hfb0 : graphFun φ (fun i ↦ (a i : M)) b ≠ 0)
    (hfbNot : ¬ HasValIn (A : Set M) (graphFun φ (fun i ↦ (a i : M)) b)) :
    ∃ d ∈ A, ¬ HasValIn (A : Set M) (b - d) := by
  let aM : Fin m → M := fun i ↦ (a i : M)
  have huc : M ⊨ (realExpansionTheory anStarFamily).universalConsequences :=
    models_universalConsequences_of_realExpansionTheory
  have hstep_pos : ∃ φ₁ : L_anStar.Formula (Fin m ⊕ Fin 2),
      0 < graphFun φ₁ aM b ∧ ¬ HasValIn (A : Set M) (graphFun φ₁ aM b) := by
    rcases lt_or_gt_of_ne hfb0 with hneg | hpos
    · refine ⟨negGraphFormula φ, ?_, ?_⟩
      · rw [graphFun_negGraphFormula]; exact neg_pos.mpr hneg
      · rw [graphFun_negGraphFormula]
        intro ⟨c, hcA, hc0, hveq⟩
        exact hfbNot ⟨c, hcA, hc0, valEquiv_trans (valEquiv_symm (valEquiv_neg_left _)) hveq⟩
    · exact ⟨φ, hpos, hfbNot⟩
  obtain ⟨φ₁, hy1_pos, hy1_not⟩ := hstep_pos
  have hdf1_ex : ∃ df₁ : M, HasDerivAtM (graphFun φ₁ aM) df₁ b := by
    by_contra hnot
    exact hbA (finite_not_hasDerivAtM_graphFun φ₁ A a hnot)
  obtain ⟨df₁, hdf₁⟩ := hdf1_ex
  have hdf1_ne : df₁ ≠ 0 := by
    intro h0
    rw [h0] at hdf₁
    exact hy1_not ⟨graphFun φ₁ aM b, mem_substructure_of_hasDerivAtM_zero φ₁ A a hbA hdf₁,
      hy1_pos.ne', valEquiv_refl _⟩
  suffices hmain : ∀ (φ₂ : L_anStar.Formula (Fin m ⊕ Fin 2)) (b₂ df₂ : M),
      b₂ ∉ A → 0 < graphFun φ₂ aM b₂ → ¬ HasValIn (A : Set M) (graphFun φ₂ aM b₂) →
      HasDerivAtM (graphFun φ₂ aM) df₂ b₂ → 0 < df₂ →
      ∃ d₂ ∈ A, ¬ HasValIn (A : Set M) (b₂ - d₂) by
    rcases lt_or_gt_of_ne hdf1_ne with hneg | hpos
    · have hnbA : -b ∉ A := fun h ↦ hbA (by simpa using substructure_neg_mem A h)
      have hcomp_val : graphFun (compNegGraphFormula φ₁) aM (-b) = graphFun φ₁ aM b := by
        rw [graphFun_compNegGraphFormula, neg_neg]
      have hd_neg : HasDerivAtM (fun t ↦ -t) (-1) (-b) := by
        simpa only [neg_one_mul] using hasDerivAtM_neg (hasDerivAtM_id (-b))
      have hdf2 : HasDerivAtM (graphFun (compNegGraphFormula φ₁) aM) (-df₁) (-b) := by
        have hcomp := hasDerivAtM_comp (by rwa [neg_neg] : HasDerivAtM _ df₁ (-(-b))) hd_neg
        rw [mul_neg_one] at hcomp
        exact hasDerivAtM_congr_eventually
          ⟨1, zero_lt_one, fun t _ ↦ (graphFun_compNegGraphFormula φ₁ aM t).symm⟩ hcomp
      obtain ⟨d₂, hd₂A, hd₂Not⟩ := hmain (compNegGraphFormula φ₁) (-b) (-df₁) hnbA
        (by rwa [hcomp_val]) (by rwa [hcomp_val]) hdf2 (neg_pos.mpr hneg)
      refine ⟨-d₂, substructure_neg_mem A hd₂A, fun ⟨c, hcA, hc0, hveq⟩ ↦ ?_⟩
      refine hd₂Not ⟨c, hcA, hc0, valEquiv_trans ?_ hveq⟩
      have heq : -b - d₂ = -(b - -d₂) := by ring
      rw [heq]
      exact valEquiv_neg_left _
    · exact hmain φ₁ b df₁ hbA hy1_pos hy1_not hdf₁ hpos
  intro φ₂ b₂ df₂ hb₂A hy_pos hy_not hdf₂ hdf₂_pos
  let y : M := graphFun φ₂ aM b₂
  obtain ⟨lo, hi, u, v, huA, hvA, _, _, hkfx, hdk⟩ :=
    hasDerivAtM_localInv_graphFun φ₂ A a hb₂A hdf₂ hdf₂_pos
  let a2 : Fin (m + 2) → A := Fin.snoc (Fin.snoc a ⟨u, huA⟩) ⟨v, hvA⟩
  have ha2M : (fun i ↦ (a2 i : M)) = Fin.snoc (Fin.snoc aM u) v := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ Fin.lastCases ?_ (fun k ↦ ?_) j) i
    · simp [a2]
    · simp [a2]
    · simp [a2, aM]
  let φ_k : L_anStar.Formula (Fin (m + 2) ⊕ Fin 2) := localInvGraphFormula φ₂ lo hi
  rw [← ha2M] at hkfx hdk
  let k : M → M := graphFun φ_k (fun i ↦ (a2 i : M))
  have hk_y : k y = b₂ := hkfx
  let dk : M := df₂⁻¹
  have hdk_pos : 0 < dk := inv_pos.mpr hdf₂_pos
  have hydk_pos : 0 < y * dk := mul_pos hy_pos hdk_pos
  have hydk_not : ¬ HasValIn (A : Set M) (y * dk) := by
    intro hhas
    obtain ⟨a₀, ha₀A, ha₀0, ha₀_as⟩ :=
      (@hasValIn_iff_exists_valAsymp anStarFamily M _ _ _ _ _ _ huc A (y * dk)).mp hhas
    have ha₀_pos : 0 < a₀ := valAsymp_same_sign (valAsymp_symm ha₀_as) hydk_pos
    let a3 : Fin (m + 3) → A := Fin.snoc a2 ⟨a₀⁻¹, substructure_inv_mem anStarFamily_inv_mem A ha₀A⟩
    let a3M : Fin (m + 3) → M := fun i ↦ (a3 i : M)
    have ha3M : a3M = Fin.snoc (fun i ↦ (a2 i : M)) a₀⁻¹ := by
      ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [a3M, a3]
    let φ_c : L_anStar.Formula (Fin (m + 3) ⊕ Fin 2) := constMulGraphFormula φ_k
    have hkc_eq : ∀ t : M, graphFun φ_c a3M t = a₀⁻¹ * k t := fun t ↦ by
      rw [ha3M, graphFun_constMulGraphFormula]
    have hdkc : HasDerivAtM (graphFun φ_c a3M) (a₀⁻¹ * dk) y :=
      hasDerivAtM_congr_eventually ⟨1, zero_lt_one, fun t _ ↦ (hkc_eq t).symm⟩
        (hasDerivAtM_const_mul a₀⁻¹ hdk)
    obtain ⟨K, hK8, hnoC⟩ := transfer_schemaC_graphFun φ_c (M := M)
    have hK1 : 1 < K := by linarith
    let ψC : L_anStar.BoundedFormula (Fin (m + 3)) 1 :=
      (subst2 (hasDerivFormula φ_c) (anStarVar 0) (anStarVar 1) ⊓
        anStarLt (anStarDiv (anStarConst (1 / 2 : ℝ)) (anStarVar 0)) (anStarVar 1) ⊓
        anStarLt (anStarVar 1) (anStarDiv (anStarConst (3 / 2 : ℝ)) (anStarVar 0))).ex
    have hψC_iff : ∀ t : M, ψC.Realize a3M ![t] ↔
        ∃ d : M, HasDerivAtM (graphFun φ_c a3M) d t ∧
          dmmEmbed anStarFamily M (1 / 2 : ℝ) / t < d ∧
          d < dmmEmbed anStarFamily M (3 / 2 : ℝ) / t := fun t ↦ by
      simp only [ψC, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_subst2,
        realize_hasDerivFormula, realize_anStarLt, @realize_anStarDiv M _ _ _ _ _ _ huc,
        realize_anStarConst, realize_anStarVar, fin_snoc1_0, fin_snoc1_1, and_assoc]
    have h12 : dmmEmbed anStarFamily M (1 / 2 : ℝ) = (1 / 2 : M) := by
      have h := @realEmbed_ratCast anStarFamily M _ _ _ _ _ _ huc (1 / 2 : ℚ)
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h
    have h32 : dmmEmbed anStarFamily M (3 / 2 : ℝ) = (3 / 2 : M) := by
      have h := @realEmbed_ratCast anStarFamily M _ _ _ _ _ _ huc (3 / 2 : ℚ)
      simpa only [Rat.cast_div, Rat.cast_ofNat] using h
    have hyC : ψC.Realize a3M ![y] := by
      rw [hψC_iff]
      refine ⟨a₀⁻¹ * dk, hdkc, ?_⟩
      have hinf3 := ha₀_as.2.2 3 (by norm_num)
      rw [Nat.cast_ofNat] at hinf3
      have habs : |y * dk / a₀ - 1| < (1 / 2 : M) := by linarith
      rw [abs_lt] at habs
      have heq : y * dk / a₀ = y * (a₀⁻¹ * dk) := by ring
      rw [heq] at habs
      rw [h12, h32, div_lt_iff₀ hy_pos, lt_div_iff₀ hy_pos]
      exact ⟨by linarith, by linarith⟩
    obtain ⟨d₁, hd₁, _, _, hall⟩ := Ioo_subset_of_not_hasValIn_anStar ψC A a3 hy_pos hy_not hyC hK1
    exact hnoC ⟨a3M, d₁, hd₁, fun t h1 h2 ↦ (hψC_iff t).mp (hall t h1 h2)⟩
  let φ_g : L_anStar.Formula (Fin (m + 2) ⊕ Fin 2) := mulDerivGraphFormula φ_k
  have hgy : graphFun φ_g (fun i ↦ (a2 i : M)) y = y * dk :=
    graphFun_mulDerivGraphFormula_of_hasDerivAtM φ_k hdk
  obtain ⟨a₀, ha₀A, _, q, hq0, hasymp⟩ :=
    exists_valAsymp_rpowM_of_not_hasValIn_anStar φ_g A a2 hy_pos hy_not
      (by rw [hgy]; exact hydk_pos.ne') (by rw [hgy]; exact hydk_not)
  rw [hgy] at hasymp
  have ha₀_pos : 0 < a₀ := by
    have hmul := valAsymp_same_sign (valAsymp_symm hasymp) hydk_pos
    exact (mul_pos_iff_of_pos_right (rpowM_pos anStarFamily_root_mem hy_pos q)).mp hmul
  rcases lt_or_gt_of_ne hq0 with hq_neg | hq_pos
  · let φ_k' : L_anStar.Formula (Fin (m + 2) ⊕ Fin 2) :=
      negGraphFormula (compInvGraphFormula φ_k)
    have hk'_eq : ∀ t : M, graphFun φ_k' (fun i ↦ (a2 i : M)) t = -k t⁻¹ := fun t ↦ by
      rw [graphFun_negGraphFormula, @graphFun_compInvGraphFormula _ φ_k M _ _ _ _ _ _ huc]
    let y' : M := y⁻¹
    have hy'_pos : 0 < y' := inv_pos.mpr hy_pos
    have hy'_not : ¬ HasValIn (A : Set M) y' := by
      rintro ⟨c, hcA, hc0, hveq⟩
      have hinv := valEquiv_inv hy'_pos.ne' hc0 hveq
      rw [inv_inv] at hinv
      exact hy_not ⟨c⁻¹, substructure_inv_mem anStarFamily_inv_mem A hcA, inv_ne_zero hc0, hinv⟩
    have hd_inv : HasDerivAtM (fun t ↦ t⁻¹) (-1 / y' ^ 2) y' :=
      hasDerivAtM_inv (hasDerivAtM_id y') hy'_pos.ne'
    have hdk' : HasDerivAtM (graphFun φ_k' (fun i ↦ (a2 i : M))) (dk * y ^ 2) y' := by
      have hcomp := hasDerivAtM_comp (by simpa only [y', inv_inv] using hdk) hd_inv
      have hneg := hasDerivAtM_neg hcomp
      have heq_d : -(dk * (-1 / y' ^ 2)) = dk * y ^ 2 := by
        dsimp only [y']; field_simp [hy_pos.ne']
      rw [heq_d] at hneg
      exact hasDerivAtM_congr_eventually ⟨1, zero_lt_one, fun t _ ↦ (hk'_eq t).symm⟩ hneg
    have hasymp' : ValAsymp (y' * (dk * y ^ 2))
        (a₀ * rpowM anStarFamily anStarFamily_root_mem y' (-q)) := by
      have h1 : y' * (dk * y ^ 2) = y * dk := by dsimp only [y']; field_simp [hy_pos.ne']
      have h2 : rpowM anStarFamily anStarFamily_root_mem y' (-q) =
          rpowM anStarFamily anStarFamily_root_mem y q := by
        dsimp only [y']
        rw [rpowM_inv_base anStarFamily_root_mem hy_pos (-q),
          rpowM_neg anStarFamily_root_mem hy_pos q, inv_inv]
      rwa [h1, h2]
    obtain ⟨d', hd'A, hd'Not⟩ := exists_sub_not_hasValIn_of_pos_exp φ_k' A a2 hy'_pos hy'_not
      hdk' ha₀A ha₀_pos (neg_pos.mpr hq_neg) hasymp'
    rw [hk'_eq y', show y'⁻¹ = y from inv_inv y, hk_y] at hd'Not
    refine ⟨-d', substructure_neg_mem A hd'A, fun ⟨c, hcA, hc0, hveq⟩ ↦ ?_⟩
    refine hd'Not ⟨c, hcA, hc0, valEquiv_trans ?_ hveq⟩
    have heq : -b₂ - d' = -(b₂ - -d') := by ring
    rw [heq]
    exact valEquiv_neg_left _
  · obtain ⟨d₂, hd₂A, hd₂Not⟩ := exists_sub_not_hasValIn_of_pos_exp φ_k A a2 hy_pos hy_not
      hdk ha₀A ha₀_pos hq_pos hasymp
    change ¬ HasValIn (A : Set M) (k y - d₂) at hd₂Not
    rw [hk_y] at hd₂Not
    exact ⟨d₂, hd₂A, hd₂Not⟩

/-- **The Valuation Property for $\mathbb{R}_{\mathrm{an}}^*$**
(van den Dries–Macintyre–Marker 1994, §2):
for any ordered-field model `M ⊨ realExpansionTheory anStarFamily`, substructure `A ≤ M`,
`b : M`, and `y ∈ Substructure.closure L_anStar (↑A ∪ {b})` with `y ≠ 0` and `¬ HasValIn A y`,
there exist `d, c ∈ A` (`c ≠ 0`) and `q : ℚ` (`q ≠ 0`) such that `¬ HasValIn A (b - d)` and
`ValAsymp y (c * rpowM anStarFamily anStarFamily_root_mem |b - d| q)`. -/
theorem valuationProperty_anStar {M : Type w} [LinearOrder M] [Field M] [IsStrictOrderedRing M]
    [(realExpansion anStarFamily).Structure M] [(realExpansion anStarFamily).OrderedStructure M]
    [RealExpansionField anStarFamily M] [M ⊨ realExpansionTheory anStarFamily]
    (A : (realExpansion anStarFamily).Substructure M) {b y : M}
    (hy : y ∈ Substructure.closure (realExpansion anStarFamily) ((A : Set M) ∪ {b}))
    (hy0 : y ≠ 0) (hyNot : ¬ HasValIn (A : Set M) y) :
    ∃ d ∈ A, ∃ c ∈ A, c ≠ 0 ∧ ∃ q : ℚ, q ≠ 0 ∧
      ¬ HasValIn (A : Set M) (b - d) ∧
      ValAsymp y (c * rpowM anStarFamily anStarFamily_root_mem |b - d| q) := by
  have hbA : b ∉ A := by
    intro hb_in
    have hsub : Substructure.closure L_anStar ((A : Set M) ∪ {b}) ≤ A :=
      Substructure.closure_le.mpr (Set.union_subset (Set.Subset.refl _)
        (Set.singleton_subset_iff.mpr hb_in))
    exact hyNot ⟨y, hsub hy, hy0, valEquiv_refl y⟩
  obtain ⟨t, hty⟩ := Substructure.mem_closure_iff_exists_term.mp hy
  let s : Finset ↑((A : Set M) ∪ {b}) := @Term.varFinset _ _ (Classical.decEq _) t
  let n : ℕ := s.card
  let e : ↥s ≃ Fin n := s.equivFin
  let a : Fin n → A := fun i ↦
    @dite _ (((e.symm i).val : M) ∈ A) (Classical.propDecidable _)
      (fun h ↦ ⟨(e.symm i).val, h⟩) (fun _ ↦ ⟨0, substructure_zero_mem A⟩)
  let g : ↥s → Fin n ⊕ Fin 1 := fun z ↦
    @dite _ ((z.val : M) ∈ A) (Classical.propDecidable _)
      (fun _ ↦ Sum.inl (e z)) (fun _ ↦ Sum.inr 0)
  let τ : L_anStar.Term (Fin n ⊕ Fin 1) := @Term.restrictVar _ _ _ (Classical.decEq _) t g
  have hy_term : Term.realize (Sum.elim (fun i ↦ (a i : M)) ![b]) τ = y := by
    rw [← hty]
    exact @Term.realize_restrictVar _ _ _ _ _ (Classical.decEq _) t g
      (Sum.elim (fun i ↦ (a i : M)) ![b]) Subtype.val fun z ↦ by
        dsimp only [g]
        split_ifs with h
        · simp only [Sum.elim_inl, a, Equiv.symm_apply_apply, h, ↓reduceDIte]
        · rcases z.val.property with hA | hB
          · exact absurd hA h
          · exact (Set.mem_singleton_iff.mp hB).symm
  have hy_gf : graphFun (termGraphFormula τ) (fun i ↦ (a i : M)) b = y := by
    rw [graphFun_termGraphFormula, hy_term]
  obtain ⟨d, hdA, hdNot⟩ := exists_sub_not_hasValIn_of_val_jump_anStar (termGraphFormula τ) A a hbA
    (by rw [hy_gf]; exact hy0) (by rw [hy_gf]; exact hyNot)
  have hbd_ne : b - d ≠ 0 := fun h ↦ hbA (by
    have hbd : b = d := sub_eq_zero.mp h
    rwa [hbd])
  let s' : M := |b - d|
  have hs_pos : 0 < s' := abs_pos.mpr hbd_ne
  have hs_not : ¬ HasValIn (A : Set M) s' := fun ⟨c, hcA, hc0, hveq⟩ ↦
    hdNot ⟨c, hcA, hc0, valEquiv_trans (valEquiv_symm (valEquiv_abs_left (b - d))) hveq⟩
  let a' : Fin (n + 1) → A := Fin.snoc a ⟨d, hdA⟩
  let bTerm : L_anStar.Term (Fin (n + 1) ⊕ Fin 1) :=
    if 0 < b - d then anStarAdd (anStarFree (Fin.last n)) (anStarVar 0)
    else anStarSub (anStarFree (Fin.last n)) (anStarVar 0)
  let τ' : L_anStar.Term (Fin (n + 1) ⊕ Fin 1) :=
    τ.subst (Sum.elim (fun i ↦ anStarFree i.castSucc) ![bTerm])
  have hy_gf' : graphFun (termGraphFormula τ') (fun i ↦ (a' i : M)) s' = y := by
    rw [graphFun_termGraphFormula, ← hy_term, Term.realize_subst]
    congr 1
    ext (i | j)
    · simp [a', realize_anStarFree]
    · obtain rfl : j = 0 := Fin.eq_zero j
      simp only [Sum.elim_inr, Matrix.cons_val_zero, bTerm]
      split_ifs with hpos
      · simp only [realize_anStarAdd, realize_anStarFree, realize_anStarVar, a', Fin.snoc_last,
          Matrix.cons_val_zero, s', abs_of_pos hpos]
        ring
      · have hneg : b - d < 0 := lt_of_le_of_ne (not_lt.mp hpos) hbd_ne
        simp only [realize_anStarSub, realize_anStarFree, realize_anStarVar, a', Fin.snoc_last,
          Matrix.cons_val_zero, s', abs_of_neg hneg]
        ring
  obtain ⟨c, hcA, hc0, q, hq0, hasymp⟩ :=
    exists_valAsymp_rpowM_of_not_hasValIn_anStar (termGraphFormula τ') A a' hs_pos hs_not
      (by rw [hy_gf']; exact hy0) (by rw [hy_gf']; exact hyNot)
  rw [hy_gf'] at hasymp
  exact ⟨d, hdA, c, hcA, hc0, q, hq0, hdNot, hasymp⟩

end Real
