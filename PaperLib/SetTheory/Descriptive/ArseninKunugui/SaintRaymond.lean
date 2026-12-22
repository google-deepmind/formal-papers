module

public import PaperLib.SetTheory.Descriptive.ArseninKunugui.LinkedInseparability

import Mathlib.Data.Nat.Pairing
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Saint Raymond's Borel Compact-Section Decomposition Theorem

This module proves Saint Raymond's decomposition theorem (Saint Raymond 1976; Kechris 1995,
*Classical Descriptive Set Theory*, Theorem 35.45) for Borel subsets $E \subseteq X \times Y$ of a
product of a Polish Borel space $X$ and a compact Polish Borel space $Y$ whose vertical sections
$E_x = \{y \in Y \mid (x, y) \in E\}$ are $\sigma$-compact:

1. **Hurewicz metric tree diagonalization against $\sigma$-compactness**: if $S \subseteq Y$ in a
   metric space $Y$ admits finite-node witnesses $z : \mathrm{List}\,\mathbb{N} \to Y$ outside $S$
   and branch points $y : (\mathbb{N} \to \mathbb{N}) \to Y$ inside $S$ satisfying
   $\mathrm{dist}(y(\gamma), z(\gamma \upharpoonright n)) < 1 / (\gamma(n) + 1)$, then $S$ is not
   $\sigma$-compact (`Descriptive.not_isSigmaCompact_of_hurewicz_scheme`).
2. **Rectangular $\sigma$-covering from $\sigma$-compact vertical sections**: if $E \subseteq
   X \times Y$ is Borel measurable on Polish Borel spaces $X$ and $Y$ with $\sigma$-compact
   vertical sections, then `Descriptive.IsRectSigmaCovered E E` holds
   (`Descriptive.isRectSigmaCovered_of_isSigmaCompact_sections`), proved by contrapositive via an
   inductive Hurewicz–Saint-Raymond linked-inseparability tree construction.
3. **Saint Raymond decomposition and compact-codomain Arsenin–Kunugui**: consequently $E$ is a
   countable union $E = \bigcup_{n \in \mathbb{N}} C_n$ of Borel sets with compact vertical sections
   (`Descriptive.exists_borel_isCompact_section_iUnion`), and $E$ has a Borel first-coordinate
   projection and a Borel uniformization (`Descriptive.arsenin_kunugui_of_compactSpace`).

## Main declarations

- `Descriptive.not_isSigmaCompact_of_hurewicz_scheme`
- `Descriptive.isRectSigmaCovered_of_isSigmaCompact_sections`
- `Descriptive.exists_borel_isCompact_section_iUnion`
- `Descriptive.arsenin_kunugui_of_compactSpace`

## References

* Julius Lohmann, Bernhard Schmitzer, Benedikt Wirth, *Formulation of branched transport as
  geometry optimization*, arXiv:2109.07820 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Function MeasureTheory Metric Set TopologicalSpace Topology

namespace Descriptive

/-! ### Hurewicz metric tree diagonalization -/

/-- **Hurewicz metric tree diagonalization**: if `S ⊆ Y` in a metric space `Y` admits a family
`z : List ℕ → Y` outside `S` and a family `y : (ℕ → ℕ) → Y` inside `S` such that
`dist (y γ) (z (List.ofFn (fun i : Fin n ↦ γ i))) < 1 / ((γ n : ℝ) + 1)` for all `γ` and `n`, then
`S` is not $\sigma$-compact. -/
theorem not_isSigmaCompact_of_hurewicz_scheme {Y : Type*} [MetricSpace Y]
    {S : Set Y} {z : List ℕ → Y} {y : (ℕ → ℕ) → Y}
    (hz : ∀ w : List ℕ, z w ∉ S)
    (hy : ∀ γ : ℕ → ℕ, y γ ∈ S)
    (hdist : ∀ (γ : ℕ → ℕ) (n : ℕ),
      dist (y γ) (z (List.ofFn (fun i : Fin n ↦ γ i))) < 1 / ((γ n : ℝ) + 1)) :
    ¬ IsSigmaCompact S := by
  rintro ⟨K, hK, hU⟩
  have hex : ∀ (w : List ℕ) (n : ℕ), ∃ k : ℕ, ball (z w) (1 / ((k : ℝ) + 1)) ⊆ (K n)ᶜ := by
    intro w n
    have hzw : z w ∈ (K n)ᶜ := fun hmem ↦ hz w (hU ▸ mem_iUnion.mpr ⟨n, hmem⟩)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hK n).isClosed.isOpen_compl (z w) hzw
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    exact ⟨k, (ball_subset_ball hk.le).trans hball⟩
  choose step hstep using hex
  let wSeq : ℕ → List ℕ := fun n ↦ Nat.rec [] (fun m w ↦ w ++ [step w m]) n
  let γ : ℕ → ℕ := fun n ↦ step (wSeq n) n
  have hwSeq : ∀ n : ℕ, wSeq n = List.ofFn (fun i : Fin n ↦ γ i) := by
    intro n
    induction n with
    | zero => simp [wSeq]
    | succ n ih =>
      rw [List.ofFn_succ', List.concat_eq_append]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [← ih]
  obtain ⟨n, hn⟩ := mem_iUnion.mp (hU.symm ▸ hy γ)
  have hmem_ball : y γ ∈ ball (z (wSeq n)) (1 / ((γ n : ℝ) + 1)) := by
    rw [mem_ball, hwSeq n]
    exact hdist γ n
  exact hstep (wSeq n) n hmem_ball hn

/-! ### Auxiliary tree encoding and stagewise linked-inseparability helpers -/

private def encodeList (u : List ℕ) : ℕ :=
  u.foldl (fun acc k ↦ Nat.pair acc k + 1) 0

private lemma encodeList_nil : encodeList [] = 0 := rfl

private lemma encodeList_append_singleton (u : List ℕ) (k : ℕ) :
    encodeList (u ++ [k]) = Nat.pair (encodeList u) k + 1 := by
  simp [encodeList]

private lemma foldl_pair_ge (u : List ℕ) (init : ℕ) :
    u.length + init ≤ u.foldl (fun acc k ↦ Nat.pair acc k + 1) init := by
  induction u generalizing init with
  | nil => simp
  | cons k u ih =>
    simp only [List.length_cons, List.foldl_cons]
    have h1 : u.length + (init + 1) ≤ u.length + (Nat.pair init k + 1) :=
      Nat.add_le_add_left (Nat.succ_le_succ (Nat.left_le_pair init k)) u.length
    have h2 : u.length + 1 + init = u.length + (init + 1) := by omega
    rw [h2]
    exact h1.trans (ih (Nat.pair init k + 1))

private lemma length_le_encodeList (u : List ℕ) : u.length ≤ encodeList u := by
  simpa [encodeList] using foldl_pair_ge u 0

private noncomputable def stageRad (s : ℕ) : ℝ :=
  1 / (8 * ((s : ℝ) + 1))

private lemma stageRad_pos (s : ℕ) : 0 < stageRad s := by
  unfold stageRad
  positivity

private lemma two_mul_stageRad_lt_one_div {k s : ℕ} (hks : k ≤ s) :
    2 * stageRad s < 1 / ((k : ℝ) + 1) := by
  have hks' : (k : ℝ) + 1 ≤ (s : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hks 1
  have hlt : (k : ℝ) + 1 < 4 * ((s : ℝ) + 1) := by linarith
  have heq : 2 * stageRad s = 1 / (4 * ((s : ℝ) + 1)) := by
    unfold stageRad
    field_simp
    ring
  rw [heq]
  exact one_div_lt_one_div_of_lt (by positivity) hlt

private lemma eq_of_dist_lt_four_mul_stageRad {X : Type*} [MetricSpace X] {x₁ x₂ : X}
    (N : ℕ) (h : ∀ s : ℕ, N ≤ s → dist x₁ x₂ < 4 * stageRad s) : x₁ = x₂ := by
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt (mul_pos two_pos hε)
  let s : ℕ := N + t
  have hNs : N ≤ s := Nat.le_add_right N t
  have hts : (t : ℝ) + 1 ≤ (s : ℝ) + 1 := by
    exact_mod_cast Nat.add_le_add_right (Nat.le_add_left t N) 1
  have hrad_le : 4 * stageRad s ≤ (1 / ((t : ℝ) + 1)) / 2 := by
    have heq1 : 4 * stageRad s = 1 / (2 * ((s : ℝ) + 1)) := by
      unfold stageRad
      field_simp
      ring
    have heq2 : (1 / ((t : ℝ) + 1)) / 2 = 1 / (2 * ((t : ℝ) + 1)) := by
      field_simp
    rw [heq1, heq2]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hlt : 4 * stageRad s < ε := by linarith
  exact ((h s hNs).trans hlt).le

private lemma exists_baire_continuous_range {Z : Type*} [TopologicalSpace Z] [PolishSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] {A : Set Z} (hA : MeasurableSet A) (hne : A.Nonempty) :
    ∃ f : (ℕ → ℕ) → Z, Continuous f ∧ Set.range f = A := by
  obtain ⟨β, tβ, hpβ, f₀, hf₀, hrange⟩ :=
    MeasureTheory.analyticSet_iff_exists_polishSpace_range.mp hA.analyticSet
  obtain ⟨p, hp⟩ := hne
  obtain ⟨b, _⟩ := hrange ▸ hp
  have : Nonempty β := ⟨b⟩
  obtain ⟨g₀, hg₀, hsurj⟩ := @PolishSpace.exists_nat_nat_continuous_surjective β tβ hpβ ‹_›
  refine ⟨f₀ ∘ g₀, hf₀.comp hg₀, ?_⟩
  rw [hsurj.range_comp, hrange]

private lemma refine_all_baireCyl_right
    {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [PseudoMetricSpace Y]
    [Nonempty X] [Nonempty Y]
    {E : Set (X × Y)} {V : ℕ → Set Y}
    {r q : ℕ} {M : Fin r → Set (X × Y)} {P : Fin q → Set (X × Y)}
    {g : (ℕ → ℕ) → X × Y} (hg : Continuous g)
    (w₀ : Fin q → List ℕ)
    (h : IsLinkedInseparable E V M P (fun l ↦ g '' baireCyl (w₀ l)))
    (L : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (w' : Fin q → List ℕ) (xN : Fin q → X) (zN : Fin q → Y),
      (∀ l : Fin q, w₀ l <+: w' l) ∧
        (∀ l : Fin q, L < (w' l).length) ∧
        (∀ l : Fin q, g '' baireCyl (w' l) ⊆ ball (xN l) ε ×ˢ ball (zN l) ε) ∧
        IsLinkedInseparable E V M P (fun l ↦ g '' baireCyl (w' l)) := by
  classical
  obtain ⟨x_def⟩ := ‹Nonempty X›
  obtain ⟨z_def⟩ := ‹Nonempty Y›
  have haux : ∀ k : ℕ, k ≤ q →
      ∃ (w' : Fin q → List ℕ) (xN : Fin q → X) (zN : Fin q → Y),
        (∀ l : Fin q, l.val < k →
          w₀ l <+: w' l ∧ L < (w' l).length ∧
            g '' baireCyl (w' l) ⊆ ball (xN l) ε ×ˢ ball (zN l) ε) ∧
          (∀ l : Fin q, ¬ l.val < k → w' l = w₀ l) ∧
          IsLinkedInseparable E V M P (fun l ↦ g '' baireCyl (w' l)) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨w₀, fun _ ↦ x_def, fun _ ↦ z_def, ?_, fun _ _ ↦ rfl, h⟩
      intro l hl
      exact absurd hl (Nat.not_lt_zero l.val)
    | succ k ih =>
      have hk_lt : k < q := hk
      obtain ⟨wk, xNk, zNk, hdone, htodo, hinsep⟩ := ih (Nat.le_of_succ_le hk)
      let l₀ : Fin q := ⟨k, hk_lt⟩
      have hwk_eq : wk l₀ = w₀ l₀ := htodo l₀ (Nat.lt_irrefl k)
      obtain ⟨w_new, x_new, z_new, hpref, hlen, hsub, hinsep'⟩ :=
        hinsep.refine_baireCyl_right l₀ hg (rfl : g '' baireCyl (wk l₀) = g '' baireCyl (wk l₀))
          L hε
      let wNext : Fin q → List ℕ := Function.update wk l₀ w_new
      let xNext : Fin q → X := Function.update xNk l₀ x_new
      let zNext : Fin q → Y := Function.update zNk l₀ z_new
      have hfun_eq : (fun l ↦ g '' baireCyl (wNext l)) =
          Function.update (fun l ↦ g '' baireCyl (wk l)) l₀ (g '' baireCyl w_new) := by
        ext l p
        by_cases hl : l = l₀
        · subst hl
          simp [wNext]
        · simp [wNext, hl]
      refine ⟨wNext, xNext, zNext, ?_, ?_, hfun_eq ▸ hinsep'⟩
      · intro l hl
        by_cases hll₀ : l = l₀
        · subst hll₀
          simp only [wNext, xNext, zNext, Function.update_self]
          exact ⟨hwk_eq ▸ hpref, hlen, hsub⟩
        · have hl_lt : l.val < k := by
            have hne : l.val ≠ k := fun heq ↦ hll₀ (Fin.ext heq)
            omega
          simp only [wNext, xNext, zNext, Function.update_of_ne hll₀]
          exact hdone l hl_lt
      · intro l hl
        have hll₀ : l ≠ l₀ := by
          intro heq
          subst heq
          exact hl (Nat.lt_succ_self k)
        have hl_not : ¬ l.val < k := fun hlt ↦ hl (Nat.lt_succ_of_lt hlt)
        simp only [wNext, Function.update_of_ne hll₀]
        exact htodo l hl_not
  obtain ⟨w', xN, zN, hdone, _, hinsep⟩ := haux q le_rfl
  exact ⟨w', xN, zN, fun l ↦ (hdone l l.isLt).1, fun l ↦ (hdone l l.isLt).2.1,
    fun l ↦ (hdone l l.isLt).2.2, hinsep⟩

private abbrev StageTuple (X Y : Type*) (s : ℕ) :=
  (Fin (s + 1) → List ℕ) × (Fin (s + 1) → X) ×
    (Fin (s + 1) → List ℕ) × (Fin (s + 1) → X) × (Fin (s + 1) → Y)

private def IsStageValid {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [PseudoMetricSpace Y] (E : Set (X × Y)) (V : ℕ → Set Y)
    (f g : (ℕ → ℕ) → X × Y) (s : ℕ) (st : StageTuple X Y s) : Prop :=
  IsLinkedInseparable E V (fun i ↦ f '' baireCyl (st.1 i))
      (fun i ↦ f '' baireCyl (st.1 i)) (fun l ↦ g '' baireCyl (st.2.2.1 l)) ∧
    (∀ i : Fin (s + 1),
      i.val < (st.1 i).length ∧
        f '' baireCyl (st.1 i) ⊆ ball (st.2.1 i) (stageRad i.val) ×ˢ Set.univ) ∧
    (∀ l : Fin (s + 1),
      s < (st.2.2.1 l).length ∧
        g '' baireCyl (st.2.2.1 l) ⊆
          ball (st.2.2.2.1 l) (stageRad s) ×ˢ ball (st.2.2.2.2 l) (stageRad s))

private def IsStageStep {X Y : Type*} [PseudoMetricSpace Y]
    (f : (ℕ → ℕ) → X × Y) (s : ℕ) (st : StageTuple X Y s) (st' : StageTuple X Y (s + 1)) : Prop :=
  let l₀ : Fin (s + 1) := ⟨(Nat.unpair s).1, Nat.lt_succ_of_le (Nat.unpair_left_le s)⟩
  (∀ i : Fin (s + 1), st'.1 i.castSucc = st.1 i ∧ st'.2.1 i.castSucc = st.2.1 i) ∧
    (∀ l : Fin (s + 1), st.2.2.1 l <+: st'.2.2.1 l.castSucc) ∧
    st.1 l₀ <+: st'.1 (Fin.last (s + 1)) ∧
    baireCyl (st'.1 (Fin.last (s + 1))) ⊆
      f ⁻¹' (Set.univ ×ˢ ball (st.2.2.2.2 l₀) (stageRad s))

private lemma exists_stage_zero
    {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [PseudoMetricSpace Y]
    [Nonempty X] [Nonempty Y]
    {E : Set (X × Y)} {V : ℕ → Set Y} (hbasis : IsTopologicalBasis (Set.range V))
    (hnot : ¬ IsRectSigmaCovered E E)
    {f g : (ℕ → ℕ) → X × Y} (hf : Continuous f) (hg : Continuous g)
    (hrange_f : Set.range f = E) (hrange_g : Set.range g = Eᶜ) :
    ∃ st₀ : StageTuple X Y 0, IsStageValid E V f g 0 st₀ := by
  classical
  have h0 : IsLinkedInseparable E V ![E] ![] ![] :=
    isLinkedInseparable_singleton_of_not_isRectSigmaCovered V hnot
  have hM0 : (![E] : Fin 1 → Set (X × Y)) 0 = f '' (baireCyl [] ∩ Set.univ) := by
    rw [Matrix.cons_val_zero, baireCyl_nil, inter_univ, image_univ, hrange_f]
  obtain ⟨u₀, xM₀, yM₀, _, hlen_u₀, _, hsub_u₀, h1⟩ :=
    h0.refine_baireCyl_left 0 hf isOpen_univ hM0 0 (stageRad_pos 0)
  let uInit : Fin 1 → List ℕ := fun _ ↦ u₀
  let xMInit : Fin 1 → X := fun _ ↦ xM₀
  have hM1_eq : Function.update (![E] : Fin 1 → Set (X × Y)) 0 (f '' baireCyl u₀) =
      fun i : Fin 1 ↦ f '' baireCyl (uInit i) := by
    ext i p
    rw [Fin.eq_zero i, Function.update_self]
  rw [hM1_eq] at h1
  have h2 := h1.spawn_compl hbasis 0
  have hP2_eq : Fin.snoc (![] : Fin 0 → Set (X × Y)) (f '' baireCyl (uInit 0)) =
      fun i : Fin 1 ↦ f '' baireCyl (uInit i) := by
    ext i p
    refine Fin.lastCases ?_ (fun i₀ ↦ i₀.elim0) i
    simp [uInit]
  have hN2_eq : Fin.snoc (![] : Fin 0 → Set (X × Y)) Eᶜ =
      fun l : Fin 1 ↦ g '' baireCyl ((fun _ : Fin 1 ↦ ([] : List ℕ)) l) := by
    ext l p
    refine Fin.lastCases ?_ (fun i₀ ↦ i₀.elim0) l
    simp [baireCyl_nil, hrange_g]
  rw [hP2_eq, hN2_eq] at h2
  obtain ⟨w₀, xN₀, zN₀, _, hlen_w₀, hsub_w₀, h3⟩ :=
    refine_all_baireCyl_right hg (fun _ : Fin 1 ↦ []) h2 0 (stageRad_pos 0)
  refine ⟨(uInit, xMInit, w₀, xN₀, zN₀), h3, ?_, fun l ↦ ⟨hlen_w₀ l, hsub_w₀ l⟩⟩
  intro i
  rw [Fin.eq_zero i]
  exact ⟨hlen_u₀, hsub_u₀.trans (prod_mono_right (subset_univ _))⟩

private lemma exists_stage_succ
    {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [PseudoMetricSpace Y]
    [Nonempty X] [Nonempty Y]
    {E : Set (X × Y)} {V : ℕ → Set Y} (hbasis : IsTopologicalBasis (Set.range V))
    {f g : (ℕ → ℕ) → X × Y} (hf : Continuous f) (hg : Continuous g)
    (hrange_g : Set.range g = Eᶜ) (s : ℕ) (st : StageTuple X Y s)
    (hst : IsStageValid E V f g s st) :
    ∃ st' : StageTuple X Y (s + 1), IsStageValid E V f g (s + 1) st' ∧ IsStageStep f s st st' := by
  classical
  obtain ⟨u, xM, w, xN, zN⟩ := st
  obtain ⟨hinsep, hu_valid, hw_valid⟩ := hst
  let l₀ : Fin (s + 1) := ⟨(Nat.unpair s).1, Nat.lt_succ_of_le (Nat.unpair_left_le s)⟩
  let U : Set Y := ball (zN l₀) (stageRad s)
  have hN_sub : g '' baireCyl (w l₀) ⊆ Set.univ ×ˢ U :=
    (hw_valid l₀).2.trans (prod_mono_left (subset_univ _))
  have h1 := hinsep.spawn_open_inter hbasis l₀ isOpen_ball hN_sub
  let M₁ : Fin (s + 2) → Set (X × Y) :=
    Fin.snoc (fun i ↦ f '' baireCyl (u i)) ((f '' baireCyl (u l₀)) ∩ (Set.univ ×ˢ U))
  let W : Set (ℕ → ℕ) := f ⁻¹' (Set.univ ×ˢ U)
  have hW_open : IsOpen W := (isOpen_univ.prod isOpen_ball).preimage hf
  have hM_last : M₁ (Fin.last (s + 1)) = f '' (baireCyl (u l₀) ∩ W) := by
    simp only [M₁, Fin.snoc_last, W]
    exact (image_inter_preimage f (baireCyl (u l₀)) (Set.univ ×ˢ U)).symm
  obtain ⟨u_new, xM_new, yM_new, hpref_u, hlen_u, hsub_W, hsub_ball, h2⟩ :=
    h1.refine_baireCyl_left (Fin.last (s + 1)) hf hW_open hM_last (s + 1) (stageRad_pos (s + 1))
  let u' : Fin (s + 2) → List ℕ := Fin.snoc u u_new
  let xM' : Fin (s + 2) → X := Fin.snoc xM xM_new
  have hM2_eq : Function.update M₁ (Fin.last (s + 1)) (f '' baireCyl u_new) =
      fun i : Fin (s + 2) ↦ f '' baireCyl (u' i) := by
    ext i p
    refine Fin.lastCases ?_ ?_ i
    · simp [u']
    · intro i₀
      rw [Function.update_of_ne (Fin.castSucc_lt_last i₀).ne]
      simp [M₁, u']
  rw [hM2_eq] at h2
  have h3 := h2.spawn_compl hbasis (Fin.last (s + 1))
  have hP3_eq : Fin.snoc (fun i ↦ f '' baireCyl (u i))
      (f '' baireCyl (u' (Fin.last (s + 1)))) =
      fun i : Fin (s + 2) ↦ f '' baireCyl (u' i) := by
    ext i p
    refine Fin.lastCases ?_ ?_ i
    · simp [u']
    · intro i₀
      simp [u']
  let wInit : Fin (s + 2) → List ℕ := Fin.snoc w []
  have hN3_eq : Fin.snoc (fun l ↦ g '' baireCyl (w l)) Eᶜ =
      fun l : Fin (s + 2) ↦ g '' baireCyl (wInit l) := by
    ext l p
    refine Fin.lastCases ?_ ?_ l
    · simp [wInit, baireCyl_nil, hrange_g]
    · intro i₀
      simp [wInit]
  rw [hP3_eq, hN3_eq] at h3
  obtain ⟨w', xN', zN', hpref_w, hlen_w, hsub_w, h4⟩ :=
    refine_all_baireCyl_right hg wInit h3 (s + 1) (stageRad_pos (s + 1))
  refine ⟨(u', xM', w', xN', zN'), ⟨h4, ?_, fun l ↦ ⟨hlen_w l, hsub_w l⟩⟩, ?_⟩
  · intro i
    refine Fin.lastCases ?_ ?_ i
    · simp only [u', xM', Fin.val_last, Fin.snoc_last]
      exact ⟨hlen_u, hsub_ball.trans (prod_mono_right (subset_univ _))⟩
    · intro i₀
      simp only [u', xM', Fin.val_castSucc, Fin.snoc_castSucc]
      exact hu_valid i₀
  · refine ⟨fun i ↦ ?_, fun l ↦ ?_, ?_, ?_⟩
    · simp [u', xM']
    · have hp := hpref_w l.castSucc
      simpa [wInit] using hp
    · simpa [u'] using hpref_u
    · simpa [u', W, U] using hsub_W

/-! ### Saint Raymond's rectangular $\sigma$-covering and compact-section decomposition -/

/-- **Saint Raymond's Rectangular $\sigma$-Covering Theorem**: if `X` and `Y` are Polish Borel
spaces and `E ⊆ X × Y` is Borel measurable with $\sigma$-compact vertical sections
`{y : Y | (x, y) ∈ E}` for all `x : X`, then `IsRectSigmaCovered E E` holds. -/
theorem isRectSigmaCovered_of_isSigmaCompact_sections
    {X Y : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {E : Set (X × Y)} (hE : MeasurableSet E)
    (hsec : ∀ x : X, IsSigmaCompact {y : Y | (x, y) ∈ E}) :
    IsRectSigmaCovered E E := by
  classical
  by_contra hnot
  have hE_ne : E.Nonempty := by
    rw [← ne_empty_iff_nonempty]
    rintro rfl
    exact hnot ⟨fun _ ↦ ∅, fun _ ↦ isRectClosedInter_empty, fun _ ↦ Subset.rfl, empty_subset _⟩
  have hEc_ne : Eᶜ.Nonempty := by
    rw [← ne_empty_iff_nonempty]
    intro hEc
    have hE_univ : E = Set.univ := compl_empty_iff.mp hEc
    subst hE_univ
    exact hnot ⟨fun _ ↦ Set.univ, fun _ ↦ isRectClosedInter_univ, fun _ ↦ Subset.rfl,
      fun _ _ ↦ mem_iUnion.mpr ⟨0, trivial⟩⟩
  have : Nonempty X := ⟨hE_ne.some.1⟩
  have : Nonempty Y := ⟨hE_ne.some.2⟩
  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable X
  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable Y
  obtain ⟨f, hf, hrange_f⟩ := exists_baire_continuous_range hE hE_ne
  obtain ⟨g, hg, hrange_g⟩ := exists_baire_continuous_range hE.compl hEc_ne
  obtain ⟨b, hb_cnt, _, hb_basis⟩ := TopologicalSpace.exists_countable_basis Y
  have hb_ne : b.Nonempty := by
    rw [← ne_empty_iff_nonempty]
    rintro rfl
    have huniv : (Set.univ : Set Y) = ∅ := by simpa using hb_basis.sUnion_eq.symm
    exact univ_nonempty.ne_empty huniv
  obtain ⟨V, rfl⟩ := hb_cnt.exists_eq_range hb_ne
  let zeroEx := exists_stage_zero hb_basis hnot hf hg hrange_f hrange_g
  let stepEx := fun (s : ℕ) (st : StageTuple X Y s) (hst : IsStageValid E V f g s st) ↦
    exists_stage_succ hb_basis hf hg hrange_g s st hst
  let seq : (s : ℕ) → { st : StageTuple X Y s // IsStageValid E V f g s st } :=
    Nat.rec ⟨zeroEx.choose, zeroEx.choose_spec⟩ fun s ih ↦
      ⟨(stepEx s ih.val ih.property).choose, (stepEx s ih.val ih.property).choose_spec.1⟩
  have hvalid : ∀ s : ℕ, IsStageValid E V f g s (seq s).val := fun s ↦ (seq s).property
  have hstep : ∀ s : ℕ, IsStageStep f s (seq s).val (seq (s + 1)).val :=
    fun s ↦ (stepEx s (seq s).val (seq s).property).choose_spec.2
  let uAt : (s : ℕ) → Fin (s + 1) → List ℕ := fun s ↦ (seq s).val.1
  let xMAt : (s : ℕ) → Fin (s + 1) → X := fun s ↦ (seq s).val.2.1
  let wAt : (s : ℕ) → Fin (s + 1) → List ℕ := fun s ↦ (seq s).val.2.2.1
  let xNAt : (s : ℕ) → Fin (s + 1) → X := fun s ↦ (seq s).val.2.2.2.1
  let zNAt : (s : ℕ) → Fin (s + 1) → Y := fun s ↦ (seq s).val.2.2.2.2
  have hcommon : ∀ s : ℕ, ∃ x : X,
      (∀ i : Fin (s + 1), x ∈ ball (xMAt s i) (stageRad i.val)) ∧
        (∀ l : Fin (s + 1), x ∈ ball (xNAt s l) (stageRad s)) := by
    intro s
    obtain ⟨hinsep, hu_v, hw_v⟩ := hvalid s
    have hne := hinsep.nonempty_iInter_of_subset_prod
      (fun _ ↦ isOpen_ball.measurableSet)
      (fun _ ↦ isOpen_ball.measurableSet)
      (fun i ↦ (hu_v i).2)
      (fun l ↦ (hw_v l).2.trans (prod_mono_right (subset_univ _)))
    obtain ⟨x, hxD, hxB⟩ := hne
    exact ⟨x, fun i ↦ mem_iInter.mp hxD i, fun l ↦ mem_iInter.mp hxB l⟩
  have hdist_NN : ∀ (s : ℕ) (l₁ l₂ : Fin (s + 1)),
      dist (xNAt s l₁) (xNAt s l₂) < 2 * stageRad s := by
    intro s l₁ l₂
    obtain ⟨x, _, hxB⟩ := hcommon s
    have h1 : dist (xNAt s l₁) x < stageRad s := by
      rw [dist_comm]
      exact mem_ball.mp (hxB l₁)
    have h2 : dist x (xNAt s l₂) < stageRad s := mem_ball.mp (hxB l₂)
    linarith [dist_triangle (xNAt s l₁) x (xNAt s l₂)]
  have hdist_MN : ∀ s : ℕ,
      dist (xMAt s (Fin.last s)) (xNAt s ⟨0, Nat.zero_lt_succ s⟩) < 2 * stageRad s := by
    intro s
    obtain ⟨x, hxD, hxB⟩ := hcommon s
    have h1 : dist (xMAt s (Fin.last s)) x < stageRad s := by
      rw [dist_comm]
      simpa using mem_ball.mp (hxD (Fin.last s))
    have h2 : dist x (xNAt s ⟨0, Nat.zero_lt_succ s⟩) < stageRad s :=
      mem_ball.mp (hxB ⟨0, Nat.zero_lt_succ s⟩)
    linarith [dist_triangle (xMAt s (Fin.last s)) x (xNAt s ⟨0, Nat.zero_lt_succ s⟩)]
  have hu_freeze : ∀ (m s : ℕ) (hms : m ≤ s),
      uAt s ⟨m, Nat.lt_succ_of_le hms⟩ = uAt m (Fin.last m) := by
    intro m s hms
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hms
    induction t with
    | zero => rfl
    | succ t ih =>
      have hcast : (⟨m, Nat.lt_succ_of_le (Nat.le_add_right m (t + 1))⟩ : Fin (m + (t + 1) + 1)) =
          (⟨m, Nat.lt_succ_of_le (Nat.le_add_right m t)⟩ : Fin (m + t + 1)).castSucc := rfl
      rw [hcast]
      have hst_eq : uAt (m + (t + 1))
          (⟨m, Nat.lt_succ_of_le (Nat.le_add_right m t)⟩ : Fin (m + t + 1)).castSucc =
          uAt (m + t) ⟨m, Nat.lt_succ_of_le (Nat.le_add_right m t)⟩ :=
        ((hstep (m + t)).1 ⟨m, Nat.lt_succ_of_le (Nat.le_add_right m t)⟩).1
      rw [hst_eq]
      exact ih (Nat.le_add_right m t)
  have hw_chain : ∀ m : ℕ, ∃ β : ℕ → ℕ, ∀ (s : ℕ) (hms : m ≤ s),
      β ∈ baireCyl (wAt s ⟨m, Nat.lt_succ_of_le hms⟩) := by
    intro m
    have hpref : ∀ t : ℕ,
        wAt (m + t) ⟨m, Nat.lt_succ_of_le (Nat.le_add_right m t)⟩ <+:
          wAt (m + (t + 1)) ⟨m, Nat.lt_succ_of_le (Nat.le_add_right m (t + 1))⟩ := by
      intro t
      exact (hstep (m + t)).2.1 ⟨m, Nat.lt_succ_of_le (Nat.le_add_right m t)⟩
    have hlen : ∀ t : ℕ,
        t ≤ (wAt (m + t) ⟨m, Nat.lt_succ_of_le (Nat.le_add_right m t)⟩).length := by
      intro t
      have hgt : m + t < (wAt (m + t) ⟨m, Nat.lt_succ_of_le (Nat.le_add_right m t)⟩).length :=
        ((hvalid (m + t)).2.2 ⟨m, Nat.lt_succ_of_le (Nat.le_add_right m t)⟩).1
      exact (Nat.le_add_left t m).trans hgt.le
    obtain ⟨β, hβ⟩ := exists_mem_iInter_baireCyl hpref hlen
    refine ⟨β, fun s hms ↦ ?_⟩
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hms
    exact hβ t
  choose β hβ using hw_chain
  let xStar : X := (g (β 0)).1
  have hg_fst : ∀ m : ℕ, (g (β m)).1 = xStar := by
    intro m
    refine eq_of_dist_lt_four_mul_stageRad m fun s hms ↦ ?_
    have hm_mem := ((hvalid s).2.2 ⟨m, Nat.lt_succ_of_le hms⟩).2
      ⟨β m, hβ m s hms, rfl⟩
    have h0_mem := ((hvalid s).2.2 ⟨0, Nat.zero_lt_succ s⟩).2
      ⟨β 0, hβ 0 s (Nat.zero_le s), rfl⟩
    have hd1 : dist (g (β m)).1 (xNAt s ⟨m, Nat.lt_succ_of_le hms⟩) < stageRad s :=
      mem_ball.mp hm_mem.1
    have hd2 : dist (xNAt s ⟨m, Nat.lt_succ_of_le hms⟩)
        (xNAt s ⟨0, Nat.zero_lt_succ s⟩) < 2 * stageRad s :=
      hdist_NN s ⟨m, Nat.lt_succ_of_le hms⟩ ⟨0, Nat.zero_lt_succ s⟩
    have hd3 : dist (xNAt s ⟨0, Nat.zero_lt_succ s⟩) xStar < stageRad s := by
      rw [dist_comm]
      exact mem_ball.mp h0_mem.1
    linarith [dist_triangle (g (β m)).1 (xNAt s ⟨m, Nat.lt_succ_of_le hms⟩) xStar,
      dist_triangle (xNAt s ⟨m, Nat.lt_succ_of_le hms⟩) (xNAt s ⟨0, Nat.zero_lt_succ s⟩) xStar]
  let z : List ℕ → Y := fun v ↦ (g (β (encodeList v))).2
  have hz_not_mem : ∀ v : List ℕ, z v ∉ {y : Y | (xStar, y) ∈ E} := by
    intro v hv
    have hvE : (xStar, z v) ∈ E := hv
    have hpair : (xStar, z v) = g (β (encodeList v)) :=
      Prod.ext (hg_fst (encodeList v)).symm rfl
    have hmem_Ec : g (β (encodeList v)) ∈ Eᶜ := hrange_g ▸ mem_range_self (β (encodeList v))
    rw [hpair] at hvE
    exact hmem_Ec hvE
  let uPool : ℕ → List ℕ := fun m ↦ uAt m (Fin.last m)
  let pref : (ℕ → ℕ) → ℕ → List ℕ := fun γ n ↦ List.ofFn (fun i : Fin n ↦ γ i)
  have hpref_succ : ∀ (γ : ℕ → ℕ) (n : ℕ), pref γ (n + 1) = pref γ n ++ [γ n] := by
    intro γ n
    simp only [pref]
    rw [List.ofFn_succ', List.concat_eq_append]
    rfl
  have huPool_chain : ∀ γ : ℕ → ℕ, ∃ α : ℕ → ℕ, ∀ n : ℕ,
      α ∈ baireCyl (uPool (encodeList (pref γ n))) := by
    intro γ
    have hpref_u : ∀ n : ℕ,
        uPool (encodeList (pref γ n)) <+: uPool (encodeList (pref γ (n + 1))) := by
      intro n
      let m : ℕ := encodeList (pref γ n)
      let s : ℕ := Nat.pair m (γ n)
      have hm_le_s : m ≤ s := Nat.left_le_pair m (γ n)
      have henc_succ : encodeList (pref γ (n + 1)) = s + 1 := by
        rw [hpref_succ, encodeList_append_singleton]
      have hunpair : (Nat.unpair s).1 = m := by
        simp [s]
      have hl₀_eq : (⟨(Nat.unpair s).1, Nat.lt_succ_of_le (Nat.unpair_left_le s)⟩ : Fin (s + 1)) =
          ⟨m, Nat.lt_succ_of_le hm_le_s⟩ := Fin.ext hunpair
      have hstep_pref : uAt s ⟨(Nat.unpair s).1, Nat.lt_succ_of_le (Nat.unpair_left_le s)⟩ <+:
          uPool (s + 1) := (hstep s).2.2.1
      rw [hl₀_eq, hu_freeze m s hm_le_s] at hstep_pref
      rw [henc_succ]
      exact hstep_pref
    have hlen_u : ∀ n : ℕ, n ≤ (uPool (encodeList (pref γ n))).length := by
      intro n
      have hn_le_m : n ≤ encodeList (pref γ n) := by
        have hlen_pref : (pref γ n).length = n := List.length_ofFn
        simpa [hlen_pref] using length_le_encodeList (pref γ n)
      have hm_lt : encodeList (pref γ n) < (uPool (encodeList (pref γ n))).length :=
        ((hvalid (encodeList (pref γ n))).2.1 (Fin.last (encodeList (pref γ n)))).1
      exact hn_le_m.trans hm_lt.le
    exact exists_mem_iInter_baireCyl hpref_u hlen_u
  choose α hα using huPool_chain
  have hf_fst : ∀ γ : ℕ → ℕ, (f (α γ)).1 = xStar := by
    intro γ
    refine eq_of_dist_lt_four_mul_stageRad 0 fun s _ ↦ ?_
    let m : ℕ := encodeList (pref γ s)
    have hs_le_m : s ≤ m := by
      have hlen_pref : (pref γ s).length = s := List.length_ofFn
      simpa [m, hlen_pref] using length_le_encodeList (pref γ s)
    have hrad_le : stageRad m ≤ stageRad s := by
      unfold stageRad
      have hsm : (s : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hs_le_m 1
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have hf_mem := ((hvalid m).2.1 (Fin.last m)).2 ⟨α γ, hα γ s, rfl⟩
    have hd1 : dist (f (α γ)).1 (xMAt m (Fin.last m)) < stageRad m := by
      simpa using mem_ball.mp hf_mem.1
    have hd2 : dist (xMAt m (Fin.last m)) (xNAt m ⟨0, Nat.zero_lt_succ m⟩) < 2 * stageRad m :=
      hdist_MN m
    have h0_mem := ((hvalid m).2.2 ⟨0, Nat.zero_lt_succ m⟩).2
      ⟨β 0, hβ 0 m (Nat.zero_le m), rfl⟩
    have hd3 : dist (xNAt m ⟨0, Nat.zero_lt_succ m⟩) xStar < stageRad m := by
      rw [dist_comm]
      exact mem_ball.mp h0_mem.1
    linarith [dist_triangle (f (α γ)).1 (xMAt m (Fin.last m)) xStar,
      dist_triangle (xMAt m (Fin.last m)) (xNAt m ⟨0, Nat.zero_lt_succ m⟩) xStar]
  let y : (ℕ → ℕ) → Y := fun γ ↦ (f (α γ)).2
  have hy_mem : ∀ γ : ℕ → ℕ, y γ ∈ {y₀ : Y | (xStar, y₀) ∈ E} := by
    intro γ
    change (xStar, y γ) ∈ E
    have hpair : (xStar, y γ) = f (α γ) := Prod.ext (hf_fst γ).symm rfl
    rw [hpair]
    exact hrange_f ▸ mem_range_self (α γ)
  have hyz_dist : ∀ (γ : ℕ → ℕ) (n : ℕ),
      dist (y γ) (z (pref γ n)) < 1 / ((γ n : ℝ) + 1) := by
    intro γ n
    let m : ℕ := encodeList (pref γ n)
    let s : ℕ := Nat.pair m (γ n)
    have hm_le_s : m ≤ s := Nat.left_le_pair m (γ n)
    have hk_le_s : γ n ≤ s := Nat.right_le_pair m (γ n)
    have henc_succ : encodeList (pref γ (n + 1)) = s + 1 := by
      rw [hpref_succ, encodeList_append_singleton]
    have hunpair : (Nat.unpair s).1 = m := by
      simp [s]
    have hl₀_eq : (⟨(Nat.unpair s).1, Nat.lt_succ_of_le (Nat.unpair_left_le s)⟩ : Fin (s + 1)) =
        ⟨m, Nat.lt_succ_of_le hm_le_s⟩ := Fin.ext hunpair
    have hα_mem : α γ ∈ baireCyl (uAt (s + 1) (Fin.last (s + 1))) := by
      simpa [uPool, henc_succ] using hα γ (n + 1)
    have hf_sub := (hstep s).2.2.2 hα_mem
    rw [hl₀_eq] at hf_sub
    have hd1 : dist (y γ) (zNAt s ⟨m, Nat.lt_succ_of_le hm_le_s⟩) < stageRad s :=
      mem_ball.mp hf_sub.2
    have hg_mem := ((hvalid s).2.2 ⟨m, Nat.lt_succ_of_le hm_le_s⟩).2
      ⟨β m, hβ m s hm_le_s, rfl⟩
    have hd2 : dist (zNAt s ⟨m, Nat.lt_succ_of_le hm_le_s⟩) (z (pref γ n)) < stageRad s := by
      rw [dist_comm]
      exact mem_ball.mp hg_mem.2
    have hd_sum : dist (y γ) (z (pref γ n)) < 2 * stageRad s := by
      linarith [dist_triangle (y γ) (zNAt s ⟨m, Nat.lt_succ_of_le hm_le_s⟩) (z (pref γ n))]
    exact hd_sum.trans (two_mul_stageRad_lt_one_div hk_le_s)
  exact not_isSigmaCompact_of_hurewicz_scheme hz_not_mem hy_mem hyz_dist (hsec xStar)

/-- **Saint Raymond's Borel Compact-Section Decomposition Theorem** (Saint Raymond 1976; Kechris
1995, *Classical Descriptive Set Theory*, Theorem 35.45): if `X` is a Polish Borel space, `Y` is a
compact Polish Borel space, and `E ⊆ X × Y` is Borel measurable with $\sigma$-compact vertical
sections, then `E` can be expressed as a countable union `E = ⋃ n : ℕ, C n` of Borel measurable
sets `C n` whose vertical sections `{y : Y | (x, y) ∈ C n}` are compact for all `n` and `x`. -/
theorem exists_borel_isCompact_section_iUnion
    {X Y : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {E : Set (X × Y)} (hE : MeasurableSet E)
    (hsec : ∀ x : X, IsSigmaCompact {y : Y | (x, y) ∈ E}) :
    ∃ C : ℕ → Set (X × Y),
      (∀ n : ℕ, MeasurableSet (C n)) ∧
        (∀ (n : ℕ) (x : X), IsCompact {y : Y | (x, y) ∈ C n}) ∧
        E = ⋃ n : ℕ, C n := by
  obtain ⟨C, hC_rect, hC_sub, hE_sub⟩ :=
    isRectSigmaCovered_iff.mp (isRectSigmaCovered_of_isSigmaCompact_sections hE hsec)
  exact ⟨C, fun n ↦ (hC_rect n).measurableSet, fun n x ↦ (hC_rect n).isCompact_verticalSection x,
    Subset.antisymm hE_sub (iUnion_subset hC_sub)⟩

/-- **Compact-Codomain Arsenin–Kunugui Uniformization Theorem**: if `X` is a Polish Borel space,
`Y` is a compact Polish Borel space, and `E ⊆ X × Y` is Borel measurable with $\sigma$-compact
vertical sections, then `Prod.fst '' E` is Borel measurable in `X` and `E` admits a Borel
measurable uniformization `S ⊆ E`. -/
theorem arsenin_kunugui_of_compactSpace
    {X Y : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {E : Set (X × Y)} (hE : MeasurableSet E)
    (hsec : ∀ x : X, IsSigmaCompact {y : Y | (x, y) ∈ E}) :
    MeasurableSet (Prod.fst '' E) ∧
      ∃ S : Set (X × Y), MeasurableSet S ∧ IsUniformization S E := by
  obtain ⟨C, hC_rect, hC_sub, hE_sub⟩ :=
    isRectSigmaCovered_iff.mp (isRectSigmaCovered_of_isSigmaCompact_sections hE hsec)
  have hE_eq : E = ⋃ n : ℕ, C n := Subset.antisymm hE_sub (iUnion_subset hC_sub)
  rw [hE_eq]
  exact exists_borel_uniformization_iUnion
    (fun n ↦ (hC_rect n).exists_borel_uniformization.1)
    (fun n ↦ (hC_rect n).exists_borel_uniformization.2)

end Descriptive
