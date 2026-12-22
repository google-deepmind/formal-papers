module

public import PaperLib.Combinatorics.ExtremalGraphTheory.GeneralizedTuran
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

import PaperLib.Combinatorics.ExtremalGraphTheory.EdgeCriticalStability
import PaperLib.Combinatorics.ExtremalGraphTheory.ErdosStone
import PaperLib.Combinatorics.ExtremalGraphTheory.TuranStability
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.Positivity
import TauCeti.Combinatorics.SimpleGraph.Counting

/-!
# Turán-Good Graphs, Erdős–Stone–Simonovits Asymptotics, and Dense Extension Counts

This module develops foundational extremal graph theory around Turán-goodness, asymptotic
Turán bounds, Füredi's sharp stability theorem, and partial injective homomorphism extensions
in dense graphs on canonical `Mathlib` `SimpleGraph` carriers:

1. **Turán-good graphs (`SimpleGraph.IsTuranGood`)**: `H` is `F`-Turán-good when `F` has finite
   positive chromatic number `k + 1` and `ex(n, H, F) = N(H, T_{n,k})` for all large `n`,
   with isomorphism invariance and concrete positive (`K₂` is `K_{r+1}`-Turán-good for `r ≥ 1`)
   and negative (`K_{1,4}` is not `K₃`-Turán-good) witnesses.
2. **Erdős–Stone–Simonovits theorem**: quadratic error form `ex(n, K₂, H) - e(T_{n,k-1}) = o(n²)`
   and edge-density limit for all finite `H` with `χ(H) = k ≥ 2`, together with the multiplicative
   form `ex(n, K₂, H) - e(T_{n,k-1}) = o(e(T_{n,k-1}))` for `k ≥ 3`.
3. **Füredi's sharp Turán stability theorem**: every `n`-vertex `K_{r+1}`-free finite simple
   graph `G` admits an `r`-colorable (and maximally `r`-partite) spanning subgraph `G₀ ≤ G` with
   `e(G) - e(G₀) ≤ e(T_{n,r}) - e(G)`.
4. **$\delta$-dense graphs and partial injective homomorphism extension**:
   `SimpleGraph.IsDeltaDense` with monotonicity, the Turán graph `(2 / r)`-density lemma, and the
   quantitative lower bound extending any partial injective homomorphism `H[X] →g G` to `H →g G`.

## Main declarations

* `SimpleGraph.IsTuranGood`, `SimpleGraph.isTuranGood_def`, `SimpleGraph.isTuranGood_iff`,
  `SimpleGraph.isTuranGood_iff_of_chromaticNumber_eq`, `SimpleGraph.isTuranGood_congr`,
  `SimpleGraph.isTuranGood_top_fin_two_top`,
  `SimpleGraph.not_isTuranGood_completeBipartiteGraph_one_four_top_fin_three`.
* `SimpleGraph.erdos_stone_simonovits_isLittleO_sq`,
  `SimpleGraph.tendsto_generalizedExtremalNumber_top_fin_two_div_sq`,
  `SimpleGraph.erdos_stone_simonovits`.
* `SimpleGraph.exists_colorable_subgraph_furedi`,
  `SimpleGraph.exists_maximal_colorable_subgraph_furedi`.
* `SimpleGraph.IsDeltaDense`, `SimpleGraph.isDeltaDense_def`, `SimpleGraph.isDeltaDense_iff`,
  `SimpleGraph.IsDeltaDense.mono_adj`, `SimpleGraph.IsDeltaDense.mono_delta`,
  `SimpleGraph.isDeltaDense_turanGraph`, `SimpleGraph.card_copy_extend_of_isDeltaDense`,
  `SimpleGraph.mul_pow_le_labelledCopyCount_of_isDeltaDense`.

## References

* Natasha Morrison, JD Nir, Sergey Norin, Paweł Rzążewski, Alexandra Wesolek, *Every graph is
  eventually Turán-good*, arXiv:2208.08499 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset
open scoped Topology Asymptotics

namespace SimpleGraph

/-! ### 1. Turán-Good Graphs and Witness Constructions -/

section TuranGood

/-- A simple graph `H` is **$F$-Turán-good** if `F` has finite positive chromatic number `k + 1`
and for all sufficiently large `n`, `generalizedExtremalNumber n H F` equals the number of
unlabelled copies of `H` in `turanGraph n k`. -/
@[expose] def IsTuranGood {W U : Type*} (H : SimpleGraph W) (F : SimpleGraph U) : Prop :=
  ∃ k : ℕ, F.chromaticNumber = (k + 1 : ℕ) ∧
    ∀ᶠ n in atTop, generalizedExtremalNumber n H F = (turanGraph n k).copyCount H

/-- Definitional unfolding of `SimpleGraph.IsTuranGood`. -/
theorem isTuranGood_def {W U : Type*} (H : SimpleGraph W) (F : SimpleGraph U) :
    H.IsTuranGood F =
      (∃ k : ℕ, F.chromaticNumber = (k + 1 : ℕ) ∧
        ∀ᶠ n in atTop, generalizedExtremalNumber n H F = (turanGraph n k).copyCount H) := rfl

/-- Characterization of `SimpleGraph.IsTuranGood`. -/
@[simp, grind =]
theorem isTuranGood_iff {W U : Type*} (H : SimpleGraph W) (F : SimpleGraph U) :
    H.IsTuranGood F ↔
      ∃ k : ℕ, F.chromaticNumber = (k + 1 : ℕ) ∧
        ∀ᶠ n in atTop, generalizedExtremalNumber n H F = (turanGraph n k).copyCount H := Iff.rfl

/-- When `F` has chromatic number `k + 1`, `H` is `F`-Turán-good if and only if
`ex(n, H, F) = N(H, T_{n, k})` eventually. -/
theorem isTuranGood_iff_of_chromaticNumber_eq {W U : Type*} {H : SimpleGraph W}
    {F : SimpleGraph U} {k : ℕ} (hχ : F.chromaticNumber = (k + 1 : ℕ)) :
    H.IsTuranGood F ↔
      ∀ᶠ n in atTop, generalizedExtremalNumber n H F = (turanGraph n k).copyCount H := by
  refine ⟨fun ⟨k', hk', hev⟩ ↦ ?_, fun hev ↦ ⟨k, hχ, hev⟩⟩
  have hk_eq : k' = k := by
    have hnat : ((k' + 1 : ℕ) : ℕ∞) = ((k + 1 : ℕ) : ℕ∞) := hk'.symm.trans hχ
    exact Nat.succ.inj (Nat.cast_injective hnat)
  exact hk_eq ▸ hev

/-- Turán-goodness is invariant under graph isomorphisms of both the target and forbidden
graphs. -/
theorem isTuranGood_congr {W₁ W₂ U₁ U₂ : Type*}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} {F₁ : SimpleGraph U₁} {F₂ : SimpleGraph U₂}
    (eH : H₁ ≃g H₂) (eF : F₁ ≃g F₂) :
    H₁.IsTuranGood F₁ ↔ H₂.IsTuranGood F₂ := by
  simp only [isTuranGood_iff, chromaticNumber_congr eF]
  refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
  exact eventually_congr (Eventually.of_forall fun n ↦ by
    rw [generalizedExtremalNumber_iso_congr eH eF, copyCount_iso_congr .refl eH])

/-- Positive witness: for every `r ≥ 1`, the single edge `K₂` is `K_{r+1}`-Turán-good. -/
theorem isTuranGood_top_fin_two_top {r : ℕ} (hr : 1 ≤ r) :
    (⊤ : SimpleGraph (Fin 2)).IsTuranGood (⊤ : SimpleGraph (Fin (r + 1))) := by
  have : Nontrivial (Fin (r + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hχ : (⊤ : SimpleGraph (Fin (r + 1))).chromaticNumber = (r + 1 : ℕ) := by
    rw [chromaticNumber_top, Fintype.card_fin]
  rw [isTuranGood_iff_of_chromaticNumber_eq hχ]
  refine Eventually.of_forall fun n ↦ ?_
  rw [generalizedExtremalNumber_top_fin_two_eq_extremalNumber, extremalNumber_top,
    Fintype.card_fin, Nat.add_sub_cancel, copyCount_top_fin_two]

private lemma degree_turanGraph_two_le (n : ℕ) (v : Fin n) :
    (turanGraph n 2).degree v ≤ (n + 1) / 2 := by
  classical
  let samePar : Finset (Fin n) := Finset.univ.filter fun w : Fin n ↦ w.val % 2 = v.val % 2
  have hdisj : Disjoint ((turanGraph n 2).neighborFinset v) samePar := by
    rw [Finset.disjoint_left]
    intro w hw hmem
    rw [mem_neighborFinset, turanGraph_adj] at hw
    rw [Finset.mem_filter] at hmem
    exact hw hmem.2.symm
  have hle_n : ((turanGraph n 2).neighborFinset v).card + samePar.card ≤ n := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have hsame_ge : n / 2 ≤ samePar.card := by
    have hinj : Function.Injective (fun j : Fin (n / 2) ↦
        (⟨2 * j.val + v.val % 2, by omega⟩ : Fin n)) := fun j₁ j₂ h ↦ by
      ext; have := congrArg Fin.val h; dsimp at this; omega
    calc n / 2 = (Finset.univ : Finset (Fin (n / 2))).card := (Fintype.card_fin (n / 2)).symm
      _ ≤ samePar.card := by
        refine Finset.card_le_card_of_injOn
          (fun j ↦ ⟨2 * j.val + v.val % 2, by omega⟩) ?_ (fun _ _ _ _ h ↦ hinj h)
        intro j _
        simp only [samePar, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        have hv2 : v.val % 2 < 2 := Nat.mod_lt _ (by omega)
        rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hv2]
  rw [← card_neighborFinset_eq_degree]
  omega

private lemma labelledCopyCount_turanGraph_two_starFour_le (n : ℕ) :
    (turanGraph n 2).labelledCopyCount (completeBipartiteGraph (Fin 1) (Fin 4)) ≤
      n * ((n + 1) / 2) ^ 4 := by
  classical
  let K14 := completeBipartiteGraph (Fin 1) (Fin 4)
  let T := turanGraph n 2
  rw [← card_injective_hom_eq_labelledCopyCount]
  let π : {φ : K14 →g T // Function.Injective φ} → Fin n := fun φ ↦ φ.val (.inl 0)
  have hfib : Nat.card {φ : K14 →g T // Function.Injective φ} =
      ∑ v : Fin n, Nat.card {φ : {φ : K14 →g T // Function.Injective φ} // π φ = v} := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv π), Nat.card_sigma]
  rw [hfib]
  have hterm : ∀ v : Fin n,
      Nat.card {φ : {φ : K14 →g T // Function.Injective φ} // π φ = v} ≤
        ((n + 1) / 2) ^ 4 := fun v ↦ by
    let toF : {φ : {φ : K14 →g T // Function.Injective φ} // π φ = v} →
        (Fin 4 → T.neighborSet v) := fun φ j ↦
      ⟨φ.val.val (.inr j), by
        rw [mem_neighborSet]
        have hadj : T.Adj (φ.val.val (.inl 0)) (φ.val.val (.inr j)) :=
            φ.val.val.map_adj (by simp [K14])
        exact (congrArg (fun w ↦ T.Adj w (φ.val.val (.inr j))) φ.property).mp hadj⟩
    have htoF_inj : Function.Injective toF := fun φ₁ φ₂ hEq ↦ by
      have h0 : φ₁.val.val (.inl 0) = φ₂.val.val (.inl 0) := φ₁.property.trans φ₂.property.symm
      apply Subtype.ext; apply Subtype.ext; ext x
      rcases x with i | j
      · fin_cases i; exact congrArg Fin.val h0
      · exact congrArg (fun g ↦ (g j).val.val) hEq
    calc Nat.card {φ : {φ : K14 →g T // Function.Injective φ} // π φ = v}
        ≤ Nat.card (Fin 4 → T.neighborSet v) := Nat.card_le_card_of_injective toF htoF_inj
      _ = (T.degree v) ^ 4 := by
        rw [Nat.card_fun, Nat.card_eq_fintype_card, card_neighborSet_eq_degree,
          Nat.card_eq_fintype_card, Fintype.card_fin]
      _ ≤ ((n + 1) / 2) ^ 4 := Nat.pow_le_pow_left (degree_turanGraph_two_le n v) 4
  calc ∑ v : Fin n, Nat.card {φ : {φ : K14 →g T // Function.Injective φ} // π φ = v}
      ≤ ∑ _v : Fin n, ((n + 1) / 2) ^ 4 := Finset.sum_le_sum fun v _ ↦ hterm v
    _ = n * ((n + 1) / 2) ^ 4 := by simp

private lemma mul_descFactorial_le_labelledCopyCount_starFour (a b : ℕ) :
    a * b.descFactorial 4 ≤
      (completeBipartiteGraph (Fin a) (Fin b)).labelledCopyCount
        (completeBipartiteGraph (Fin 1) (Fin 4)) := by
  classical
  let K14 := completeBipartiteGraph (Fin 1) (Fin 4)
  let G := completeBipartiteGraph (Fin a) (Fin b)
  rw [← card_injective_hom_eq_labelledCopyCount]
  let mkHom : Fin a × (Fin 4 ↪ Fin b) → {φ : K14 →g G // Function.Injective φ} := fun ⟨x, e⟩ ↦
    ⟨{ toFun := Sum.elim (fun _ ↦ .inl x) (fun j ↦ .inr (e j))
       map_rel' := by
         rintro (i | j) (i' | j') h
         · exact absurd h (by simp [K14])
         · simp [G]
         · simp [G]
         · exact absurd h (by simp [K14]) }, by
       rintro (i | j) (i' | j') h
       · fin_cases i; fin_cases i'; rfl
       · exact absurd h (by simp)
       · exact absurd h (by simp)
       · exact congrArg Sum.inr (e.injective (Sum.inr.inj h))⟩
  have hmk_inj : Function.Injective mkHom := fun ⟨x₁, e₁⟩ ⟨x₂, e₂⟩ hEq ↦ by
    have hx : x₁ = x₂ := Sum.inl.inj (congrArg (fun φ ↦ φ.val (.inl 0)) hEq)
    have he : e₁ = e₂ := by
      ext j
      have hj : (mkHom (x₁, e₁)).val (.inr j) = (mkHom (x₂, e₂)).val (.inr j) :=
        congrArg (fun φ ↦ φ.val (.inr j)) hEq
      exact congrArg Fin.val (Sum.inr.inj hj)
    exact Prod.ext hx he
  calc a * b.descFactorial 4
      = Nat.card (Fin a × (Fin 4 ↪ Fin b)) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_embedding_eq]
        simp only [Fintype.card_fin]
    _ ≤ Nat.card {φ : K14 →g G // Function.Injective φ} :=
        Nat.card_le_card_of_injective mkHom hmk_inj

/-- Negative witness: the star `K_{1,4}` (`completeBipartiteGraph (Fin 1) (Fin 4)`) is not
`K₃`-Turán-good. -/
theorem not_isTuranGood_completeBipartiteGraph_one_four_top_fin_three :
    ¬ (completeBipartiteGraph (Fin 1) (Fin 4)).IsTuranGood (⊤ : SimpleGraph (Fin 3)) := by
  have hχ : (⊤ : SimpleGraph (Fin 3)).chromaticNumber = (2 + 1 : ℕ) := by
    rw [chromaticNumber_top, Fintype.card_fin]
  rw [isTuranGood_iff_of_chromaticNumber_eq hχ]
  intro hev
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  let n : ℕ := max N 1000
  have hnN : N ≤ n := le_max_left N 1000
  have hn1000 : 1000 ≤ n := le_max_right N 1000
  let a : ℕ := n / 5
  let b : ℕ := n - a
  let G := completeBipartiteGraph (Fin a) (Fin b)
  have hcardG : Fintype.card (Fin a ⊕ Fin b) = n := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  have hG_free : (⊤ : SimpleGraph (Fin 3)).Free G := by
    have hcf : G.CliqueFree (Fintype.card (Fin 3)) :=
      (IsBipartite.completeBipartiteGraph (Fin a) (Fin b)).cliqueFree (by decide)
    exact cliqueFree_card_iff_free_top.mp hcf
  have hG_le : G.copyCount (completeBipartiteGraph (Fin 1) (Fin 4)) ≤
      generalizedExtremalNumber n (completeBipartiteGraph (Fin 1) (Fin 4))
        (⊤ : SimpleGraph (Fin 3)) :=
    copyCount_le_generalizedExtremalNumber hcardG hG_free
  have hT_lt_G_lab :
      (turanGraph n 2).labelledCopyCount (completeBipartiteGraph (Fin 1) (Fin 4)) <
        G.labelledCopyCount (completeBipartiteGraph (Fin 1) (Fin 4)) := by
    have h1 := labelledCopyCount_turanGraph_two_starFour_le n
    have h2 := mul_descFactorial_le_labelledCopyCount_starFour a b
    have hb_desc : (b - 3) ^ 4 ≤ b.descFactorial 4 := by
      calc (b - 3) ^ 4 = (b - 3) * (b - 3) * (b - 3) * (b - 3) := by ring
        _ ≤ b * (b - 1) * (b - 2) * (b - 3) := by gcongr <;> omega
        _ = b.descFactorial 4 := by
          simp [Nat.descFactorial_succ, Nat.descFactorial_zero]; ring
    have hreal : (n : ℝ) * (((n + 1) / 2 : ℕ) : ℝ) ^ 4 < (a : ℝ) * ((b - 3 : ℕ) : ℝ) ^ 4 := by
      have hn_r : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1000
      have ha_r : (0.199 : ℝ) * (n : ℝ) ≤ (a : ℝ) := by
        have hnat : n < 5 * a + 5 := by dsimp [a]; omega
        have : (n : ℝ) < 5 * (a : ℝ) + 5 := by exact_mod_cast hnat
        linarith
      have hb_r : (0.796 : ℝ) * (n : ℝ) ≤ ((b - 3 : ℕ) : ℝ) := by
        have hnat : 4 * n ≤ 5 * (b - 3) + 19 := by dsimp [b, a]; omega
        have : 4 * (n : ℝ) ≤ 5 * ((b - 3 : ℕ) : ℝ) + 19 := by exact_mod_cast hnat
        linarith
      have hhalf_r : (((n + 1) / 2 : ℕ) : ℝ) ≤ (0.501 : ℝ) * (n : ℝ) := by
        have hnat : 2 * ((n + 1) / 2) ≤ n + 1 := Nat.mul_div_le (n + 1) 2
        have : 2 * (((n + 1) / 2 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hnat
        linarith
      have hpow_lhs : (n : ℝ) * (((n + 1) / 2 : ℕ) : ℝ) ^ 4 ≤
          (n : ℝ) * ((0.501 : ℝ) * (n : ℝ)) ^ 4 := by gcongr
      have hpow_rhs : (0.199 : ℝ) * (n : ℝ) * ((0.796 : ℝ) * (n : ℝ)) ^ 4 ≤
          (a : ℝ) * ((b - 3 : ℕ) : ℝ) ^ 4 := by
        have ha_nonneg : 0 ≤ (0.199 : ℝ) * (n : ℝ) := by positivity
        have hb_nonneg : 0 ≤ (0.796 : ℝ) * (n : ℝ) := by positivity
        gcongr
      have hn5 : 0 < (n : ℝ) ^ 5 := pow_pos (by linarith) 5
      have hgap : (n : ℝ) * ((0.501 : ℝ) * (n : ℝ)) ^ 4 <
          (0.199 : ℝ) * (n : ℝ) * ((0.796 : ℝ) * (n : ℝ)) ^ 4 := by
        have h1 : (n : ℝ) * ((0.501 : ℝ) * (n : ℝ)) ^ 4 = (0.501 : ℝ) ^ 4 * (n : ℝ) ^ 5 := by ring
        have h2 : (0.199 : ℝ) * (n : ℝ) * ((0.796 : ℝ) * (n : ℝ)) ^ 4 =
            ((0.199 : ℝ) * (0.796 : ℝ) ^ 4) * (n : ℝ) ^ 5 := by ring
        rw [h1, h2]
        exact mul_lt_mul_of_pos_right (by norm_num) hn5
      linarith
    have hnat_strict : n * ((n + 1) / 2) ^ 4 < a * (b - 3) ^ 4 := by exact_mod_cast hreal
    have h3 : a * (b - 3) ^ 4 ≤ a * b.descFactorial 4 := Nat.mul_le_mul_left a hb_desc
    have h2' : a * b.descFactorial 4 ≤
        G.labelledCopyCount (completeBipartiteGraph (Fin 1) (Fin 4)) := h2
    omega
  have hlab_T := labelledCopyCount_eq_card_iso_mul_copyCount (turanGraph n 2)
    (completeBipartiteGraph (Fin 1) (Fin 4))
  have hlab_G := labelledCopyCount_eq_card_iso_mul_copyCount G
    (completeBipartiteGraph (Fin 1) (Fin 4))
  rw [hlab_T, hlab_G] at hT_lt_G_lab
  have hcopy_lt : (turanGraph n 2).copyCount (completeBipartiteGraph (Fin 1) (Fin 4)) <
      G.copyCount (completeBipartiteGraph (Fin 1) (Fin 4)) :=
    Nat.lt_of_mul_lt_mul_left hT_lt_G_lab
  have heq_n := hN n hnN
  omega

end TuranGood

/-! ### 2. The Erdős–Stone–Simonovits Asymptotic Theorem -/

section ErdosStoneSimonovits

/-- **Erdős–Stone–Simonovits theorem (quadratic error form).** For every finite simple graph `H`
with `H.chromaticNumber = k` (`2 ≤ k`),
`ex(n, K₂, H) - e(T_{n, k - 1}) = o(n²)` as `n → ∞`. -/
theorem erdos_stone_simonovits_isLittleO_sq {W : Type*} [Finite W]
    (H : SimpleGraph W) {k : ℕ} (hk : 2 ≤ k) (hχ : H.chromaticNumber = (k : ℕ)) :
    (fun n : ℕ ↦ (generalizedExtremalNumber n (⊤ : SimpleGraph (Fin 2)) H : ℝ) -
        ((turanGraph n (k - 1)).edgeFinset.card : ℝ)) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  classical
  have := Fintype.ofFinite W
  obtain ⟨CH⟩ := chromaticNumber_le_iff_colorable.mp hχ.le
  let N : ℕ := max 1 (Fintype.card W)
  have hH_in_K : H ⊑ completeEquipartiteGraph k N :=
    isContained_completeEquipartiteGraph_of_colorable CH N
      fun c ↦ (Fintype.card_subtype_le _).trans (le_max_right 1 _)
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨n₀, hn₀⟩ := erdos_stone hk N hε
  filter_upwards [eventually_ge_atTop n₀] with n hn
  have hfree_T : H.Free (turanGraph n (k - 1)) := by
    refine free_turanGraph_of_chromaticNumber_eq (by omega) ?_ n
    rw [hχ]; congr 1; omega
  have hlb : ((turanGraph n (k - 1)).edgeFinset.card : ℝ) ≤
      (generalizedExtremalNumber n (⊤ : SimpleGraph (Fin 2)) H : ℝ) := by
    rw [generalizedExtremalNumber_top_fin_two_eq_extremalNumber]
    exact_mod_cast (by
      simpa only [Fintype.card_fin] using card_edgeFinset_le_extremalNumber hfree_T)
  have hub : (generalizedExtremalNumber n (⊤ : SimpleGraph (Fin 2)) H : ℝ) ≤
      ((turanGraph n (k - 1)).edgeFinset.card : ℝ) + ε * (n : ℝ) ^ 2 := by
    rw [generalizedExtremalNumber_top_fin_two_eq_extremalNumber, ← Fintype.card_fin n,
      extremalNumber_le_iff_of_nonneg _ (by positivity)]
    intro G _ hG_free
    by_contra! hgt
    have hK_in_G := hn₀ G (by simpa only [Fintype.card_fin] using hn)
      (by simpa only [Fintype.card_fin] using hgt.le)
    exact hG_free (hH_in_K.trans hK_in_G)
  rw [Real.norm_of_nonneg (sub_nonneg.mpr hlb), Real.norm_of_nonneg (sq_nonneg _)]
  linarith

/-- **Erdős–Stone–Simonovits theorem (edge-density limit).** For every finite simple graph `H`
with `H.chromaticNumber = k` (`2 ≤ k`),
`ex(n, K₂, H) / n² → (1 - 1 / (k - 1)) / 2` as `n → ∞`. -/
theorem tendsto_generalizedExtremalNumber_top_fin_two_div_sq {W : Type*} [Finite W]
    (H : SimpleGraph W) {k : ℕ} (hk : 2 ≤ k) (hχ : H.chromaticNumber = (k : ℕ)) :
    Tendsto
      (fun n : ℕ ↦ (generalizedExtremalNumber n (⊤ : SimpleGraph (Fin 2)) H : ℝ) / (n : ℝ) ^ 2)
      atTop (𝓝 ((1 - 1 / ((k - 1 : ℕ) : ℝ)) / 2)) := by
  have ht := (erdos_stone_simonovits_isLittleO_sq H hk hχ).tendsto_div_nhds_zero
  have hturan : Tendsto
      (fun n : ℕ ↦ ((turanGraph n (k - 1)).edgeFinset.card : ℝ) / (n : ℝ) ^ 2)
      atTop (𝓝 ((1 - 1 / ((k - 1 : ℕ) : ℝ)) / 2)) := by
    have hlim_c : Tendsto (fun n : ℕ ↦ ((k - 1 : ℕ) : ℝ) / 8 / (n : ℝ) ^ 2) atTop (𝓝 0) :=
      ((tendsto_const_div_atTop_nhds_zero_nat (((k - 1 : ℕ) : ℝ) / 8)).comp
        (tendsto_pow_atTop (by omega : 2 ≠ 0))).congr (fun n ↦ by simp)
    have hconst : Tendsto
        (fun n : ℕ ↦ (1 - 1 / ((k - 1 : ℕ) : ℝ)) / 2 - ((k - 1 : ℕ) : ℝ) / 8 / (n : ℝ) ^ 2)
        atTop (𝓝 ((1 - 1 / ((k - 1 : ℕ) : ℝ)) / 2)) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hlim_c
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hconst tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
      have hlo := sub_le_card_edgeFinset_turanGraph_real n (k - 1) (by omega)
      rw [le_div_iff₀ hn_pos, sub_mul, div_mul_cancel₀ _ hn_pos.ne']
      linarith
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
      have hhi := card_edgeFinset_turanGraph_le_real n (k - 1) (by omega)
      rw [div_le_iff₀ hn_pos]
      linarith
  have hsum := ht.add hturan
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_ne : (n : ℝ) ^ 2 ≠ 0 := by positivity
  field_simp [hn_ne]
  ring

/-- **Erdős–Stone–Simonovits theorem (multiplicative form for non-bipartite graphs).** For every
finite simple graph `H` with `H.chromaticNumber = k` (`3 ≤ k`),
`ex(n, K₂, H) - e(T_{n, k - 1}) = o(e(T_{n, k - 1}))` as `n → ∞`, i.e.,
`ex(n, K₂, H) = (1 + o(1)) e(T_{n, k - 1})`. -/
theorem erdos_stone_simonovits {W : Type*} [Finite W]
    (H : SimpleGraph W) {k : ℕ} (hk : 3 ≤ k) (hχ : H.chromaticNumber = (k : ℕ)) :
    (fun n : ℕ ↦ (generalizedExtremalNumber n (⊤ : SimpleGraph (Fin 2)) H : ℝ) -
        ((turanGraph n (k - 1)).edgeFinset.card : ℝ)) =o[atTop]
      (fun n : ℕ ↦ ((turanGraph n (k - 1)).edgeFinset.card : ℝ)) := by
  have hbigO : (fun n : ℕ ↦ (n : ℝ) ^ 2) =O[atTop]
      (fun n : ℕ ↦ ((turanGraph n (k - 1)).edgeFinset.card : ℝ)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨8, ?_⟩
    filter_upwards [eventually_ge_atTop k] with n hn
    have hlo := sub_le_card_edgeFinset_turanGraph_real n (k - 1) (by omega)
    have hk2 : (2 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k - 1)
    have hinv : 1 / ((k - 1 : ℕ) : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) hk2
    have hcoef : (1 / 4 : ℝ) * (n : ℝ) ^ 2 ≤ (1 - 1 / ((k - 1 : ℕ) : ℝ)) * ((n : ℝ) ^ 2 / 2) := by
      have : (1 / 2 : ℝ) ≤ 1 - 1 / ((k - 1 : ℕ) : ℝ) := by linarith
      nlinarith [sq_nonneg (n : ℝ)]
    have hkn : ((k - 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
      have h1 : ((k - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : k - 1 ≤ n)
      have h2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        nlinarith
      exact h1.trans h2
    have h8 : (n : ℝ) ^ 2 ≤ 8 * ((turanGraph n (k - 1)).edgeFinset.card : ℝ) := by linarith
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact h8
  exact (erdos_stone_simonovits_isLittleO_sq H (by omega) hχ).trans_isBigO hbigO

end ErdosStoneSimonovits

/-! ### 3. Füredi's Sharp Turán Stability Theorem -/

section FurediStability

/-- **Füredi's sharp Turán stability theorem.** Every `K_{r+1}`-free finite simple graph `G`
contains an `r`-colorable spanning subgraph `G₀ ≤ G` such that
`e(G) - e(G₀) ≤ e(T_{n, r}) - e(G)`. -/
theorem exists_colorable_subgraph_furedi {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (hcf : G.CliqueFree (r + 1)) :
    ∃ (G₀ : SimpleGraph V) (_ : DecidableRel G₀.Adj),
      G₀ ≤ G ∧ G₀.Colorable r ∧
      G.edgeFinset.card - G₀.edgeFinset.card ≤
        (turanGraph (Fintype.card V) r).edgeFinset.card - G.edgeFinset.card := by
  classical
  let k : ℕ := (turanGraph (Fintype.card V) r).edgeFinset.card - G.edgeFinset.card
  have hedges : (turanGraph (Fintype.card V) r).edgeFinset.card - k ≤ G.edgeFinset.card := by
    have hle := hcf.card_edgeFinset_le
    dsimp only [turanNumber] at hle
    dsimp only [k]
    omega
  obtain ⟨s, hs_sub, hs_card, hcol⟩ := exists_deleteEdges_colorable_of_cliqueFree G r k hcf hedges
  refine ⟨G.deleteEdges (s : Set (Sym2 V)), inferInstance, deleteEdges_le _, hcol, ?_⟩
  have hG0_edges : (G.deleteEdges (s : Set (Sym2 V))).edgeFinset = G.edgeFinset \ s := by simp
  rw [hG0_edges, Finset.card_sdiff_of_subset hs_sub]
  have hs_le : s.card ≤ G.edgeFinset.card := Finset.card_le_card hs_sub
  omega

/-- **Maximal `r`-partite Füredi stability.** Every `K_{r+1}`-free finite simple graph `G`
admits a vertex `r`-coloring `c : V → Fin r` whose cross-color spanning subgraph `G₀` satisfies
`e(G) - e(G₀) ≤ e(T_{n, r}) - e(G)` and contains every edge of `G` between distinct color classes.
-/
theorem exists_maximal_colorable_subgraph_furedi {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (hcf : G.CliqueFree (r + 1)) :
    ∃ (G₀ : SimpleGraph V) (_ : DecidableRel G₀.Adj) (c : G₀.Coloring (Fin r)),
      G₀ ≤ G ∧
      (∀ ⦃u v : V⦄, G.Adj u v → ¬ G₀.Adj u v → c u = c v) ∧
      G.edgeFinset.card - G₀.edgeFinset.card ≤
        (turanGraph (Fintype.card V) r).edgeFinset.card - G.edgeFinset.card := by
  classical
  obtain ⟨G₁, _, hG₁_le, hcol, hdiff⟩ := exists_colorable_subgraph_furedi G r hcf
  obtain ⟨c₁⟩ := hcol
  let G₀ : SimpleGraph V :=
    { Adj := fun u v ↦ G.Adj u v ∧ c₁ u ≠ c₁ v
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun u h ↦ G.loopless.irrefl u h.1⟩ }
  let c₀ : G₀.Coloring (Fin r) := Coloring.mk c₁ fun {u v} huv ↦ huv.2
  have hG₁_le_G₀ : G₁ ≤ G₀ := fun u v huv ↦ ⟨hG₁_le huv, c₁.valid huv⟩
  have hG₀_le_G : G₀ ≤ G := fun _ _ huv ↦ huv.1
  have hcard_le : G₁.edgeFinset.card ≤ G₀.edgeFinset.card :=
    Finset.card_le_card (edgeFinset_mono hG₁_le_G₀)
  refine ⟨G₀, inferInstance, c₀, hG₀_le_G, fun u v huv hn ↦ ?_, by omega⟩
  by_contra hne
  exact hn ⟨huv, hne⟩

end FurediStability

/-! ### 4. $\delta$-Dense Graphs and Partial Injective Homomorphism Extensions -/

section DeltaDense

/-- A finite simple graph `G` is **$\delta$-dense** if every vertex `v` has degree at least
`(1 - δ) * |V|`. -/
@[expose] def IsDeltaDense {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (δ : ℝ) : Prop :=
  ∀ v : V, (1 - δ) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)

/-- Definitional unfolding of `SimpleGraph.IsDeltaDense`. -/
theorem isDeltaDense_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (δ : ℝ) :
    G.IsDeltaDense δ = (∀ v : V, (1 - δ) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ)) := rfl

/-- Characterization of `SimpleGraph.IsDeltaDense`. -/
@[simp, grind =]
theorem isDeltaDense_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (δ : ℝ) :
    G.IsDeltaDense δ ↔ ∀ v : V, (1 - δ) * (Fintype.card V : ℝ) ≤ (G.degree v : ℝ) := Iff.rfl

/-- Adding edges preserves $\delta$-density. -/
theorem IsDeltaDense.mono_adj {V : Type*} [Fintype V] {G G' : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] {δ : ℝ}
    (hG : G.IsDeltaDense δ) (hle : G ≤ G') : G'.IsDeltaDense δ := fun v ↦ by
  refine (hG v).trans (Nat.cast_le.mpr ?_)
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  exact Finset.card_le_card fun w hw ↦ by
    rw [mem_neighborFinset] at hw ⊢; exact hle hw

/-- Increasing `δ` preserves $\delta$-density. -/
theorem IsDeltaDense.mono_delta {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {δ₁ δ₂ : ℝ} (hG : G.IsDeltaDense δ₁) (hle : δ₁ ≤ δ₂) :
    G.IsDeltaDense δ₂ := fun v ↦ by
  have h1 : (1 - δ₂) * (Fintype.card V : ℝ) ≤ (1 - δ₁) * (Fintype.card V : ℝ) :=
    mul_le_mul_of_nonneg_right (sub_le_sub_left hle 1) (Nat.cast_nonneg _)
  exact h1.trans (hG v)

/-- For `r ≥ 1` and `n ≥ r + 1`, the Turán graph `turanGraph n r` is `(2 / r)`-dense. -/
theorem isDeltaDense_turanGraph {n r : ℕ} (hr : 1 ≤ r) (hn : r + 1 ≤ n) :
    (turanGraph n r).IsDeltaDense (2 / (r : ℝ)) := by
  intro v
  rw [Fintype.card_fin]
  let samePart : Finset (Fin n) := Finset.univ.filter fun w : Fin n ↦ w.val % r = v.val % r
  have hdisj : Disjoint ((turanGraph n r).neighborFinset v) samePart := by
    rw [Finset.disjoint_left]
    intro w hw hmem
    rw [mem_neighborFinset, turanGraph_adj] at hw
    rw [Finset.mem_filter] at hmem
    exact hw hmem.2.symm
  have hunion : (turanGraph n r).neighborFinset v ∪ samePart = Finset.univ := by
    ext w
    simp only [Finset.mem_union, mem_neighborFinset, turanGraph_adj, samePart, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]
    exact ne_or_eq (v.val % r) (w.val % r) |>.imp id Eq.symm
  have hcard_sum : (turanGraph n r).degree v + samePart.card = n := by
    rw [← card_neighborFinset_eq_degree, ← Finset.card_union_of_disjoint hdisj, hunion,
      Finset.card_univ, Fintype.card_fin]
  have hsame_le : samePart.card ≤ n / r + 1 := by
    have hinj : Function.Injective (fun w : samePart ↦ (⟨w.val.val / r, by
        have hlt : w.val.val < n := w.val.isLt
        have : w.val.val / r < n / r + 1 := by
          rw [Nat.div_lt_iff_lt_mul (by omega)]
          have h1 := Nat.div_add_mod n r
          have h2 := Nat.mod_lt n hr
          have h3 : (n / r + 1) * r = r * (n / r) + r := by ring
          omega
        exact this⟩ : Fin (n / r + 1))) := fun w₁ w₂ h ↦ by
      have hw₁ := (Finset.mem_filter.mp w₁.property).2
      have hw₂ := (Finset.mem_filter.mp w₂.property).2
      have hdiv : w₁.val.val / r = w₂.val.val / r := congrArg Fin.val h
      have hval : w₁.val.val = w₂.val.val := calc
        w₁.val.val = r * (w₁.val.val / r) + w₁.val.val % r := (Nat.div_add_mod _ _).symm
        _ = r * (w₂.val.val / r) + w₂.val.val % r := by rw [hdiv, hw₁, hw₂]
        _ = w₂.val.val := Nat.div_add_mod _ _
      exact Subtype.ext (Fin.ext hval)
    simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective _ hinj
  have hdeg_ge : (n : ℝ) - ((n : ℝ) / (r : ℝ) + 1) ≤ ((turanGraph n r).degree v : ℝ) := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    have hdiv_r : ((n / r : ℕ) : ℝ) ≤ (n : ℝ) / (r : ℝ) := by
      rw [le_div_iff₀ hr_pos]; exact_mod_cast Nat.div_mul_le_self n r
    have hsum_r : ((turanGraph n r).degree v : ℝ) + (samePart.card : ℝ) = (n : ℝ) := by
      exact_mod_cast hcard_sum
    have hsame_r : (samePart.card : ℝ) ≤ ((n / r : ℕ) : ℝ) + 1 := by exact_mod_cast hsame_le
    linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hn_gt_r : (r : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : r < n)
  have h1_lt : (1 : ℝ) < (n : ℝ) / (r : ℝ) := (one_lt_div hr_pos).mpr hn_gt_r
  have hrhs : (1 - 2 / (r : ℝ)) * (n : ℝ) = (n : ℝ) - 2 * ((n : ℝ) / (r : ℝ)) := by ring
  linarith

private lemma card_goodV_ge {W V : Type*} [Fintype W] [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {δ : ℝ} (hδ : 0 ≤ δ) (hG : G.IsDeltaDense δ)
    {X : Finset W} (f : X → V) :
    (1 - δ * (Fintype.card W : ℝ)) * (Fintype.card V : ℝ) ≤
      ((Finset.univ.filter fun v : V ↦ ∀ x : X, G.Adj (f x) v).card : ℝ) := by
  classical
  let GoodV : Finset V := Finset.univ.filter fun v : V ↦ ∀ x : X, G.Adj (f x) v
  have hbad_le : ((Finset.univ \ GoodV).card : ℝ) ≤ (X.card : ℝ) * (δ * (Fintype.card V : ℝ)) := by
    have hsub_union : Finset.univ \ GoodV ⊆
        X.attach.biUnion fun x ↦ Finset.univ.filter fun v : V ↦ ¬ G.Adj (f x) v := by
      intro v hv
      rw [Finset.mem_sdiff, Finset.mem_filter] at hv
      have hnot : ¬ ∀ x : X, G.Adj (f x) v := fun h ↦ hv.2 ⟨Finset.mem_univ v, h⟩
      push Not at hnot
      obtain ⟨x, hx⟩ := hnot
      exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_attach _ x,
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, hx⟩⟩
    have hcard_le := Finset.card_le_card hsub_union |>.trans Finset.card_biUnion_le
    have hcard_r : ((Finset.univ \ GoodV).card : ℝ) ≤
        ∑ x ∈ X.attach, ((Finset.univ.filter fun v : V ↦ ¬ G.Adj (f x) v).card : ℝ) := by
      exact_mod_cast hcard_le
    refine hcard_r.trans ?_
    have hterm : ∀ x ∈ X.attach,
        ((Finset.univ.filter fun v : V ↦ ¬ G.Adj (f x) v).card : ℝ) ≤
          δ * (Fintype.card V : ℝ) := fun x _ ↦ by
      have hpart : (Finset.univ.filter fun v : V ↦ G.Adj (f x) v).card +
          (Finset.univ.filter fun v : V ↦ ¬ G.Adj (f x) v).card = Fintype.card V := by
        simpa only [Finset.card_univ] using
          Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun v : V ↦ G.Adj (f x) v)
      have hdeg : (Finset.univ.filter fun v : V ↦ G.Adj (f x) v).card = G.degree (f x) := by
        rw [← card_neighborFinset_eq_degree]
        congr 1; ext v; simp [mem_neighborFinset]
      have hpart_r : (G.degree (f x) : ℝ) +
          ((Finset.univ.filter fun v : V ↦ ¬ G.Adj (f x) v).card : ℝ) =
          (Fintype.card V : ℝ) := by exact_mod_cast (hdeg ▸ hpart)
      linarith [hG (f x)]
    calc ∑ x ∈ X.attach, ((Finset.univ.filter fun v : V ↦ ¬ G.Adj (f x) v).card : ℝ)
        ≤ ∑ _x ∈ X.attach, (δ * (Fintype.card V : ℝ)) := Finset.sum_le_sum hterm
      _ = (X.card : ℝ) * (δ * (Fintype.card V : ℝ)) := by
          rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
  have hsplit : GoodV.card + (Finset.univ \ GoodV).card = Fintype.card V := by
    rw [add_comm]
    simpa only [Finset.card_univ] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ GoodV)
  have hsplit_r : (GoodV.card : ℝ) + ((Finset.univ \ GoodV).card : ℝ) = (Fintype.card V : ℝ) := by
    exact_mod_cast hsplit
  have hX_le : (X.card : ℝ) ≤ (Fintype.card W : ℝ) := by exact_mod_cast Finset.card_le_univ X
  have hδV : 0 ≤ δ * (Fintype.card V : ℝ) := mul_nonneg hδ (Nat.cast_nonneg _)
  have hX_bound : (X.card : ℝ) * (δ * (Fintype.card V : ℝ)) ≤
      (Fintype.card W : ℝ) * (δ * (Fintype.card V : ℝ)) :=
    mul_le_mul_of_nonneg_right hX_le hδV
  linarith

private def extendCopyByVertex {W V : Type*} [DecidableEq W] {H : SimpleGraph W}
    {G : SimpleGraph V} {X : Finset W} (φ' : (H.induce (X : Set W)).Copy G) {u : W}
    (v : {v : V // ∀ x : X, G.Adj (φ' x) v}) :
    (H.induce ((insert u X : Finset W) : Set W)).Copy G :=
  let f (y : ↥(insert u X : Finset W)) : V :=
    if hy : y.val = u then v.val else φ' ⟨y.val, (Finset.mem_insert.mp y.property).resolve_left hy⟩
  { toHom :=
      { toFun := f
        map_rel' := by
          intro a b hab
          by_cases ha : a.val = u <;> by_cases hb : b.val = u
          · exfalso; exact H.ne_of_adj hab (ha.trans hb.symm)
          · simp only [f, ha, hb, ↓reduceDIte]
            exact (v.property ⟨b.val, (Finset.mem_insert.mp b.property).resolve_left hb⟩).symm
          · simp only [f, ha, hb, ↓reduceDIte]
            exact v.property ⟨a.val, (Finset.mem_insert.mp a.property).resolve_left ha⟩
          · simp only [f, ha, hb, ↓reduceDIte]
            exact φ'.toHom.map_adj hab }
    injective' := fun a b hEq ↦ by
      have hEq' : f a = f b := hEq
      by_cases ha : a.val = u <;> by_cases hb : b.val = u
      · exact Subtype.ext (ha.trans hb.symm)
      · exfalso
        simp only [f, ha, hb, ↓reduceDIte] at hEq'
        have hadj := v.property ⟨b.val, (Finset.mem_insert.mp b.property).resolve_left hb⟩
        rw [← hEq'] at hadj
        exact G.loopless.irrefl _ hadj
      · exfalso
        simp only [f, ha, hb, ↓reduceDIte] at hEq'
        have hadj := v.property ⟨a.val, (Finset.mem_insert.mp a.property).resolve_left ha⟩
        rw [hEq'] at hadj
        exact G.loopless.irrefl _ hadj
      · simp only [f, ha, hb, ↓reduceDIte] at hEq'
        exact Subtype.ext (congrArg (fun x : X ↦ x.val) (φ'.injective hEq')) }

private lemma card_copy_extend_succ {W V : Type*} [Fintype W] [Fintype V] [DecidableEq W]
    {H : SimpleGraph W} {G : SimpleGraph V} [DecidableRel G.Adj] {δ : ℝ} (hδ : 0 ≤ δ)
    (hG : G.IsDeltaDense δ) {m : ℕ} {X : Finset W} {u : W} (huX : u ∉ X)
    (φ' : (H.induce (X : Set W)).Copy G)
    (hnonpos : ¬ 1 - δ * ((m + 1 : ℕ) : ℝ) * (Fintype.card W : ℝ) ≤ 0)
    (hih : ∀ v : {v : V // ∀ x : X, G.Adj (φ' x) v},
      (1 - δ * (m : ℝ) * (Fintype.card W : ℝ)) * (Fintype.card V : ℝ) ^ m ≤
        (Nat.card {φ : H.Copy G //
          ∀ x : (insert u X : Finset W), φ x.val = extendCopyByVertex φ' v x} : ℝ)) :
    (1 - δ * ((m + 1 : ℕ) : ℝ) * (Fintype.card W : ℝ)) * (Fintype.card V : ℝ) ^ (m + 1) ≤
      (Nat.card {φ : H.Copy G // ∀ x : X, φ x.val = φ' x} : ℝ) := by
  classical
  push Not at hnonpos
  let GoodV : Finset V := Finset.univ.filter fun v : V ↦ ∀ x : X, G.Adj (φ' x) v
  let toGood (v : GoodV) : {v : V // ∀ x : X, G.Adj (φ' x) v} :=
    ⟨v.val, (Finset.mem_filter.mp v.property).2⟩
  let extMap (v : GoodV) := extendCopyByVertex (u := u) φ' (toGood v)
  let injSigma :
      (Σ v : GoodV, {φ : H.Copy G // ∀ x : (insert u X : Finset W), φ x.val = extMap v x}) →
      {φ : H.Copy G // ∀ x : X, φ x.val = φ' x} := fun ⟨v, ⟨φ, hφ⟩⟩ ↦
    ⟨φ, fun x ↦ by
      have hux : x.val ≠ u := fun h ↦ huX (h ▸ x.property)
      simpa [extMap, extendCopyByVertex, hux] using hφ ⟨x.val, Finset.mem_insert_of_mem x.property⟩⟩
  have hinjSigma : Function.Injective injSigma := by
    rintro ⟨v₁, ⟨φ₁, hφ₁⟩⟩ ⟨v₂, ⟨φ₂, hφ₂⟩⟩ hEq
    have hφ_eq : φ₁ = φ₂ := congrArg Subtype.val hEq
    have hv_eq : v₁ = v₂ := by
      have hu1 : φ₁ u = v₁.val := by
        simpa [extMap, extendCopyByVertex] using hφ₁ ⟨u, Finset.mem_insert_self u X⟩
      have hu2 : φ₂ u = v₂.val := by
        simpa [extMap, extendCopyByVertex] using hφ₂ ⟨u, Finset.mem_insert_self u X⟩
      exact Subtype.ext (hu1.symm.trans ((congrArg (fun g : H.Copy G ↦ g u) hφ_eq).trans hu2))
    subst hv_eq
    congr 1; exact Subtype.ext hφ_eq
  have hcard_sum :
      ∑ v : GoodV,
        (Nat.card {φ : H.Copy G // ∀ x : (insert u X : Finset W), φ x.val = extMap v x} : ℝ) ≤
      (Nat.card {φ : H.Copy G // ∀ x : X, φ x.val = φ' x} : ℝ) := by
    have hnat :
        (∑ v : GoodV,
          Nat.card {φ : H.Copy G // ∀ x : (insert u X : Finset W), φ x.val = extMap v x}) ≤
        Nat.card {φ : H.Copy G // ∀ x : X, φ x.val = φ' x} := by
      rw [← Nat.card_sigma]; exact Nat.card_le_card_of_injective injSigma hinjSigma
    exact_mod_cast hnat
  have hsum_lb : (GoodV.card : ℝ) *
      ((1 - δ * (m : ℝ) * (Fintype.card W : ℝ)) * (Fintype.card V : ℝ) ^ m) ≤
      (Nat.card {φ : H.Copy G // ∀ x : X, φ x.val = φ' x} : ℝ) := by
    calc (GoodV.card : ℝ) * ((1 - δ * (m : ℝ) * (Fintype.card W : ℝ)) * (Fintype.card V : ℝ) ^ m)
        = ∑ _v : GoodV, (1 - δ * (m : ℝ) * (Fintype.card W : ℝ)) * (Fintype.card V : ℝ) ^ m := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      _ ≤ ∑ v : GoodV,
            (Nat.card {φ : H.Copy G //
              ∀ x : (insert u X : Finset W), φ x.val = extMap v x} : ℝ) :=
          Finset.sum_le_sum fun v _ ↦ hih (toGood v)
      _ ≤ (Nat.card {φ : H.Copy G // ∀ x : X, φ x.val = φ' x} : ℝ) := hcard_sum
  have hpos2 : 0 ≤ 1 - δ * (m : ℝ) * (Fintype.card W : ℝ) := by
    have hm_le : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
    have ha_nonneg : 0 ≤ δ * (Fintype.card W : ℝ) := mul_nonneg hδ (Nat.cast_nonneg _)
    have hle :
        δ * (m : ℝ) * (Fintype.card W : ℝ) ≤
          δ * ((m + 1 : ℕ) : ℝ) * (Fintype.card W : ℝ) := by
      nlinarith
    linarith
  have h1ab : 1 - δ * ((m + 1 : ℕ) : ℝ) * (Fintype.card W : ℝ) ≤
      (1 - δ * (Fintype.card W : ℝ)) * (1 - δ * (m : ℝ) * (Fintype.card W : ℝ)) := by
    have hm1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    have ha_nonneg : 0 ≤ δ * (Fintype.card W : ℝ) := mul_nonneg hδ (Nat.cast_nonneg _)
    have hb_nonneg : 0 ≤ δ * (m : ℝ) * (Fintype.card W : ℝ) := by positivity
    rw [hm1]; nlinarith
  have hprod_ge :
      (1 - δ * ((m + 1 : ℕ) : ℝ) * (Fintype.card W : ℝ)) * (Fintype.card V : ℝ) ^ (m + 1) ≤
      ((1 - δ * (Fintype.card W : ℝ)) * (Fintype.card V : ℝ)) *
        ((1 - δ * (m : ℝ) * (Fintype.card W : ℝ)) * (Fintype.card V : ℝ) ^ m) := by
    have hpow_eq :
        (Fintype.card V : ℝ) ^ (m + 1) = (Fintype.card V : ℝ) * (Fintype.card V : ℝ) ^ m := by
      ring
    rw [hpow_eq]
    have hmul := mul_le_mul_of_nonneg_right h1ab
      (by positivity : 0 ≤ (Fintype.card V : ℝ) * (Fintype.card V : ℝ) ^ m)
    linarith [hmul]
  have hgood_mul := mul_le_mul_of_nonneg_right (card_goodV_ge hδ hG φ')
    (mul_nonneg hpos2 (pow_nonneg (Nat.cast_nonneg (Fintype.card V)) m))
  exact hprod_ge.trans (hgood_mul.trans hsum_lb)

private lemma card_copy_extend_aux {W V : Type*} [Fintype W] [Fintype V] [DecidableEq W]
    {H : SimpleGraph W} {G : SimpleGraph V} [DecidableRel G.Adj] {δ : ℝ} (hδ : 0 ≤ δ)
    (hG : G.IsDeltaDense δ) :
    ∀ (k : ℕ) (X : Finset W), (Finset.univ \ X).card = k →
      ∀ (φ' : (H.induce (X : Set W)).Copy G),
        (1 - δ * (k : ℝ) * (Fintype.card W : ℝ)) * (Fintype.card V : ℝ) ^ k ≤
          (Nat.card {φ : H.Copy G // ∀ x : X, φ x.val = φ' x} : ℝ) := by
  classical
  intro k
  induction k with
  | zero =>
    intro X hX φ'
    have hX_eq : X = Finset.univ := by
      have hemp : Finset.univ \ X = ∅ := Finset.card_eq_zero.mp hX
      exact Finset.eq_univ_of_forall fun w ↦ by
        by_contra hnw
        exact Finset.notMem_empty w (hemp ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hnw⟩)
    let φ₀ : H.Copy G :=
      { toHom :=
          { toFun := fun w ↦ φ' ⟨w, hX_eq ▸ Finset.mem_univ w⟩
            map_rel' := fun {a b} hab ↦ φ'.toHom.map_adj hab }
        injective' := fun a b h ↦ congrArg Subtype.val (φ'.injective h) }
    have hpos : 0 < Nat.card {φ : H.Copy G // ∀ x : X, φ x.val = φ' x} := by
      rw [Nat.card_pos_iff]
      exact ⟨⟨φ₀, fun x ↦ congrArg φ' (Subtype.ext rfl)⟩, Finite.of_fintype _⟩
    have h1 : (1 : ℝ) ≤ (Nat.card {φ : H.Copy G // ∀ x : X, φ x.val = φ' x} : ℝ) := by
      exact_mod_cast hpos
    simpa only [Nat.cast_zero, mul_zero, zero_mul, sub_zero, pow_zero, mul_one] using h1
  | succ m ih =>
    intro X hX φ'
    by_cases hnonpos : 1 - δ * ((m + 1 : ℕ) : ℝ) * (Fintype.card W : ℝ) ≤ 0
    · have hpow : 0 ≤ (Fintype.card V : ℝ) ^ (m + 1) := by positivity
      exact (mul_nonpos_of_nonpos_of_nonneg hnonpos hpow).trans (Nat.cast_nonneg _)
    · obtain ⟨u, hu_sdiff⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ X).card)
      have huX : u ∉ X := (Finset.mem_sdiff.mp hu_sdiff).2
      have hX'_card : (Finset.univ \ insert u X).card = m := by
        have hsub : Finset.univ \ insert u X = (Finset.univ \ X).erase u := by
          ext w; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
            Finset.mem_erase, true_and]; tauto
        rw [hsub, Finset.card_erase_of_mem hu_sdiff, hX]; omega
      exact card_copy_extend_succ hδ hG huX φ' hnonpos fun v ↦ ih (insert u X) hX'_card _

/-- **Partial injective homomorphism extension in $\delta$-dense graphs.** If `G` is $\delta$-dense
(`0 ≤ δ`) and `X ⊆ V(H)`, then every injective homomorphism `φ' : H[X] →g G` extends to at least
`(1 - δ * (v(H) - |X|) * v(H)) * v(G) ^ (v(H) - |X|)` injective homomorphisms `φ : H →g G`. -/
theorem card_copy_extend_of_isDeltaDense {W V : Type*} [Fintype W] [Fintype V]
    {H : SimpleGraph W} {G : SimpleGraph V} [DecidableRel G.Adj] {δ : ℝ} (hδ : 0 ≤ δ)
    (hG : G.IsDeltaDense δ) (X : Finset W)
    (φ' : (H.induce (X : Set W)).Copy G) :
    (1 - δ * ((Fintype.card W - X.card : ℕ) : ℝ) * (Fintype.card W : ℝ)) *
        (Fintype.card V : ℝ) ^ (Fintype.card W - X.card) ≤
      (Nat.card {φ : H.Copy G // ∀ x : X, φ x.val = φ' x} : ℝ) := by
  classical
  have hsdiff : (Finset.univ \ X).card = Fintype.card W - X.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ X), Finset.card_univ]
  exact card_copy_extend_aux hδ hG (Fintype.card W - X.card) X hsdiff φ'

/-- **Dense graph injective homomorphism lower bound.** If `G` is $\delta$-dense (`0 ≤ δ`), then
`inj(H, G) ≥ (1 - δ * v(H)²) * v(G) ^ v(H)`. -/
theorem mul_pow_le_labelledCopyCount_of_isDeltaDense {W V : Type*} [Fintype W] [Fintype V]
    (H : SimpleGraph W) {G : SimpleGraph V} [DecidableRel G.Adj] {δ : ℝ} (hδ : 0 ≤ δ)
    (hG : G.IsDeltaDense δ) :
    (1 - δ * (Fintype.card W : ℝ) ^ 2) * (Fintype.card V : ℝ) ^ (Fintype.card W) ≤
      (G.labelledCopyCount H : ℝ) := by
  classical
  let φ₀ : (H.induce ((∅ : Finset W) : Set W)).Copy G :=
    { toHom :=
        { toFun := fun x ↦ absurd x.property (Finset.notMem_empty x.val)
          map_rel' := fun {x} ↦ absurd x.property (Finset.notMem_empty x.val) }
      injective' := fun x ↦ absurd x.property (Finset.notMem_empty x.val) }
  have hext := card_copy_extend_of_isDeltaDense hδ hG (∅ : Finset W) φ₀
  simp only [Finset.card_empty, Nat.sub_zero] at hext
  have hcard_eq : Nat.card {φ : H.Copy G // ∀ x : (∅ : Finset W), φ x.val = φ₀ x} =
      G.labelledCopyCount H := by
    rw [← card_injective_hom_eq_labelledCopyCount H G]
    exact Nat.card_congr
      { toFun := fun ⟨φ, _⟩ ↦ ⟨φ.toHom, φ.injective'⟩
        invFun := fun φ ↦ ⟨⟨φ.val, φ.property⟩, fun x ↦ absurd x.property
            (Finset.notMem_empty x.val)⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hcard_r : (Nat.card {φ : H.Copy G // ∀ x : (∅ : Finset W), φ x.val = φ₀ x} : ℝ) =
      (G.labelledCopyCount H : ℝ) := by exact_mod_cast hcard_eq
  have hsq : δ * (Fintype.card W : ℝ) ^ 2 = δ * (Fintype.card W : ℝ) * (Fintype.card W : ℝ) := by
    ring
  linarith [hext, hcard_r]

end DeltaDense

end SimpleGraph
