module

public import PaperLib.Combinatorics.HypergraphRegularity.PolyadicTower

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of the Rödl–Skokan–Gowers Strong Polyadic Regularity Lemma

Completes the induction on hypergraph arity `k ≥ 2` for multi-colored seeded polyadic regularity
and derives the canonical `UniformHypergraph.rodl_skokan_gowers_regularity` theorem:

* `TauCeti.applyLowerSup`: uniform supremum wrapper around `regularize_lower_level` over seed
  partition sizes `1 ≤ t ≤ T_max`.
* `TauCeti.outerMult`: multiplicity factor packing coarse cell indices on levels `2..k - 1` and
  all irregular polyad witness subpolyads on level `k - 1`.
* `TauCeti.polyadic_step`: single outer `L²`-energy increment step showing that refining an
  irregular `k`-family while encoding its coarse cells and irregularity witnesses boosts
  `colorEnergy` by at least `δk ^ 4 / 2`.
* `TauCeti.polyadic_colored_regularity`: full induction on `k ≥ 2` establishing
  `PolyadicColoredRegularity.{u} k` (base `k = 2` from `regularity_two_seeded`, step `k ≥ 3`
  via the bounded-energy outer iteration of `applyLowerSup`).
* `TauCeti.rodl_skokan_gowers_regularity_proof`: specialization to a 2-coloring of `H.edges`
  giving `UniformHypergraph.AdmitsRegularPolyadicPartition`.
-/

@[expose] public section

open Finset

namespace TauCeti

/-! ### Uniform Supremum Wrapper and Outer Packing Helpers -/

section OuterHelpers

/-- Multiplicity factor packing coarse cell indices on levels `2..k - 2` and both coarse cell
indices and witness-subpolyad bitvectors on level `k - 1`. -/
def outerMult (k T R j : ℕ) : ℕ :=
  if j ∈ Icc 2 (k - 2) then max 1 T
  else if j = k - 1 then max 1 T * 2 ^ (polyadCardBound T (k - 1) * R)
  else 1

/-- At level `1` (for `3 ≤ k`), `outerMult` equals `1`. -/
@[simp] lemma outerMult_one {k : ℕ} (hk : 3 ≤ k) (T R : ℕ) : outerMult k T R 1 = 1 := by
  have h1 : (1 : ℕ) ∉ Icc 2 (k - 2) := by simp
  have h2 : (1 : ℕ) ≠ k - 1 := by omega
  simp [outerMult, h1, h2]

/-- At level `k` (for `3 ≤ k`), `outerMult` equals `1`. -/
@[simp] lemma outerMult_self {k : ℕ} (hk : 3 ≤ k) (T R : ℕ) : outerMult k T R k = 1 := by
  have h1 : k ∉ Icc 2 (k - 2) := by simp; omega
  have h2 : k ≠ k - 1 := by omega
  simp [outerMult, h1, h2]

/-- `outerMult k T R j` is always at least `1`. -/
lemma outerMult_pos (k T R j : ℕ) : 1 ≤ outerMult k T R j := by
  unfold outerMult
  split_ifs
  · exact le_max_left 1 T
  · exact Nat.mul_pos (le_max_left 1 T) (Nat.pow_pos (by omega))
  · exact le_rfl

/-- Wraps `regularize_lower_level.{u}` to yield uniform bounds `(T_out, N_out)` valid for every
seed equipartition with `1 ≤ #P_seed.parts ≤ T_max`. -/
theorem applyLowerSup.{u} {k : ℕ} (hk : 3 ≤ k)
    (H_rec : PolyadicColoredRegularity.{u} (k - 1))
    {T_max : ℕ} (_hT_max : 1 ≤ T_max)
    (q : ℕ → ℕ) (hq : ∀ j, 1 ≤ q j)
    (η : ℕ → ℝ) (hη : ∀ j ∈ Icc 1 (k - 1), 0 < η j)
    (δF : ℕ → (ℕ → ℕ) → ℝ)
    (hδF : ∀ j ∈ Icc 2 (k - 1), ∀ a : ℕ → ℕ, (∀ i ∈ Icc 1 (k - 1), 1 ≤ a i) →
      0 < δF j a ∧ δF j a ≤ 1) :
    ∃ T_out N_out : ℕ, T_max ≤ T_out ∧ k ≤ N_out ∧
      ∀ (V : Type u) [Fintype V] [DecidableEq V]
        (P_seed : Finpartition (univ : Finset V)),
        P_seed.IsEquipartition → 1 ≤ #P_seed.parts → #P_seed.parts ≤ T_max →
        N_out ≤ Fintype.card V →
        ∀ (χ : ∀ j : ℕ, Finset V → Fin (q j)),
          ∃ (a : ℕ → ℕ) (P₁ : Finpartition (univ : Finset V))
            (cell : ℕ → Finset (Finset V) → ℕ → Finset (Finset V))
            (π₁ : Finset V → Fin (q 1))
            (π : ∀ j : ℕ, Finset (Finset V) → ℕ → Fin (q j)),
            IsPolyadicPartitionFamily k a P₁ cell ∧
            IsCanonVec k T_out a ∧
            #P_seed.parts ≤ a 1 ∧
            P₁ ≤ P_seed ∧
            (∀ j ∈ Icc 2 (k - 1), ∀ Phat ∈ polyads P₁ cell a (j - 1), ∀ c < a j,
              IsPolyadRegular P₁ j (δF j a) (1 / (a j : ℝ)) 1 (cell j Phat c) Phat) ∧
            (#(badVerts P₁ π₁ (χ 1)) : ℝ) ≤ η 1 * (Fintype.card V : ℝ) ∧
            (∀ j ∈ Icc 2 (k - 1),
              (#((univ : Finset V).powersetCard j \
                  goodLevelEdges P₁ cell a j (χ j) (π j)) : ℝ) ≤
                η j * ((Fintype.card V).choose j : ℝ)) := by
  classical
  have hper : ∀ t ∈ Icc 1 T_max,
      ∃ T_t N_t : ℕ, t ≤ T_t ∧ k ≤ N_t ∧
        ∀ (V : Type u) [Fintype V] [DecidableEq V]
          (P_seed : Finpartition (univ : Finset V)),
          P_seed.IsEquipartition → #P_seed.parts = t → N_t ≤ Fintype.card V →
          ∀ (χ : ∀ j : ℕ, Finset V → Fin (q j)),
            ∃ (a : ℕ → ℕ) (P₁ : Finpartition (univ : Finset V))
              (cell : ℕ → Finset (Finset V) → ℕ → Finset (Finset V))
              (π₁ : Finset V → Fin (q 1))
              (π : ∀ j : ℕ, Finset (Finset V) → ℕ → Fin (q j)),
              IsPolyadicPartitionFamily k a P₁ cell ∧
              IsCanonVec k T_t a ∧
              t ≤ a 1 ∧
              P₁ ≤ P_seed ∧
              (∀ j ∈ Icc 2 (k - 1), ∀ Phat ∈ polyads P₁ cell a (j - 1), ∀ c < a j,
                IsPolyadRegular P₁ j (δF j a) (1 / (a j : ℝ)) 1 (cell j Phat c) Phat) ∧
              (#(badVerts P₁ π₁ (χ 1)) : ℝ) ≤ η 1 * (Fintype.card V : ℝ) ∧
              (∀ j ∈ Icc 2 (k - 1),
                (#((univ : Finset V).powersetCard j \
                    goodLevelEdges P₁ cell a j (χ j) (π j)) : ℝ) ≤
                  η j * ((Fintype.card V).choose j : ℝ)) :=
    fun t ht ↦ regularize_lower_level.{u} hk H_rec (mem_Icc.mp ht).1 q hq η hη δF hδF
  let T_of (t : ℕ) : ℕ := if h : t ∈ Icc 1 T_max then (hper t h).choose else 0
  let N_of (t : ℕ) : ℕ := if h : t ∈ Icc 1 T_max then (hper t h).choose_spec.choose else 0
  let T_out : ℕ := max T_max ((Icc 1 T_max).sup T_of)
  let N_out : ℕ := max k ((Icc 1 T_max).sup N_of)
  refine ⟨T_out, N_out, le_max_left _ _, le_max_left _ _, ?_⟩
  intro V _ _ P_seed hPeq hP1 hPmax hn χ
  have htmem : #P_seed.parts ∈ Icc 1 T_max := mem_Icc.mpr ⟨hP1, hPmax⟩
  have hspec := (hper #P_seed.parts htmem).choose_spec.choose_spec
  have hTle : (hper #P_seed.parts htmem).choose ≤ T_out := by
    have h1 : (hper #P_seed.parts htmem).choose = T_of #P_seed.parts := by
      simp only [T_of, htmem, dite_true]
    rw [h1]
    exact (le_sup (f := T_of) htmem).trans (le_max_right _ _)
  have hNle : (hper #P_seed.parts htmem).choose_spec.choose ≤ Fintype.card V := by
    have h1 : (hper #P_seed.parts htmem).choose_spec.choose = N_of #P_seed.parts := by
      simp only [N_of, htmem, dite_true]
    rw [h1]
    exact ((le_sup (f := N_of) htmem).trans (le_max_right _ _)).trans hn
  obtain ⟨a, P₁, cell, π₁, π, hFam, ha, ha1, href, hreg, hbv, hgood⟩ :=
    hspec.2.2 V P_seed hPeq rfl hNle χ
  exact ⟨a, P₁, cell, π₁, π, hFam, ha.mono hTle, ha1, href, hreg, hbv, hgood⟩

end OuterHelpers

/-! ### Single Outer `L²`-Energy Increment Step -/

section OuterEnergyStep

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If a coarse `k`-family `(a, P₁, cell)` has more than `δk * (|V|.choose k)` irregular `k`-cliques
for `χ_k`, and a fine `k`-family `(a', P₁', cell')` refines `P₁` while its auxiliary coloring
`χ_aux` resolves coarse cell indices on levels `2..k - 1` and all irregularity witness subpolyads
on level `k - 1` with at most `(δk ^ 4 / 4) * (|V|.choose k)` non-good `k`-subsets, then the
`k`-level `colorEnergy` strictly increases by at least `δk ^ 4 / 2`. -/
theorem polyadic_step {k T r_a q_k : ℕ} {q_aux : ℕ → ℕ}
    {a a' : ℕ → ℕ} {P₁ P₁' : Finpartition (univ : Finset V)}
    {cell cell' : ℕ → Finset (Finset V) → ℕ → Finset (Finset V)}
    (hk : 3 ≤ k) (hT : 1 ≤ T)
    (hFam : IsPolyadicPartitionFamily k a P₁ cell) (ha : IsCanonVec k T a)
    (hFam' : IsPolyadicPartitionFamily k a' P₁' cell') (href : P₁' ≤ P₁)
    {δk : ℝ} (hδk : 0 < δk)
    {χ_k : Finset V → Fin q_k}
    (hirreg : δk * ((Fintype.card V).choose k : ℝ) <
      (#(irregularColoredCliques P₁ cell a k δk r_a χ_k) : ℝ))
    {χ_aux : ∀ j, Finset V → Fin (q_aux j)}
    {π' : ∀ j, Finset (Finset V) → ℕ → Fin (q_aux j)}
    (hχ_cell : ∀ s ∈ Icc 2 (k - 1), ∀ f₁ f₂ : Finset V,
      χ_aux s f₁ = χ_aux s f₂ →
        cellIdx P₁ cell a T hT s f₁ = cellIdx P₁ cell a T hT s f₂)
    {Q_wit : Finset (Finset V) → Fin r_a → Finset (Finset V)}
    {b_wit : Finset (Finset V) → Fin q_k}
    (hWit_spec : ∀ Phat ∈ polyads P₁ cell a (k - 1),
      (¬∀ b : Fin q_k, IsPolyadSelfRegular P₁ k δk r_a
        ((polyadSupportedCliques P₁ k Phat).filter fun e ↦ χ_k e = b) Phat) →
      (∀ s, Q_wit Phat s ⊆ Phat) ∧
      let B := polyadSupportedCliques P₁ k Phat
      let U := (univ : Finset (Fin r_a)).biUnion fun s ↦ polyadSupportedCliques P₁ k (Q_wit Phat s)
      U ⊆ B ∧ δk * (#B : ℝ) ≤ (#U : ℝ) ∧
        δk ≤ |colorDensity χ_k U (b_wit Phat) - colorDensity χ_k B (b_wit Phat)|)
    (hχ_wit : ∀ Phat ∈ polyads P₁ cell a (k - 1),
      (¬∀ b : Fin q_k, IsPolyadSelfRegular P₁ k δk r_a
        ((polyadSupportedCliques P₁ k Phat).filter fun e ↦ χ_k e = b) Phat) →
      ∀ f₁ f₂ : Finset V, χ_aux (k - 1) f₁ = χ_aux (k - 1) f₂ →
        ∀ s : Fin r_a, (f₁ ∈ Q_wit Phat s ↔ f₂ ∈ Q_wit Phat s))
    (hΩ_bad : (#((univ : Finset V).powersetCard k \
        goodSubsets P₁ P₁' cell' a' χ_aux π' k) : ℝ) ≤
      (δk ^ 4 / 4) * ((Fintype.card V).choose k : ℝ))
    (hn_k : k ≤ Fintype.card V) :
    colorEnergy ((univ : Finset V).powersetCard k) χ_k (polyadBlocks P₁ cell a k) +
        δk ^ 4 / 2 ≤
      colorEnergy ((univ : Finset V).powersetCard k) χ_k (polyadBlocks P₁' cell' a' k) := by
  classical
  set Ω : Finset (Finset V) := (univ : Finset V).powersetCard k
  set Ωg : Finset (Finset V) := goodSubsets P₁ P₁' cell' a' χ_aux π' k
  set P₁_blk := polyadBlocks P₁ cell a k
  set P₂_blk := polyadBlocks P₁' cell' a' k
  set N_ch : ℝ := ((Fintype.card V).choose k : ℝ)
  have hk2 : 2 ≤ k := by omega
  have hΩcard : (#Ω : ℝ) = N_ch := by simp [Ω, N_ch, card_powersetCard, card_univ]
  have hNpos : 0 < N_ch := Nat.cast_pos.mpr (Nat.choose_pos hn_k)
  have hdisj_c := (isPolyadicPartitionFamily_structure hFam k hk2 le_rfl).1.1
  let badPhats := (polyads P₁ cell a (k - 1)).filter fun Phat ↦
    ¬∀ b : Fin q_k, IsPolyadSelfRegular P₁ k δk r_a
      ((polyadSupportedCliques P₁ k Phat).filter fun e ↦ χ_k e = b) Phat
  let badPhats_ne := badPhats.filter fun Phat ↦ (polyadSupportedCliques P₁ k Phat).Nonempty
  let P_bad := badPhats_ne.image (polyadSupportedCliques P₁ k)
  have hbad_sub : P_bad ⊆ P₁_blk := by
    intro B hB
    rcases mem_image.mp hB with ⟨Phat, hPhat, rfl⟩
    exact mem_polyadBlocks.mpr ⟨Phat, (mem_filter.mp (mem_filter.mp hPhat).1).1, rfl⟩
  have hcov₂ : Ωg ⊆ P₂_blk.biUnion id := by
    rw [polyadBlocks_biUnion hFam' hk2 le_rfl]
    exact (goodSubsets_subset_crossEdges P₁ P₁' cell' a' χ_aux π' k).trans
      (crossEdges_mono_of_le href k)
  have href_blk : ∀ C ∈ P₂_blk, (C ∩ Ωg).Nonempty → ∃ B ∈ P₁_blk, C ∩ Ωg ⊆ B := by
    intro C hC hne
    rcases mem_polyadBlocks.mp hC with ⟨Qhat, hQhat, rfl⟩
    obtain ⟨_, Phat, hPhat, hsub⟩ :=
      coarse_polyad_refinement hFam hFam' hT ha href hk2 le_rfl le_rfl hχ_cell hQhat hne
    exact ⟨polyadSupportedCliques P₁ k Phat, mem_polyadBlocks.mpr ⟨Phat, hPhat, rfl⟩, hsub⟩
  have hwit : ∀ B ∈ P_bad, ∃ U ⊆ B, ∃ b₀ : Fin q_k,
      δk * (#B : ℝ) ≤ (#U : ℝ) ∧
      δk ≤ |colorDensity χ_k U b₀ - colorDensity χ_k B b₀| ∧
      ∀ C ∈ P₂_blk, (C ∩ Ωg).Nonempty → C ∩ Ωg ⊆ B →
        (C ∩ Ωg ⊆ U ∨ Disjoint (C ∩ Ωg) U) := by
    intro B hB
    rcases mem_image.mp hB with ⟨Phat, hPhat_ne, rfl⟩
    have hPhat_bad := (mem_filter.mp hPhat_ne).1
    have hPhat_mem := (mem_filter.mp hPhat_bad).1
    have hPhat_not := (mem_filter.mp hPhat_bad).2
    obtain ⟨_, hUB, hUbig, hUdev⟩ := hWit_spec Phat hPhat_mem hPhat_not
    refine ⟨(univ : Finset (Fin r_a)).biUnion fun s ↦ polyadSupportedCliques P₁ k (Q_wit Phat s),
      hUB, b_wit Phat, hUbig, hUdev, fun C hC _ _ ↦ ?_⟩
    rcases mem_polyadBlocks.mp hC with ⟨Qhat, hQhat, rfl⟩
    exact coarse_polyad_witness_split hFam' hk le_rfl (hχ_wit Phat hPhat_mem hPhat_not) hQhat
  have hboost := rawEnergy_boost_of_partial_refines_irregular χ_k
    (polyadBlocks_pairwiseDisjoint hFam hk2 le_rfl)
    (polyadBlocks_pairwiseDisjoint hFam' hk2 le_rfl)
    (polyadBlocks_biUnion_subset hFam hk2 le_rfl)
    (polyadBlocks_biUnion_subset hFam' hk2 le_rfl)
    hcov₂ hbad_sub href_blk hδk.le hwit
  -- Identify `∑ B ∈ P_bad, (#B : ℝ)` with `#(irregularColoredCliques ...)`.
  have hsum_Pbad : (∑ B ∈ P_bad, (#B : ℝ)) =
      (#(irregularColoredCliques P₁ cell a k δk r_a χ_k) : ℝ) := by
    have hinj : Set.InjOn (polyadSupportedCliques P₁ k)
        (badPhats_ne : Set (Finset (Finset V))) := fun P₁h h₁ P₂h h₂ hEq ↦ by
      by_contra hne
      obtain ⟨e, he⟩ := (mem_filter.mp h₁).2
      exact Finset.disjoint_left.mp
        (hdisj_c P₁h (mem_filter.mp (mem_filter.mp h₁).1).1
          P₂h (mem_filter.mp (mem_filter.mp h₂).1).1 hne) he (hEq ▸ he)
    have h1 : (∑ B ∈ P_bad, (#B : ℝ)) =
        ∑ Phat ∈ badPhats_ne, (#(polyadSupportedCliques P₁ k Phat) : ℝ) :=
      sum_image (s := badPhats_ne) (g := polyadSupportedCliques P₁ k)
        (f := fun B ↦ (#B : ℝ)) hinj
    have h2 : (∑ Phat ∈ badPhats_ne, (#(polyadSupportedCliques P₁ k Phat) : ℝ)) =
        ∑ Phat ∈ badPhats, (#(polyadSupportedCliques P₁ k Phat) : ℝ) := by
      refine sum_subset (filter_subset _ _) fun Phat hPhat hnot ↦ ?_
      have hemp : polyadSupportedCliques P₁ k Phat = ∅ :=
        not_nonempty_iff_eq_empty.mp fun hne ↦ hnot (mem_filter.mpr ⟨hPhat, hne⟩)
      simp [hemp]
    have hdisj_bad : (badPhats : Set (Finset (Finset V))).PairwiseDisjoint
        (polyadSupportedCliques P₁ k) := fun P₁h h₁ P₂h h₂ hne ↦
      hdisj_c P₁h (mem_filter.mp h₁).1 P₂h (mem_filter.mp h₂).1 hne
    have hbiU : badPhats.biUnion (polyadSupportedCliques P₁ k) =
        irregularColoredCliques P₁ cell a k δk r_a χ_k := by
      ext e
      simp only [mem_biUnion, badPhats, mem_filter, mem_irregularColoredCliques, and_assoc]
    rw [h1, h2, ← Nat.cast_sum, ← card_biUnion hdisj_bad, hbiU]
  have hterm1 : δk ^ 4 * N_ch ≤ δk ^ 3 * (∑ B ∈ P_bad, (#B : ℝ)) := by
    rw [hsum_Pbad]
    have h1 : δk ^ 3 * (δk * N_ch) ≤
        δk ^ 3 * (#(irregularColoredCliques P₁ cell a k δk r_a χ_k) : ℝ) :=
      mul_le_mul_of_nonneg_left hirreg.le (by positivity)
    have h2 : δk ^ 4 * N_ch = δk ^ 3 * (δk * N_ch) := by ring
    linarith only [h1, h2]
  have hraw : rawEnergy χ_k P₁_blk + (δk ^ 4 / 2) * N_ch ≤ rawEnergy χ_k P₂_blk := by
    linarith only [hboost, hterm1, hΩ_bad]
  rw [colorEnergy_def, colorEnergy_def, hΩcard]
  have hdiv : (rawEnergy χ_k P₁_blk + (δk ^ 4 / 2) * N_ch) / N_ch ≤
      rawEnergy χ_k P₂_blk / N_ch := div_le_div_of_nonneg_right hraw hNpos.le
  have hsplit : (rawEnergy χ_k P₁_blk + (δk ^ 4 / 2) * N_ch) / N_ch =
      rawEnergy χ_k P₁_blk / N_ch + δk ^ 4 / 2 := by
    field_simp [hNpos.ne']
  linarith only [hdiv, hsplit]

end OuterEnergyStep

/-! ### Full Arity Induction for Multi-Colored Seeded Polyadic Regularity -/

section MainInduction

/-- Specification of one `V`-independent step of the outer energy-increment iteration. -/
private def OuterStepProp.{u} (k : ℕ) (q : ℕ → ℕ) (η_pack : ℕ → ℝ)
    (δF : ℕ → (ℕ → ℕ) → ℝ) (r : (ℕ → ℕ) → ℕ)
    (T_prev T_next N_next R_prev : ℕ) : Prop :=
  T_prev ≤ T_next ∧
  k ≤ N_next ∧
  1 ≤ R_prev ∧
  (∀ a : ℕ → ℕ, IsCanonVec k T_prev a → r a ≤ R_prev) ∧
  ∀ (V : Type u) [Fintype V] [DecidableEq V]
    (P_seed : Finpartition (univ : Finset V)),
    P_seed.IsEquipartition → 1 ≤ #P_seed.parts → #P_seed.parts ≤ T_prev →
    N_next ≤ Fintype.card V →
    ∀ (χ : ∀ j : ℕ, Finset V → Fin (q j * outerMult k T_prev R_prev j)),
      ∃ (a : ℕ → ℕ) (P₁ : Finpartition (univ : Finset V))
        (cell : ℕ → Finset (Finset V) → ℕ → Finset (Finset V))
        (π₁ : Finset V → Fin (q 1 * outerMult k T_prev R_prev 1))
        (π : ∀ j : ℕ, Finset (Finset V) → ℕ → Fin (q j * outerMult k T_prev R_prev j)),
        IsPolyadicPartitionFamily k a P₁ cell ∧
        IsCanonVec k T_next a ∧
        #P_seed.parts ≤ a 1 ∧
        P₁ ≤ P_seed ∧
        (∀ j ∈ Icc 2 (k - 1), ∀ Phat ∈ polyads P₁ cell a (j - 1), ∀ c < a j,
          IsPolyadRegular P₁ j (δF j a) (1 / (a j : ℝ)) 1 (cell j Phat c) Phat) ∧
        (#(badVerts P₁ π₁ (χ 1)) : ℝ) ≤ η_pack 1 * (Fintype.card V : ℝ) ∧
        (∀ j ∈ Icc 2 (k - 1),
          (#((univ : Finset V).powersetCard j \
              goodLevelEdges P₁ cell a j (χ j) (π j)) : ℝ) ≤
            η_pack j * ((Fintype.card V).choose j : ℝ))

/-- Bundled `k`-arity polyadic family with unpacked colorings on a fixed vertex type `V`. -/
private structure OuterFamily (V : Type*) [Fintype V] [DecidableEq V] (q : ℕ → ℕ) where
  a : ℕ → ℕ
  P₁ : Finpartition (univ : Finset V)
  cell : ℕ → Finset (Finset V) → ℕ → Finset (Finset V)
  π₁ : Finset V → Fin (q 1)
  π : ∀ j : ℕ, Finset (Finset V) → ℕ → Fin (q j)

/-- Inductive step: `PolyadicColoredRegularity.{u} (k - 1)` implies
`PolyadicColoredRegularity.{u} k` for every `k ≥ 3`. -/
private theorem polyadic_colored_regularity_step.{u} {k : ℕ} (hk : 3 ≤ k)
    (H_rec : PolyadicColoredRegularity.{u} (k - 1)) :
    PolyadicColoredRegularity.{u} k := by
  intro t_seed ht_seed q hq δk hδk η hη δF hδF r _hr
  classical
  -- Step 1: Fix outer energy increment `γ`, iteration cap `S_outer`, pre-refinement `M₀`, and
  -- sub-level error tolerance `η_sub`.
  let γ : ℝ := δk ^ 4 / 2
  have hγ : 0 < γ := by positivity
  let S_outer : ℕ := Nat.floor (1 / γ) + 1
  have hS_gt : 1 / γ < (S_outer : ℝ) := by
    have := Nat.lt_floor_add_one (1 / γ)
    exact_mod_cast this
  let ε_nc : ℝ := δk ^ 4 / 8
  have hεnc0 : 0 < ε_nc := by positivity
  let M₀ : ℕ := Nat.ceil ((2 : ℝ) ^ k * (k.factorial : ℝ) / ε_nc) + 1
  have hM₀ : 1 ≤ M₀ := Nat.succ_pos _
  let t_pre : ℕ := t_seed * M₀
  have ht_pre : 1 ≤ t_pre := Nat.mul_pos ht_seed hM₀
  have hnc_ratio : (2 : ℝ) ^ k * (k.factorial : ℝ) / (t_pre : ℝ) ≤ ε_nc := by
    have hMge : (2 : ℝ) ^ k * (k.factorial : ℝ) / ε_nc ≤ (M₀ : ℝ) := by
      have h1 := Nat.le_ceil ((2 : ℝ) ^ k * (k.factorial : ℝ) / ε_nc)
      have h2 : (Nat.ceil ((2 : ℝ) ^ k * (k.factorial : ℝ) / ε_nc) : ℝ) ≤ (M₀ : ℝ) := by
        dsimp only [M₀]; push_cast; linarith
      linarith
    have hMle_t : (M₀ : ℝ) ≤ (t_pre : ℝ) := by
      have : M₀ ≤ t_seed * M₀ := Nat.le_mul_of_pos_left M₀ ht_seed
      exact_mod_cast this
    have htpos : (0 : ℝ) < (t_pre : ℝ) := Nat.cast_pos.mpr ht_pre
    rw [div_le_iff₀ htpos]
    have h1 := (div_le_iff₀ hεnc0).mp (hMge.trans hMle_t)
    linarith
  let C_sub : ℝ := ∑ s ∈ Icc 2 (k - 1), (k.choose s : ℝ)
  have hCsub_pos : 0 < C_sub := by
    have h2mem : (2 : ℕ) ∈ Icc 2 (k - 1) := mem_Icc.mpr ⟨le_rfl, by omega⟩
    have h2pos : (0 : ℝ) < (k.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    exact h2pos.trans_le (single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) h2mem)
  let η_sub : ℝ := (δk ^ 4 / 8) / C_sub
  have hηsub0 : 0 < η_sub := div_pos (by positivity) hCsub_pos
  have hsum_ηsub : (∑ s ∈ Icc 2 (k - 1), η_sub * (k.choose s : ℝ)) = δk ^ 4 / 8 := by
    rw [← mul_sum]
    exact div_mul_cancel₀ (δk ^ 4 / 8) hCsub_pos.ne'
  let η_pack (j : ℕ) : ℝ := if j = 1 then η 1 else min (η j) η_sub
  have hη_pack : ∀ j ∈ Icc 1 (k - 1), 0 < η_pack j := fun j hj ↦ by
    dsimp only [η_pack]
    split_ifs
    · exact hη 1 (mem_Icc.mpr ⟨le_rfl, by omega⟩)
    · exact lt_min (hη j hj) hηsub0
  -- Step 2: Base `k`-family at `i = 0` on `t_pre`.
  obtain ⟨T_base, N_base, hTbase_ge, hk_Nbase, hbase⟩ :=
    regularize_lower_level.{u} hk H_rec ht_pre q hq η hη δF hδF
  have hTbase_pos : 1 ≤ T_base := ht_pre.trans hTbase_ge
  -- Step 3: Build `V`-independent outer step sequence `T_seq : ℕ → ℕ` of length `S_outer`.
  let StepRel (T₁ T₂ : ℕ) : Prop :=
    ∃ N_next R_prev : ℕ, OuterStepProp.{u} k q η_pack δF r T₁ T₂ N_next R_prev
  obtain ⟨T_seq, hT_pos, hT_step⟩ :=
    exists_seq_of_step S_outer (fun _ T ↦ 1 ≤ T ∧ T_base ≤ T) (fun _ T₁ T₂ ↦ StepRel T₁ T₂)
      ⟨T_base, hTbase_pos, le_rfl⟩
      (fun _ _ T₁ hT₁ ↦ by
        obtain ⟨R₁, hR₁_pos, hR₁_bd⟩ := exists_max_canonVec (k := k) (T := T₁) r
        obtain ⟨T₂, N₂, hT₁T₂, hkN₂, hlow⟩ :=
          applyLowerSup.{u} hk H_rec hT₁.1
            (fun j ↦ q j * outerMult k T₁ R₁ j)
            (fun j ↦ Nat.mul_pos (hq j) (outerMult_pos k T₁ R₁ j))
            η_pack hη_pack δF hδF
        exact ⟨T₂, ⟨hT₁.1.trans hT₁T₂, hT₁.2.trans hT₁T₂⟩, N₂, R₁,
          hT₁T₂, hkN₂, hR₁_pos, hR₁_bd, hlow⟩)
  let N_step (i : ℕ) : ℕ := if h : i < S_outer then (hT_step i h).choose else 0
  let R_step (i : ℕ) : ℕ := if h : i < S_outer then (hT_step i h).choose_spec.choose else 1
  have hStep_spec : ∀ i (hi : i < S_outer),
      OuterStepProp.{u} k q η_pack δF r (T_seq i) (T_seq (i + 1)) (N_step i) (R_step i) :=
    fun i hi ↦ by
      simp only [N_step, R_step, hi, dite_true]
      exact (hT_step i hi).choose_spec.choose_spec
  have hT_mono : ∀ {i j}, i ≤ j → j ≤ S_outer → T_seq i ≤ T_seq j := by
    intro i j hij hjS
    induction j with
    | zero =>
      have hi0 : i = 0 := by omega
      subst hi0; exact le_rfl
    | succ j ih =>
      by_cases heq : i = j + 1
      · subst heq; exact le_rfl
      · exact (ih (by omega) (by omega)).trans (hStep_spec j (by omega)).1
  let T₀ : ℕ := T_seq S_outer
  let N₀ : ℕ := max (max k (max (2 * k) t_pre)) (max N_base ((range S_outer).sup N_step))
  have hT₀_ge : t_seed ≤ T₀ :=
    ((Nat.le_mul_of_pos_right t_seed hM₀).trans hTbase_ge).trans (hT_pos S_outer le_rfl).2
  refine ⟨T₀, N₀, hT₀_ge, (le_max_left _ _).trans (le_max_left _ _), ?_⟩
  -- Step 4: Given `V, P_seed, χ`, pre-refine `P_seed` and argue by contradiction on energy.
  intro V _ _ P_seed hP_eq hP_card hn χ
  have hn_tpre : #P_seed.parts * M₀ ≤ Fintype.card V := by
    rw [hP_card]
    exact ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hn)
  obtain ⟨P_pre, hPpre_eq, hPpre_le, hPpre_card, _⟩ :=
    exists_equipartition_refining_atoms le_rfl hM₀ P_seed hP_eq (by omega) hn_tpre
      (fun _ ↦ (⟨0, Nat.one_pos⟩ : Fin 1))
  rw [hP_card] at hPpre_card
  by_contra hnone
  -- Base family `F₀` on `P_pre`.
  have hn_base : N_base ≤ Fintype.card V :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  obtain ⟨a₀, P₁₀, cell₀, π₁₀, π₀, hFam₀, ha₀, ha1₀, href₀, hreg₀, hbv₀, hgood₀⟩ :=
    hbase V P_pre hPpre_eq hPpre_card hn_base χ
  set Ω_k : Finset (Finset V) := (univ : Finset V).powersetCard k
  let E (F : OuterFamily V q) : ℝ :=
    colorEnergy Ω_k (χ k) (polyadBlocks F.P₁ F.cell F.a k)
  let Inv (i : ℕ) (F : OuterFamily V q) : Prop :=
    IsPolyadicPartitionFamily k F.a F.P₁ F.cell ∧
    IsCanonVec k (T_seq i) F.a ∧
    t_pre ≤ F.a 1 ∧
    F.P₁ ≤ P_pre ∧
    (∀ j ∈ Icc 2 (k - 1), ∀ Phat ∈ polyads F.P₁ F.cell F.a (j - 1), ∀ c < F.a j,
      IsPolyadRegular F.P₁ j (δF j F.a) (1 / (F.a j : ℝ)) 1 (F.cell j Phat c) Phat) ∧
    (#(badVerts F.P₁ F.π₁ (χ 1)) : ℝ) ≤ η 1 * (Fintype.card V : ℝ) ∧
    (∀ j ∈ Icc 2 (k - 1),
      (#((univ : Finset V).powersetCard j \
          goodLevelEdges F.P₁ F.cell F.a j (χ j) (F.π j)) : ℝ) ≤
        η j * ((Fintype.card V).choose j : ℝ))
  have hF0 : ∃ F : OuterFamily V q, Inv 0 F :=
    ⟨⟨a₀, P₁₀, cell₀, π₁₀, π₀⟩, hFam₀, ha₀.mono (hT_pos 0 (Nat.zero_le _)).2, ha1₀, href₀,
      hreg₀, hbv₀, hgood₀⟩
  obtain ⟨F, hF_inv, hF_step⟩ :=
    exists_seq_of_step S_outer Inv (fun _ F₁ F₂ ↦ E F₁ + γ ≤ E F₂) hF0 fun i hi Fi hFi ↦ by
      have hsp := hStep_spec i hi
      have hTi_pos : 1 ≤ T_seq i := (hT_pos i (by omega)).1
      have hRi_pos : 1 ≤ R_step i := hsp.2.2.1
      have hrai_le : r Fi.a ≤ R_step i := hsp.2.2.2.1 Fi.a hFi.2.1
      -- By `hnone`, `Fi` must fail the `k`-level regularity bound!
      have hirreg_i : δk * ((Fintype.card V).choose k : ℝ) <
          (#(irregularColoredCliques Fi.P₁ Fi.cell Fi.a k δk (r Fi.a) (χ k)) : ℝ) := by
        by_contra hle
        push Not at hle
        exact hnone ⟨Fi.a, Fi.P₁, Fi.cell, Fi.π₁, Fi.π, hFi.1,
          hFi.2.1.mono (hT_mono (by omega) le_rfl),
          (Nat.le_mul_of_pos_right t_seed hM₀).trans hFi.2.2.1,
          hFi.2.2.2.1.trans hPpre_le, hFi.2.2.2.2.1, hFi.2.2.2.2.2.1, hFi.2.2.2.2.2.2, hle⟩
      -- Extract irregularity witnesses `(b_wit, Q_wit)` for every irregular `(k - 1)`-polyad.
      let IsIrreg (Phat : Finset (Finset V)) : Prop :=
        ¬∀ b : Fin (q k), IsPolyadSelfRegular Fi.P₁ k δk (r Fi.a)
          ((polyadSupportedCliques Fi.P₁ k Phat).filter fun e ↦ χ k e = b) Phat
      have hwit_ex : ∀ Phat, IsIrreg Phat →
          ∃ (b₀ : Fin (q k)) (Q : Fin (r Fi.a) → Finset (Finset V)),
            (∀ s, Q s ⊆ Phat) ∧
            let B := polyadSupportedCliques Fi.P₁ k Phat
            let U := (univ : Finset (Fin (r Fi.a))).biUnion fun s ↦
              polyadSupportedCliques Fi.P₁ k (Q s)
            U ⊆ B ∧ δk * (#B : ℝ) ≤ (#U : ℝ) ∧
              δk ≤ |colorDensity (χ k) U b₀ - colorDensity (χ k) B b₀| :=
        fun _ hnot ↦ exists_witness_of_not_selfRegular hnot
      let b_wit (Phat : Finset (Finset V)) : Fin (q k) :=
        if h : IsIrreg Phat then (hwit_ex Phat h).choose else ⟨0, hq k⟩
      let Q_wit (Phat : Finset (Finset V)) : Fin (r Fi.a) → Finset (Finset V) :=
        if h : IsIrreg Phat then (hwit_ex Phat h).choose_spec.choose else fun _ ↦ ∅
      have hWit_spec : ∀ Phat ∈ polyads Fi.P₁ Fi.cell Fi.a (k - 1), IsIrreg Phat →
          (∀ s, Q_wit Phat s ⊆ Phat) ∧
          let B := polyadSupportedCliques Fi.P₁ k Phat
          let U := (univ : Finset (Fin (r Fi.a))).biUnion fun s ↦
            polyadSupportedCliques Fi.P₁ k (Q_wit Phat s)
          U ⊆ B ∧ δk * (#B : ℝ) ≤ (#U : ℝ) ∧
            δk ≤ |colorDensity (χ k) U (b_wit Phat) - colorDensity (χ k) B (b_wit Phat)| :=
        fun Phat _ hnot ↦ by
          simp only [b_wit, Q_wit, hnot, dite_true]
          exact (hwit_ex Phat hnot).choose_spec.choose_spec
      -- Enumerate all irregular `(k - 1)`-polyads into `Fin (polyadCardBound (T_seq i) (k - 1))`.
      let badPhats := (polyads Fi.P₁ Fi.cell Fi.a (k - 1)).filter IsIrreg
      have hFi_parts : #Fi.P₁.parts = Fi.a 1 := (isPolyadicPartitionFamily_iff.mp hFi.1).2.2.2.1
      have hFi_eq : Fi.P₁.IsEquipartition := (isPolyadicPartitionFamily_iff.mp hFi.1).2.2.1
      have hFi_pMax : #Fi.P₁.parts ≤ T_seq i := by
        rw [hFi_parts]; exact (hFi.2.1.1 1 (mem_Icc.mpr ⟨le_rfl, by omega⟩)).2
      have hcard_bad : #badPhats ≤ polyadCardBound (T_seq i) (k - 1) :=
        (card_le_card (filter_subset _ _)).trans
          (card_polyads_le hFi_pMax (k - 1) fun j hj ↦
            (hFi.2.1.1 j (mem_Icc.mpr ⟨by have := (mem_Icc.mp hj).1; omega,
              (mem_Icc.mp hj).2⟩)).2)
      let eBad : {P // P ∈ badPhats} ≃ Fin #badPhats :=
        (Fintype.equivFin {P // P ∈ badPhats}).trans (finCongr (Fintype.card_coe badPhats))
      let B_cnt : ℕ := polyadCardBound (T_seq i) (k - 1)
      let Q_all (idx : Fin (B_cnt * R_step i)) : Finset (Finset V) :=
        let p : Fin B_cnt := unpackFst idx
        let s : Fin (R_step i) := unpackSnd hRi_pos idx
        if hp : p.val < #badPhats then
          if hs : s.val < r Fi.a then Q_wit (eBad.symm ⟨p.val, hp⟩).val ⟨s.val, hs⟩ else ∅
        else ∅
      -- Build the packed coloring `χ_pack` resolving coarse cells and witness bitvectors.
      let aux (j : ℕ) (f : Finset V) : Fin (outerMult k (T_seq i) (R_step i) j) :=
        if hj1 : j ∈ Icc 2 (k - 2) then
          ⟨(cellIdx Fi.P₁ Fi.cell Fi.a (T_seq i) hTi_pos j f).val, by
            simp only [outerMult, hj1, ite_true]
            exact (cellIdx Fi.P₁ Fi.cell Fi.a (T_seq i) hTi_pos j f).isLt.trans_le
                (le_max_right 1 _)⟩
        else if hj2 : j = k - 1 then
          let c_idx : Fin (max 1 (T_seq i)) :=
            ⟨(cellIdx Fi.P₁ Fi.cell Fi.a (T_seq i) hTi_pos (k - 1) f).val,
              (cellIdx Fi.P₁ Fi.cell Fi.a (T_seq i) hTi_pos (k - 1) f).isLt.trans_le
                (le_max_right 1 _)⟩
          let w_idx : Fin (2 ^ (B_cnt * R_step i)) :=
            encodeBits fun idx ↦ decide (f ∈ Q_all idx)
          Fin.cast (by
            simp only [outerMult, hj1, ite_false]
            simp only [hj2, ite_true]; rfl) (packFin c_idx w_idx)
        else ⟨0, by simp only [outerMult, hj1, hj2, ite_false]; exact Nat.one_pos⟩
      let χ_pack (j : ℕ) (f : Finset V) : Fin (q j * outerMult k (T_seq i) (R_step i) j) :=
        packFin (χ j f) (aux j f)
      -- Apply `OuterStepProp` at step `i` to `Fi.P₁` and `χ_pack`.
      have hFi_p1 : 1 ≤ #Fi.P₁.parts := by rw [hFi_parts]; exact ht_pre.trans hFi.2.2.1
      have hn_i : N_step i ≤ Fintype.card V :=
        (le_sup (f := N_step) (mem_range.mpr hi)).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
      obtain ⟨a', P₁', cell', π₁', π', hFam', ha', ha1', href', hreg', hbv', hgood'⟩ :=
        hsp.2.2.2.2 V Fi.P₁ hFi_eq hFi_p1 hFi_pMax hn_i χ_pack
      let π₁_un (A : Finset V) : Fin (q 1) := unpackFst (π₁' A)
      let π_un (j : ℕ) (Qhat : Finset (Finset V)) (c : ℕ) : Fin (q j) := unpackFst (π' j Qhat c)
      -- Verify coarse-cell and witness resolution of `χ_pack`.
      have hχ_cell : ∀ s ∈ Icc 2 (k - 1), ∀ f₁ f₂ : Finset V,
          χ_pack s f₁ = χ_pack s f₂ →
            cellIdx Fi.P₁ Fi.cell Fi.a (T_seq i) hTi_pos s f₁ =
            cellIdx Fi.P₁ Fi.cell Fi.a (T_seq i) hTi_pos s f₂ := by
        intro s hs f₁ f₂ hEq
        have haux := (packFin_injective hEq).2
        by_cases hs1 : s ∈ Icc 2 (k - 2)
        · have hval := congrArg Fin.val haux
          simp only [aux, hs1, dite_true] at hval
          exact Fin.ext hval
        · have hs2 : s = k - 1 := by
            have h1 := (mem_Icc.mp hs).1
            have h2 := (mem_Icc.mp hs).2
            simp only [mem_Icc, not_and, not_le] at hs1
            omega
          subst hs2
          have hval := congrArg Fin.val haux
          simp only [aux, hs1, dite_false, dite_true, Fin.val_cast] at hval
          have hpf : packFin
              (⟨(cellIdx Fi.P₁ Fi.cell Fi.a (T_seq i) hTi_pos (k - 1) f₁).val,
                (cellIdx Fi.P₁ Fi.cell Fi.a (T_seq i) hTi_pos (k - 1) f₁).isLt.trans_le
                  (le_max_right 1 _)⟩ : Fin (max 1 (T_seq i)))
              (encodeBits fun idx : Fin (B_cnt * R_step i) ↦ decide (f₁ ∈ Q_all idx)) =
            packFin
              (⟨(cellIdx Fi.P₁ Fi.cell Fi.a (T_seq i) hTi_pos (k - 1) f₂).val,
                (cellIdx Fi.P₁ Fi.cell Fi.a (T_seq i) hTi_pos (k - 1) f₂).isLt.trans_le
                  (le_max_right 1 _)⟩ : Fin (max 1 (T_seq i)))
              (encodeBits fun idx : Fin (B_cnt * R_step i) ↦ decide (f₂ ∈ Q_all idx)) :=
            Fin.ext hval
          exact Fin.ext (congrArg (Fin.val (n := max 1 (T_seq i))) (packFin_injective hpf).1)
      have hχ_wit : ∀ Phat ∈ polyads Fi.P₁ Fi.cell Fi.a (k - 1), IsIrreg Phat →
          ∀ f₁ f₂ : Finset V, χ_pack (k - 1) f₁ = χ_pack (k - 1) f₂ →
            ∀ s : Fin (r Fi.a), (f₁ ∈ Q_wit Phat s ↔ f₂ ∈ Q_wit Phat s) := by
        intro Phat hPhat hnot f₁ f₂ hEq s
        have hk1_not : k - 1 ∉ Icc 2 (k - 2) := by simp; omega
        have haux := (packFin_injective hEq).2
        have hval := congrArg Fin.val haux
        simp only [aux, hk1_not, dite_false, dite_true, Fin.val_cast] at hval
        have hpf : packFin
            (⟨(cellIdx Fi.P₁ Fi.cell Fi.a (T_seq i) hTi_pos (k - 1) f₁).val,
              (cellIdx Fi.P₁ Fi.cell Fi.a (T_seq i) hTi_pos (k - 1) f₁).isLt.trans_le
                (le_max_right 1 _)⟩ : Fin (max 1 (T_seq i)))
            (encodeBits fun idx : Fin (B_cnt * R_step i) ↦ decide (f₁ ∈ Q_all idx)) =
          packFin
            (⟨(cellIdx Fi.P₁ Fi.cell Fi.a (T_seq i) hTi_pos (k - 1) f₂).val,
              (cellIdx Fi.P₁ Fi.cell Fi.a (T_seq i) hTi_pos (k - 1) f₂).isLt.trans_le
                (le_max_right 1 _)⟩ : Fin (max 1 (T_seq i)))
            (encodeBits fun idx : Fin (B_cnt * R_step i) ↦ decide (f₂ ∈ Q_all idx)) :=
          Fin.ext hval
        have hbits := encodeBits_injective (packFin_injective hpf).2
        have hPmem : Phat ∈ badPhats := mem_filter.mpr ⟨hPhat, hnot⟩
        let p0 : Fin #badPhats := eBad ⟨Phat, hPmem⟩
        let p : Fin B_cnt := ⟨p0.val, lt_of_lt_of_le p0.isLt hcard_bad⟩
        let sR : Fin (R_step i) := ⟨s.val, lt_of_lt_of_le s.isLt hrai_le⟩
        let idx : Fin (B_cnt * R_step i) := packFin p sR
        have hbit_eq := congrFun hbits idx
        have hQ_eq : Q_all idx = Q_wit Phat s := by
          dsimp only [Q_all]
          rw [unpackFst_packFin p sR, unpackSnd_packFin hRi_pos p sR]
          have hp_lt : p.val < #badPhats := p0.isLt
          have hs_lt : sR.val < r Fi.a := s.isLt
          simp only [hp_lt, hs_lt, dite_true]
          have heqP : (eBad.symm ⟨p.val, hp_lt⟩).val = Phat := by
            have : (⟨p.val, hp_lt⟩ : Fin #badPhats) = eBad ⟨Phat, hPmem⟩ := Fin.ext rfl
            rw [this, Equiv.symm_apply_apply]
          rw [heqP]
        rw [hQ_eq] at hbit_eq
        simpa using hbit_eq
      -- Bound `#(Ω_k \ goodSubsets ...) ≤ (δk ^ 4 / 4) * (|V|.choose k)`.
      have hΩ_bad : (#(Ω_k \ goodSubsets Fi.P₁ P₁' cell' a' χ_pack π' k) : ℝ) ≤
          (δk ^ 4 / 4) * ((Fintype.card V).choose k : ℝ) := by
        have hnc_i : (#(Ω_k \ crossEdges Fi.P₁ k) : ℝ) ≤
            ε_nc * ((Fintype.card V).choose k : ℝ) := by
          have hn2k : 2 * k ≤ Fintype.card V :=
            ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hn)
          have hparts_ge : t_pre ≤ #Fi.P₁.parts := by rw [hFi_parts]; exact hFi.2.2.1
          have h1 := card_powersetCard_sdiff_crossEdges_le_choose hFi_eq (ht_pre.trans hparts_ge)
            (by omega) hn2k
          have hdiv_le : (2 : ℝ) ^ k * (k.factorial : ℝ) / (#Fi.P₁.parts : ℝ) ≤
              (2 : ℝ) ^ k * (k.factorial : ℝ) / (t_pre : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr ht_pre)
              (by exact_mod_cast hparts_ge)
          exact h1.trans (mul_le_mul_of_nonneg_right (hdiv_le.trans hnc_ratio) (Nat.cast_nonneg _))
        have hgood_sub : ∀ s ∈ Icc 2 (k - 1),
            (#((univ : Finset V).powersetCard s \
                goodLevelEdges P₁' cell' a' s (χ_pack s) (π' s)) : ℝ) ≤
              η_sub * ((Fintype.card V).choose s : ℝ) := fun s hs ↦ by
          have hs1 : s ≠ 1 := by have := (mem_Icc.mp hs).1; omega
          have hle : η_pack s ≤ η_sub := by
            simp only [η_pack, hs1, ite_false]; exact min_le_right _ _
          exact (hgood' s hs).trans (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _))
        have hbad_cross : (#(crossEdges Fi.P₁ k \
              goodSubsets Fi.P₁ P₁' cell' a' χ_pack π' k) : ℝ) ≤
            (δk ^ 4 / 8) * ((Fintype.card V).choose k : ℝ) := by
          have h1 := card_crossEdges_sdiff_goodSubsets_le (η' := fun _ ↦ η_sub)
            Fi.P₁ P₁' cell' a' χ_pack π' (fun _ _ ↦ hηsub0.le) hgood_sub
          rw [hsum_ηsub] at h1
          exact h1
        have hsubU : Ω_k \ goodSubsets Fi.P₁ P₁' cell' a' χ_pack π' k ⊆
            (Ω_k \ crossEdges Fi.P₁ k) ∪
              (crossEdges Fi.P₁ k \ goodSubsets Fi.P₁ P₁' cell' a' χ_pack π' k) := by
          intro e he
          rcases mem_sdiff.mp he with ⟨heΩ, hnotg⟩
          by_cases heC : e ∈ crossEdges Fi.P₁ k
          · exact mem_union_right _ (mem_sdiff.mpr ⟨heC, hnotg⟩)
          · exact mem_union_left _ (mem_sdiff.mpr ⟨heΩ, heC⟩)
        have hR : (#(Ω_k \ goodSubsets Fi.P₁ P₁' cell' a' χ_pack π' k) : ℝ) ≤
            (#(Ω_k \ crossEdges Fi.P₁ k) : ℝ) +
              (#(crossEdges Fi.P₁ k \ goodSubsets Fi.P₁ P₁' cell' a' χ_pack π' k) : ℝ) := by
          have hnat := (card_le_card hsubU).trans (card_union_le _ _)
          exact_mod_cast hnat
        dsimp only [ε_nc] at hnc_i
        linarith only [hR, hnc_i, hbad_cross]
      -- Assemble `F_{i+1}` and apply `polyadic_step` for the `γ`-energy boost!
      have hn_k : k ≤ Fintype.card V := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
      refine ⟨⟨a', P₁', cell', π₁_un, π_un⟩, ⟨hFam', ha', ?_, href'.trans hFi.2.2.2.1, hreg',
        ?_, ?_⟩, ?_⟩
      · rw [hFi_parts] at ha1'; exact hFi.2.2.1.trans ha1'
      · have h1not1 : (1 : ℕ) ∉ Icc 2 (k - 2) := by simp
        have h1not2 : (1 : ℕ) ≠ k - 1 := by omega
        have hbv_eq : badVerts P₁' π₁_un (χ 1) = badVerts P₁' π₁' (χ_pack 1) := by
          ext v
          simp only [mem_badVerts, π₁_un]
          refine exists_congr fun A ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
            not_congr ?_
          constructor
          · intro hEq
            have hu := congrArg Fin.val hEq
            simp only [unpackFst_val, outerMult_one hk, Nat.div_one] at hu
            apply Fin.ext
            simp only [χ_pack, packFin_val, aux, h1not1, h1not2, dite_false, outerMult_one hk,
              mul_one, add_zero, hu]
          · intro hEq
            have hval := congrArg Fin.val hEq
            simp only [χ_pack, packFin_val, aux, h1not1, h1not2, dite_false, outerMult_one hk,
              mul_one, add_zero] at hval
            apply Fin.ext
            simp only [unpackFst_val, outerMult_one hk, Nat.div_one, hval]
        rw [hbv_eq]
        simpa only [η_pack, ite_true] using hbv'
      · intro j hj
        have hsub_g : goodLevelEdges P₁' cell' a' j (χ_pack j) (π' j) ⊆
            goodLevelEdges P₁' cell' a' j (χ j) (π_un j) :=
          goodLevelEdges_subset_unpackFst (χ j) (aux j) (π' j)
        have hle1 : (#((univ : Finset V).powersetCard j \
              goodLevelEdges P₁' cell' a' j (χ j) (π_un j)) : ℝ) ≤
            (#((univ : Finset V).powersetCard j \
              goodLevelEdges P₁' cell' a' j (χ_pack j) (π' j)) : ℝ) := by
          exact_mod_cast card_le_card (sdiff_subset_sdiff Subset.rfl hsub_g)
        have hj1 : j ≠ 1 := by have := (mem_Icc.mp hj).1; omega
        have hηle : η_pack j ≤ η j := by simp only [η_pack, hj1, ite_false]; exact min_le_left _ _
        exact hle1.trans ((hgood' j hj).trans (mul_le_mul_of_nonneg_right hηle (Nat.cast_nonneg _)))
      · exact polyadic_step hk hTi_pos hFi.1 hFi.2.1 hFam' href' hδk hirreg_i
          hχ_cell hWit_spec hχ_wit hΩ_bad hn_k
  -- Step 5: Telescoping energy increase contradicts `E (F S_outer) ≤ 1`!
  have hE_grow : ∀ n ≤ S_outer, E (F 0) + (n : ℝ) * γ ≤ E (F n) := by
    intro n hnS
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := ih (by omega)
      have h2 := hF_step n (by omega)
      push_cast
      linarith only [h1, h2]
  have hE0 : 0 ≤ E (F 0) := colorEnergy_nonneg _ _ _
  have hES1 : E (F S_outer) ≤ 1 :=
    colorEnergy_le_one (χ k)
      (polyadBlocks_pairwiseDisjoint (hF_inv S_outer le_rfl).1 (by omega) le_rfl)
      (polyadBlocks_biUnion_subset (hF_inv S_outer le_rfl).1 (by omega) le_rfl)
  have h1lt : 1 < (S_outer : ℝ) * γ := by rwa [div_lt_iff₀ hγ] at hS_gt
  have hFinal := hE_grow S_outer le_rfl
  linarith only [hE0, hES1, h1lt, hFinal]

/-- Full multi-colored seeded polyadic regularity theorem for every arity `k ≥ 2`. -/
theorem polyadic_colored_regularity.{u} (k : ℕ) (hk : 2 ≤ k) :
    PolyadicColoredRegularity.{u} k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction n with
  | zero => exact regularity_two_seeded.{u}
  | succ n ih => exact polyadic_colored_regularity_step.{u} (k := n + 3) (by omega) ih

end MainInduction

/-! ### Proof of `UniformHypergraph.rodl_skokan_gowers_regularity` -/

section MainTheoremProof

/-- Pure-proof under standard Lean axioms of the Rödl–Skokan–Gowers strong `k`-uniform polyadic
regularity lemma. -/
theorem rodl_skokan_gowers_regularity_proof.{u} {k : ℕ} (hk : 2 ≤ k)
    {δk : ℝ} (hδk : 0 < δk) {t₀ : ℕ} (ht₀ : 1 ≤ t₀)
    (δF : ℕ → (ℕ → ℕ) → ℝ)
    (hδF : ∀ j ∈ Icc 2 (k - 1), ∀ a : ℕ → ℕ, (∀ i ∈ Icc 1 (k - 1), 1 ≤ a i) →
      0 < δF j a ∧ δF j a ≤ 1)
    (r : (ℕ → ℕ) → ℕ)
    (hr : ∀ a : ℕ → ℕ, (∀ i ∈ Icc 1 (k - 1), 1 ≤ a i) → 1 ≤ r a) :
    ∃ T₀ N₀ : ℕ, t₀ ≤ T₀ ∧ k ≤ N₀ ∧
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (H : UniformHypergraph k V),
        N₀ ≤ Fintype.card V →
        H.AdmitsRegularPolyadicPartition t₀ T₀ δk δF r := by
  classical
  let q (j : ℕ) : ℕ := if j = k then 2 else 1
  have hq : ∀ j, 1 ≤ q j := fun j ↦ by dsimp only [q]; split_ifs <;> omega
  obtain ⟨T₀, N₀, hT₀, hkN₀, hmain⟩ :=
    polyadic_colored_regularity.{u} k hk ht₀ q hq hδk (fun _ ↦ 1) (fun _ _ ↦ zero_lt_one)
      δF hδF r hr
  refine ⟨T₀, max N₀ t₀, hT₀, hkN₀.trans (le_max_left _ _), ?_⟩
  intro V _ _ H hn
  obtain ⟨P_seed, hP_eq, hP_card⟩ :=
    exists_equipartition_of_card (V := V) ht₀ ((le_max_right N₀ t₀).trans hn)
  let χ (j : ℕ) (e : Finset V) : Fin (q j) :=
    if hj : j = k then
      ⟨if e ∈ H.edges then 1 else 0, by simp only [q, hj, ite_true]; split_ifs <;> omega⟩
    else ⟨0, by simp only [q, hj, ite_false]; exact Nat.one_pos⟩
  obtain ⟨a, P₁, cell, _, _, hFam, ha, ha1, _, hreg, _, _, hirreg⟩ :=
    hmain V P_seed hP_eq hP_card ((le_max_left N₀ t₀).trans hn) χ
  have hsub_irreg : irregularPolyadCliques P₁ cell a k δk (r a) H.edges ⊆
      irregularColoredCliques P₁ cell a k δk (r a) (χ k) := by
    intro M hM
    rcases mem_irregularPolyadCliques.mp hM with ⟨Phat, hPhat, hnotH, hMK⟩
    refine mem_irregularColoredCliques.mpr ⟨Phat, hPhat, fun hall ↦ hnotH ?_, hMK⟩
    let b₁ : Fin (q k) := ⟨1, by simp [q]⟩
    have hreg1 := hall b₁
    have hfilt_eq : ((polyadSupportedCliques P₁ k Phat).filter fun e ↦ χ k e = b₁) =
        H.edges ∩ polyadSupportedCliques P₁ k Phat := by
      ext e
      simp only [mem_filter, mem_inter, χ, b₁, dite_true, Fin.mk.injEq]
      by_cases he : e ∈ H.edges <;> simp [he]
    rw [isPolyadSelfRegular_iff, isPolyadRegular_iff] at hreg1 ⊢
    intro Q hQ hpos hbig
    have hUsub : (univ.biUnion fun s ↦ polyadSupportedCliques P₁ k (Q s)) ⊆
        polyadSupportedCliques P₁ k Phat :=
      biUnion_subset.mpr fun s _ ↦ polyadSupportedCliques_mono (hQ s)
    have hIntU : ((polyadSupportedCliques P₁ k Phat).filter fun e ↦ χ k e = b₁) ∩
          (univ.biUnion fun s ↦ polyadSupportedCliques P₁ k (Q s)) =
        H.edges ∩ (univ.biUnion fun s ↦ polyadSupportedCliques P₁ k (Q s)) := by
      rw [hfilt_eq, inter_assoc, inter_eq_right.mpr hUsub]
    have hIntP : ((polyadSupportedCliques P₁ k Phat).filter fun e ↦ χ k e = b₁) ∩
          polyadSupportedCliques P₁ k Phat =
        H.edges ∩ polyadSupportedCliques P₁ k Phat := by
      rw [hfilt_eq, inter_assoc, inter_self]
    have hspec := hreg1 Q hQ hpos hbig
    rwa [hIntU, hIntP] at hspec
  have hirreg_H : (#(irregularPolyadCliques P₁ cell a k δk (r a) H.edges) : ℝ) ≤
      δk * ((Fintype.card V).choose k : ℝ) :=
    (Nat.cast_le.mpr (card_le_card hsub_irreg)).trans hirreg
  exact UniformHypergraph.admitsRegularPolyadicPartition_iff.mpr
    ⟨a, P₁, cell, hFam, ha1, fun j hj ↦ (ha.1 j hj).2, hreg, hirreg_H⟩

end MainTheoremProof

end TauCeti
