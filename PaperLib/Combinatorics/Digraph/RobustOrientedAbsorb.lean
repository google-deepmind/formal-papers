module

public import PaperLib.Combinatorics.Digraph.OrientedAbsorbSlots

import PaperLib.Combinatorics.HypergraphRegularity.AbsorbingPath
import PaperLib.Combinatorics.HypergraphRegularity.RobustTupleSampler
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Common-In-Neighbor Expansion and Switch-Rich Oriented-Path Absorbers

This module develops (under standard Lean axioms) common-in-neighbor robust expansion, sink-swap
chains, and Case 1
(switch-rich segments) of the oriented-path absorbing theorem on top of the slotted oriented-path
frame in `PaperLib.Combinatorics.Digraph.OrientedAbsorbSlots`:

1. **Common-in-neighbor robust expansion and sink-swap chains**:
   `Digraph.isRobustExpander_of_symm`, `Digraph.robustOutNeighborhood_eq_univ_of_gt`,
   `Digraph.robustInNeighborhood_eq_univ_of_gt`, `Digraph.count_snoc_tuples`,
   `Digraph.snoc_injective_of_ne`, `Digraph.commonInAdj`, `Digraph.robustCommonInStep`,
   `Digraph.robustOut_robustIn_subset_robustCommonInStep`, `Digraph.IsSinkSwapChain`, and
   `Digraph.card_sinkSwapChains_ge`.
2. **Switch-rich oriented-path absorbers**:
   `Digraph.exists_orientedPath_absorber_of_many_sinks` and
   `Digraph.exists_orientedPath_absorber_of_many_switches` (via `Digraph.reverse` duality), plus
   nontrivial positive and negative witnesses on `Fin 4`.

## Main declarations

- `Digraph.isRobustExpander_of_symm`, `Digraph.robustOutNeighborhood_eq_univ_of_gt`,
  `Digraph.robustInNeighborhood_eq_univ_of_gt`, `Digraph.count_snoc_tuples`,
  `Digraph.snoc_injective_of_ne`
- `Digraph.commonInAdj`, `Digraph.robustCommonInStep`,
  `Digraph.robustOut_robustIn_subset_robustCommonInStep`, `Digraph.IsSinkSwapChain`,
  `Digraph.card_sinkSwapChains_ge`
- `Digraph.exists_orientedPath_absorber_of_many_sinks`,
  `Digraph.exists_orientedPath_absorber_of_many_switches`
-/

public section

open Finset

namespace Digraph

/-! ### Section 1: Common-In-Neighbor Robust Expansion and Sink-Swap Chains -/

section CommonInExpansion

lemma ncard_inNeighborSet_inter_eq_card_filter {V : Type*} (D : Digraph V)
    [DecidableRel D.Adj] (v : V) (S : Finset V) :
    (D.inNeighborSet v ∩ (S : Set V)).ncard = #(S.filter fun u ↦ D.Adj u v) := by
  rw [← Set.ncard_coe_finset]; congr 1; ext u; simp [and_comm]

lemma ncard_outNeighborSet_inter_eq_card_filter {V : Type*} (D : Digraph V)
    [DecidableRel D.Adj] (u : V) (S : Finset V) :
    (D.outNeighborSet u ∩ (S : Set V)).ncard = #(S.filter fun v ↦ D.Adj u v) := by
  rw [← Set.ncard_coe_finset]; congr 1; ext v; simp [and_comm]

/-- Symmetric derivation of two-sided `(ν'', ν'', 2 * τ)`-robust expansion (`ν'' = min (ν ^ 2 / 2)
((η - 2 * τ) / 2)`) from `(ν, τ)`-out-expansion of `D` or `D.reverse` and minimum semidegree
`η * |V|`. -/
theorem isRobustExpander_of_symm {V : Type*} [Fintype V] {D : Digraph V} {ν τ η : ℝ}
    (hD : D.IsRobustOutExpander ν τ ∨ D.reverse.IsRobustOutExpander ν τ)
    (hdeg : η * (Fintype.card V : ℝ) ≤ (D.minSemidegree : ℝ))
    (hν0 : 0 < ν) (hν4 : ν ≤ 1 / 4) (hντ : ν ≤ τ) (hτη : 2 * τ < η)
    (hντη : ν ^ 2 / 2 < τ * η) :
    D.IsRobustExpander (min (ν ^ 2 / 2) ((η - 2 * τ) / 2))
      (min (ν ^ 2 / 2) ((η - 2 * τ) / 2)) (2 * τ) := by
  have hbase : D.IsRobustExpander (ν ^ 2 / 2) (ν ^ 2 / 2) (2 * τ) := by
    rcases hD with hDout | hDrev
    · exact hDout.isRobustExpander_of_minSemidegree hdeg hν0 hντ hτη hντη (by linarith)
    · exact isRobustExpander_reverse_iff.mp (hDrev.isRobustExpander_of_minSemidegree
        (by rwa [minSemidegree_reverse]) hν0 hντ hτη hντη (by linarith))
  exact hbase.mono le_rfl (min_le_left _ _) (min_le_left _ _) le_rfl

/-- When `(1 - τ') * |V| < #S` and `ν' + τ' ≤ η`, every vertex lies in
`D.robustOutNeighborhood ν' S`. -/
theorem robustOutNeighborhood_eq_univ_of_gt {V : Type*} [Fintype V] {D : Digraph V}
    {ν' τ' η : ℝ} (hdeg : η * (Fintype.card V : ℝ) ≤ (D.minSemidegree : ℝ))
    (hν' : ν' + τ' ≤ η) {S : Finset V} (hS : (1 - τ') * (Fintype.card V : ℝ) < (#S : ℝ)) :
    D.robustOutNeighborhood ν' S = univ := by
  classical
  ext v; simp only [mem_robustOutNeighborhood_iff, mem_univ, iff_true,
    ncard_inNeighborSet_inter_eq_card_filter]
  have : Nonempty V := ⟨v⟩
  have hv_deg : η * (Fintype.card V : ℝ) ≤ (#(univ.filter fun u ↦ D.Adj u v) : ℝ) := by
    rw [← D.inDegree_eq_card_filter v]; exact (real_le_minSemidegree_iff.mp hdeg v).2
  have hsdiff : (#(univ \ S) : ℝ) < τ' * (Fintype.card V : ℝ) := by
    have h1 : #(univ \ S) + #S = Fintype.card V := by
      rw [card_sdiff_of_subset (subset_univ S), card_univ]
      exact Nat.sub_add_cancel (card_le_univ S)
    have h2 : (#(univ \ S) : ℝ) + (#S : ℝ) = (Fintype.card V : ℝ) := by exact_mod_cast h1
    linarith
  have hsub : (univ.filter fun u ↦ D.Adj u v) \ (univ \ S) ⊆ S.filter fun u ↦ D.Adj u v := by
    intro u hu; rcases mem_sdiff.mp hu with ⟨hu1, hu2⟩
    exact mem_filter.mpr ⟨by by_contra h3; exact hu2 (mem_sdiff.mpr ⟨mem_univ _, h3⟩),
      (mem_filter.mp hu1).2⟩
  have hcard : (#(univ.filter fun u ↦ D.Adj u v) : ℝ) ≤
      (#(S.filter fun u ↦ D.Adj u v) : ℝ) + (#(univ \ S) : ℝ) := by
    have := card_sdiff_add_card_inter (univ.filter fun u ↦ D.Adj u v) (univ \ S)
    have := card_le_card (inter_subset_right (s₁ := univ.filter fun u ↦ D.Adj u v) (s₂ := univ \ S))
    have := card_le_card hsub
    exact_mod_cast (by omega : #(univ.filter fun u ↦ D.Adj u v) ≤
      #(S.filter fun u ↦ D.Adj u v) + #(univ \ S))
  have := mul_le_mul_of_nonneg_right hν' (Nat.cast_nonneg (Fintype.card V)); linarith

/-- Dual of `robustOutNeighborhood_eq_univ_of_gt` for `robustInNeighborhood`. -/
theorem robustInNeighborhood_eq_univ_of_gt {V : Type*} [Fintype V] {D : Digraph V}
    {ν' τ' η : ℝ} (hdeg : η * (Fintype.card V : ℝ) ≤ (D.minSemidegree : ℝ))
    (hν' : ν' + τ' ≤ η) {S : Finset V} (hS : (1 - τ') * (Fintype.card V : ℝ) < (#S : ℝ)) :
    D.robustInNeighborhood ν' S = univ := by
  rw [← robustOutNeighborhood_reverse]
  exact robustOutNeighborhood_eq_univ_of_gt (D := D.reverse) (by rwa [minSemidegree_reverse]) hν' hS

/-- Reusable `Fin.snoc` tuple-extension counting lower bound. -/
theorem count_snoc_tuples {V : Type*} [Fintype V] {m : ℕ}
    (P : ∀ s : ℕ, (Fin s → V) → Prop) [∀ s, DecidablePred (P s)]
    {M : ℝ} (hM : 0 ≤ M) (h0 : P 0 Fin.elim0)
    (hstep : ∀ s, s < m → ∀ f : Fin s → V, P s f →
      M ≤ (#(univ.filter fun v : V ↦ P (s + 1) (Fin.snoc f v)) : ℝ)) :
    M ^ m ≤ (#(univ.filter (P m)) : ℝ) := by
  classical
  induction m with
  | zero =>
    simp only [pow_zero]
    exact_mod_cast (Finset.card_pos.mpr ⟨Fin.elim0, mem_filter.mpr ⟨mem_univ _, h0⟩⟩)
  | succ m ih =>
    have hprev := ih (fun s hs f hf ↦ hstep s (Nat.lt_succ_of_lt hs) f hf)
    let S := univ.filter (P m)
    let Sig := S.sigma fun f ↦ univ.filter fun v : V ↦ P (m + 1) (Fin.snoc f v)
    let φ : (Σ _ : Fin m → V, V) → (Fin (m + 1) → V) := fun q ↦ Fin.snoc q.1 q.2
    have hinj : Set.InjOn φ (Sig : Set _) := fun ⟨f₁, v₁⟩ _ ⟨f₂, v₂⟩ _ heq ↦ by
      have hv : v₁ = v₂ := by simpa [φ] using congrFun heq (Fin.last m)
      have hf : f₁ = f₂ := funext fun i ↦ by simpa [φ] using congrFun heq i.castSucc
      subst hf; subst hv; rfl
    have hmaps : Set.MapsTo φ (Sig : Set _) ((univ.filter (P (m + 1))) : Set _) :=
      fun ⟨_, _⟩ hq ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_sigma.mp hq).2).2⟩
    have hle : #Sig ≤ #(univ.filter (P (m + 1))) := card_le_card_of_injOn φ hmaps hinj
    have hmul : (#S : ℝ) * M ≤ (#Sig : ℝ) := by
      rw [Finset.card_sigma, Nat.cast_sum]
      calc (#S : ℝ) * M = ∑ _f ∈ S, M := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ f ∈ S, (#(univ.filter fun v : V ↦ P (m + 1) (Fin.snoc f v)) : ℝ) :=
              sum_le_sum fun f hf ↦ hstep m (Nat.lt_succ_self m) f (mem_filter.mp hf).2
    rw [pow_succ]
    exact ((mul_le_mul_of_nonneg_right hprev hM).trans hmul).trans (Nat.cast_le.mpr hle)

/-- Appending a fresh element via `Fin.snoc` preserves injectivity. -/
theorem snoc_injective_of_ne {V : Type*} {s : ℕ} {f : Fin s → V} {w : V}
    (hf : Function.Injective f) (hw : ∀ a : Fin s, f a ≠ w) :
    Function.Injective (Fin.snoc f w) := fun a b ↦
  Fin.lastCases
    (Fin.lastCases (fun _ ↦ rfl) (fun b' hab ↦ (hw b' (by simpa using hab.symm)).elim) b)
    (fun a' ↦ Fin.lastCases (fun hab ↦ (hw a' (by simpa using hab)).elim)
      (fun b' hab ↦ congrArg Fin.castSucc (hf (by simpa using hab))) b) a

/-- Undirected common-in-neighbor relation `G^-_c`: distinct vertices `x ≠ y` sharing at least
`c * |V|` common `D`-in-neighbors. -/
def commonInAdj {V : Type*} [Fintype V] (D : Digraph V) (c : ℝ) (x y : V) : Prop :=
  x ≠ y ∧ c * (Fintype.card V : ℝ) ≤ ((D.inNeighborSet x ∩ D.inNeighborSet y).ncard : ℝ)

lemma commonInAdj_def {V : Type*} [Fintype V] (D : Digraph V) (c : ℝ) (x y : V) :
    D.commonInAdj c x y =
      (x ≠ y ∧ c * (Fintype.card V : ℝ) ≤ ((D.inNeighborSet x ∩ D.inNeighborSet y).ncard : ℝ)) := by
  rfl

@[simp, grind =] theorem commonInAdj_iff {V : Type*} [Fintype V] {D : Digraph V}
    {c : ℝ} {x y : V} :
    D.commonInAdj c x y ↔
      x ≠ y ∧ c * (Fintype.card V : ℝ) ≤ ((D.inNeighborSet x ∩ D.inNeighborSet y).ncard : ℝ) :=
  Iff.rfl

theorem commonInAdj_iff_card_filter {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    {c : ℝ} {x y : V} :
    D.commonInAdj c x y ↔
      x ≠ y ∧ c * (Fintype.card V : ℝ) ≤ (#(univ.filter fun u ↦ D.Adj u x ∧ D.Adj u y) : ℝ) := by
  rw [commonInAdj_def]
  have hnc : (D.inNeighborSet x ∩ D.inNeighborSet y).ncard =
      #(univ.filter fun u ↦ D.Adj u x ∧ D.Adj u y) := by
    rw [← Set.ncard_coe_finset]; congr 1; ext u; simp
  rw [hnc]

theorem commonInAdj_symm {V : Type*} [Fintype V] {D : Digraph V} {c : ℝ} {x y : V}
    (h : D.commonInAdj c x y) : D.commonInAdj c y x := by
  rw [commonInAdj_def] at h ⊢; exact ⟨h.1.symm, by rw [Set.inter_comm]; exact h.2⟩

/-- Robust common-in-neighbor step `RN^{G^-_c}_{c_deg}(X)`: vertices `y` adjacent in
`commonInAdj D c` to at least `c_deg * |V|` vertices `x ∈ X`. -/
noncomputable def robustCommonInStep {V : Type*} [Fintype V] (D : Digraph V)
    (c c_deg : ℝ) (X : Finset V) : Finset V :=
  (Set.toFinite
    {y : V | c_deg * (Fintype.card V : ℝ) ≤
      (((X : Set V) ∩ {x : V | D.commonInAdj c x y}).ncard : ℝ)}).toFinset

lemma robustCommonInStep_def {V : Type*} [Fintype V] (D : Digraph V)
    (c c_deg : ℝ) (X : Finset V) :
    D.robustCommonInStep c c_deg X =
      (Set.toFinite
        {y : V | c_deg * (Fintype.card V : ℝ) ≤
          (((X : Set V) ∩ {x : V | D.commonInAdj c x y}).ncard : ℝ)}).toFinset := by
  rfl

@[simp, grind =] theorem mem_robustCommonInStep_iff {V : Type*} [Fintype V] {D : Digraph V}
    {c c_deg : ℝ} {X : Finset V} {y : V} :
    y ∈ D.robustCommonInStep c c_deg X ↔
      c_deg * (Fintype.card V : ℝ) ≤
        (((X : Set V) ∩ {x : V | D.commonInAdj c x y}).ncard : ℝ) :=
  Set.Finite.mem_toFinset _

theorem mem_robustCommonInStep_iff_card_filter {V : Type*} [Fintype V] {D : Digraph V}
    {c c_deg : ℝ} {X : Finset V} {y : V} [DecidablePred fun x ↦ D.commonInAdj c x y] :
    y ∈ D.robustCommonInStep c c_deg X ↔
      c_deg * (Fintype.card V : ℝ) ≤ (#(X.filter fun x ↦ D.commonInAdj c x y) : ℝ) := by
  rw [mem_robustCommonInStep_iff]
  have hnc : ((X : Set V) ∩ {x : V | D.commonInAdj c x y}).ncard =
      #(X.filter fun x ↦ D.commonInAdj c x y) := by
    rw [← Set.ncard_coe_finset]; congr 1; ext x; simp
  rw [hnc]

/-- **Double-counting bridge from `RN^+ ∘ RN^-` to common-in-neighbor robust step**: whenever
`0 < ν'` and `4 / ν' ^ 2 ≤ |V|`, every `y ∈ RN^+_{ν'}(RN^-_{ν'}(X))` has at least
`(ν' ^ 2 / 4) * |V|` vertices `x ∈ X` with `D.commonInAdj (ν' ^ 2 / 2) x y`. -/
theorem robustOut_robustIn_subset_robustCommonInStep {V : Type*} [Fintype V] (D : Digraph V)
    {ν' : ℝ} (hν' : 0 < ν') (hn : 4 / ν' ^ 2 ≤ (Fintype.card V : ℝ)) (X : Finset V) :
    D.robustOutNeighborhood ν' (D.robustInNeighborhood ν' X) ⊆
      D.robustCommonInStep (ν' ^ 2 / 2) (ν' ^ 2 / 4) X := by
  classical
  set n : ℝ := (Fintype.card V : ℝ)
  have h1_le : 1 ≤ (ν' ^ 2 / 4) * n := by
    have := (div_le_iff₀ (by positivity : 0 < ν' ^ 2)).mp hn; linarith
  have hn_pos : 0 < n := pos_of_mul_pos_right (a := ν' ^ 2 / 4) (by linarith) (by positivity)
  intro y hy
  rw [mem_robustCommonInStep_iff_card_filter]
  let R : Finset V := D.robustInNeighborhood ν' X
  let InY : Finset V := univ.filter fun u ↦ D.Adj u y
  have hyR : ν' * n ≤ (#(R.filter fun u ↦ D.Adj u y) : ℝ) := by
    simpa [ncard_inNeighborSet_inter_eq_card_filter, n] using mem_robustOutNeighborhood_iff.mp hy
  let cnt : V → ℕ := fun x ↦ #(univ.filter fun u ↦ D.Adj u x ∧ D.Adj u y)
  have hsum_eq : ∑ x ∈ X, cnt x = ∑ u ∈ InY, #(X.filter fun x ↦ D.Adj u x) := by
    have h1 : ∀ x : V, cnt x = #(InY.filter fun u ↦ D.Adj u x) := fun x ↦
      congrArg Finset.card (by ext u; simp [InY, and_comm])
    simp_rw [h1, card_filter]; rw [sum_comm]
  have hsub_R : R.filter (fun u ↦ D.Adj u y) ⊆ InY := fun u hu ↦
    mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2⟩
  have hsum_lb : ν' ^ 2 * n ^ 2 ≤ ∑ x ∈ X, (cnt x : ℝ) := by
    rw [← Nat.cast_sum, hsum_eq, Nat.cast_sum]
    calc ν' ^ 2 * n ^ 2 = (ν' * n) * (ν' * n) := by ring
      _ ≤ (#(R.filter fun u ↦ D.Adj u y) : ℝ) * (ν' * n) :=
            mul_le_mul_of_nonneg_right hyR (by positivity)
      _ = ∑ _u ∈ R.filter (fun u ↦ D.Adj u y), (ν' * n) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ u ∈ R.filter (fun u ↦ D.Adj u y), (#(X.filter fun x ↦ D.Adj u x) : ℝ) :=
            sum_le_sum fun u hu ↦ by
              simpa [ncard_outNeighborSet_inter_eq_card_filter, n] using
                mem_robustInNeighborhood_iff.mp (mem_filter.mp hu).1
      _ ≤ ∑ u ∈ InY, (#(X.filter fun x ↦ D.Adj u x) : ℝ) :=
            sum_le_sum_of_subset_of_nonneg hsub_R fun _ _ _ ↦ Nat.cast_nonneg _
  let GoodAll : Finset V := X.filter fun x ↦ (ν' ^ 2 / 2) * n ≤ (cnt x : ℝ)
  have hsum_ub : ∑ x ∈ X, (cnt x : ℝ) ≤ (#GoodAll : ℝ) * n + (ν' ^ 2 / 2) * n ^ 2 := by
    have hsplit : ∑ x ∈ X \ GoodAll, (cnt x : ℝ) + ∑ x ∈ GoodAll, (cnt x : ℝ) =
        ∑ x ∈ X, (cnt x : ℝ) := sum_sdiff (filter_subset _ X)
    have h1 : ∑ x ∈ GoodAll, (cnt x : ℝ) ≤ (#GoodAll : ℝ) * n :=
      (sum_le_sum fun x _ ↦ Nat.cast_le.mpr ((card_filter_le _ _).trans_eq card_univ)).trans_eq
        (by rw [sum_const, nsmul_eq_mul])
    have h2 : ∑ x ∈ X \ GoodAll, (cnt x : ℝ) ≤ (ν' ^ 2 / 2) * n ^ 2 := by
      calc ∑ x ∈ X \ GoodAll, (cnt x : ℝ)
          ≤ ∑ _x ∈ X \ GoodAll, ((ν' ^ 2 / 2) * n) := sum_le_sum fun x hx ↦ by
              linarith [show ¬ (ν' ^ 2 / 2) * n ≤ (cnt x : ℝ) from
                fun h ↦ (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1, h⟩)]
        _ = (#(X \ GoodAll) : ℝ) * ((ν' ^ 2 / 2) * n) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ n * ((ν' ^ 2 / 2) * n) :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (by positivity)
        _ = (ν' ^ 2 / 2) * n ^ 2 := by ring
    linarith
  have hGoodAll_lb : (ν' ^ 2 / 2) * n ≤ (#GoodAll : ℝ) :=
    le_of_mul_le_mul_right (by nlinarith) hn_pos
  have hsub_good : GoodAll.erase y ⊆ X.filter fun x ↦ D.commonInAdj (ν' ^ 2 / 2) x y := by
    intro x hx; rcases mem_erase.mp hx with ⟨hxy, hxG⟩
    rcases mem_filter.mp hxG with ⟨hxX, hxcnt⟩
    exact mem_filter.mpr ⟨hxX, (commonInAdj_iff_card_filter D).mpr ⟨hxy, hxcnt⟩⟩
  have herase : (#GoodAll : ℝ) - 1 ≤ (#(GoodAll.erase y) : ℝ) := by
    by_cases hyG : y ∈ GoodAll
    · have h1r : (#(GoodAll.erase y) : ℝ) + 1 = (#GoodAll : ℝ) := by
        exact_mod_cast card_erase_add_one hyG
      linarith
    · rw [erase_eq_of_notMem hyG]; linarith
  have hle_filt : (#(GoodAll.erase y) : ℝ) ≤
      (#(X.filter fun x ↦ D.commonInAdj (ν' ^ 2 / 2) x y) : ℝ) :=
    Nat.cast_le.mpr (card_le_card hsub_good)
  linarith

private lemma iter_robustCommonInStep_eq_univ {V : Type*} [Fintype V] {D : Digraph V}
    {ν'' τ η : ℝ} (hexp : D.IsRobustExpander ν'' ν'' (2 * τ))
    (hdeg : η * (Fintype.card V : ℝ) ≤ (D.minSemidegree : ℝ))
    (hν''0 : 0 < ν'') (hν''1 : ν'' ≤ 1) (hν''η : ν'' + 2 * τ ≤ η) (h4τ : 4 * τ < 1)
    (hτ0 : 0 < τ) (hn : 4 / ν'' ^ 2 ≤ (Fintype.card V : ℝ))
    {D_0 : ℕ} (hD0 : Nat.ceil (1 / (2 * ν'')) + 2 ≤ D_0) (w : V)
    [DecidablePred fun x ↦ D.commonInAdj (ν'' ^ 2 / 2) w x] :
    (D.robustCommonInStep (ν'' ^ 2 / 2) (ν'' ^ 2 / 4))^[D_0 - 1]
      (univ.filter fun x ↦ D.commonInAdj (ν'' ^ 2 / 2) w x) = univ := by
  classical
  set n : ℝ := (Fintype.card V : ℝ)
  have h1_le : 1 ≤ (ν'' ^ 2 / 4) * n := by
    have := (div_le_iff₀ (by positivity : 0 < ν'' ^ 2)).mp hn; linarith
  have hn_nn : 0 ≤ n := Nat.cast_nonneg _
  have hν''_sq : ν'' ^ 2 ≤ 1 := by nlinarith
  have hn_ge4 : 4 ≤ n := by nlinarith
  have hν''n_gt1 : 1 < ν'' * n := by nlinarith
  have : Nonempty V := ⟨w⟩
  let Step := D.robustCommonInStep (ν'' ^ 2 / 2) (ν'' ^ 2 / 4)
  let A₀ : Finset V := univ.filter fun x ↦ D.commonInAdj (ν'' ^ 2 / 2) w x
  have hA₀_lb : 2 * τ * n ≤ (#A₀ : ℝ) := by
    let InW : Finset V := univ.filter fun u ↦ D.Adj u w
    have hInW_deg : η * n ≤ (#InW : ℝ) := by
      rw [← D.inDegree_eq_card_filter w]; exact (real_le_minSemidegree_iff.mp hdeg w).2
    let RN := D.robustOutNeighborhood ν'' InW
    have hsub : RN.erase w ⊆ A₀ := by
      intro y hy; rcases mem_erase.mp hy with ⟨hyw, hyRN⟩
      refine mem_filter.mpr ⟨mem_univ _, (commonInAdj_iff_card_filter D).mpr ⟨hyw.symm, ?_⟩⟩
      have h1 : ν'' * n ≤ (#(InW.filter fun u ↦ D.Adj u y) : ℝ) := by
        simpa [ncard_inNeighborSet_inter_eq_card_filter, n] using
          mem_robustOutNeighborhood_iff.mp hyRN
      have h2 : InW.filter (fun u ↦ D.Adj u y) = univ.filter fun u ↦ D.Adj u w ∧ D.Adj u y := by
        ext u; simp [InW]
      rw [← h2]; exact (mul_le_mul_of_nonneg_right (by nlinarith) hn_nn).trans h1
    have hRN_lb : 2 * τ * n + 1 ≤ (#RN : ℝ) := by
      by_cases hbig : (1 - 2 * τ) * n < (#InW : ℝ)
      · dsimp only [RN]
        rw [robustOutNeighborhood_eq_univ_of_gt hdeg hν''η hbig, card_univ]; nlinarith
      · push Not at hbig
        have hInW_lo : 2 * τ * n ≤ (#InW : ℝ) := by nlinarith
        have hexp1 : (#InW : ℝ) + ν'' * n ≤ (#RN : ℝ) :=
          isRobustParamOutExpander_iff.mp (isRobustExpander_iff.mp hexp).1 InW hInW_lo hbig
        linarith
    have herase : (#RN : ℝ) - 1 ≤ (#(RN.erase w) : ℝ) := by
      by_cases hwRN : w ∈ RN
      · have h1r : (#(RN.erase w) : ℝ) + 1 = (#RN : ℝ) := by exact_mod_cast card_erase_add_one hwRN
        linarith
      · rw [erase_eq_of_notMem hwRN]; linarith
    have := Nat.cast_le (α := ℝ).mpr (card_le_card hsub); linarith
  have hStep_grow : ∀ X : Finset V, 2 * τ * n ≤ (#X : ℝ) →
      Step X = univ ∨ (#X : ℝ) + 2 * ν'' * n ≤ (#(Step X) : ℝ) := by
    intro X hX
    have hsub := robustOut_robustIn_subset_robustCommonInStep D hν''0 hn X
    let Y := D.robustInNeighborhood ν'' X
    have hY_or : Y = univ ∨ (#X : ℝ) + ν'' * n ≤ (#Y : ℝ) := by
      by_cases hbig : (1 - 2 * τ) * n < (#X : ℝ)
      · exact Or.inl (robustInNeighborhood_eq_univ_of_gt hdeg hν''η hbig)
      · exact Or.inr (isRobustParamInExpander_iff.mp (isRobustExpander_iff.mp hexp).2 X hX
          (not_lt.mp hbig))
    rcases hY_or with hY_univ | hY_grow
    · left
      have hOut : D.robustOutNeighborhood ν'' Y = univ :=
        robustOutNeighborhood_eq_univ_of_gt hdeg hν''η (by
          rw [hY_univ, card_univ]; change (1 - 2 * τ) * n < n; nlinarith)
      exact eq_univ_iff_forall.mpr fun v ↦ hsub (hOut ▸ mem_univ v)
    · by_cases hbigY : (1 - 2 * τ) * n < (#Y : ℝ)
      · left
        have hOut : D.robustOutNeighborhood ν'' Y = univ :=
          robustOutNeighborhood_eq_univ_of_gt hdeg hν''η hbigY
        exact eq_univ_iff_forall.mpr fun v ↦ hsub (hOut ▸ mem_univ v)
      · right
        have hexp2 := isRobustParamOutExpander_iff.mp (isRobustExpander_iff.mp hexp).1 Y
          (by nlinarith) (not_lt.mp hbigY)
        have hle := Nat.cast_le (α := ℝ).mpr (card_le_card hsub); linarith
  let A : ℕ → Finset V := fun k ↦ Step^[k] A₀
  have hiter : ∀ k : ℕ, A k = univ ∨ (#A₀ : ℝ) + (k : ℝ) * (2 * ν'' * n) ≤ (#(A k) : ℝ) := by
    intro k; induction k with
    | zero => right; simp [A]
    | succ k ih =>
      have hsucc : A (k + 1) = Step (A k) := Function.iterate_succ_apply' Step k A₀
      rcases ih with huniv | hgrow
      · left; rw [hsucc]
        rcases hStep_grow (A k) (by rw [huniv, card_univ]; nlinarith) with h1 | h2
        · exact h1
        · rw [huniv, card_univ] at h2
          have := Nat.cast_le (α := ℝ).mpr (card_le_univ (Step univ)); nlinarith
      · have hk_nn : (0 : ℝ) ≤ (k : ℝ) * (2 * ν'' * n) := by positivity
        rcases hStep_grow (A k) (by linarith) with h1 | h2
        · left; rwa [hsucc]
        · right; rw [hsucc]; push_cast; linarith
  have hfin : Step^[D_0 - 1] A₀ = univ := by
    rcases hiter (D_0 - 1) with huniv | hgrow
    · exact huniv
    · exfalso
      have hk_gt : 1 / (2 * ν'') < ((D_0 - 1 : ℕ) : ℝ) :=
        lt_of_le_of_lt (Nat.le_ceil _) (Nat.cast_lt.mpr (by omega))
      have hmul : n < ((D_0 - 1 : ℕ) : ℝ) * (2 * ν'' * n) := by
        have := (div_lt_iff₀ (by positivity : 0 < 2 * ν'')).mp hk_gt; nlinarith
      have hle_n : (#(A (D_0 - 1)) : ℝ) ≤ n := Nat.cast_le.mpr (card_le_univ _)
      have hA0_nn : (0 : ℝ) ≤ (#A₀ : ℝ) := Nat.cast_nonneg _
      linarith
  convert hfin using 2

/-- A `D_0`-step **sink-swap chain** `g : Fin (3 * D_0) → V` for `(w, c_v, d_v)` avoiding `B`:
coordinates `0 .. D_0 - 1` store `z_{D_0}, ..., z_1` (with `c_v → z_{D_0} ← d_v`), and coordinates
`D_0 + 2 * r`, `D_0 + 2 * r + 1` store `a_r, b_r` satisfying both `a_r → z_{r+1} ← b_r` (base) and
`a_r → z_r ← b_r` (swapped, with `z_0 = w`). -/
def IsSinkSwapChain {V : Type*} (D : Digraph V) {D_0 : ℕ} (hD0 : 1 ≤ D_0)
    (w c_v d_v : V) (B : Finset V) (g : Fin (3 * D_0) → V) : Prop :=
  Function.Injective g ∧ (∀ p : Fin (3 * D_0), g p ≠ w ∧ g p ∉ B) ∧
  D.Adj c_v (g ⟨0, by omega⟩) ∧ D.Adj d_v (g ⟨0, by omega⟩) ∧
  ∀ r : Fin D_0,
    D.Adj (g ⟨D_0 + 2 * r.val, by omega⟩) (g ⟨D_0 - 1 - r.val, by omega⟩) ∧
    D.Adj (g ⟨D_0 + 2 * r.val + 1, by omega⟩) (g ⟨D_0 - 1 - r.val, by omega⟩) ∧
    D.Adj (g ⟨D_0 + 2 * r.val, by omega⟩)
      (if r.val = 0 then w else g ⟨D_0 - r.val, by omega⟩) ∧
    D.Adj (g ⟨D_0 + 2 * r.val + 1, by omega⟩)
      (if r.val = 0 then w else g ⟨D_0 - r.val, by omega⟩)

lemma isSinkSwapChain_def {V : Type*} (D : Digraph V) {D_0 : ℕ} (hD0 : 1 ≤ D_0)
    (w c_v d_v : V) (B : Finset V) (g : Fin (3 * D_0) → V) :
    IsSinkSwapChain D hD0 w c_v d_v B g =
      (Function.Injective g ∧ (∀ p : Fin (3 * D_0), g p ≠ w ∧ g p ∉ B) ∧
        D.Adj c_v (g ⟨0, by omega⟩) ∧ D.Adj d_v (g ⟨0, by omega⟩) ∧
        ∀ r : Fin D_0,
          D.Adj (g ⟨D_0 + 2 * r.val, by omega⟩) (g ⟨D_0 - 1 - r.val, by omega⟩) ∧
          D.Adj (g ⟨D_0 + 2 * r.val + 1, by omega⟩) (g ⟨D_0 - 1 - r.val, by omega⟩) ∧
          D.Adj (g ⟨D_0 + 2 * r.val, by omega⟩)
            (if r.val = 0 then w else g ⟨D_0 - r.val, by omega⟩) ∧
          D.Adj (g ⟨D_0 + 2 * r.val + 1, by omega⟩)
            (if r.val = 0 then w else g ⟨D_0 - r.val, by omega⟩)) := by rfl

@[simp, grind =] theorem isSinkSwapChain_iff {V : Type*} {D : Digraph V} {D_0 : ℕ}
    {hD0 : 1 ≤ D_0} {w c_v d_v : V} {B : Finset V} {g : Fin (3 * D_0) → V} :
    IsSinkSwapChain D hD0 w c_v d_v B g ↔
      Function.Injective g ∧ (∀ p : Fin (3 * D_0), g p ≠ w ∧ g p ∉ B) ∧
        D.Adj c_v (g ⟨0, by omega⟩) ∧ D.Adj d_v (g ⟨0, by omega⟩) ∧
        ∀ r : Fin D_0,
          D.Adj (g ⟨D_0 + 2 * r.val, by omega⟩) (g ⟨D_0 - 1 - r.val, by omega⟩) ∧
          D.Adj (g ⟨D_0 + 2 * r.val + 1, by omega⟩) (g ⟨D_0 - 1 - r.val, by omega⟩) ∧
          D.Adj (g ⟨D_0 + 2 * r.val, by omega⟩)
            (if r.val = 0 then w else g ⟨D_0 - r.val, by omega⟩) ∧
          D.Adj (g ⟨D_0 + 2 * r.val + 1, by omega⟩)
            (if r.val = 0 then w else g ⟨D_0 - r.val, by omega⟩) :=
  Iff.rfl

/-- Dense counting of `D_0`-step sink-swap chains: for every `(w, c_v, d_v)` with at least
`(η ^ 2 / 2) * |V|` common out-neighbors of `(c_v, d_v)`, at least
`(ν'' ^ 2 / 8) ^ (3 * D_0) * |V| ^ (3 * D_0)` chains avoid `B`. -/
theorem card_sinkSwapChains_ge {V : Type*} [Fintype V] {D : Digraph V} {ν'' τ η : ℝ}
    (hexp : D.IsRobustExpander ν'' ν'' (2 * τ))
    (hdeg : η * (Fintype.card V : ℝ) ≤ (D.minSemidegree : ℝ))
    (hν''0 : 0 < ν'') (hν''η : ν'' + 2 * τ ≤ η) (h4τ : 4 * τ < 1) (hτ0 : 0 < τ)
    {D_0 : ℕ} (hD0 : Nat.ceil (1 / (2 * ν'')) + 2 ≤ D_0)
    (B : Finset V) (hB : (#B : ℝ) + 3 * (D_0 : ℝ) + 1 ≤ (ν'' ^ 2 / 8) * (Fintype.card V : ℝ))
    (w c_v d_v : V) [DecidableRel D.Adj]
    (hcd : (η ^ 2 / 2) * (Fintype.card V : ℝ) ≤
      (#(univ.filter fun z ↦ D.Adj c_v z ∧ D.Adj d_v z) : ℝ)) :
    ∃ S : Finset (Fin (3 * D_0) → V),
      (∀ g ∈ S, IsSinkSwapChain D (by omega : 1 ≤ D_0) w c_v d_v B g) ∧
      (ν'' ^ 2 / 8) ^ (3 * D_0) * (Fintype.card V : ℝ) ^ (3 * D_0) ≤ (#S : ℝ) := by
  classical
  set n : ℝ := (Fintype.card V : ℝ)
  have h1D0 : 1 ≤ D_0 := by omega
  have hB0 : (0 : ℝ) ≤ (#B : ℝ) := Nat.cast_nonneg _
  have hD0_r : (2 : ℝ) ≤ (D_0 : ℝ) := by exact_mod_cast (show 2 ≤ D_0 by omega)
  have hn_big : 4 / ν'' ^ 2 ≤ n := by
    rw [div_le_iff₀ (by positivity : 0 < ν'' ^ 2)]; linarith
  have hn_pos : 0 < n := pos_of_mul_pos_right (a := ν'' ^ 2 / 8) (by linarith) (by positivity)
  have hη1 : η ≤ 1 := by
    have : Nonempty V := ⟨w⟩
    have h1 : η * n ≤ n :=
      ((real_le_minSemidegree_iff.mp hdeg w).1).trans
        (by rw [D.outDegree_eq_card_filter w]; exact Nat.cast_le.mpr (card_le_univ _))
    exact le_of_mul_le_mul_right (by linarith) hn_pos
  have hν''1 : ν'' ≤ 1 := by linarith
  set c_in : ℝ := ν'' ^ 2 / 2
  set c_deg : ℝ := ν'' ^ 2 / 4
  have hc_deg_eta : c_deg * n ≤ (η ^ 2 / 2) * n :=
    mul_le_mul_of_nonneg_right (by change ν'' ^ 2 / 4 ≤ η ^ 2 / 2; nlinarith) hn_pos.le
  have hc_deg_in : c_deg * n ≤ c_in * n :=
    mul_le_mul_of_nonneg_right (by change ν'' ^ 2 / 4 ≤ ν'' ^ 2 / 2; nlinarith) hn_pos.le
  let A₀ : Finset V := univ.filter fun x ↦ D.commonInAdj c_in w x
  let Step : Finset V → Finset V := D.robustCommonInStep c_in c_deg
  let A : ℕ → Finset V := fun k ↦ Step^[k] A₀
  have hA_succ : ∀ k : ℕ, A (k + 1) = Step (A k) := fun k ↦ Function.iterate_succ_apply' Step k A₀
  have hA_top : A (D_0 - 1) = univ := by
    have hu := iter_robustCommonInStep_eq_univ hexp hdeg hν''0 hν''1 hν''η h4τ hτ0 hn_big hD0 w
    simpa [A, Step, A₀, c_in, c_deg, Finset.filter_congr_decidable] using hu
  let P : ∀ s : ℕ, (Fin s → V) → Prop := fun s f ↦
    Function.Injective f ∧ (∀ a : Fin s, f a ≠ w ∧ f a ∉ B) ∧
    (∀ h0 : 0 < s, D.Adj c_v (f ⟨0, h0⟩) ∧ D.Adj d_v (f ⟨0, h0⟩)) ∧
    (∀ q : ℕ, ∀ hq : q < min s D_0, f ⟨q, by omega⟩ ∈ A (D_0 - 1 - q)) ∧
    (∀ q : ℕ, ∀ hq : q + 1 < min s D_0,
      D.commonInAdj c_in (f ⟨q + 1, by omega⟩) (f ⟨q, by omega⟩)) ∧
    ∀ u : ℕ, ∀ hu : D_0 + u < s,
      D.Adj (f ⟨D_0 + u, hu⟩) (f ⟨D_0 - 1 - u / 2, by omega⟩) ∧
      D.Adj (f ⟨D_0 + u, hu⟩) (if hr : u / 2 = 0 then w else f ⟨D_0 - u / 2, by omega⟩)
  have hP0 : P 0 Fin.elim0 :=
    ⟨fun a ↦ a.elim0, fun a ↦ a.elim0, fun h ↦ by omega, fun _ h ↦ by simp at h,
      fun _ h ↦ by simp at h, fun _ h ↦ by omega⟩
  have hP_step : ∀ s, s < 3 * D_0 → ∀ f : Fin s → V, P s f →
      (ν'' ^ 2 / 8) * n ≤ (#(univ.filter fun v : V ↦ P (s + 1) (Fin.snoc f v)) : ℝ) := by
    intro s hs f ⟨hfinj, hfav, hf0, hfA, hfG, hfU⟩
    let Used : Finset V := insert w (B ∪ univ.image f)
    have hUsed_le : (#Used : ℝ) ≤ (#B : ℝ) + (s : ℝ) + 1 := by
      have h1 : #Used ≤ (#B + #(univ.image f)) + 1 :=
        (card_insert_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) 1)
      have h2 : #(univ.image f) ≤ s := card_image_le.trans (by simp)
      exact_mod_cast (by omega : #Used ≤ #B + s + 1)
    have hsnoc_lt : ∀ {idx : ℕ} (hidx : idx < s) (v : V),
        Fin.snoc (α := fun _ ↦ V) f v ⟨idx, Nat.lt_succ_of_lt hidx⟩ = f ⟨idx, hidx⟩ :=
      fun {idx} hidx v ↦ by
        change Fin.snoc (α := fun _ ↦ V) f v (⟨idx, hidx⟩ : Fin s).castSucc = f ⟨idx, hidx⟩
        exact Fin.snoc_castSucc _ _ _
    have hsnoc_eq : ∀ (v : V), Fin.snoc (α := fun _ ↦ V) f v ⟨s, Nat.lt_succ_self s⟩ = v := fun v ↦
      Fin.snoc_last _ _
    have hext_from_base : ∀ (Base : Finset V), c_deg * n ≤ (#Base : ℝ) →
        (∀ v ∈ Base, v ∉ Used → P (s + 1) (Fin.snoc f v)) →
        (ν'' ^ 2 / 8) * n ≤ (#(univ.filter fun v : V ↦ P (s + 1) (Fin.snoc f v)) : ℝ) := by
      intro Base hBase hok
      have hsub : Base \ Used ⊆ univ.filter fun v : V ↦ P (s + 1) (Fin.snoc f v) := fun v hv ↦
        mem_filter.mpr ⟨mem_univ _, hok v (mem_sdiff.mp hv).1 (mem_sdiff.mp hv).2⟩
      have h1 := card_sdiff_add_card_inter Base Used
      have h2 := card_le_card (inter_subset_right (s₁ := Base) (s₂ := Used))
      have h3 := card_le_card hsub
      have hdiff_r : (#Base : ℝ) - (#Used : ℝ) ≤
          (#(univ.filter fun v : V ↦ P (s + 1) (Fin.snoc f v)) : ℝ) := by
        have h4 : #Base ≤ #(univ.filter fun v : V ↦ P (s + 1) (Fin.snoc f v)) + #Used := by omega
        have h5 : (#Base : ℝ) ≤
            (#(univ.filter fun v : V ↦ P (s + 1) (Fin.snoc f v)) : ℝ) + (#Used : ℝ) := by
          exact_mod_cast h4
        linarith
      have hs_r : (s : ℝ) ≤ 3 * (D_0 : ℝ) := by exact_mod_cast hs.le
      dsimp [c_deg] at hBase; linarith
    have hmkP : ∀ (v : V), v ∉ Used →
        (s = 0 → D.Adj c_v v ∧ D.Adj d_v v) →
        (s < D_0 → v ∈ A (D_0 - 1 - s)) →
        (∀ hs0 : 0 < s, s < D_0 → D.commonInAdj c_in v (f ⟨s - 1, by omega⟩)) →
        (∀ hge : D_0 ≤ s,
          let u := s - D_0
          D.Adj v (f ⟨D_0 - 1 - u / 2, by omega⟩) ∧
          D.Adj v (if hr : u / 2 = 0 then w else f ⟨D_0 - u / 2, by omega⟩)) →
        P (s + 1) (Fin.snoc f v) := by
      intro v hvU hv0 hvA hvG hvD
      have hvw : v ≠ w := fun h ↦ hvU (h ▸ mem_insert_self _ _)
      have hvB : v ∉ B := fun h ↦ hvU (mem_insert_of_mem (mem_union_left _ h))
      have hvf : ∀ a : Fin s, f a ≠ v := fun a h ↦
        hvU (mem_insert_of_mem (mem_union_right _ (h ▸ mem_image_of_mem f (mem_univ a))))
      refine ⟨snoc_injective_of_ne hfinj hvf,
        fun a ↦ Fin.lastCases (by simpa using ⟨hvw, hvB⟩) (fun a' ↦ by simpa using hfav a') a,
        ?_, ?_, ?_, ?_⟩
      · intro _
        by_cases hs0 : s = 0
        · subst hs0
          have h0 : (⟨0, Nat.zero_lt_one⟩ : Fin 1) = Fin.last 0 := rfl
          rw [h0, Fin.snoc_last]; exact hv0 rfl
        · rw [hsnoc_lt (by omega) v]; exact hf0 (by omega)
      · intro q hq
        by_cases hqs : q = s
        · subst hqs; rw [hsnoc_eq]; exact hvA (by omega)
        · rw [hsnoc_lt (by omega) v]; exact hfA q (by omega)
      · intro q hq
        by_cases hqs : q + 1 = s
        · have hs_lt : s < D_0 := by omega
          have h1 : (⟨q + 1, by omega⟩ : Fin (s + 1)) = ⟨s, Nat.lt_succ_self s⟩ :=
            Fin.ext (by dsimp; omega)
          have h2 : (⟨q, by omega⟩ : Fin (s + 1)) = ⟨s - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [h1, hsnoc_eq, h2, hsnoc_lt (by omega) v]; exact hvG (by omega) hs_lt
        · rw [hsnoc_lt (by omega) v, hsnoc_lt (by omega) v]; exact hfG q (by omega)
      · intro u hu
        by_cases hus : D_0 + u = s
        · have hu_eq : u = s - D_0 := by omega
          subst hu_eq
          have h1 : (⟨D_0 + (s - D_0), hu⟩ : Fin (s + 1)) = ⟨s, Nat.lt_succ_self s⟩ :=
            Fin.ext (by dsimp; omega)
          rw [h1, hsnoc_eq, hsnoc_lt (by omega) v]
          rcases hvD (by omega) with ⟨hd1, hd2⟩
          refine ⟨hd1, ?_⟩
          split_ifs with hr
          · simpa [hr] using hd2
          · rw [hsnoc_lt (by omega) v]; simpa [hr] using hd2
        · rw [hsnoc_lt (by omega) v, hsnoc_lt (by omega) v]
          rcases hfU u (by omega) with ⟨hd1, hd2⟩
          refine ⟨hd1, ?_⟩
          split_ifs with hr
          · simpa [hr] using hd2
          · rw [hsnoc_lt (by omega) v]; simpa [hr] using hd2
    by_cases hs0 : s = 0
    · subst hs0
      refine hext_from_base (univ.filter fun v ↦ D.Adj c_v v ∧ D.Adj d_v v)
        (hc_deg_eta.trans hcd) fun v hv hvU ↦ hmkP v hvU (fun _ ↦ (mem_filter.mp hv).2)
        (fun _ ↦ by simp [hA_top]) (fun h ↦ by omega) (fun h ↦ by omega)
    · by_cases hsD : s < D_0
      · have hprev := hfA (s - 1) (by omega)
        rw [show D_0 - 1 - (s - 1) = (D_0 - 1 - s) + 1 by omega, hA_succ] at hprev
        dsimp only [Step] at hprev
        rw [mem_robustCommonInStep_iff_card_filter] at hprev
        refine hext_from_base
          ((A (D_0 - 1 - s)).filter fun v ↦ D.commonInAdj c_in v (f ⟨s - 1, by omega⟩)) hprev
          fun v hv hvU ↦ hmkP v hvU (fun h ↦ (hs0 h).elim) (fun _ ↦ (mem_filter.mp hv).1)
            (fun _ _ ↦ (mem_filter.mp hv).2) (fun h ↦ by omega)
      · let r : ℕ := (s - D_0) / 2
        let z₁ : V := f ⟨D_0 - 1 - r, by omega⟩
        let z₀ : V := if hr : r = 0 then w else f ⟨D_0 - r, by omega⟩
        have hz_adj : D.commonInAdj c_in z₀ z₁ := by
          by_cases hr0 : r = 0
          · have hA0_mem := hfA (D_0 - 1) (by omega)
            rw [Nat.sub_self] at hA0_mem
            simpa [z₀, z₁, hr0, A, A₀] using (mem_filter.mp hA0_mem).2
          · have hG := hfG (D_0 - 1 - r) (by omega)
            have h1 : (⟨D_0 - 1 - r + 1, by omega⟩ : Fin s) = ⟨D_0 - r, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            simpa [z₀, z₁, hr0, h1] using hG
        have hBase_lb : c_deg * n ≤ (#(univ.filter fun v ↦ D.Adj v z₁ ∧ D.Adj v z₀) : ℝ) := by
          have hc := ((commonInAdj_iff_card_filter D).mp hz_adj).2
          refine hc_deg_in.trans (hc.trans_eq (congrArg Nat.cast (congrArg Finset.card ?_)))
          ext v; simp [and_comm]
        exact hext_from_base (univ.filter fun v ↦ D.Adj v z₁ ∧ D.Adj v z₀) hBase_lb
          fun v hv hvU ↦ hmkP v hvU (fun h ↦ (hs0 h).elim) (fun h ↦ (hsD h).elim)
            (fun _ h ↦ (hsD h).elim) (fun _ ↦ (mem_filter.mp hv).2)
  have hcnt := count_snoc_tuples P (m := 3 * D_0) (M := (ν'' ^ 2 / 8) * n) (by positivity) hP0
    hP_step
  refine ⟨univ.filter (IsSinkSwapChain D h1D0 w c_v d_v B), fun _ h ↦ (mem_filter.mp h).2, ?_⟩
  have hsub : univ.filter (P (3 * D_0)) ⊆ univ.filter (IsSinkSwapChain D h1D0 w c_v d_v B) := by
    intro g hg; rcases (mem_filter.mp hg).2 with ⟨hginj, hgav, hg0, _, _, hgU⟩
    refine mem_filter.mpr ⟨mem_univ _, hginj, hgav, (hg0 (by omega)).1, (hg0 (by omega)).2,
      fun r ↦ ?_⟩
    have hu0 := hgU (2 * r.val) (by omega)
    have hu1 := hgU (2 * r.val + 1) (by omega)
    have hd0 : (2 * r.val) / 2 = r.val := by omega
    have hd1 : (2 * r.val + 1) / 2 = r.val := by omega
    simp only [hd0] at hu0; simp only [hd1] at hu1
    exact ⟨hu0.1, hu1.1, hu0.2, hu1.2⟩
  rw [← mul_pow]; exact hcnt.trans (Nat.cast_le.mpr (card_le_card hsub))

end CommonInExpansion

/-! ### Section 2: Switch-Rich Oriented-Path Absorbers -/

section SwitchRichAbsorber

/-- Assembly half of Case 1a: given sampled disjoint sink-swap chains
`chains : Fin Q → Fin (3 * D_0) → V`, gap pairs `(c_gap, d_gap)`, and `t + Q * D_0` spaced sink
positions, assemble the slotted absorber. -/
private lemma sink_absorber_of_family {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {ν τ η : ℝ}
    (hD : D.IsRobustOutExpander ν τ ∨ D.reverse.IsRobustOutExpander ν τ)
    (hdeg : η * (Fintype.card V : ℝ) ≤ (D.minSemidegree : ℝ))
    (hν0 : 0 < ν) (hν4 : ν ≤ 1 / 4) (hντ : ν ≤ τ) (hτη : 2 * τ < η)
    (hντη : ν ^ 2 / 2 < τ * η) (h4τ : 4 * τ < 1)
    {L_I t D_0 Q : ℕ} (ht1 : 1 ≤ t) (h1D0 : 1 ≤ D_0) (hQ_pos : 0 < Q)
    (hLI_hi : (L_I : ℝ) ≤ ν ^ 3 * (Fintype.card V : ℝ) / 16)
    (hLI_tau : 2 * (L_I : ℝ) + 5 ≤ (1 - 4 * τ) * (Fintype.card V : ℝ))
    (hn_nu : 32 / ν ^ 2 ≤ (Fintype.card V : ℝ))
    (dirs : Fin L_I → Bool) (v_start : V)
    (c_gap d_gap : Fin t → V) (hc_inj : Function.Injective c_gap)
    (hd_inj : Function.Injective d_gap)
    (hcd_ne : ∀ i j : Fin t, c_gap i ≠ d_gap j)
    (hcd_av0 : ∀ j : Fin t, c_gap j ∉ ({v_start} : Finset V) ∧ d_gap j ∉ ({v_start} : Finset V))
    (chains : Fin Q → Fin (3 * D_0) → V)
    (hch_not_B₀ : ∀ (q : Fin Q) (p : Fin (3 * D_0)),
      chains q p ∉ insert v_start (univ.image c_gap ∪ univ.image d_gap))
    (hch_disj_eq : ∀ {q₁ q₂ : Fin Q} {p₁ p₂ : Fin (3 * D_0)},
      chains q₁ p₁ = chains q₂ p₂ → q₁ = q₂ ∧ p₁ = p₂)
    (hch_some : ∀ q : Fin Q, ∃ (w : V) (j : Fin t),
      IsSinkSwapChain D h1D0 w (c_gap j) (d_gap j)
        (insert v_start (univ.image c_gap ∪ univ.image d_gap)) (chains q))
    (hch_hit : ∀ (w : V) (j : Fin t), ∃ S : Finset (Fin Q), t ≤ #S ∧
      ∀ q ∈ S, IsSinkSwapChain D h1D0 w (c_gap j) (d_gap j)
        (insert v_start (univ.image c_gap ∪ univ.image d_gap)) (chains q))
    (q_pos : Fin (t + Q * D_0) → ℕ)
    (hq_gap : ∀ (m : ℕ) (hm : m + 1 < t + Q * D_0),
      q_pos ⟨m, by omega⟩ + (Nat.ceil (2 / ν ^ 3) + 2) ≤ q_pos ⟨m + 1, hm⟩)
    (ha_sink : ∀ m : Fin (t + Q * D_0),
      Nat.ceil (2 / ν ^ 3) ≤ q_pos m ∧ q_pos m + 2 + Nat.ceil (2 / ν ^ 3) ≤ L_I ∧
      ∃ h0 : q_pos m < L_I, ∃ h1 : q_pos m + 1 < L_I,
        dirs ⟨q_pos m, h0⟩ = true ∧ dirs ⟨q_pos m + 1, h1⟩ = false) :
    ∃ (S_abs : Finset V) (v_end : V),
      #S_abs = L_I + 1 - t ∧ v_start ∈ S_abs ∧ v_end ∈ S_abs ∧ v_end ≠ v_start ∧
      ∀ U : Finset V, Disjoint U S_abs → #U = t →
        ∃ f : Fin (L_I + 1) → V,
          Function.Injective f ∧ f 0 = v_start ∧ f (Fin.last L_I) = v_end ∧
          univ.image f = S_abs ∪ U ∧
          ∀ i : Fin L_I, if dirs i then D.Adj (f i.castSucc) (f i.succ)
            else D.Adj (f i.succ) (f i.castSucc) := by
  classical
  let K_conn : ℕ := Nat.ceil (2 / ν ^ 3)
  have h1K : 1 ≤ K_conn := Nat.succ_le_of_lt (Nat.ceil_pos.mpr (by positivity))
  let M : ℕ := Q * D_0
  let B₀ : Finset V := insert v_start (univ.image c_gap ∪ univ.image d_gap)
  let a : Fin (t + M) → ℕ := q_pos
  let b : Fin (t + M) → ℕ := fun m ↦ q_pos m + 2
  have hLayout : IsSlotLayout K_conn L_I (t + M) a b :=
    { one_le_K := h1K
      one_le_N := by omega
      first_margin := (ha_sink ⟨0, by omega⟩).1
      two_le_slot := fun _ ↦ le_rfl
      gap_margin := fun m hm ↦ by have := hq_gap m hm; dsimp [a, b, K_conn] at this ⊢; omega
      last_margin := (ha_sink ⟨t + M - 1, by omega⟩).2.1 }
  let qOf : Fin M → Fin Q := fun i ↦
    ⟨i.val / D_0, Nat.div_lt_of_lt_mul (by simpa [M, mul_comm] using i.isLt)⟩
  let rOf : Fin M → Fin D_0 := fun i ↦ ⟨i.val % D_0, Nat.mod_lt _ (by omega)⟩
  let leftV : Fin (t + M) → V := fun m ↦
    if hm : m.val < t then c_gap ⟨m.val, hm⟩
    else chains (qOf ⟨m.val - t, by omega⟩) ⟨D_0 + 2 * (rOf ⟨m.val - t, by omega⟩).val, by omega⟩
  let rightV : Fin (t + M) → V := fun m ↦
    if hm : m.val < t then d_gap ⟨m.val, hm⟩
    else chains (qOf ⟨m.val - t, by omega⟩)
      ⟨D_0 + 2 * (rOf ⟨m.val - t, by omega⟩).val + 1, by omega⟩
  have hqr_inj : ∀ {i₁ i₂ : Fin M}, qOf i₁ = qOf i₂ → rOf i₁ = rOf i₂ → i₁ = i₂ :=
    fun {i₁ i₂} hq hr ↦ Fin.ext (by
      have h1 : i₁.val / D_0 = i₂.val / D_0 := congrArg Fin.val hq
      have h2 : i₁.val % D_0 = i₂.val % D_0 := congrArg Fin.val hr
      rw [← Nat.div_add_mod i₁.val D_0, ← Nat.div_add_mod i₂.val D_0, h1, h2])
  have hlv_inj : Function.Injective leftV := fun m₁ m₂ hEq ↦ by
    dsimp only [leftV] at hEq; split_ifs at hEq with hm1 hm2 hm2'
    · exact Fin.ext (by simpa using congrArg Fin.val (hc_inj hEq))
    · exfalso; exact hch_not_B₀ _ _ (hEq ▸ mem_insert_of_mem
        (mem_union_left _ (mem_image_of_mem c_gap (mem_univ _))))
    · exfalso; exact hch_not_B₀ _ _ (hEq.symm ▸ mem_insert_of_mem
        (mem_union_left _ (mem_image_of_mem c_gap (mem_univ _))))
    · rcases hch_disj_eq hEq with ⟨hq, hp⟩
      have hr : rOf ⟨m₁.val - t, by omega⟩ = rOf ⟨m₂.val - t, by omega⟩ :=
        Fin.ext (by have := congrArg Fin.val hp; dsimp at this; omega)
      have hi := congrArg Fin.val (hqr_inj hq hr); dsimp at hi; exact Fin.ext (by omega)
  have hrv_inj : Function.Injective rightV := fun m₁ m₂ hEq ↦ by
    dsimp only [rightV] at hEq; split_ifs at hEq with hm1 hm2 hm2'
    · exact Fin.ext (by simpa using congrArg Fin.val (hd_inj hEq))
    · exfalso; exact hch_not_B₀ _ _ (hEq ▸ mem_insert_of_mem
        (mem_union_right _ (mem_image_of_mem d_gap (mem_univ _))))
    · exfalso; exact hch_not_B₀ _ _ (hEq.symm ▸ mem_insert_of_mem
        (mem_union_right _ (mem_image_of_mem d_gap (mem_univ _))))
    · rcases hch_disj_eq hEq with ⟨hq, hp⟩
      have hr : rOf ⟨m₁.val - t, by omega⟩ = rOf ⟨m₂.val - t, by omega⟩ :=
        Fin.ext (by have := congrArg Fin.val hp; dsimp at this; omega)
      have hi := congrArg Fin.val (hqr_inj hq hr); dsimp at hi; exact Fin.ext (by omega)
  have hlrv_ne : ∀ m₁ m₂ : Fin (t + M), leftV m₁ ≠ rightV m₂ := fun m₁ m₂ hEq ↦ by
    dsimp only [leftV, rightV] at hEq; split_ifs at hEq with hm1 hm2 hm2'
    · exact hcd_ne _ _ hEq
    · exact hch_not_B₀ _ _ (hEq ▸ mem_insert_of_mem
        (mem_union_left _ (mem_image_of_mem c_gap (mem_univ _))))
    · exact hch_not_B₀ _ _ (hEq.symm ▸ mem_insert_of_mem
        (mem_union_right _ (mem_image_of_mem d_gap (mem_univ _))))
    · have hp := congrArg Fin.val (hch_disj_eq hEq).2; dsimp at hp; omega
  have hstart_av : ∀ m : Fin (t + M), leftV m ≠ v_start ∧ rightV m ≠ v_start := fun m ↦ by
    constructor <;> dsimp only [leftV, rightV] <;> split_ifs with hm
    · exact fun h ↦ (hcd_av0 ⟨m.val, hm⟩).1 (mem_singleton.mpr h)
    · exact fun h ↦ hch_not_B₀ _ _ (by rw [h]; exact mem_insert_self v_start _)
    · exact fun h ↦ (hcd_av0 ⟨m.val, hm⟩).2 (mem_singleton.mpr h)
    · exact fun h ↦ hch_not_B₀ _ _ (by rw [h]; exact mem_insert_self v_start _)
  let baseMid : Fin M → V := fun i ↦ chains (qOf i) ⟨D_0 - 1 - (rOf i).val, by omega⟩
  let baseSlot : ∀ i : Fin M, Fin (b ⟨t + i.val, by omega⟩ - a ⟨t + i.val, by omega⟩ + 1) → V :=
    fun i r ↦
      if r.val = 0 then leftV ⟨t + i.val, by omega⟩
      else if r.val = 1 then baseMid i
      else rightV ⟨t + i.val, by omega⟩
  have hslot_int_eq : ∀ (i : Fin M)
      (sl : Fin (b ⟨t + i.val, by omega⟩ - a ⟨t + i.val, by omega⟩ + 1) → V),
      slotInteriorFinset sl = {sl ⟨1, by dsimp [a, b]; omega⟩} := fun i sl ↦ by
    have hlen : b ⟨t + i.val, by omega⟩ - a ⟨t + i.val, by omega⟩ = 2 := by dsimp [a, b]; omega
    ext v; simp only [mem_slotInteriorFinset_iff, mem_singleton]
    exact ⟨fun ⟨r, ⟨hr0, hr2⟩, hv⟩ ↦ by
        rw [← hv]; exact congrArg sl (Fin.ext (by dsimp; omega)),
      fun hv ↦ ⟨⟨1, by omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩, hv.symm⟩⟩
  have hbase_inj : ∀ i : Fin M, Function.Injective (baseSlot i) := fun i r₁ r₂ hEq ↦ by
    have hr1 : r₁.val < 3 := by have := r₁.isLt; dsimp [a, b] at this; omega
    have hr2 : r₂.val < 3 := by have := r₂.isLt; dsimp [a, b] at this; omega
    have hlv : leftV ⟨t + i.val, by omega⟩ = chains (qOf i) ⟨D_0 + 2 * (rOf i).val, by omega⟩ := by
      simp [leftV, show ¬ (t + i.val < t) by omega]
    have hrv : rightV ⟨t + i.val, by omega⟩ =
        chains (qOf i) ⟨D_0 + 2 * (rOf i).val + 1, by omega⟩ := by
      simp [rightV, show ¬ (t + i.val < t) by omega]
    rcases (show r₁.val = 0 ∨ r₁.val = 1 ∨ r₁.val = 2 by omega) with h1 | h1 | h1 <;>
      rcases (show r₂.val = 0 ∨ r₂.val = 1 ∨ r₂.val = 2 by omega) with h2 | h2 | h2
    all_goals try exact Fin.ext (by omega)
    all_goals simp only [baseSlot, h1, h2, one_ne_zero, ↓reduceIte,
      show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, hlv, hrv, baseMid] at hEq
    all_goals (have hp := congrArg Fin.val (hch_disj_eq hEq).2; dsimp at hp; omega)
  have hbase_av : ∀ i : Fin M, ∀ v ∈ slotInteriorFinset (baseSlot i),
      v ≠ v_start ∧ ∀ m : Fin (t + M), v ≠ leftV m ∧ v ≠ rightV m := fun i v hv ↦ by
    rw [hslot_int_eq] at hv; simp only [mem_singleton, baseSlot, one_ne_zero, ↓reduceIte] at hv
    subst hv
    refine ⟨fun h ↦ hch_not_B₀ (qOf i) ⟨D_0 - 1 - (rOf i).val, by omega⟩
        (by change baseMid i ∈ _; rw [h]; exact mem_insert_self v_start _), fun m ↦ ⟨?_, ?_⟩⟩
    · dsimp only [leftV]; split_ifs with hm
      · exact fun h ↦ hch_not_B₀ _ _ (h ▸ mem_insert_of_mem
          (mem_union_left _ (mem_image_of_mem c_gap (mem_univ _))))
      · intro h; have hp := congrArg Fin.val (hch_disj_eq h).2; dsimp at hp; omega
    · dsimp only [rightV]; split_ifs with hm
      · exact fun h ↦ hch_not_B₀ _ _ (h ▸ mem_insert_of_mem
          (mem_union_right _ (mem_image_of_mem d_gap (mem_univ _))))
      · intro h; have hp := congrArg Fin.val (hch_disj_eq h).2; dsimp at hp; omega
  have hbase_disj : ∀ i₁ i₂ : Fin M, i₁ ≠ i₂ →
      Disjoint (slotInteriorFinset (baseSlot i₁)) (slotInteriorFinset (baseSlot i₂)) := by
    intro i₁ i₂ hne
    rw [hslot_int_eq, hslot_int_eq, disjoint_singleton]
    simp only [baseSlot, one_ne_zero, ↓reduceIte, baseMid]
    intro hEq; rcases hch_disj_eq hEq with ⟨hq, hp⟩
    have hr : rOf i₁ = rOf i₂ := Fin.ext (by
      have hv := congrArg Fin.val hp; dsimp at hv
      have := (rOf i₁).isLt; have := (rOf i₂).isLt; omega)
    exact hne (hqr_inj hq hr)
  refine exists_slotted_absorber hD hdeg hν0 hν4 hντ hτη hντη h4τ ht1 hLI_hi hLI_tau
    hn_nu dirs v_start hLayout (fun _ ↦ rfl) leftV rightV hlv_inj hrv_inj hlrv_ne hstart_av
    baseSlot hbase_inj hbase_av hbase_disj ?_
  intro U _ hU_card
  let u_enum : Fin t ≃ U :=
    (finCongr hU_card.symm).trans
      ((finCongr (Fintype.card_coe U).symm).trans (Fintype.equivFin U).symm)
  let avail : Fin t → Finset (Fin Q) := fun j ↦
    univ.filter fun q : Fin Q ↦
      IsSinkSwapChain D h1D0 (u_enum j).val (c_gap j) (d_gap j) B₀ (chains q)
  have havail_lb : ∀ j ∈ (univ : Finset (Fin t)), #(univ : Finset (Fin t)) ≤ #(avail j) := by
    intro j _
    rw [card_univ, Fintype.card_fin]
    obtain ⟨S, hSt, hSok⟩ := hch_hit (u_enum j).val j
    exact hSt.trans (card_le_card fun q hq ↦ mem_filter.mpr ⟨mem_univ _, hSok q hq⟩)
  obtain ⟨φ, hφ_mem, hφ_injOn⟩ := exists_greedy_inj_assign ⟨0, hQ_pos⟩ univ avail havail_lb
  have hφ_inj : Function.Injective φ := fun j₁ j₂ h ↦ hφ_injOn (mem_univ _) (mem_univ _) h
  have hφ_ok : ∀ j : Fin t, IsSinkSwapChain D h1D0 (u_enum j).val (c_gap j) (d_gap j) B₀
      (chains (φ j)) := fun j ↦ (mem_filter.mp (hφ_mem j (mem_univ j))).2
  let gapMid : Fin t → V := fun j ↦ chains (φ j) ⟨0, by omega⟩
  let absMid : Fin M → V := fun i ↦
    if hj : ∃ j : Fin t, φ j = qOf i then
      if (rOf i).val = 0 then (u_enum hj.choose).val
      else chains (qOf i) ⟨D_0 - (rOf i).val, by omega⟩
    else baseMid i
  let absSlot : ∀ i : Fin M, Fin (b ⟨t + i.val, by omega⟩ - a ⟨t + i.val, by omega⟩ + 1) → V :=
    fun i r ↦
      if r.val = 0 then leftV ⟨t + i.val, by omega⟩
      else if r.val = 1 then absMid i
      else rightV ⟨t + i.val, by omega⟩
  refine ⟨gapMid, absSlot, ?_, ?_, ?_⟩
  · intro j
    rcases ha_sink ⟨j.val, by omega⟩ with ⟨_, _, _, _, hd0, hd1⟩
    rcases hφ_ok j with ⟨_, _, hcj, hdj, _⟩
    have hd0' : dirs ⟨a ⟨j.val, by omega⟩, _⟩ = true := hd0
    have hd1' : dirs ⟨a ⟨j.val, by omega⟩ + 1, _⟩ = false := hd1
    simp only [hd0', hd1', ↓reduceIte, Bool.false_eq_true, leftV, rightV, j.isLt, ↓reduceDIte]
    exact ⟨hcj, hdj⟩
  · intro i
    have hlv : leftV ⟨t + i.val, by omega⟩ = chains (qOf i) ⟨D_0 + 2 * (rOf i).val, by omega⟩ := by
      simp [leftV, show ¬ (t + i.val < t) by omega]
    have hrv : rightV ⟨t + i.val, by omega⟩ =
        chains (qOf i) ⟨D_0 + 2 * (rOf i).val + 1, by omega⟩ := by
      simp [rightV, show ¬ (t + i.val < t) by omega]
    refine ⟨by simp [absSlot], by simp [absSlot, show b ⟨t + i.val, by omega⟩ -
      a ⟨t + i.val, by omega⟩ = 2 by dsimp [a, b]; omega], fun r ↦ ?_⟩
    rcases ha_sink ⟨t + i.val, by omega⟩ with ⟨_, _, _, _, hd0, hd1⟩
    have hr_cases : r = ⟨0, by dsimp [a, b]; omega⟩ ∨ r = ⟨1, by dsimp [a, b]; omega⟩ := by
      have hr01 : r.val = 0 ∨ r.val = 1 := by have := r.isLt; dsimp [a, b] at this; omega
      rcases hr01 with h0 | h1
      · exact Or.inl (Fin.ext h0)
      · exact Or.inr (Fin.ext h1)
    by_cases hj : ∃ j : Fin t, φ j = qOf i
    · have hchain := (hφ_ok hj.choose).2.2.2.2 (rOf i)
      rw [hj.choose_spec] at hchain
      rcases hr_cases with rfl | rfl
      · have hd0' : dirs ⟨a ⟨t + i.val, by omega⟩ + 0, by dsimp [a]; omega⟩ = true := by
          simpa [a] using hd0
        simp only [hd0', ↓reduceIte, absSlot, Fin.val_castSucc, Fin.val_succ, zero_add,
          one_ne_zero, hlv, absMid, hj, ↓reduceDIte]
        exact hchain.2.2.1
      · have hd1' : dirs ⟨a ⟨t + i.val, by omega⟩ + 1, by dsimp [a]; omega⟩ = false := by
          simpa [a] using hd1
        simp only [hd1', Bool.false_eq_true, ↓reduceIte, absSlot, Fin.val_castSucc, Fin.val_succ,
          one_ne_zero, show (1 + 1 : ℕ) ≠ 0 by omega, show (1 + 1 : ℕ) ≠ 1 by omega,
          hrv, absMid, hj, ↓reduceDIte]
        exact hchain.2.2.2
    · obtain ⟨_, _, hι⟩ := hch_some (qOf i)
      have hchain := hι.2.2.2.2 (rOf i)
      rcases hr_cases with rfl | rfl
      · have hd0' : dirs ⟨a ⟨t + i.val, by omega⟩ + 0, by dsimp [a]; omega⟩ = true := by
          simpa [a] using hd0
        simp only [hd0', ↓reduceIte, absSlot, Fin.val_castSucc, Fin.val_succ, zero_add,
          one_ne_zero, hlv, absMid, hj, ↓reduceDIte, baseMid]
        exact hchain.1
      · have hd1' : dirs ⟨a ⟨t + i.val, by omega⟩ + 1, by dsimp [a]; omega⟩ = false := by
          simpa [a] using hd1
        simp only [hd1', Bool.false_eq_true, ↓reduceIte, absSlot, Fin.val_castSucc, Fin.val_succ,
          one_ne_zero, show (1 + 1 : ℕ) ≠ 0 by omega, show (1 + 1 : ℕ) ≠ 1 by omega,
          hrv, absMid, hj, ↓reduceDIte, baseMid]
        exact hchain.2.1
  · let mkSlot : Fin Q → Fin D_0 → Fin M := fun q r ↦
      ⟨q.val * D_0 + r.val, by
        have h1 : q.val * D_0 + D_0 ≤ Q * D_0 := by
          have := Nat.mul_le_mul_right D_0 (Nat.succ_le_of_lt q.isLt)
          rwa [Nat.succ_mul] at this
        dsimp [M]; omega⟩
    have hq_mk : ∀ (q : Fin Q) (r : Fin D_0), qOf (mkSlot q r) = q := fun q r ↦
      Fin.ext (by
        dsimp [qOf, mkSlot]
        rw [mul_comm q.val D_0, Nat.mul_add_div (by omega), Nat.div_eq_of_lt r.isLt, add_zero])
    have hr_mk : ∀ (q : Fin Q) (r : Fin D_0), rOf (mkSlot q r) = r := fun q r ↦
      Fin.ext (by
        dsimp [rOf, mkSlot]
        rw [mul_comm q.val D_0, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt])
    ext v
    simp only [mem_union, mem_image, mem_univ, true_and, mem_biUnion]
    simp_rw [hslot_int_eq, mem_singleton,
      show ∀ i : Fin M, absSlot i ⟨1, by dsimp [a, b]; omega⟩ = absMid i from
        fun i ↦ by simp [absSlot],
      show ∀ i : Fin M, baseSlot i ⟨1, by dsimp [a, b]; omega⟩ = baseMid i from
        fun i ↦ by simp [baseSlot]]
    constructor
    · rintro (⟨j, rfl⟩ | ⟨i, rfl⟩)
      · exact Or.inl ⟨mkSlot (φ j) ⟨D_0 - 1, by omega⟩, by
          simp [baseMid, hq_mk, hr_mk, gapMid]⟩
      · dsimp only [absMid]; split_ifs with hj hr
        · exact Or.inr (u_enum hj.choose).property
        · exact Or.inl ⟨mkSlot (qOf i) ⟨(rOf i).val - 1, by omega⟩, by
            simp only [baseMid, hq_mk, hr_mk]
            exact congrArg (chains (qOf i)) (Fin.ext (by dsimp; have := (rOf i).isLt; omega))⟩
        · exact Or.inl ⟨i, rfl⟩
    · rintro (⟨i, rfl⟩ | hvU)
      · by_cases hj : ∃ j : Fin t, φ j = qOf i
        · by_cases hrtop : (rOf i).val = D_0 - 1
          · obtain ⟨j, hj_eq⟩ := hj
            exact Or.inl ⟨j, by simp [gapMid, hj_eq, baseMid, hrtop]⟩
          · refine Or.inr ⟨mkSlot (qOf i) ⟨(rOf i).val + 1, by have := (rOf i).isLt; omega⟩, ?_⟩
            simp only [absMid, hq_mk, hj, ↓reduceDIte, hr_mk, show (rOf i).val + 1 ≠ 0 by omega,
              ↓reduceIte, baseMid]
            exact congrArg (chains (qOf i)) (Fin.ext (by dsimp; omega))
        · exact Or.inr ⟨i, by simp [absMid, hj]⟩
      · let j : Fin t := u_enum.symm ⟨v, hvU⟩
        have huj : (u_enum j).val = v := by simp [j]
        refine Or.inr ⟨mkSlot (φ j) ⟨0, by omega⟩, ?_⟩
        have hj' : ∃ j' : Fin t, φ j' = qOf (mkSlot (φ j) ⟨0, by omega⟩) := ⟨j, (hq_mk _ _).symm⟩
        have hj_eq : hj'.choose = j := hφ_inj (hj'.choose_spec.trans (hq_mk _ _))
        simp [absMid, hj', hr_mk, hj_eq, huj]

/-- Opaque parameter selection for `exists_orientedPath_absorber_of_many_sinks`, avoiding nested
`let`-expression blowup during elaboration. -/
private lemma exists_sink_absorber_params {ν τ η γ_sw : ℝ}
    (hν0 : 0 < ν) (hντ : ν ≤ τ) (hτη : 2 * τ < η) (h4τ : 4 * τ < 1) (hγ0 : 0 < γ_sw) :
    let ν'' : ℝ := min (ν ^ 2 / 2) ((η - 2 * τ) / 2)
    let K_conn : ℕ := Nat.ceil (2 / ν ^ 3)
    let D_0 : ℕ := Nat.ceil (1 / (2 * ν'')) + 2
    ∃ (α_samp α_abs : ℝ) (n₀ : ℕ),
      0 < α_samp ∧ 0 < α_abs ∧
      α_samp ≤ ((ν'' ^ 2 / 8) ^ (3 * D_0)) / (16 * (3 * (D_0 : ℝ)) ^ 2) ∧
      α_samp * (D_0 : ℝ) * ((K_conn + 2 : ℕ) : ℝ) ≤ γ_sw / 4 ∧
      α_abs ≤ ((ν'' ^ 2 / 8) ^ (3 * D_0)) * α_samp / 8 ∧
      α_abs * ((K_conn + 2 : ℕ) : ℝ) ≤ γ_sw / 4 ∧
      α_abs ≤ η ^ 2 / 16 ∧ α_abs ≤ ν'' ^ 2 / 32 ∧ α_abs ≤ 1 / 2 ∧
      ∀ n : ℝ, (n₀ : ℝ) ≤ n →
        0 < n ∧ 32 / ν ^ 2 ≤ n ∧ 20 / (1 - 4 * τ) ≤ n ∧
        2 * (K_conn : ℝ) + 2 ≤ (γ_sw / 2) * n ∧ 8 ≤ (η ^ 2 / 2) * n ∧
        3 * (D_0 : ℝ) + 2 ≤ (ν'' ^ 2 / 16) * n ∧ 2 / α_samp ≤ n ∧
        1000000 / (((ν'' ^ 2 / 8) ^ (3 * D_0)) ^ 6 * α_samp ^ 3) ≤ n := by
  intro ν'' K_conn D_0
  have hη0 : 0 < η := by linarith
  have hν''0 : 0 < ν'' := lt_min (by positivity) (by linarith)
  have h1K : 1 ≤ K_conn := Nat.succ_le_of_lt (Nat.ceil_pos.mpr (by positivity))
  have hD0_pos : (0 : ℝ) < (D_0 : ℝ) := by positivity
  have hstep_pos : (0 : ℝ) < ((K_conn + 2 : ℕ) : ℝ) := by positivity
  let c_chain : ℝ := (ν'' ^ 2 / 8) ^ (3 * D_0)
  have hc0 : 0 < c_chain := by positivity
  let α_samp : ℝ :=
    min (c_chain / (16 * (3 * (D_0 : ℝ)) ^ 2)) (γ_sw / (4 * (D_0 : ℝ) * ((K_conn + 2 : ℕ) : ℝ)))
  have hαs0 : 0 < α_samp := lt_min (by positivity) (by positivity)
  let α_abs : ℝ :=
    min (c_chain * α_samp / 8)
      (min (γ_sw / (4 * ((K_conn + 2 : ℕ) : ℝ))) (min (η ^ 2 / 16) (min (ν'' ^ 2 / 32) (1 / 2))))
  have hα0 : 0 < α_abs := lt_min (by positivity)
    (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by norm_num))))
  let B : ℝ := max (32 / ν ^ 2)
    (max (20 / (1 - 4 * τ))
      (max ((2 * (K_conn : ℝ) + 2) / (γ_sw / 2))
        (max (8 / (η ^ 2 / 2))
          (max ((3 * (D_0 : ℝ) + 2) / (ν'' ^ 2 / 16))
            (max (2 / α_samp) (1000000 / (c_chain ^ 6 * α_samp ^ 3)))))))
  refine ⟨α_samp, α_abs, Nat.ceil B + 1, hαs0, hα0, min_le_left _ _, ?_, min_le_left _ _, ?_,
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
    (min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
    (min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))),
    fun n hn ↦ ?_⟩
  · have h1 : α_samp ≤ γ_sw / (4 * (D_0 : ℝ) * ((K_conn + 2 : ℕ) : ℝ)) := min_le_right _ _
    have hDs : (0 : ℝ) < (D_0 : ℝ) * ((K_conn + 2 : ℕ) : ℝ) := mul_pos hD0_pos hstep_pos
    calc α_samp * (D_0 : ℝ) * ((K_conn + 2 : ℕ) : ℝ)
        = α_samp * ((D_0 : ℝ) * ((K_conn + 2 : ℕ) : ℝ)) := by ring
      _ ≤ (γ_sw / (4 * (D_0 : ℝ) * ((K_conn + 2 : ℕ) : ℝ))) *
            ((D_0 : ℝ) * ((K_conn + 2 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_right h1 hDs.le
      _ = (γ_sw / 4) * (((D_0 : ℝ) * ((K_conn + 2 : ℕ) : ℝ)) /
            ((D_0 : ℝ) * ((K_conn + 2 : ℕ) : ℝ))) := by ring
      _ = γ_sw / 4 := by rw [div_self hDs.ne', mul_one]
  · have h1 : α_abs ≤ γ_sw / (4 * ((K_conn + 2 : ℕ) : ℝ)) :=
      (min_le_right _ _).trans (min_le_left _ _)
    calc α_abs * ((K_conn + 2 : ℕ) : ℝ)
        ≤ (γ_sw / (4 * ((K_conn + 2 : ℕ) : ℝ))) * ((K_conn + 2 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right h1 hstep_pos.le
      _ = (γ_sw / 4) * (((K_conn + 2 : ℕ) : ℝ) / ((K_conn + 2 : ℕ) : ℝ)) := by ring
      _ = γ_sw / 4 := by rw [div_self hstep_pos.ne', mul_one]
  · have hBn : B < n := by
      have : B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
      push_cast at hn; linarith
    have hB1 : 32 / ν ^ 2 ≤ n := (le_max_left _ _).trans hBn.le
    have hB2 := (le_max_right _ _).trans hBn.le
    have hB3 := (le_max_right _ _).trans hB2
    have hB4 := (le_max_right _ _).trans hB3
    have hB5 := (le_max_right _ _).trans hB4
    have hB6 := (le_max_right _ _).trans hB5
    refine ⟨lt_of_lt_of_le (by positivity) hB1, hB1, (le_max_left _ _).trans hB2,
      (div_le_iff₀ (by linarith : 0 < γ_sw / 2)).mp ((le_max_left _ _).trans hB3) |>.trans_eq
        (mul_comm _ _),
      (div_le_iff₀ (by positivity : 0 < η ^ 2 / 2)).mp ((le_max_left _ _).trans hB4) |>.trans_eq
        (mul_comm _ _),
      (div_le_iff₀ (by positivity : 0 < ν'' ^ 2 / 16)).mp ((le_max_left _ _).trans hB5) |>.trans_eq
        (mul_comm _ _),
      (le_max_left _ _).trans hB6, (le_max_right _ _).trans hB6⟩

/-- **Case 1a (sink-rich absorber)**: if `dirs` has at least `γ_sw * |V|` sink positions, there
exists an absorbing subset `S_abs` of size `L_I + 1 - t` starting at `v_start`. -/
theorem exists_orientedPath_absorber_of_many_sinks {ν τ η γ_sw : ℝ}
    (hν0 : 0 < ν) (hν4 : ν ≤ 1 / 4) (hντ : ν ≤ τ) (hτη : 2 * τ < η)
    (hντη : ν ^ 2 / 2 < τ * η) (h4τ : 4 * τ < 1) (hγ0 : 0 < γ_sw) :
    ∃ (n₀ : ℕ) (α_abs : ℝ), 0 < α_abs ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V),
        n₀ ≤ Fintype.card V →
        (D.IsRobustOutExpander ν τ ∨ D.reverse.IsRobustOutExpander ν τ) →
        η * (Fintype.card V : ℝ) ≤ (D.minSemidegree : ℝ) →
        ∀ (v_start : V) (L_I : ℕ),
          (L_I : ℝ) ≤ min (ν ^ 3 / 16) ((1 - 4 * τ) / 4) * (Fintype.card V : ℝ) →
          ∀ (dirs : Fin L_I → Bool),
            γ_sw * (Fintype.card V : ℝ) ≤ (#(sinkPositions L_I dirs) : ℝ) →
            ∀ (t : ℕ), 1 ≤ t → (t : ℝ) ≤ α_abs * (Fintype.card V : ℝ) →
              ∃ (S_abs : Finset V) (v_end : V),
                #S_abs = L_I + 1 - t ∧ v_start ∈ S_abs ∧ v_end ∈ S_abs ∧ v_end ≠ v_start ∧
                ∀ U : Finset V, Disjoint U S_abs → #U = t →
                  ∃ f : Fin (L_I + 1) → V,
                    Function.Injective f ∧ f 0 = v_start ∧ f (Fin.last L_I) = v_end ∧
                    univ.image f = S_abs ∪ U ∧
                    ∀ i : Fin L_I, if dirs i then D.Adj (f i.castSucc) (f i.succ)
                      else D.Adj (f i.succ) (f i.castSucc) := by
  obtain ⟨α_samp, α_abs, n₀, hαs0, hα0, hαs_tup, hαs_sw, hα_hit, hα_sw, hα_eta, hα_nu, hα_half,
      hn_bounds⟩ := exists_sink_absorber_params hν0 hντ hτη h4τ hγ0
  refine ⟨n₀, α_abs, hα0, ?_⟩
  intro V _ _ D hn0 hD hdeg v_start L_I hLI_ub dirs hsinks t ht1 ht_ub
  classical
  set n : ℝ := (Fintype.card V : ℝ)
  set ν'' : ℝ := min (ν ^ 2 / 2) ((η - 2 * τ) / 2)
  set K_conn : ℕ := Nat.ceil (2 / ν ^ 3)
  set D_0 : ℕ := Nat.ceil (1 / (2 * ν'')) + 2
  set c_chain : ℝ := (ν'' ^ 2 / 8) ^ (3 * D_0)
  have hν''0 : 0 < ν'' := lt_min (by positivity) (by linarith)
  have h1D0 : 1 ≤ D_0 := by omega
  have hr_tup : 1 ≤ 3 * D_0 := by omega
  have hc0 : 0 < c_chain := by positivity
  have hc1 : c_chain ≤ 1 := pow_le_one₀ (by positivity) (by
    have hν''_le : ν'' ≤ 1 / 32 := (min_le_left _ _).trans (by nlinarith)
    nlinarith)
  obtain ⟨hn_pos, hn_nu, hn_tau, hn_sw, hn_eta, hn_d0, hn_αs, hn_big⟩ :=
    hn_bounds n (Nat.cast_le.mpr hn0)
  have : Nonempty V := ⟨v_start⟩
  have hexp : D.IsRobustExpander ν'' ν'' (2 * τ) :=
    isRobustExpander_of_symm hD hdeg hν0 hν4 hντ hτη hντη
  have ht_eta : (t : ℝ) ≤ (η ^ 2 / 16) * n :=
    ht_ub.trans (mul_le_mul_of_nonneg_right hα_eta hn_pos.le)
  have ht_nu : (t : ℝ) ≤ (ν'' ^ 2 / 32) * n :=
    ht_ub.trans (mul_le_mul_of_nonneg_right hα_nu hn_pos.le)
  have ht_half : (t : ℝ) ≤ n / 2 := by
    have := ht_ub.trans (mul_le_mul_of_nonneg_right hα_half hn_pos.le); linarith
  obtain ⟨c_gap, d_gap, hc_inj, hd_inj, hcd_ne, hcd_av0, hcd_common⟩ :=
    exists_disjoint_twoStepCommon_pairs D.Adj D.reverse.Adj (γ := η) (by linarith)
      (fun c ↦ by
        rw [← D.outDegree_eq_card_filter c]; exact (real_le_minSemidegree_iff.mp hdeg c).1)
      (fun z ↦ by
        simp only [reverse_adj, ← D.inDegree_eq_card_filter z]
        exact (real_le_minSemidegree_iff.mp hdeg z).2)
      {v_start} t (by rw [card_singleton]; linarith)
  let B₀ : Finset V := insert v_start (univ.image c_gap ∪ univ.image d_gap)
  have hB₀_card : (#B₀ : ℝ) ≤ 2 * (t : ℝ) + 1 := by
    have hc_le : #(univ.image c_gap) ≤ t :=
      card_image_le.trans_eq (by rw [card_univ, Fintype.card_fin])
    have hd_le : #(univ.image d_gap) ≤ t :=
      card_image_le.trans_eq (by rw [card_univ, Fintype.card_fin])
    have h1 : #B₀ ≤ (t + t) + 1 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
        (Nat.add_le_add hc_le hd_le)) 1)
    exact_mod_cast (by omega : #B₀ ≤ 2 * t + 1)
  have hB₀_chain : (#B₀ : ℝ) + 3 * (D_0 : ℝ) + 1 ≤ (ν'' ^ 2 / 8) * n := by linarith
  let 𝒢 : V × Fin t → Finset (Fin (3 * D_0) → V) := fun ι ↦
    univ.filter (IsSinkSwapChain D h1D0 ι.1 (c_gap ι.2) (d_gap ι.2) B₀)
  have h𝒢_card : ∀ ι : V × Fin t, c_chain * n ^ (3 * D_0) ≤ (#(𝒢 ι) : ℝ) := fun ⟨w, j⟩ ↦ by
    obtain ⟨S, hS_sub, hS_lb⟩ := card_sinkSwapChains_ge hexp hdeg hν''0
      (by have : ν'' ≤ (η - 2 * τ) / 2 := min_le_right _ _; linarith)
      h4τ (lt_of_lt_of_le hν0 hντ) le_rfl B₀ hB₀_chain w (c_gap j) (d_gap j)
      (by simpa [reverse_adj] using hcd_common j)
    exact hS_lb.trans (Nat.cast_le.mpr
      (card_le_card fun g hg ↦ mem_filter.mpr ⟨mem_univ _, hS_sub g hg⟩))
  obtain ⟨ℱ, hℱ_ub, hℱ_inj, hℱ_disj, hℱ_hit⟩ :=
    exists_disjoint_tuple_family hr_tup hc0 hc1 hαs0
      (by simpa [Nat.cast_mul, Nat.cast_ofNat] using hαs_tup) 𝒢
      (fun ι g hg ↦ (mem_filter.mp hg).2.1) h𝒢_card
      (by
        rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
        calc n * (t : ℝ) ≤ n * n := mul_le_mul_of_nonneg_left (by linarith) hn_pos.le
          _ = n ^ 2 := (sq n).symm)
      hn_αs hn_big
  let ℱ' : Finset (Fin (3 * D_0) → V) := ℱ.filter fun g ↦ ∃ ι : V × Fin t, g ∈ 𝒢 ι
  have hℱ'_hit : ∀ ι : V × Fin t, (c_chain * α_samp / 8) * n ≤ (#(ℱ' ∩ 𝒢 ι) : ℝ) := fun ι ↦ by
    have heq : ℱ' ∩ 𝒢 ι = ℱ ∩ 𝒢 ι := by
      ext g; simp only [ℱ', mem_inter, mem_filter]
      exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, ι, h2⟩, h2⟩⟩
    rw [heq]; exact hℱ_hit ι
  have hℱ'_ub : (#ℱ' : ℝ) ≤ α_samp * n :=
    (Nat.cast_le.mpr (card_le_card (filter_subset _ ℱ))).trans hℱ_ub
  let Q : ℕ := #ℱ'
  let eℱ : Fin Q ≃ ℱ' := (finCongr (Fintype.card_coe ℱ').symm).trans (Fintype.equivFin ℱ').symm
  have hQ_pos : 0 < Q := by
    have h1 : (t : ℝ) ≤ (#(ℱ' ∩ 𝒢 (v_start, ⟨0, by omega⟩)) : ℝ) :=
      (ht_ub.trans (mul_le_mul_of_nonneg_right hα_hit hn_pos.le)).trans
        (hℱ'_hit (v_start, ⟨0, by omega⟩))
    have h2 := card_le_card (inter_subset_left (s₁ := ℱ') (s₂ := 𝒢 (v_start, ⟨0, by omega⟩)))
    have : 1 ≤ #(ℱ' ∩ 𝒢 (v_start, ⟨0, by omega⟩)) := ht1.trans (Nat.cast_le (α := ℝ).mp h1)
    omega
  let S_all : Finset ℕ := (sinkPositions L_I dirs).image Fin.val
  let S_nat : Finset ℕ := S_all.filter fun x ↦ K_conn ≤ x ∧ x + 2 + K_conn ≤ L_I
  have hS_nat_lb : (t + Q * D_0) * (K_conn + 2) ≤ #S_nat := by
    have hcard_all : #S_all = #(sinkPositions L_I dirs) :=
      card_image_of_injective _ Fin.val_injective
    have hbad_sub : S_all \ S_nat ⊆ Finset.range K_conn ∪
        Finset.Ico (L_I - (K_conn + 2)) L_I := by
      intro x hx; rcases mem_sdiff.mp hx with ⟨hxA, hxN⟩
      obtain ⟨p, _, rfl⟩ := mem_image.mp hxA
      have hp_lt : p.val < L_I - 1 := p.isLt
      by_cases hk : p.val < K_conn
      · exact mem_union_left _ (mem_range.mpr hk)
      · have : ¬ (K_conn ≤ p.val ∧ p.val + 2 + K_conn ≤ L_I) :=
          fun h ↦ hxN (mem_filter.mpr ⟨hxA, h⟩)
        exact mem_union_right _ (mem_Ico.mpr ⟨by omega, by omega⟩)
    have hbad_le : #(S_all \ S_nat) ≤ 2 * K_conn + 2 := by
      have h1 := (card_le_card hbad_sub).trans (card_union_le _ _)
      rw [card_range, Nat.card_Ico] at h1; omega
    have h1 := card_sdiff_add_card_inter S_all S_nat
    rw [inter_eq_right.mpr (filter_subset _ _)] at h1
    change #(S_all \ S_nat) + #S_nat = #S_all at h1
    have hSn_r : (γ_sw / 2) * n ≤ (#S_nat : ℝ) := by
      have h2 : (#S_all : ℝ) ≤ (#S_nat : ℝ) + (2 * (K_conn : ℝ) + 2) := by
        exact_mod_cast (show #S_all ≤ #S_nat + (2 * K_conn + 2) by omega)
      rw [hcard_all] at h2; linarith
    have ht_step : (t : ℝ) * ((K_conn + 2 : ℕ) : ℝ) ≤ (γ_sw / 4) * n := calc
      (t : ℝ) * ((K_conn + 2 : ℕ) : ℝ)
          ≤ (α_abs * n) * ((K_conn + 2 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right ht_ub (Nat.cast_nonneg _)
      _ = (α_abs * ((K_conn + 2 : ℕ) : ℝ)) * n := by ring
      _ ≤ (γ_sw / 4) * n := mul_le_mul_of_nonneg_right hα_sw hn_pos.le
    have hM_step : (Q : ℝ) * (D_0 : ℝ) * ((K_conn + 2 : ℕ) : ℝ) ≤ (γ_sw / 4) * n := calc
      (Q : ℝ) * (D_0 : ℝ) * ((K_conn + 2 : ℕ) : ℝ)
          = (Q : ℝ) * ((D_0 : ℝ) * ((K_conn + 2 : ℕ) : ℝ)) := by ring
      _ ≤ (α_samp * n) * ((D_0 : ℝ) * ((K_conn + 2 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hℱ'_ub (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      _ = (α_samp * (D_0 : ℝ) * ((K_conn + 2 : ℕ) : ℝ)) * n := by ring
      _ ≤ (γ_sw / 4) * n := mul_le_mul_of_nonneg_right hαs_sw hn_pos.le
    exact Nat.cast_le (α := ℝ).mp (calc
      (((t + Q * D_0) * (K_conn + 2) : ℕ) : ℝ)
          = (t : ℝ) * ((K_conn + 2 : ℕ) : ℝ) +
            (Q : ℝ) * (D_0 : ℝ) * ((K_conn + 2 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (γ_sw / 4) * n + (γ_sw / 4) * n := add_le_add ht_step hM_step
      _ = (γ_sw / 2) * n := by ring
      _ ≤ (#S_nat : ℝ) := hSn_r)
  obtain ⟨q_pos, hq_mem, hq_gap⟩ := exists_spaced_fin_of_finset (by omega : 1 ≤ K_conn + 2)
    (t + Q * D_0) S_nat hS_nat_lb
  refine sink_absorber_of_family hD hdeg hν0 hν4 hντ hτη hντη h4τ ht1 h1D0 hQ_pos
    (by have := mul_le_mul_of_nonneg_right (min_le_left (ν ^ 3 / 16) ((1 - 4 * τ) / 4)) hn_pos.le
        linarith)
    (by have := mul_le_mul_of_nonneg_right (min_le_right (ν ^ 3 / 16) ((1 - 4 * τ) / 4)) hn_pos.le
        have := (div_le_iff₀ (sub_pos.mpr h4τ)).mp hn_tau; linarith)
    hn_nu dirs v_start c_gap d_gap hc_inj hd_inj hcd_ne hcd_av0 (fun q ↦ (eℱ q).val)
    (fun q p ↦ by
      obtain ⟨ι, hι⟩ := (mem_filter.mp (eℱ q).property).2; exact ((mem_filter.mp hι).2.2.1 p).2)
    (fun {q₁ q₂ p₁ p₂} hEq ↦ by
      by_cases hq : q₁ = q₂
      · subst hq; exact ⟨rfl, hℱ_inj (eℱ q₁).val (filter_subset _ _ (eℱ q₁).property) hEq⟩
      · exfalso
        have hne : (eℱ q₁).val ≠ (eℱ q₂).val := fun h ↦ hq (eℱ.injective (Subtype.ext h))
        exact hℱ_disj (eℱ q₁).val (filter_subset _ _ (eℱ q₁).property)
          (eℱ q₂).val (filter_subset _ _ (eℱ q₂).property) hne p₁ p₂ hEq)
    (fun q ↦ by
      obtain ⟨⟨w, j⟩, hι⟩ := (mem_filter.mp (eℱ q).property).2
      exact ⟨w, j, (mem_filter.mp hι).2⟩)
    (fun w j ↦ by
      refine ⟨univ.filter fun q : Fin Q ↦ (eℱ q).val ∈ 𝒢 (w, j), ?_,
        fun q hq ↦ (mem_filter.mp (mem_filter.mp hq).2).2⟩
      have hbij : #(univ.filter fun q : Fin Q ↦ (eℱ q).val ∈ 𝒢 (w, j)) = #(ℱ' ∩ 𝒢 (w, j)) :=
        card_bij (fun q _ ↦ (eℱ q).val)
          (fun q hq ↦ mem_inter.mpr ⟨(eℱ q).property, (mem_filter.mp hq).2⟩)
          (fun _ _ _ _ h ↦ eℱ.injective (Subtype.ext h))
          (fun g hg ↦ ⟨eℱ.symm ⟨g, (mem_inter.mp hg).1⟩,
            mem_filter.mpr ⟨mem_univ _, by simpa using (mem_inter.mp hg).2⟩, by simp⟩)
      rw [hbij]
      exact Nat.cast_le (α := ℝ).mp
        ((ht_ub.trans (mul_le_mul_of_nonneg_right hα_hit hn_pos.le)).trans (hℱ'_hit (w, j))))
    q_pos hq_gap
    (fun m ↦ by
      rcases mem_filter.mp (hq_mem m) with ⟨hmA, hmK1, hmK2⟩
      obtain ⟨p, hpS, hp_eq⟩ := mem_image.mp hmA
      rcases mem_sinkPositions_iff.mp hpS with ⟨hd0, hd1⟩
      exact ⟨hmK1, hmK2, by omega, by omega,
        (congrArg dirs (Fin.ext hp_eq.symm)).trans hd0,
        (congrArg dirs (Fin.ext (by dsimp; omega))).trans hd1⟩)

/-- **Case 1 (switch-rich oriented-path absorber)**: if `dirs` has at least `γ_sw * |V|` direction
switches, there exists an absorbing subset `S_abs` of size `L_I + 1 - t` starting at `v_start`,
proved by pigeonholing switches into sinks (`≥ (γ_sw / 2) * |V|`) or sources (reduced to sinks via
`D.reverse`). -/
theorem exists_orientedPath_absorber_of_many_switches {ν τ η γ_sw : ℝ}
    (hν0 : 0 < ν) (hν4 : ν ≤ 1 / 4) (hντ : ν ≤ τ) (hτη : 2 * τ < η)
    (hντη : ν ^ 2 / 2 < τ * η) (h4τ : 4 * τ < 1) (hγ0 : 0 < γ_sw) :
    ∃ (n₀ : ℕ) (α_abs : ℝ), 0 < α_abs ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V),
        n₀ ≤ Fintype.card V →
        (D.IsRobustOutExpander ν τ ∨ D.reverse.IsRobustOutExpander ν τ) →
        η * (Fintype.card V : ℝ) ≤ (D.minSemidegree : ℝ) →
        ∀ (v_start : V) (L_I : ℕ),
          (L_I : ℝ) ≤ min (ν ^ 3 / 16) ((1 - 4 * τ) / 4) * (Fintype.card V : ℝ) →
          ∀ (dirs : Fin L_I → Bool),
            γ_sw * (Fintype.card V : ℝ) ≤ (#(switchPositions L_I dirs) : ℝ) →
            ∀ (t : ℕ), 1 ≤ t → (t : ℝ) ≤ α_abs * (Fintype.card V : ℝ) →
              ∃ (S_abs : Finset V) (v_end : V),
                #S_abs = L_I + 1 - t ∧ v_start ∈ S_abs ∧ v_end ∈ S_abs ∧ v_end ≠ v_start ∧
                ∀ U : Finset V, Disjoint U S_abs → #U = t →
                  ∃ f : Fin (L_I + 1) → V,
                    Function.Injective f ∧ f 0 = v_start ∧ f (Fin.last L_I) = v_end ∧
                    univ.image f = S_abs ∪ U ∧
                    ∀ i : Fin L_I, if dirs i then D.Adj (f i.castSucc) (f i.succ)
                      else D.Adj (f i.succ) (f i.castSucc) := by
  obtain ⟨n₀, α_abs, hα0, hsinks_thm⟩ :=
    exists_orientedPath_absorber_of_many_sinks hν0 hν4 hντ hτη hντη h4τ
      (show 0 < γ_sw / 2 by linarith)
  refine ⟨n₀, α_abs, hα0, fun {V} _ _ D hn0 hD hdeg v_start L_I hLI dirs hsw t ht1 ht_ub ↦ ?_⟩
  have hsum : (#(switchPositions L_I dirs) : ℝ) =
      (#(sinkPositions L_I dirs) : ℝ) + (#(sourcePositions L_I dirs) : ℝ) := by
    exact_mod_cast card_switchPositions_eq_add L_I dirs
  by_cases hsink : (γ_sw / 2) * (Fintype.card V : ℝ) ≤ (#(sinkPositions L_I dirs) : ℝ)
  · exact hsinks_thm D hn0 hD hdeg v_start L_I hLI dirs hsink t ht1 ht_ub
  · have hsrc : (γ_sw / 2) * (Fintype.card V : ℝ) ≤
        (#(sinkPositions L_I (fun i ↦ !dirs i)) : ℝ) := by
      rw [← sourcePositions_eq_sinkPositions_not]; linarith
    have hDrev : D.reverse.IsRobustOutExpander ν τ ∨ D.reverse.reverse.IsRobustOutExpander ν τ := by
      rw [reverse_reverse]; exact hD.symm
    obtain ⟨S_abs, v_end, hcard, hst, hend, hne, habs⟩ :=
      hsinks_thm D.reverse hn0 hDrev (by rwa [minSemidegree_reverse]) v_start L_I hLI
        (fun i ↦ !dirs i) hsrc t ht1 ht_ub
    refine ⟨S_abs, v_end, hcard, hst, hend, hne, fun U hUd hUc ↦ ?_⟩
    obtain ⟨f, hfinj, hf0, hfL, hfimg, hfadj⟩ := habs U hUd hUc
    refine ⟨f, hfinj, hf0, hfL, hfimg, fun i ↦ ?_⟩
    have hi := hfadj i; cases hd : dirs i <;> simpa [hd] using hi

end SwitchRichAbsorber

/-! ### Section 3: Non-Vacuity and Non-Tautology Witnesses on `Fin 4` -/

section Witnesses

/-- Positive non-vacuity witness on `Fin 4`: vertices `0` and `1` in
`(⊤ : Digraph (Fin 4)).loopless` share `2 = (1 / 2) * 4` common in-neighbors (`2` and `3`). -/
theorem commonInAdj_top_loopless_fin4 :
    (⊤ : Digraph (Fin 4)).loopless.commonInAdj (1 / 2) 0 1 := by
  classical
  rw [commonInAdj_iff_card_filter]
  refine ⟨by decide, ?_⟩
  have hfilt : (univ.filter fun u : Fin 4 ↦
      (⊤ : Digraph (Fin 4)).loopless.Adj u 0 ∧ (⊤ : Digraph (Fin 4)).loopless.Adj u 1) =
      ({2, 3} : Finset (Fin 4)) := by
    ext u; fin_cases u <;> simp
  rw [hfilt, card_pair (by decide), Fintype.card_fin]; norm_num

/-- Negative non-tautology witness on `Fin 4`: no pair of vertices is `commonInAdj` at density
`1 / 4` in `(⊥ : Digraph (Fin 4))`. -/
theorem not_commonInAdj_bot_fin4 :
    ¬ (⊥ : Digraph (Fin 4)).commonInAdj (1 / 4) 0 1 := by
  classical
  rw [commonInAdj_iff_card_filter]; simp

end Witnesses

end Digraph
