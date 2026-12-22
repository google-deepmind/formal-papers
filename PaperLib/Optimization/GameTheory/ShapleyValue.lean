module

public import PaperLib.Optimization.GameTheory.CooperativeCore
public import Mathlib.Data.Fintype.Perm

import Mathlib.Data.Nat.Choose.Sum

/-!
# The Shapley Value, Random-Order Representation, and Shapley Axioms

This module develops Shapley's (1953) value operator, combinatorial weights, ordering-average
representation, and core axiomatic properties for finite transferable-utility cooperative games
`v : Finset ι → ℝ` under standard Lean axioms:

- **Combinatorial Shapley weights (`shapleyWeight`)**: nonnegativity and positivity
  (`shapleyWeight_nonneg`, `shapleyWeight_pos`), binomial-reciprocal identities on the
  non-truncated coalition-size domain `s < n` (`choose_pred_mul_shapleyWeight`,
  `choose_mul_shapleyWeight`), and powerset normalization (`sum_shapleyWeight_powerset_erase`).
- **The Shapley value (`shapleyValue`, `shapleyLinearMap`)**: additivity, scalar homogeneity,
  finite-sum linearity, and bundling as an `ℝ`-linear map (`shapleyValue_add`,
  `shapleyValue_smul`, `shapleyValue_zero`, `shapleyValue_sum`, `shapleyLinearMap_apply`).
- **Random-order representation & Shapley's four axioms**: equivalence with the uniform average of
  marginal contribution vectors across all `(Fintype.card ι)!` linear orderings
  (`shapleyValue_eq_avg_marginalVector`), grand-coalition telescoping and efficiency
  (`sum_shapleyValue_eq`, `isEfficient_shapleyValue`), the null-player property
  (`shapleyValue_eq_zero_of_nullPlayer`), and permutation equivariance together with equal
  treatment of symmetric players (`shapleyValue_comp_perm`, `shapleyValue_eq_of_symmetric`).

## Main declarations

- `CooperativeGame.shapleyWeight`, `CooperativeGame.shapleyWeight_nonneg`,
  `CooperativeGame.shapleyWeight_pos`, `CooperativeGame.choose_pred_mul_shapleyWeight`,
  `CooperativeGame.choose_mul_shapleyWeight`, `CooperativeGame.sum_shapleyWeight_powerset_erase`:
  Shapley combinatorial weights, binomial identities, and normalization.
- `CooperativeGame.shapleyValue`, `CooperativeGame.shapleyValue_add`,
  `CooperativeGame.shapleyValue_smul`, `CooperativeGame.shapleyValue_zero`,
  `CooperativeGame.shapleyValue_sum`, `CooperativeGame.shapleyLinearMap`,
  `CooperativeGame.shapleyLinearMap_apply`: the Shapley value and its `ℝ`-linearity.
- `CooperativeGame.shapleyValue_eq_avg_marginalVector`, `CooperativeGame.sum_shapleyValue_eq`,
  `CooperativeGame.isEfficient_shapleyValue`,
  `CooperativeGame.shapleyValue_eq_zero_of_nullPlayer`, `CooperativeGame.shapleyValue_comp_perm`,
  `CooperativeGame.shapleyValue_eq_of_symmetric`: random-order representation and satisfaction of
  Shapley's efficiency, null-player, and symmetry axioms.
-/

public section

namespace CooperativeGame

/-! ### Shapley combinatorial weights -/

section ShapleyWeights

/-- Combinatorial Shapley weight `s! * (n - s - 1)! / n!` for a coalition of size `s` in an
`n`-player cooperative game. Here `s < n` is the coalition-size domain (corresponding to subsets
`S ⊆ N \ {i}`) where the natural-number subtraction `n - s - 1` is non-truncated; when
`n - 1 ≤ s`, `(n - s - 1)!` evaluates to `0! = 1`. -/
noncomputable def shapleyWeight (n s : ℕ) : ℝ :=
  (s.factorial * (n - s - 1).factorial : ℝ) / (n.factorial : ℝ)

/-- Definitional unfolding of `shapleyWeight`. -/
theorem shapleyWeight_def (n s : ℕ) :
    shapleyWeight n s = (s.factorial * (n - s - 1).factorial : ℝ) / (n.factorial : ℝ) := by
  rfl

/-- Every Shapley weight is nonnegative. -/
theorem shapleyWeight_nonneg (n s : ℕ) : 0 ≤ shapleyWeight n s := by
  rw [shapleyWeight_def]
  positivity

/-- Every Shapley weight is strictly positive. -/
theorem shapleyWeight_pos (n s : ℕ) : 0 < shapleyWeight n s := by
  rw [shapleyWeight_def]
  have hs : (0 : ℝ) < (s.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos s)
  have hns : (0 : ℝ) < ((n - s - 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (n - s - 1))
  have hn : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  positivity

/-- For `s < n`, multiplying `shapleyWeight n s` by the number `(n - 1).choose s` of coalitions of
size `s` in `N \ {i}` yields `1 / n`. -/
theorem choose_pred_mul_shapleyWeight {n s : ℕ} (hs : s < n) :
    ((n - 1).choose s : ℝ) * shapleyWeight n s = 1 / (n : ℝ) := by
  rcases n with _ | m
  · omega
  · have hsm : s ≤ m := Nat.lt_succ_iff.mp hs
    have hsub : m + 1 - s - 1 = m - s := by omega
    have hchoose : (m.choose s : ℝ) * (s.factorial : ℝ) * ((m - s).factorial : ℝ) =
        (m.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hsm
    have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ m
    have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hn_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    rw [shapleyWeight_def, Nat.add_sub_cancel, hsub, hfac, ← mul_div_assoc]
    rw [div_eq_div_iff (mul_ne_zero hn_ne hm_ne) hn_ne]
    calc
      (m.choose s : ℝ) * ((s.factorial : ℝ) * ((m - s).factorial : ℝ)) * ((m + 1 : ℕ) : ℝ)
          = ((m.choose s : ℝ) * (s.factorial : ℝ) * ((m - s).factorial : ℝ)) *
              ((m + 1 : ℕ) : ℝ) := by ring
      _ = (m.factorial : ℝ) * ((m + 1 : ℕ) : ℝ) := by rw [hchoose]
      _ = 1 * (((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ)) := by ring

/-- For `s < n`, `(n.choose s : ℝ) * shapleyWeight n s = 1 / ((n - s : ℕ) : ℝ)`. -/
theorem choose_mul_shapleyWeight {n s : ℕ} (hs : s < n) :
    (n.choose s : ℝ) * shapleyWeight n s = 1 / ((n - s : ℕ) : ℝ) := by
  have hle : s ≤ n := hs.le
  have hns_pos : 0 < n - s := Nat.sub_pos_of_lt hs
  have hsucc : n - s = (n - s - 1) + 1 := by omega
  have hchoose : (n.choose s : ℝ) * (s.factorial : ℝ) * ((n - s).factorial : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  have hfac : ((n - s).factorial : ℝ) = ((n - s : ℕ) : ℝ) * ((n - s - 1).factorial : ℝ) := by
    have hnat : (n - s).factorial = (n - s) * (n - s - 1).factorial := by
      conv_lhs => rw [hsucc]
      rw [Nat.factorial_succ, ← hsucc]
    exact_mod_cast hnat
  have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hns_ne : ((n - s : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hns_pos.ne'
  rw [shapleyWeight_def, ← mul_div_assoc, div_eq_div_iff hn_ne hns_ne]
  calc
    (n.choose s : ℝ) * ((s.factorial : ℝ) * ((n - s - 1).factorial : ℝ)) * ((n - s : ℕ) : ℝ)
        = (n.choose s : ℝ) * (s.factorial : ℝ) *
            (((n - s : ℕ) : ℝ) * ((n - s - 1).factorial : ℝ)) := by ring
    _ = (n.choose s : ℝ) * (s.factorial : ℝ) * ((n - s).factorial : ℝ) := by rw [← hfac]
    _ = 1 * (n.factorial : ℝ) := by rw [hchoose, one_mul]

end ShapleyWeights

/-! ### The Shapley value and linearity -/

section ShapleyValue

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The *Shapley value* `shapleyValue v i` assigned to player `i` in cooperative game `v`, given by
the weighted sum of marginal contributions `v (insert i S) - v S` over all coalitions
`S ⊆ Finset.univ.erase i`. -/
noncomputable def shapleyValue (v : Finset ι → ℝ) (i : ι) : ℝ :=
  ∑ S ∈ (Finset.univ.erase i).powerset,
    shapleyWeight (Fintype.card ι) S.card * (v (insert i S) - v S)

/-- Definitional unfolding of `shapleyValue`. -/
theorem shapleyValue_def (v : Finset ι → ℝ) (i : ι) :
    shapleyValue v i =
      ∑ S ∈ (Finset.univ.erase i).powerset,
        shapleyWeight (Fintype.card ι) S.card * (v (insert i S) - v S) := by
  rfl

/-- The Shapley weights over all subsets `S ⊆ Finset.univ.erase i` sum to `1`. -/
theorem sum_shapleyWeight_powerset_erase (i : ι) :
    ∑ S ∈ (Finset.univ.erase i).powerset, shapleyWeight (Fintype.card ι) S.card = 1 := by
  have hcard_pos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  have herase : (Finset.univ.erase i).card = Fintype.card ι - 1 :=
    Finset.card_erase_of_mem (Finset.mem_univ i)
  rw [Finset.sum_powerset_apply_card, herase]
  have hterm : ∀ s ∈ Finset.range (Fintype.card ι - 1 + 1),
      (Fintype.card ι - 1).choose s • shapleyWeight (Fintype.card ι) s =
        1 / (Fintype.card ι : ℝ) := by
    intro s hs
    rw [Finset.mem_range] at hs
    rw [nsmul_eq_mul]
    exact choose_pred_mul_shapleyWeight (by omega)
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsub : ((Fintype.card ι - 1 + 1 : ℕ) : ℝ) = (Fintype.card ι : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hcard_pos
  have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
  rw [hsub, mul_one_div_cancel hne]

/-- The Shapley value of the identically zero game is zero. -/
@[simp, grind =]
theorem shapleyValue_zero : shapleyValue (0 : Finset ι → ℝ) = 0 := by
  ext i
  rw [Pi.zero_apply, shapleyValue_def]
  simp

/-- Additivity of the Shapley value: `shapleyValue (u + w) = shapleyValue u + shapleyValue w`. -/
@[simp, grind =]
theorem shapleyValue_add (u w : Finset ι → ℝ) :
    shapleyValue (u + w) = shapleyValue u + shapleyValue w := by
  ext i
  simp only [Pi.add_apply, shapleyValue_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  ring

/-- Scalar homogeneity of the Shapley value: `shapleyValue (c • v) = c • shapleyValue v`. -/
@[simp, grind =]
theorem shapleyValue_smul (c : ℝ) (v : Finset ι → ℝ) :
    shapleyValue (c • v) = c • shapleyValue v := by
  ext i
  simp only [Pi.smul_apply, smul_eq_mul, shapleyValue_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  ring

/-- Finite-sum linearity of `shapleyValue`. -/
theorem shapleyValue_sum {α : Type*} (s : Finset α) (f : α → Finset ι → ℝ) :
    shapleyValue (∑ a ∈ s, f a) = ∑ a ∈ s, shapleyValue (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, shapleyValue_add, ih, Finset.sum_insert hat]

/-- The Shapley value bundled as an `ℝ`-linear map `(Finset ι → ℝ) →ₗ[ℝ] (ι → ℝ)`. -/
noncomputable def shapleyLinearMap : (Finset ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun := shapleyValue
  map_add' := shapleyValue_add
  map_smul' := shapleyValue_smul

/-- Evaluating `shapleyLinearMap` at `v` yields `shapleyValue v`. -/
@[simp, grind =]
theorem shapleyLinearMap_apply (v : Finset ι → ℝ) :
    shapleyLinearMap v = shapleyValue v := by
  rfl

/-! ### Average over linear orderings and Shapley axioms -/

/-- Bijection between orderings `σ : Fin (Fintype.card ι) ≃ ι` whose predecessor set for `i` equals
`S` (`i ∉ S`) and pairs of bijections onto `S` and onto `(Finset.univ.erase i) \ S`. -/
private noncomputable def predecessorFiberEquiv (i : ι) {S : Finset ι} (hiS : i ∉ S) :
    {σ : Fin (Fintype.card ι) ≃ ι // predecessors σ i = S} ≃
      (Fin S.card ≃ S) ×
        (Fin (Fintype.card ι - S.card - 1) ≃ ↑((Finset.univ.erase i) \ S)) := by
  let n := Fintype.card ι
  let R : Finset ι := (Finset.univ.erase i) \ S
  have hsub : S ⊆ Finset.univ.erase i :=
    Finset.subset_erase.mpr ⟨Finset.subset_univ S, hiS⟩
  have hn_pos : 0 < n := Fintype.card_pos_iff.mpr ⟨i⟩
  have herase_card : (Finset.univ.erase i).card = n - 1 :=
    Finset.card_erase_of_mem (Finset.mem_univ i)
  have hs_lt : S.card < n := by
    have hle := Finset.card_le_card hsub
    omega
  refine
    { toFun := fun ⟨σ, hσ⟩ ↦
        have hpos : (σ.symm i : ℕ) = S.card := by
          rw [← card_predecessors σ i, hσ]
        ({ toFun := fun a ↦
              ⟨σ ⟨a.val, by omega⟩, by
                have hmem : σ ⟨a.val, by omega⟩ ∈ predecessors σ i := by
                  rw [mem_predecessors_iff, Fin.lt_def, hpos]
                  simp
                exact hσ ▸ hmem⟩
           invFun := fun x ↦
              ⟨(σ.symm x.val : ℕ), by
                have hx : x.val ∈ predecessors σ i := hσ ▸ x.property
                rw [mem_predecessors_iff, Fin.lt_def, hpos] at hx
                exact hx⟩
           left_inv := fun a ↦ by ext; simp
           right_inv := fun x ↦ by ext; simp },
         { toFun := fun b ↦
              ⟨σ ⟨S.card + 1 + b.val, by omega⟩, by
                rw [Finset.mem_sdiff, Finset.mem_erase]
                refine ⟨⟨?_, Finset.mem_univ _⟩, ?_⟩
                · intro heq
                  have hv := congrArg (fun j ↦ (σ.symm j : ℕ)) heq
                  simp only [Equiv.symm_apply_apply, hpos] at hv
                  omega
                · intro hmemS
                  have hmemP : σ ⟨S.card + 1 + b.val, by omega⟩ ∈ predecessors σ i :=
                    hσ.symm ▸ hmemS
                  rw [mem_predecessors_iff, Fin.lt_def, hpos] at hmemP
                  simp only [Equiv.symm_apply_apply] at hmemP
                  omega⟩
           invFun := fun y ↦
              ⟨(σ.symm y.val : ℕ) - S.card - 1, by
                have hyR := y.property
                rw [Finset.mem_sdiff, Finset.mem_erase] at hyR
                have hne_pos : (σ.symm y.val : ℕ) ≠ S.card := by
                  intro heq
                  apply hyR.1.1
                  apply σ.symm.injective
                  ext
                  omega
                have hnlt : ¬ (σ.symm y.val : ℕ) < S.card := by
                  rw [← hpos, ← Fin.lt_def, ← mem_predecessors_iff, hσ]
                  exact hyR.2
                have hlt_n : (σ.symm y.val : ℕ) < n := (σ.symm y.val).isLt
                omega⟩
           left_inv := fun b ↦ by
              ext
              simp only [Equiv.symm_apply_apply]
              omega
           right_inv := fun y ↦ by
              have hyR := y.property
              rw [Finset.mem_sdiff, Finset.mem_erase] at hyR
              have hne_pos : (σ.symm y.val : ℕ) ≠ S.card := by
                intro heq
                apply hyR.1.1
                apply σ.symm.injective
                ext
                omega
              have hnlt : ¬ (σ.symm y.val : ℕ) < S.card := by
                have hpos' : (σ.symm i : ℕ) = S.card := by
                  rw [← card_predecessors σ i, hσ]
                rw [← hpos', ← Fin.lt_def, ← mem_predecessors_iff, hσ]
                exact hyR.2
              ext
              dsimp only
              have hidx : (⟨S.card + 1 + ((σ.symm y.val : ℕ) - S.card - 1), by omega⟩ : Fin n) =
                  σ.symm y.val := by
                ext
                dsimp
                omega
              rw [hidx, σ.apply_symm_apply] })
      invFun := fun ⟨e₁, e₂⟩ ↦
        let fwd : Fin n → ι := fun m ↦
          if hm : m.val < S.card then (e₁ ⟨m.val, hm⟩).val
          else if hm2 : m.val = S.card then i
          else (e₂ ⟨m.val - S.card - 1, by omega⟩).val
        let bwd : ι → Fin n := fun j ↦
          if hjS : j ∈ S then ⟨(e₁.symm ⟨j, hjS⟩).val, by omega⟩
          else if hji : j = i then ⟨S.card, hs_lt⟩
          else
            ⟨S.card + 1 +
                (e₂.symm ⟨j, Finset.mem_sdiff.mpr
                  ⟨Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, hjS⟩⟩).val,
              by
                have hlt := (e₂.symm ⟨j, Finset.mem_sdiff.mpr
                  ⟨Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, hjS⟩⟩).isLt
                omega⟩
        have hleft : Function.LeftInverse bwd fwd := by
          intro m
          ext
          dsimp only [fwd, bwd]
          by_cases hm : m.val < S.card
          · have hmS : (e₁ ⟨m.val, hm⟩).val ∈ S := (e₁ ⟨m.val, hm⟩).property
            simp [hm, hmS]
          · by_cases hm2 : m.val = S.card
            · simp [hm2, hiS]
            · have hmemR := (e₂ ⟨m.val - S.card - 1, by omega⟩).property
              have hnS : (e₂ ⟨m.val - S.card - 1, by omega⟩).val ∉ S :=
                (Finset.mem_sdiff.mp hmemR).2
              have hni : (e₂ ⟨m.val - S.card - 1, by omega⟩).val ≠ i :=
                (Finset.mem_erase.mp (Finset.mem_sdiff.mp hmemR).1).1
              simp only [hm, hm2, hnS, hni, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
              omega
        have hright : Function.RightInverse bwd fwd := by
          intro j
          dsimp only [fwd, bwd]
          by_cases hjS : j ∈ S
          · simp [hjS, (e₁.symm ⟨j, hjS⟩).isLt]
          · by_cases hji : j = i
            · subst hji
              simp [hiS]
            · have hnlt : ¬ S.card + 1 +
                  (e₂.symm ⟨j, Finset.mem_sdiff.mpr
                    ⟨Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, hjS⟩⟩).val < S.card := by omega
              have hneq : S.card + 1 +
                  (e₂.symm ⟨j, Finset.mem_sdiff.mpr
                    ⟨Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, hjS⟩⟩).val ≠ S.card := by omega
              simp only [hjS, hji, ↓reduceDIte, hnlt, hneq]
              have hsub_eq :
                  (⟨S.card + 1 +
                      (e₂.symm ⟨j, Finset.mem_sdiff.mpr
                        ⟨Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, hjS⟩⟩).val - S.card - 1,
                    by omega⟩ : Fin (n - S.card - 1)) =
                    e₂.symm ⟨j, Finset.mem_sdiff.mpr
                      ⟨Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, hjS⟩⟩ := by
                ext
                dsimp
                omega
              rw [hsub_eq, Equiv.apply_symm_apply]
        ⟨⟨fwd, bwd, hleft, hright⟩, by
          ext j
          rw [mem_predecessors_iff]
          change bwd j < bwd i ↔ j ∈ S
          have hbwd_i : bwd i = ⟨S.card, hs_lt⟩ := by simp [bwd, hiS]
          rw [hbwd_i, Fin.lt_def]
          dsimp only [bwd]
          by_cases hjS : j ∈ S
          · simp [hjS, (e₁.symm ⟨j, hjS⟩).isLt]
          · by_cases hji : j = i
            · subst hji
              simp [hiS]
            · simp only [hjS, hji, ↓reduceDIte, iff_false]
              exact Nat.not_lt.mpr (Nat.le_trans (Nat.le_succ _) (Nat.le_add_right _ _))⟩
      left_inv := fun ⟨σ, hσ⟩ ↦ by
        have hpos : (σ.symm i : ℕ) = S.card := by
          rw [← card_predecessors σ i, hσ]
        ext m
        dsimp only [Equiv.coe_fn_mk]
        split_ifs with hm hm2
        · rfl
        · apply σ.symm.injective
          ext
          simp [hm2, hpos]
        · congr 1
          ext
          dsimp
          omega
      right_inv := fun ⟨e₁, e₂⟩ ↦ by
        refine Prod.ext ?_ ?_
        · ext a
          dsimp only [Equiv.coe_fn_mk]
          simp [a.isLt]
        · ext b
          dsimp only [Equiv.coe_fn_mk]
          have hnlt : ¬ S.card + 1 + b.val < S.card := by omega
          have hneq : S.card + 1 + b.val ≠ S.card := by omega
          simp only [hnlt, hneq, ↓reduceDIte]
          congr 2
          ext
          dsimp
          omega }

private lemma card_filter_predecessors_eq (i : ι) {S : Finset ι} (hiS : i ∉ S) :
    (Finset.univ.filter fun σ : Fin (Fintype.card ι) ≃ ι ↦ predecessors σ i = S).card =
      S.card.factorial * (Fintype.card ι - S.card - 1).factorial := by
  rw [← Fintype.card_subtype]
  rw [Fintype.card_congr (predecessorFiberEquiv i hiS), Fintype.card_prod]
  let R : Finset ι := (Finset.univ.erase i) \ S
  have hsub : S ⊆ Finset.univ.erase i :=
    Finset.subset_erase.mpr ⟨Finset.subset_univ S, hiS⟩
  have hn_pos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  have herase_card : (Finset.univ.erase i).card = Fintype.card ι - 1 :=
    Finset.card_erase_of_mem (Finset.mem_univ i)
  have hR_card : R.card = Fintype.card ι - S.card - 1 := by
    have hsdiff : R.card + S.card = (Finset.univ.erase i).card :=
      Finset.card_sdiff_add_card_eq_card hsub
    rw [herase_card] at hsdiff
    omega
  have hcardS : Fintype.card (Fin S.card ≃ S) = S.card.factorial := by
    have eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    rw [Fintype.card_equiv eS, Fintype.card_fin]
  have hcardR : Fintype.card (Fin (Fintype.card ι - S.card - 1) ≃ R) =
      (Fintype.card ι - S.card - 1).factorial := by
    have hcard_eq : Fintype.card R = Fintype.card ι - S.card - 1 := by
      rw [Fintype.card_coe, hR_card]
    have eR : Fin (Fintype.card ι - S.card - 1) ≃ R :=
      (Fintype.equivFinOfCardEq hcard_eq).symm
    rw [Fintype.card_equiv eR, Fintype.card_fin]
  rw [hcardS, hcardR]

/-- **Random-Order Representation of the Shapley Value**: `shapleyValue v i` equals the uniform
average of player `i`'s marginal contributions across all `(Fintype.card ι)!` linear orderings
`σ : Fin (Fintype.card ι) ≃ ι`. -/
theorem shapleyValue_eq_avg_marginalVector (v : Finset ι → ℝ) (i : ι) :
    shapleyValue v i =
      (1 / ((Fintype.card ι).factorial : ℝ)) *
        ∑ σ : Fin (Fintype.card ι) ≃ ι, marginalVector v σ i := by
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (Fin (Fintype.card ι) ≃ ι)),
      predecessors σ i ∈ (Finset.univ.erase i).powerset := by
    intro σ _
    rw [Finset.mem_powerset, Finset.subset_erase]
    exact ⟨Finset.subset_univ _, notMem_predecessors_self σ i⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  rw [shapleyValue_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [Finset.mem_powerset, Finset.subset_erase] at hS
  have hterm : ∀ σ ∈ Finset.univ.filter
      (fun σ : Fin (Fintype.card ι) ≃ ι ↦ predecessors σ i = S),
      marginalVector v σ i = v (insert i S) - v S := by
    intro σ hσ
    rw [Finset.mem_filter] at hσ
    rw [marginalVector_def, hσ.2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_filter_predecessors_eq i hS.2,
    nsmul_eq_mul, shapleyWeight_def]
  push_cast
  ring

/-- The sum of the Shapley values across all players equals `v Finset.univ - v ∅`. -/
theorem sum_shapleyValue_eq (v : Finset ι → ℝ) :
    ∑ i : ι, shapleyValue v i = v Finset.univ - v ∅ := by
  simp_rw [shapleyValue_eq_avg_marginalVector, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [sum_marginalVector]
  rw [Finset.sum_const, Finset.card_univ,
    Fintype.card_equiv (Fintype.equivFin ι).symm, Fintype.card_fin, nsmul_eq_mul]
  have hne : ((Fintype.card ι).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

/-- **Efficiency of the Shapley Value**: for every grounded cooperative game `v`, `shapleyValue v`
is efficient (`∑ i, shapleyValue v i = v Finset.univ`). -/
theorem isEfficient_shapleyValue {v : Finset ι → ℝ} (hg : IsGrounded v) :
    IsEfficient v (shapleyValue v) := by
  rw [isEfficient_iff, sum_shapleyValue_eq, isGrounded_iff.mp hg, sub_zero]

/-- **Null-Player Property**: if player `i` contributes zero marginal worth to every coalition not
containing `i`, then `shapleyValue v i = 0`. -/
theorem shapleyValue_eq_zero_of_nullPlayer {v : Finset ι → ℝ} {i : ι}
    (hnull : ∀ S : Finset ι, i ∉ S → v (insert i S) = v S) :
    shapleyValue v i = 0 := by
  rw [shapleyValue_def]
  refine Finset.sum_eq_zero fun S hS ↦ ?_
  rw [Finset.mem_powerset, Finset.subset_erase] at hS
  rw [hnull S hS.2, sub_self, mul_zero]

/-- **Permutation Equivariance (Symmetry)**: permuting players by `π : Equiv.Perm ι` permutes their
Shapley values accordingly. -/
theorem shapleyValue_comp_perm (v : Finset ι → ℝ) (π : Equiv.Perm ι) (i : ι) :
    shapleyValue (fun S ↦ v (S.map π.toEmbedding)) i = shapleyValue v (π i) := by
  rw [shapleyValue_def, shapleyValue_def]
  refine Finset.sum_bij (fun S _ ↦ S.map π.toEmbedding) ?_ ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_powerset, Finset.subset_erase] at hS ⊢
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.mem_map_equiv]
    simpa using hS.2
  · intro S₁ _ S₂ _ h12
    ext x
    have hmem := Finset.ext_iff.mp h12 (π x)
    simpa using hmem
  · intro T hT
    rw [Finset.mem_powerset, Finset.subset_erase] at hT
    refine ⟨T.map π.symm.toEmbedding, ?_, ?_⟩
    · rw [Finset.mem_powerset, Finset.subset_erase]
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.mem_map_equiv]
      simpa using hT.2
    · ext x
      simp
  · intro S _
    simp only [Finset.card_map, Finset.map_insert, Equiv.coe_toEmbedding]

end ShapleyValue

private lemma map_swap_eq_self {ι : Type*} [DecidableEq ι] {S : Finset ι} {i j : ι}
    (hij : i ∈ S ↔ j ∈ S) :
    S.map (Equiv.swap i j).toEmbedding = S := by
  ext x
  rw [Finset.mem_map_equiv, Equiv.symm_swap]
  by_cases hxi : x = i
  · subst hxi; simpa using hij.symm
  · by_cases hxj : x = j
    · subst hxj; simpa using hij
    · rw [Equiv.swap_apply_of_ne_of_ne hxi hxj]

private lemma map_swap_eq_of_symmetric {ι : Type*} [DecidableEq ι] {v : Finset ι → ℝ} {i j : ι}
    (hsym : ∀ S : Finset ι, i ∉ S → j ∉ S → v (insert i S) = v (insert j S))
    (S : Finset ι) :
    v (S.map (Equiv.swap i j).toEmbedding) = v S := by
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
  · rw [map_swap_eq_self (iff_of_true hi hj)]
  · let R : Finset ι := S.erase i
    have hiR : i ∉ R := Finset.notMem_erase i S
    have hjR : j ∉ R := fun h ↦ hj (Finset.mem_of_mem_erase h)
    rw [← Finset.insert_erase hi, Finset.map_insert, Equiv.coe_toEmbedding,
      Equiv.swap_apply_left, map_swap_eq_self (iff_of_false hiR hjR)]
    exact (hsym R hiR hjR).symm
  · let R : Finset ι := S.erase j
    have hjR : j ∉ R := Finset.notMem_erase j S
    have hiR : i ∉ R := fun h ↦ hi (Finset.mem_of_mem_erase h)
    rw [← Finset.insert_erase hj, Finset.map_insert, Equiv.coe_toEmbedding,
      Equiv.swap_apply_right, map_swap_eq_self (iff_of_false hiR hjR)]
    exact hsym R hiR hjR
  · rw [map_swap_eq_self (iff_of_false hi hj)]

/-- **Equal Treatment of Symmetric Players**: if players `i` and `j` make identical marginal
contributions to every coalition containing neither `i` nor `j`, then
`shapleyValue v i = shapleyValue v j`. -/
theorem shapleyValue_eq_of_symmetric {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : Finset ι → ℝ} {i j : ι}
    (hsym : ∀ S : Finset ι, i ∉ S → j ∉ S → v (insert i S) = v (insert j S)) :
    shapleyValue v i = shapleyValue v j := by
  have hinv : (fun S ↦ v (S.map (Equiv.swap i j).toEmbedding)) = v := by
    ext S
    exact map_swap_eq_of_symmetric hsym S
  calc
    shapleyValue v i
        = shapleyValue (fun S ↦ v (S.map (Equiv.swap i j).toEmbedding)) i := by rw [hinv]
    _ = shapleyValue v (Equiv.swap i j i) := shapleyValue_comp_perm v (Equiv.swap i j) i
    _ = shapleyValue v j := by rw [Equiv.swap_apply_left]

end CooperativeGame
