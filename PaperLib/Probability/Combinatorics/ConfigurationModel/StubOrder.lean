module

public import PaperLib.Probability.ConfigurationModel.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Perm

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform Stub Orderings and Finite-Sample Concentration Primitives

Finite-probability primitives on the space `StubOrder d m := Fin (2 * m) ≃ Stub d` of linear
orderings of the `2 * m` stubs in the configuration model $\mathbb{CM}(\mathbf{d})$: uniform
probability `ordProb`, expectation `ordMean`, variance `ordVar`, Chebyshev's inequality,
deterministic minimum-stub selection `minStub`, maximum degree `maxDeg`, unperturbed rank-survival
counts `unpertVertCount` / `unpertStubCount`, and falling-factorial survival probabilities
`fallingProb`.

## Main declarations

- `StubOrder`, `card_stubOrder`, `ordProb`, `ordMean`, `ordVar`, `ordProb_chebyshev`.
- `maxDeg`, `minStub`, `minStub_mem`, `unpertVertCount`, `unpertStubCount`, `fallingProb`.

## References

- S. Janson and M. J. Łuczak (2009), *A new approach to the giant component problem*,
  Random Structures & Algorithms **34**(2), 197–216, doi:10.1002/rsa.20231.
-/

public section

open Finset
open ProbabilityTheory.ConfigurationModel

namespace PaperLib.ProbabilityTheory.ConfigurationModel

/-! ### 1. Stub Orderings and Uniform Probability -/

/-- A linear ordering of the `2 * m` stubs of a degree sequence `d : V → ℕ`. -/
abbrev StubOrder {V : Type*} (d : V → ℕ) (m : ℕ) : Type _ := Fin (2 * m) ≃ Stub d

section OrdMeasure

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- When $\sum_v d(v) = 2m$, there are $(2m)!$ stub orderings. -/
theorem card_stubOrder {d : V → ℕ} {m : ℕ} (hm : degreeSequenceSum d = 2 * m) :
    Fintype.card (StubOrder d m) = (2 * m).factorial := by
  have hcard : Fintype.card (Stub d) = Fintype.card (Fin (2 * m)) := by
    rw [card_stub, hm, Fintype.card_fin]
  have e : StubOrder d m ≃ Equiv.Perm (Fin (2 * m)) :=
    Equiv.equivCongr (Equiv.refl _) (Fintype.equivOfCardEq hcard)
  rw [Fintype.card_congr e, Fintype.card_perm, Fintype.card_fin]

/-- Uniform probability on `StubOrder d m`. -/
noncomputable def ordProb {d : V → ℕ} {m : ℕ} (P : StubOrder d m → Prop) [DecidablePred P] : ℝ :=
  (#(univ.filter P) : ℝ) / (Fintype.card (StubOrder d m) : ℝ)

theorem ordProb_def {d : V → ℕ} {m : ℕ} (P : StubOrder d m → Prop) [DecidablePred P] :
    ordProb P = (#(univ.filter P) : ℝ) / (Fintype.card (StubOrder d m) : ℝ) := by rfl

/-- Uniform expectation on `StubOrder d m`. -/
noncomputable def ordMean {d : V → ℕ} {m : ℕ} (X : StubOrder d m → ℝ) : ℝ :=
  (∑ ord : StubOrder d m, X ord) / (Fintype.card (StubOrder d m) : ℝ)

theorem ordMean_def {d : V → ℕ} {m : ℕ} (X : StubOrder d m → ℝ) :
    ordMean X = (∑ ord : StubOrder d m, X ord) / (Fintype.card (StubOrder d m) : ℝ) := by rfl

/-- Uniform variance on `StubOrder d m`. -/
noncomputable def ordVar {d : V → ℕ} {m : ℕ} (X : StubOrder d m → ℝ) : ℝ :=
  ordMean (fun ord ↦ (X ord - ordMean X) ^ 2)

theorem ordVar_def {d : V → ℕ} {m : ℕ} (X : StubOrder d m → ℝ) :
    ordVar X = ordMean (fun ord ↦ (X ord - ordMean X) ^ 2) := by rfl

theorem ordProb_nonneg {d : V → ℕ} {m : ℕ} (P : StubOrder d m → Prop) [DecidablePred P] :
    0 ≤ ordProb P := by rw [ordProb_def]; positivity

theorem ordProb_le_one {d : V → ℕ} {m : ℕ} (P : StubOrder d m → Prop) [DecidablePred P] :
    ordProb P ≤ 1 := by
  rw [ordProb_def]
  rcases Nat.eq_zero_or_pos (Fintype.card (StubOrder d m)) with h0 | hpos
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr hpos)]
    exact Nat.cast_le.mpr ((card_filter_le _ _).trans_eq card_univ)

theorem ordProb_mono {d : V → ℕ} {m : ℕ} {P Q : StubOrder d m → Prop}
    [DecidablePred P] [DecidablePred Q] (hPQ : ∀ ord, P ord → Q ord) :
    ordProb P ≤ ordProb Q := by
  rw [ordProb_def, ordProb_def]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card fun ord h ↦
    mem_filter.mpr ⟨mem_univ ord, hPQ ord (mem_filter.mp h).2⟩)) (Nat.cast_nonneg _)

theorem ordProb_union_le {d : V → ℕ} {m : ℕ} (P Q : StubOrder d m → Prop)
    [DecidablePred P] [DecidablePred Q] :
    ordProb (fun ord ↦ P ord ∨ Q ord) ≤ ordProb P + ordProb Q := by
  rw [ordProb_def, ordProb_def, ordProb_def, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  norm_cast
  calc #(univ.filter fun ord ↦ P ord ∨ Q ord)
      = #(univ.filter P ∪ univ.filter Q) := by congr 1; ext ord; simp
    _ ≤ #(univ.filter P) + #(univ.filter Q) := card_union_le _ _

theorem ordProb_biUnion_le {ι : Type*} (s : Finset ι) {d : V → ℕ} {m : ℕ}
    (P : ι → StubOrder d m → Prop) [∀ i, DecidablePred (P i)]
    [DecidablePred (fun ord ↦ ∃ i ∈ s, P i ord)] :
    ordProb (fun ord ↦ ∃ i ∈ s, P i ord) ≤ ∑ i ∈ s, ordProb (P i) := by
  rw [ordProb_def]; simp_rw [ordProb_def, div_eq_mul_inv, ← sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
  norm_cast
  calc #(univ.filter fun ord ↦ ∃ i ∈ s, P i ord)
      = #(s.biUnion fun i ↦ univ.filter (P i)) := by congr 1; ext ord; simp
    _ ≤ ∑ i ∈ s, #(univ.filter (P i)) := card_biUnion_le

theorem ordProb_eq_ordMean_indicator {d : V → ℕ} {m : ℕ} (P : StubOrder d m → Prop)
    [DecidablePred P] :
    ordProb P = ordMean (fun ord ↦ if P ord then (1 : ℝ) else 0) := by
  rw [ordProb_def, ordMean_def, sum_boole]

theorem ordMean_const {d : V → ℕ} {m : ℕ} (hm : degreeSequenceSum d = 2 * m) (c : ℝ) :
    ordMean (d := d) (m := m) (fun _ ↦ c) = c := by
  rw [ordMean_def, sum_const, card_univ, nsmul_eq_mul, card_stubOrder hm]
  have hne : ((2 * m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  exact mul_div_cancel_left₀ c hne

theorem ordMean_add {d : V → ℕ} {m : ℕ} (X Y : StubOrder d m → ℝ) :
    ordMean (fun ord ↦ X ord + Y ord) = ordMean X + ordMean Y := by
  rw [ordMean_def, ordMean_def, ordMean_def, sum_add_distrib, add_div]

theorem ordMean_sub {d : V → ℕ} {m : ℕ} (X Y : StubOrder d m → ℝ) :
    ordMean (fun ord ↦ X ord - Y ord) = ordMean X - ordMean Y := by
  rw [ordMean_def, ordMean_def, ordMean_def, sum_sub_distrib, sub_div]

theorem ordMean_const_mul {d : V → ℕ} {m : ℕ} (c : ℝ) (X : StubOrder d m → ℝ) :
    ordMean (fun ord ↦ c * X ord) = c * ordMean X := by
  rw [ordMean_def, ordMean_def, ← mul_sum, mul_div_assoc]

theorem ordMean_sum {ι : Type*} (s : Finset ι) {d : V → ℕ} {m : ℕ}
    (X : ι → StubOrder d m → ℝ) :
    ordMean (fun ord ↦ ∑ i ∈ s, X i ord) = ∑ i ∈ s, ordMean (X i) := by
  rw [ordMean_def, sum_comm, sum_div]; rfl

theorem ordMean_le_ordMean {d : V → ℕ} {m : ℕ} {X Y : StubOrder d m → ℝ}
    (hXY : ∀ ord, X ord ≤ Y ord) : ordMean X ≤ ordMean Y :=
  div_le_div_of_nonneg_right (sum_le_sum fun ord _ ↦ hXY ord) (Nat.cast_nonneg _)

theorem ordVar_nonneg {d : V → ℕ} {m : ℕ} (X : StubOrder d m → ℝ) : 0 ≤ ordVar X := by
  rw [ordVar_def, ordMean_def]
  exact div_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

theorem ordVar_eq_ordMean_sq_sub_sq {d : V → ℕ} {m : ℕ} (hm : degreeSequenceSum d = 2 * m)
    (X : StubOrder d m → ℝ) :
    ordVar X = ordMean (fun ord ↦ X ord ^ 2) - (ordMean X) ^ 2 := by
  let μ := ordMean X
  have hexp : (fun ord ↦ (X ord - μ) ^ 2) =
      fun ord ↦ X ord ^ 2 - (2 * μ) * X ord + μ ^ 2 := by ext ord; ring
  rw [ordVar_def, hexp, ordMean_add, ordMean_sub, ordMean_const_mul, ordMean_const hm]
  dsimp [μ]; ring

/-- Markov's inequality on `StubOrder d m`. -/
theorem ordProb_markov {d : V → ℕ} {m : ℕ} {X : StubOrder d m → ℝ}
    (hX : ∀ ord, 0 ≤ X ord) {t : ℝ} (ht : 0 < t) [DecidablePred (fun ord ↦ t ≤ X ord)] :
    ordProb (fun ord ↦ t ≤ X ord) ≤ ordMean X / t := by
  rw [ordProb_eq_ordMean_indicator, le_div_iff₀ ht, mul_comm, ← ordMean_const_mul]
  refine ordMean_le_ordMean fun ord ↦ ?_
  by_cases h : t ≤ X ord
  · simp [h]
  · simp [h, hX ord]

/-- Chebyshev's inequality on `StubOrder d m`. -/
theorem ordProb_chebyshev {d : V → ℕ} {m : ℕ} (X : StubOrder d m → ℝ) {ε : ℝ} (hε : 0 < ε)
    [DecidablePred (fun ord ↦ ε ≤ |X ord - ordMean X|)] :
    ordProb (fun ord ↦ ε ≤ |X ord - ordMean X|) ≤ ordVar X / ε ^ 2 := by
  classical
  have hmono : ordProb (fun ord ↦ ε ≤ |X ord - ordMean X|) ≤
      ordProb (d := d) (m := m) (fun ord ↦ ε ^ 2 ≤ (X ord - ordMean X) ^ 2) := by
    refine ordProb_mono fun ord h ↦ ?_
    rw [← sq_abs (X ord - ordMean X)]
    exact pow_le_pow_left₀ hε.le h 2
  exact hmono.trans (ordProb_markov (fun _ ↦ sq_nonneg _) (pow_pos hε 2))

end OrdMeasure

/-! ### 2. Maximum Degree, Deterministic Stub Selection, and Rank-Survival Observables -/

/-- Maximum stub degree $\max_{v \in V} d(v)$ (or `0` when `V` is empty). -/
def maxDeg {V : Type*} [Fintype V] (d : V → ℕ) : ℕ := univ.sup d

theorem maxDeg_def {V : Type*} [Fintype V] (d : V → ℕ) : maxDeg d = univ.sup d := by rfl

theorem le_maxDeg {V : Type*} [Fintype V] (d : V → ℕ) (v : V) : d v ≤ maxDeg d :=
  Finset.le_sup (f := d) (mem_univ v)

theorem maxDeg_le_iff {V : Type*} [Fintype V] (d : V → ℕ) (k : ℕ) :
    maxDeg d ≤ k ↔ ∀ v : V, d v ≤ k := by
  simp [maxDeg, Finset.sup_le_iff]

/-- Deterministic minimum stub in a nonempty finset `S` of `Stub d` under a linear order on `V`
(lexicographic by host vertex, then local stub index). -/
def minStub {V : Type*} [LinearOrder V] {d : V → ℕ} (S : Finset (Stub d)) (hS : S.Nonempty) :
    Stub d :=
  let v : V := (S.image Sigma.fst).min' (hS.image _)
  have hv_mem : v ∈ S.image Sigma.fst := min'_mem _ _
  let F : Finset (Stub d) := S.filter (fun s ↦ s.1 = v)
  have hF : F.Nonempty := by
    obtain ⟨s, hs, hsv⟩ := mem_image.mp hv_mem
    exact ⟨s, mem_filter.mpr ⟨hs, hsv⟩⟩
  let i : ℕ := (F.image (fun s ↦ s.2.val)).min' (hF.image _)
  have hi_mem : i ∈ F.image (fun s ↦ s.2.val) := min'_mem _ _
  have hi_lt : i < d v := by
    obtain ⟨s, hs, hsi⟩ := mem_image.mp hi_mem
    have hsv : s.1 = v := (mem_filter.mp hs).2
    rw [← hsi, ← hsv]; exact s.2.isLt
  ⟨v, ⟨i, hi_lt⟩⟩

theorem minStub_mem {V : Type*} [LinearOrder V] {d : V → ℕ} (S : Finset (Stub d))
    (hS : S.Nonempty) : minStub S hS ∈ S := by
  unfold minStub
  set v : V := (S.image Sigma.fst).min' (hS.image _)
  have hv_mem : v ∈ S.image Sigma.fst := min'_mem _ _
  set F : Finset (Stub d) := S.filter (fun s ↦ s.1 = v)
  have hF : F.Nonempty := by
    obtain ⟨s, hs, hsv⟩ := mem_image.mp hv_mem
    exact ⟨s, mem_filter.mpr ⟨hs, hsv⟩⟩
  set i : ℕ := (F.image (fun s ↦ s.2.val)).min' (hF.image _)
  have hi_mem : i ∈ F.image (fun s ↦ s.2.val) := min'_mem _ _
  obtain ⟨s, hsF, hsi⟩ := mem_image.mp hi_mem
  obtain ⟨hsS, hsv⟩ := mem_filter.mp hsF
  have hi_lt : i < d v := by rw [← hsi, ← hsv]; exact s.2.isLt
  have heq : (⟨v, ⟨i, hi_lt⟩⟩ : Stub d) = s := by
    cases s with | mk u j =>
    dsimp only at hsv hsi; subst hsv
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hsi.symm))
  change (⟨v, ⟨i, _⟩⟩ : Stub d) ∈ S
  rw [heq]; exact hsS

/-- Number of degree-`j` vertices all of whose stubs have rank at least `r` under `ord`. -/
def unpertVertCount {V : Type*} [Fintype V] {d : V → ℕ} {m : ℕ}
    (ord : StubOrder d m) (j r : ℕ) : ℕ :=
  #(univ.filter fun v : V ↦ d v = j ∧ ∀ i : Fin (d v), r ≤ (ord.symm ⟨v, i⟩).val)

theorem unpertVertCount_def {V : Type*} [Fintype V] {d : V → ℕ} {m : ℕ}
    (ord : StubOrder d m) (j r : ℕ) :
    unpertVertCount ord j r =
      #(univ.filter fun v : V ↦ d v = j ∧ ∀ i : Fin (d v), r ≤ (ord.symm ⟨v, i⟩).val) := by rfl

/-- Total stub count of vertices all of whose stubs have rank at least `r` under `ord`. -/
def unpertStubCount {V : Type*} [Fintype V] {d : V → ℕ} {m : ℕ}
    (ord : StubOrder d m) (r : ℕ) : ℕ :=
  ∑ v : V, if ∀ i : Fin (d v), r ≤ (ord.symm ⟨v, i⟩).val then d v else 0

theorem unpertStubCount_def {V : Type*} [Fintype V] {d : V → ℕ} {m : ℕ}
    (ord : StubOrder d m) (r : ℕ) :
    unpertStubCount ord r =
      ∑ v : V, if ∀ i : Fin (d v), r ≤ (ord.symm ⟨v, i⟩).val then d v else 0 := by rfl

theorem unpertVertCount_antitone {V : Type*} [Fintype V] {d : V → ℕ} {m : ℕ}
    (ord : StubOrder d m) (j : ℕ) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    unpertVertCount ord j r₂ ≤ unpertVertCount ord j r₁ :=
  card_le_card fun _ hv ↦ by
    obtain ⟨_, hdj, hall⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨mem_univ _, hdj, fun i ↦ h.trans (hall i)⟩

theorem unpertStubCount_antitone {V : Type*} [Fintype V] {d : V → ℕ} {m : ℕ}
    (ord : StubOrder d m) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    unpertStubCount ord r₂ ≤ unpertStubCount ord r₁ :=
  sum_le_sum fun v _ ↦ by
    split_ifs with h2 h1
    · exact le_rfl
    · exact absurd (fun i ↦ h.trans (h2 i)) h1
    · exact Nat.zero_le _
    · exact le_rfl

@[simp] theorem unpertStubCount_zero {V : Type*} [Fintype V] {d : V → ℕ} {m : ℕ}
    (ord : StubOrder d m) : unpertStubCount ord 0 = degreeSequenceSum d := by
  simp [unpertStubCount, degreeSequenceSum_def]

@[simp] theorem unpertStubCount_end {V : Type*} [Fintype V] {d : V → ℕ} {m : ℕ}
    (ord : StubOrder d m) : unpertStubCount ord (2 * m) = 0 := by
  refine sum_eq_zero fun v _ ↦ ?_
  split_ifs with h
  · by_contra hd0
    have hlt := (ord.symm ⟨v, ⟨0, Nat.pos_of_ne_zero hd0⟩⟩).isLt
    have hge := h ⟨0, Nat.pos_of_ne_zero hd0⟩
    omega
  · rfl

/-- Exact falling-factorial survival probability
$q_k(N, r) = \prod_{i = 0}^{k - 1} \frac{N - r - i}{N - i}$ for $k \le N - r$, and $0$ otherwise. -/
noncomputable def fallingProb (N r k : ℕ) : ℝ :=
  if k ≤ N - r then ∏ i ∈ range k, (((N - r - i : ℕ) : ℝ) / ((N - i : ℕ) : ℝ)) else 0

theorem fallingProb_def (N r k : ℕ) :
    fallingProb N r k =
      if k ≤ N - r then ∏ i ∈ range k, (((N - r - i : ℕ) : ℝ) / ((N - i : ℕ) : ℝ)) else 0 := by
  rfl

@[simp] theorem fallingProb_zero (N r : ℕ) : fallingProb N r 0 = 1 := by simp [fallingProb]

theorem fallingProb_nonneg (N r k : ℕ) : 0 ≤ fallingProb N r k := by
  unfold fallingProb; split_ifs
  · exact prod_nonneg fun _ _ ↦ by positivity
  · exact le_rfl

end PaperLib.ProbabilityTheory.ConfigurationModel
