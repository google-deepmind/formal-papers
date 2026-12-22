module

public import PaperLib.RepresentationTheory.SymmetricGroup.RoichmanRimHook
public import TauCeti.Combinatorics.Young.RimHook
public import TauCeti.Combinatorics.Young.StandardTableau.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Abacus Rim-Hook Splitting Bounds for Roichman's Theorem

This module proves the two abacus/beta-number rim-hook splitting inequalities used in the
unconditional proof of Roichman's symmetric-group character ratio bound
(`TauCeti.roichman_spechtChar_bound`):

1. **Doubling inequality** (`PaperLib.Roichman.rimHookWeight_two_mul_le`):
   for every Young diagram `D` and positive integer `m`,
   `rimHookWeight D [2 * m] ≤ rimHookWeight D [m, m]`.
2. **Large-cycle splitting inequality** (`PaperLib.Roichman.rimHookWeight_large_cycle_le`):
   for every Young diagram `D` and integers `1 ≤ s` with `2 * s ≤ r`,
   `(rimHookWeight D [r] : ℝ) ≤ 2 * (rimHookWeight D [s] : ℝ) + (standardCount D : ℝ) / 2 ^ s`.

The proofs work on the beta-number set `betaSet D N = {D.betaNumber N i | i < N}` of `D`:
each `r`-rim-hook removal lowers one bead `y` to a free position `x = y - r`, and splits cleanly
into three cases depending on the occupancy of `y - s` and `x + s`. In the first two cases the
rim hook factors into an `s`-rim-hook followed by an `(r - s)`-rim-hook; in the third case the
rim hook contains a corner `x₀` whose removal splits the remaining cells into two incomparable
sets of size at least `s`, forcing at least `2 ^ s` skew standard Young tableaux.

## Main declarations

- `PaperLib.Roichman.rimHookWeight_two_mul_le`.
- `PaperLib.Roichman.rimHookWeight_large_cycle_le`.
-/

public section

open scoped BigOperators Nat

namespace PaperLib.Roichman

open YoungDiagram

/-! ### 1. Beta-Number Sets and Rim-Hook Factorization -/

/-- The finite set of beta-numbers `{D.betaNumber N i | i < N}`. -/
private def betaSet (D : YoungDiagram) (N : ℕ) : Finset ℕ :=
  (Finset.range N).image (D.betaNumber N)

private theorem mem_betaSet {D : YoungDiagram} {N v : ℕ} :
    v ∈ betaSet D N ↔ ∃ i < N, D.betaNumber N i = v := by
  simp [betaSet]

/-- Two Young diagrams with at most `N` rows and the same set of `N` beta-numbers are equal. -/
private theorem eq_of_betaSet_eq {D₁ D₂ : YoungDiagram} {N : ℕ}
    (h₁ : D₁.colLen 0 ≤ N) (h₂ : D₂.colLen 0 ≤ N) (heq : betaSet D₁ N = betaSet D₂ N) :
    D₁ = D₂ := by
  have hanti : ∀ D : YoungDiagram, StrictAnti fun i : Fin N => D.betaNumber N i :=
    fun D _ _ hij => D.betaNumber_lt_betaNumber hij (Fin.is_lt _)
  have hrange : Set.range (fun i : Fin N => D₁.betaNumber N i) =
      Set.range (fun i : Fin N => D₂.betaNumber N i) := by
    ext v
    simp only [Set.mem_range]
    have hmem : v ∈ betaSet D₁ N ↔ v ∈ betaSet D₂ N := by rw [heq]
    simp only [mem_betaSet] at hmem
    constructor
    · rintro ⟨⟨i, hi⟩, rfl⟩
      obtain ⟨j, hj, h⟩ := hmem.mp ⟨i, hi, rfl⟩
      exact ⟨⟨j, hj⟩, h⟩
    · rintro ⟨⟨j, hj⟩, rfl⟩
      obtain ⟨i, hi, h⟩ := hmem.mpr ⟨j, hj, rfl⟩
      exact ⟨⟨i, hi⟩, h⟩
  have hfun := ((hanti D₁).range_inj_of_wellFoundedGT (hanti D₂)).mp hrange
  exact eq_of_betaNumber_eq h₁ h₂ fun i hi => congrFun hfun ⟨i, hi⟩

/-- Removing a rim hook `D / ν` with rows `[a, b]` (`b < N`) replaces the beta-number
`ν.betaNumber N b` of `ν` by `ν.betaNumber N b + (D.card - ν.card)`. -/
private theorem betaSet_of_isRimHook {D ν : YoungDiagram} {a b N : ℕ}
    (h : IsRimHook D ν) (hab : D.rimHookRows ν = Finset.Icc a b) (hbN : b < N) :
    betaSet D N =
      insert (ν.betaNumber N b + (D.card - ν.card)) ((betaSet ν N).erase (ν.betaNumber N b)) := by
  have hu := h.update_betaNumber_eq_comp_cycleIcc hab hbN
  ext v
  simp only [mem_betaSet, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hmem : D.betaNumber N i ∈
        Set.range ((fun k : Fin N => D.betaNumber N k) ∘
          Fin.cycleIcc ⟨a, (h.le_of_rimHookRows_eq_Icc hab).trans_lt hbN⟩ ⟨b, hbN⟩) := by
      rw [EquivLike.range_comp]
      exact ⟨⟨i, hi⟩, rfl⟩
    rw [← hu] at hmem
    rcases hmem with ⟨⟨j, hj⟩, hjv⟩
    by_cases hjb : j = b
    · left
      subst hjb
      rw [Function.update_self] at hjv
      exact hjv.symm
    · right
      rw [Function.update_of_ne (by simpa [Fin.ext_iff] using hjb)] at hjv
      refine ⟨?_, j, hj, hjv⟩
      intro heq
      have hinj := ν.injOn_betaNumber N hj hbN (hjv.trans heq)
      exact hjb hinj
  · rintro (rfl | ⟨hne, j, hj, rfl⟩)
    · have haN : a < N := (h.le_of_rimHookRows_eq_Icc hab).trans_lt hbN
      have hcard := h.card_add_betaNumber hab hbN
      have hlt := h.card_lt
      exact ⟨a, haN, by omega⟩
    · have hjb : j ≠ b := by
        rintro rfl
        exact hne rfl
      have hmem : ν.betaNumber N j ∈
          Set.range (Function.update (fun k : Fin N => ν.betaNumber N k) ⟨b, hbN⟩
            (ν.betaNumber N b + (D.card - ν.card))) := by
        refine ⟨⟨j, hj⟩, ?_⟩
        rw [Function.update_of_ne (by simpa [Fin.ext_iff] using hjb)]
      rw [hu, EquivLike.range_comp] at hmem
      rcases hmem with ⟨⟨i, hi⟩, hiv⟩
      exact ⟨i, hi, hiv⟩

/-- Adding a rim hook `D / ν` of size `s₁ + s₂` factors as `D / μ` (size `s₂`) followed by `μ / ν`
(size `s₁`) whenever the intermediate position `ν.betaNumber N b + s₁` is not in `betaSet D N`. -/
private theorem exists_mid_of_notMem_betaSet {D ν : YoungDiagram} {a b N s₁ s₂ : ℕ}
    (h : IsRimHook D ν) (hab : D.rimHookRows ν = Finset.Icc a b)
    (hD : D.colLen 0 ≤ N) (hcard : ν.card + (s₁ + s₂) = D.card)
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (hfree : ν.betaNumber N b + s₁ ∉ betaSet D N) :
    ∃ μ : YoungDiagram,
      IsRimHook D μ ∧ μ.card + s₂ = D.card ∧ IsRimHook μ ν ∧ ν.card + s₁ = μ.card := by
  have hbN : b < N := (h.lt_colLen_of_rimHookRows_eq_Icc hab).trans_le hD
  have hνN : ν.colLen 0 ≤ N := (colLen_le_of_le h.le 0).trans hD
  have hsub : D.card - ν.card = s₁ + s₂ := by omega
  have hbetaD := betaSet_of_isRimHook h hab hbN
  rw [hsub] at hbetaD
  have hfree_ν : ∀ i < N, ν.betaNumber N i ≠ ν.betaNumber N b + s₁ := by
    intro i hi heq
    apply hfree
    rw [hbetaD, Finset.mem_insert, Finset.mem_erase]
    right
    exact ⟨by omega, mem_betaSet.mpr ⟨i, hi, heq⟩⟩
  obtain ⟨μ, hμν, hμN, hμcard, a₁, ha₁⟩ :=
    exists_isRimHook_rimHookRows_eq_Icc hνN hbN hfree_ν
  have hbetaμ := betaSet_of_isRimHook hμν ha₁ hbN
  have hsub1 : μ.card - ν.card = s₁ := by omega
  rw [hsub1] at hbetaμ
  have hmid_mem : ν.betaNumber N b + s₁ ∈ betaSet μ N := by
    rw [hbetaμ]; exact Finset.mem_insert_self _ _
  obtain ⟨j', hj'N, hj'eq⟩ := mem_betaSet.mp hmid_mem
  have hfree_μ : ∀ i < N, μ.betaNumber N i ≠ μ.betaNumber N j' + s₂ := by
    intro i hi heq
    have hmem : ν.betaNumber N b + (s₁ + s₂) ∈ betaSet μ N := by
      refine mem_betaSet.mpr ⟨i, hi, ?_⟩
      omega
    rw [hbetaμ, Finset.mem_insert, Finset.mem_erase] at hmem
    rcases hmem with h1 | ⟨_, h2⟩
    · omega
    · obtain ⟨k, hkN, hkeq⟩ := mem_betaSet.mp h2
      have hne := h.betaNumber_ne_betaNumber_add hab hkN hbN
      omega
  obtain ⟨D', hD'μ, hD'N, hD'card, a₂, ha₂⟩ :=
    exists_isRimHook_rimHookRows_eq_Icc hμN hj'N hfree_μ
  have hbetaD' := betaSet_of_isRimHook hD'μ ha₂ hj'N
  have hsub2 : D'.card - μ.card = s₂ := by omega
  rw [hsub2, hj'eq, Nat.add_assoc] at hbetaD'
  have hnotmem_erase : ν.betaNumber N b + s₁ ∉ (betaSet ν N).erase (ν.betaNumber N b) := by
    intro hmem
    obtain ⟨k, hkN, hkeq⟩ := mem_betaSet.mp (Finset.mem_of_mem_erase hmem)
    exact hfree_ν k hkN hkeq
  have hbeta_eq : betaSet D' N = betaSet D N := by
    rw [hbetaD', hbetaμ, Finset.erase_insert hnotmem_erase, hbetaD]
  have hD'eq : D' = D := eq_of_betaSet_eq hD'N hD hbeta_eq
  subst hD'eq
  exact ⟨μ, hD'μ, by omega, hμν, by omega⟩

/-- Adding a rim hook `D / ν` of size `s₁ + s₂` factors as `D / μ` (size `s₂`) followed by `μ / ν`
(size `s₁`) whenever the intermediate position `ν.betaNumber N b + s₂` is in `betaSet D N`. -/
private theorem exists_mid_of_mem_betaSet {D ν : YoungDiagram} {a b N s₁ s₂ : ℕ}
    (h : IsRimHook D ν) (hab : D.rimHookRows ν = Finset.Icc a b)
    (hD : D.colLen 0 ≤ N) (hcard : ν.card + (s₁ + s₂) = D.card)
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (hocc : ν.betaNumber N b + s₂ ∈ betaSet D N) :
    ∃ μ : YoungDiagram,
      IsRimHook D μ ∧ μ.card + s₂ = D.card ∧ IsRimHook μ ν ∧ ν.card + s₁ = μ.card := by
  have hbN : b < N := (h.lt_colLen_of_rimHookRows_eq_Icc hab).trans_le hD
  have hνN : ν.colLen 0 ≤ N := (colLen_le_of_le h.le 0).trans hD
  have hsub : D.card - ν.card = s₁ + s₂ := by omega
  have hbetaD := betaSet_of_isRimHook h hab hbN
  rw [hsub] at hbetaD
  have hz_mem_ν : ν.betaNumber N b + s₂ ∈ betaSet ν N := by
    rw [hbetaD, Finset.mem_insert, Finset.mem_erase] at hocc
    rcases hocc with h1 | ⟨_, h2⟩
    · omega
    · exact h2
  obtain ⟨k, hkN, hkeq⟩ := mem_betaSet.mp hz_mem_ν
  have hfree_ν : ∀ i < N, ν.betaNumber N i ≠ ν.betaNumber N k + s₁ := by
    intro i hi heq
    have hne := h.betaNumber_ne_betaNumber_add hab hi hbN
    omega
  obtain ⟨μ, hμν, hμN, hμcard, a₁, ha₁⟩ :=
    exists_isRimHook_rimHookRows_eq_Icc hνN hkN hfree_ν
  have hbetaμ := betaSet_of_isRimHook hμν ha₁ hkN
  have hsub1 : μ.card - ν.card = s₁ := by omega
  rw [hsub1, hkeq] at hbetaμ
  have hx_mem_μ : ν.betaNumber N b ∈ betaSet μ N := by
    rw [hbetaμ, Finset.mem_insert, Finset.mem_erase]
    right
    exact ⟨by omega, mem_betaSet.mpr ⟨b, hbN, rfl⟩⟩
  obtain ⟨j', hj'N, hj'eq⟩ := mem_betaSet.mp hx_mem_μ
  have hfree_μ : ∀ i < N, μ.betaNumber N i ≠ μ.betaNumber N j' + s₂ := by
    intro i hi heq
    have hmem : ν.betaNumber N b + s₂ ∈ betaSet μ N := by
      refine mem_betaSet.mpr ⟨i, hi, ?_⟩
      omega
    rw [hbetaμ, Finset.mem_insert, Finset.mem_erase] at hmem
    rcases hmem with h1 | ⟨h2, _⟩
    · omega
    · exact h2 rfl
  obtain ⟨D', hD'μ, hD'N, hD'card, a₂, ha₂⟩ :=
    exists_isRimHook_rimHookRows_eq_Icc hμN hj'N hfree_μ
  have hbetaD' := betaSet_of_isRimHook hD'μ ha₂ hj'N
  have hsub2 : D'.card - μ.card = s₂ := by omega
  rw [hsub2, hj'eq] at hbetaD'
  have hbeta_eq : betaSet D' N = betaSet D N := by
    ext v
    simp only [hbetaD', hbetaμ, hbetaD, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro (rfl | ⟨hne1, h1 | ⟨hne2, h2⟩⟩)
      · right; exact ⟨by omega, hz_mem_ν⟩
      · left; omega
      · right; exact ⟨hne1, h2⟩
    · rintro (rfl | ⟨hne1, h2⟩)
      · right; exact ⟨by omega, Or.inl (by omega)⟩
      · by_cases hv : v = ν.betaNumber N b + s₂
        · left; exact hv
        · right; exact ⟨hne1, Or.inr ⟨hv, h2⟩⟩
  have hD'eq : D' = D := eq_of_betaSet_eq hD'N hD hbeta_eq
  subst hD'eq
  exact ⟨μ, hD'μ, by omega, hμν, by omega⟩

/-! ### 2. Doubling Inequality: `W(D; [2 * m]) ≤ W(D; [m, m])` -/

/-- **Abacus doubling inequality with tail**: for every Young diagram `D`, `1 ≤ m`, and tail `rs`,
`rimHookWeight D (2 * m :: rs) ≤ rimHookWeight D (m :: m :: rs)`. -/
theorem rimHookWeight_two_mul_cons_le (D : YoungDiagram) {m : ℕ} (hm : 1 ≤ m) (rs : List ℕ) :
    rimHookWeight D (2 * m :: rs) ≤ rimHookWeight D (m :: m :: rs) := by
  classical
  simp only [rimHookWeight_cons]
  have hmid : ∀ ν ∈ rimHookRemovals D (2 * m),
      ∃ μ ∈ rimHookRemovals D m, ν ∈ rimHookRemovals μ m := by
    intro ν hν
    obtain ⟨hrim, hcard⟩ := mem_rimHookRemovals.mp hν
    obtain ⟨a, b, _, hab⟩ := hrim.exists_rimHookRows_eq_Icc
    have hcard' : ν.card + (m + m) = D.card := by omega
    by_cases hocc : ν.betaNumber (D.colLen 0) b + m ∈ betaSet D (D.colLen 0)
    · obtain ⟨μ, hDμ, hμcard, hμν, hνcard⟩ :=
        exists_mid_of_mem_betaSet hrim hab le_rfl hcard' hm hm hocc
      exact ⟨μ, mem_rimHookRemovals.mpr ⟨hDμ, hμcard.symm⟩,
        mem_rimHookRemovals.mpr ⟨hμν, hνcard.symm⟩⟩
    · obtain ⟨μ, hDμ, hμcard, hμν, hνcard⟩ :=
        exists_mid_of_notMem_betaSet hrim hab le_rfl hcard' hm hm hocc
      exact ⟨μ, mem_rimHookRemovals.mpr ⟨hDμ, hμcard.symm⟩,
        mem_rimHookRemovals.mpr ⟨hμν, hνcard.symm⟩⟩
  let g : YoungDiagram → Sigma fun _ : YoungDiagram => YoungDiagram :=
    fun ν => if h : ν ∈ rimHookRemovals D (2 * m) then ⟨(hmid ν h).choose, ν⟩ else ⟨D, ν⟩
  have hginj : Set.InjOn g (rimHookRemovals D (2 * m) : Set YoungDiagram) := by
    intro ν₁ h₁ ν₂ h₂ heq
    simp only [Finset.mem_coe] at h₁ h₂
    simp only [g, dite_eq_left h₁, dite_eq_left h₂, Sigma.mk.inj_iff] at heq
    exact eq_of_heq heq.2
  have hgsub : (rimHookRemovals D (2 * m)).image g ⊆
      (rimHookRemovals D m).sigma (fun μ => rimHookRemovals μ m) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨ν, hν, rfl⟩
    simp only [g, dite_eq_left hν, Finset.mem_sigma]
    exact (hmid ν hν).choose_spec
  rw [← Finset.sum_sigma (s := rimHookRemovals D m) (t := fun μ => rimHookRemovals μ m)
    (f := fun p : Sigma (fun _ : YoungDiagram => YoungDiagram) => rimHookWeight p.2 rs)]
  calc
    ∑ ν ∈ rimHookRemovals D (2 * m), rimHookWeight ν rs
      = ∑ ν ∈ rimHookRemovals D (2 * m), rimHookWeight (g ν).2 rs := by
        refine Finset.sum_congr rfl fun ν hν => ?_
        simp [g, dite_eq_left hν]
    _ = ∑ p ∈ (rimHookRemovals D (2 * m)).image g, rimHookWeight p.2 rs :=
        (Finset.sum_image (f := fun p : Sigma fun _ : YoungDiagram => YoungDiagram =>
          rimHookWeight p.2 rs) (fun ν₁ h₁ ν₂ h₂ heq => hginj h₁ h₂ heq)).symm
    _ ≤ ∑ p ∈ (rimHookRemovals D m).sigma (fun μ => rimHookRemovals μ m),
          rimHookWeight p.2 rs :=
        Finset.sum_le_sum_of_subset hgsub

/-- **Abacus doubling inequality**: for every Young diagram `D` and `1 ≤ m`,
`rimHookWeight D [2 * m] ≤ rimHookWeight D [m, m]`. -/
theorem rimHookWeight_two_mul_le (D : YoungDiagram) {m : ℕ} (hm : 1 ≤ m) :
    rimHookWeight D [2 * m] ≤ rimHookWeight D [m, m] :=
  rimHookWeight_two_mul_cons_le D hm []

/-! ### 3. Large-Cycle Splitting: `W(D; [r]) ≤ 2 W(D; [s]) + f^D / 2 ^ s` -/

/-- Elementary binomial lower bound: `2 ^ s ≤ (2 * s).choose s`. -/
private theorem two_pow_le_centralBinom (s : ℕ) : 2 ^ s ≤ (2 * s).choose s := by
  induction s with
  | zero => simp
  | succ k ih =>
    have h1 : (2 * (k + 1)).choose (k + 1) =
        (2 * k + 1).choose k + (2 * k + 1).choose (k + 1) := by
      have : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [this, Nat.choose_succ_succ]
    have hsym : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
      have := Nat.choose_symm (n := 2 * k + 1) (k := k) (by omega)
      have hsub : 2 * k + 1 - k = k + 1 := by omega
      rw [hsub] at this
      exact this
    have h2 : (2 * k).choose k ≤ (2 * k + 1).choose k := Nat.choose_le_succ (2 * k) k
    rw [h1, hsym, pow_succ]
    omega

/-- Monotonicity of `(a + b).choose a` in both `a` and `b`. -/
private theorem choose_add_mono {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    (a₁ + b₁).choose a₁ ≤ (a₂ + b₂).choose a₂ := by
  have h1 : (a₁ + b₁).choose a₁ ≤ (a₁ + b₂).choose a₁ :=
    Nat.choose_le_choose a₁ (Nat.add_le_add_left hb a₁)
  have hsym1 : (a₁ + b₂).choose a₁ = (a₁ + b₂).choose b₂ := by
    have := Nat.choose_symm (n := a₁ + b₂) (k := a₁) (Nat.le_add_right a₁ b₂)
    simpa [Nat.add_sub_cancel_left] using this.symm
  have hsym2 : (a₂ + b₂).choose a₂ = (a₂ + b₂).choose b₂ := by
    have := Nat.choose_symm (n := a₂ + b₂) (k := a₂) (Nat.le_add_right a₂ b₂)
    simpa [Nat.add_sub_cancel_left] using this.symm
  have h2 : (a₁ + b₂).choose b₂ ≤ (a₂ + b₂).choose b₂ :=
    Nat.choose_le_choose b₂ (Nat.add_le_add_right ha b₂)
  omega

/-- Discrete intermediate-value step: if `p < q`, `p ∉ S`, and `q ∈ S`, then there exists `m` with
`p ≤ m < q`, `m ∉ S`, and `m + 1 ∈ S`. -/
private theorem exists_gap_step {S : Finset ℕ} {p q : ℕ} (hpq : p < q)
    (hp : p ∉ S) (hq : q ∈ S) : ∃ m, p ≤ m ∧ m < q ∧ m ∉ S ∧ m + 1 ∈ S := by
  induction q with
  | zero => omega
  | succ k ih =>
    by_cases hk : k ∈ S
    · have hpk : p < k := by
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hpq) with rfl | hlt
        · exact absurd hk hp
        · exact hlt
      obtain ⟨m, hpm, hmk, hm1, hm2⟩ := ih hpk hk
      exact ⟨m, hpm, by omega, hm1, hm2⟩
    · exact ⟨k, Nat.le_of_lt_succ hpq, Nat.lt_succ_self k, hk, hq⟩

/-- In a rim hook `D / ν` with rows `[a, b]`, the number of cells of `D \ ν` in rows `< i₀`
(for `a < i₀ ≤ b`) equals `D.betaNumber N a - D.betaNumber N i₀`. -/
private theorem card_skew_rows_lt_eq_sub_betaNumber {D ν : YoungDiagram} {a b i₀ N : ℕ}
    (h : IsRimHook D ν) (hab : D.rimHookRows ν = Finset.Icc a b)
    (hai : a < i₀) (hib : i₀ ≤ b) (hbN : b < N) :
    ((D.cells \ ν.cells).filter fun c => c.1 < i₀).card =
      D.betaNumber N a - D.betaNumber N i₀ := by
  -- Decompose the filtered cells by row index `i ∈ [a, i₀ - 1]`.
  have hbiu : (D.cells \ ν.cells).filter (fun c => c.1 < i₀) =
      (Finset.Icc a (i₀ - 1)).biUnion fun i =>
        (Finset.Ico (ν.rowLen i) (D.rowLen i)).image (fun j => (i, j)) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_sdiff, mem_cells, Finset.mem_biUnion,
      Finset.mem_Icc, Finset.mem_image, Finset.mem_Ico, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hD, hν⟩, hi⟩
      have hlt : ν.rowLen i < D.rowLen i := by
        have h1 := mem_iff_lt_rowLen.mp hD
        have h2 : ¬ j < ν.rowLen i := fun hj => hν (mem_iff_lt_rowLen.mpr hj)
        omega
      have hi_mem : i ∈ Finset.Icc a b := by
        rw [← hab, mem_rimHookRows]; exact hlt
      rw [Finset.mem_Icc] at hi_mem
      refine ⟨i, ⟨hi_mem.1, by omega⟩, j, ⟨?_, mem_iff_lt_rowLen.mp hD⟩, rfl, rfl⟩
      have : ¬ j < ν.rowLen i := fun hj => hν (mem_iff_lt_rowLen.mpr hj)
      omega
    · rintro ⟨i', ⟨ha', hi'⟩, j', ⟨hj1, hj2⟩, rfl, rfl⟩
      refine ⟨⟨mem_iff_lt_rowLen.mpr hj2, ?_⟩, by omega⟩
      intro hmem
      have := mem_iff_lt_rowLen.mp hmem
      omega
  rw [hbiu, Finset.card_biUnion]
  · have hterm : ∀ i ∈ Finset.Icc a (i₀ - 1),
        ((Finset.Ico (ν.rowLen i) (D.rowLen i)).image (fun j => (i, j))).card =
          D.rowLen i - ν.rowLen i := fun i _ => by
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Nat.card_Ico]
    rw [Finset.sum_congr rfl hterm]
    -- Telescope using `D.rowLen (i + 1) = ν.rowLen i + 1` on `[a, i₀ - 1]`.
    have htele : ∀ k, a ≤ k → k < i₀ →
        ∑ i ∈ Finset.Icc a k, (D.rowLen i - ν.rowLen i) + (D.rowLen (k + 1) + (N - 1 - (k + 1))) =
          D.rowLen a + (N - 1 - a) := by
      intro k hak hki
      induction k with
      | zero =>
        have ha0 : a = 0 := by omega
        subst ha0
        have hstep := h.rowLen_succ 0 (rowLen_lt_of_rimHookRows_eq_Icc hab le_rfl (by omega))
          (rowLen_lt_of_rimHookRows_eq_Icc hab (by omega) (by omega))
        have hle0 : ν.rowLen 0 ≤ D.rowLen 0 :=
          (rowLen_lt_of_rimHookRows_eq_Icc hab le_rfl (by omega)).le
        simp only [Finset.Icc_self, Finset.sum_singleton]
        omega
      | succ m ih =>
        rcases eq_or_lt_of_le hak with rfl | ham
        · have hstep := h.rowLen_succ (m + 1)
            (rowLen_lt_of_rimHookRows_eq_Icc hab le_rfl (by omega))
            (rowLen_lt_of_rimHookRows_eq_Icc hab (by omega) (by omega))
          have hle1 : ν.rowLen (m + 1) ≤ D.rowLen (m + 1) :=
            (rowLen_lt_of_rimHookRows_eq_Icc hab le_rfl (by omega)).le
          simp only [Finset.Icc_self, Finset.sum_singleton]
          omega
        · have hIcc : Finset.Icc a (m + 1) = insert (m + 1) (Finset.Icc a m) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnotmem : m + 1 ∉ Finset.Icc a m := by simp
          rw [hIcc, Finset.sum_insert hnotmem]
          have hih := ih (by omega) (by omega)
          have hstep := h.rowLen_succ (m + 1)
            (rowLen_lt_of_rimHookRows_eq_Icc hab (by omega) (by omega))
            (rowLen_lt_of_rimHookRows_eq_Icc hab (by omega) (by omega))
          have hle1 : ν.rowLen (m + 1) ≤ D.rowLen (m + 1) :=
            (rowLen_lt_of_rimHookRows_eq_Icc hab (by omega) (by omega)).le
          omega
    have hfinal := htele (i₀ - 1) (by omega) (by omega)
    have hsucc : i₀ - 1 + 1 = i₀ := by omega
    rw [hsucc] at hfinal
    rw [betaNumber_def, betaNumber_def]
    omega
  · intro i₁ _ i₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro c hc₁ hc₂
    rcases Finset.mem_image.mp hc₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hc₂ with ⟨_, _, h2⟩
    exact hne (Prod.mk.inj h2).1.symm

/-- In Case III (`ν.betaNumber N b + s ∉ betaSet D N` and `D.betaNumber N a - s ∈ betaSet D N`),
the skew shape `D / ν` admits at least `2 ^ s` skew standard Young tableaux. -/
private theorem two_pow_le_card_skewSYT_of_caseIII {D ν : YoungDiagram} {a b r s : ℕ}
    (h : IsRimHook D ν) (hab : D.rimHookRows ν = Finset.Icc a b)
    (hcard : ν.card + r = D.card) (hs : 1 ≤ s) (hr : 2 * s ≤ r)
    (h1 : ν.betaNumber (D.colLen 0) b + (r - s) ∈ betaSet D (D.colLen 0))
    (h2 : ν.betaNumber (D.colLen 0) b + s ∉ betaSet D (D.colLen 0)) :
    2 ^ s ≤ Fintype.card (TauCeti.SkewStandardYoungTableau ν D) := by
  set N := D.colLen 0
  have hbN : b < N := h.lt_colLen_of_rimHookRows_eq_Icc hab
  have haN : a < N := (h.le_of_rimHookRows_eq_Icc hab).trans_lt hbN
  have hbeta_rel : ν.betaNumber N b + r = D.betaNumber N a := by
    have := h.card_add_betaNumber hab hbN; omega
  have hlt : ν.betaNumber N b + s < ν.betaNumber N b + (r - s) := by
    by_contra hle
    have heq : ν.betaNumber N b + s = ν.betaNumber N b + (r - s) := by omega
    exact h2 (heq ▸ h1)
  obtain ⟨m, hm_lo, hm_hi, hm_out, hm_in⟩ := exists_gap_step hlt h2 h1
  obtain ⟨i₀, hi₀N, hi₀_eq⟩ := mem_betaSet.mp hm_in
  -- Show `a < i₀ ≤ b`.
  have hai₀ : a < i₀ := by
    by_contra hle
    rcases eq_or_lt_of_le (Nat.not_lt.mp hle) with rfl | hi₀a
    · omega
    · have := D.betaNumber_lt_betaNumber hi₀a haN; omega
  have hi₀b : i₀ ≤ b := by
    by_contra hgt
    have hbi₀ : b < i₀ := Nat.not_le.mp hgt
    have hνi₀ : ν.betaNumber N i₀ = D.betaNumber N i₀ :=
      betaNumber_eq_of_notMem_rimHookRows h.le
        (by rw [hab]; simp only [Finset.mem_Icc, not_and, not_le]; omega)
    have := ν.betaNumber_lt_betaNumber hbi₀ hi₀N
    omega
  -- Show `x₀ = (i₀, D.rowLen i₀ - 1)` is a corner of `D` lying in `D \ ν`.
  have hrow_pos : 0 < D.rowLen i₀ := by
    have hb_lt := rowLen_lt_of_rimHookRows_eq_Icc hab (h.le_of_rimHookRows_eq_Icc hab) le_rfl
    have hanti := D.rowLen_anti i₀ b hi₀b
    omega
  have hrow_strict : D.rowLen (i₀ + 1) < D.rowLen i₀ := by
    by_cases hsucc : i₀ + 1 < N
    · have hlt_beta : D.betaNumber N (i₀ + 1) < D.betaNumber N i₀ :=
        D.betaNumber_lt_betaNumber (Nat.lt_succ_self i₀) hsucc
      have hne_m : D.betaNumber N (i₀ + 1) ≠ m := fun heq =>
        hm_out (mem_betaSet.mpr ⟨i₀ + 1, hsucc, heq⟩)
      rw [betaNumber_def, betaNumber_def] at hlt_beta
      rw [betaNumber_def] at hne_m hi₀_eq
      omega
    · rw [rowLen_eq_zero_iff.mpr (by omega : D.colLen 0 ≤ i₀ + 1)]
      exact hrow_pos
  let x₀ : ℕ × ℕ := (i₀, D.rowLen i₀ - 1)
  have hx₀_mem : x₀ ∈ D.cells \ ν.cells := by
    rw [Finset.mem_sdiff, mem_cells, mem_cells]
    have hlt_i₀ := rowLen_lt_of_rimHookRows_eq_Icc hab (by omega) hi₀b
    refine ⟨mem_iff_lt_rowLen.mpr (by omega), fun hmem => ?_⟩
    have := mem_iff_lt_rowLen.mp hmem
    omega
  have hx₀_max : ∀ y ∈ D.cells \ ν.cells, ¬ (x₀.1 ≤ y.1 ∧ x₀.2 ≤ y.2 ∧ x₀ ≠ y) := by
    rintro ⟨yi, yj⟩ hy ⟨h1, h2, hne⟩
    have hyD : (yi, yj) ∈ D := by simpa using (Finset.mem_sdiff.mp hy).1
    have hy_lt := mem_iff_lt_rowLen.mp hyD
    dsimp only [x₀] at h1 h2 hne
    rcases eq_or_lt_of_le h1 with h1eq | h1lt
    · subst h1eq
      have : yj = D.rowLen i₀ - 1 := by omega
      exact hne (Prod.ext rfl this.symm)
    · have hanti := D.rowLen_anti (i₀ + 1) yi (by omega)
      omega
  -- Split `D \ ν` into `{x₀}`, `A₁ = {c | c.1 < i₀}`, and `A₂ = {c | c.1 ≥ i₀ ∧ c ≠ x₀}`.
  let A₁ : Finset (ℕ × ℕ) := (D.cells \ ν.cells).filter fun c => c.1 < i₀
  let A₂ : Finset (ℕ × ℕ) := (D.cells \ ν.cells).filter fun c => i₀ ≤ c.1 ∧ c ≠ x₀
  have hA₁_sub : A₁ ⊆ D.cells \ ν.cells := Finset.filter_subset _ _
  have hA₂_sub : A₂ ⊆ D.cells \ ν.cells := Finset.filter_subset _ _
  have hdisj : Disjoint A₁ A₂ := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    simp only [A₁, A₂, Finset.mem_filter] at hc1 hc2
    omega
  have hx₀_not_A₁ : x₀ ∉ A₁ := by
    simp only [A₁, Finset.mem_filter, x₀]; omega
  have hx₀_not_A₂ : x₀ ∉ A₂ := by
    simp only [A₂, Finset.mem_filter]; tauto
  have hrow_prev : ν.rowLen (i₀ - 1) = D.rowLen i₀ - 1 := by
    have hstep := h.rowLen_succ (i₀ - 1)
      (rowLen_lt_of_rimHookRows_eq_Icc hab (by omega) (by omega))
      (rowLen_lt_of_rimHookRows_eq_Icc hab (by omega) (by omega))
    have hsucc : i₀ - 1 + 1 = i₀ := by omega
    rw [hsucc] at hstep
    omega
  have hincomp : ∀ c₁ ∈ A₁, ∀ c₂ ∈ A₂, c₁.1 ≠ c₂.1 ∧ c₁.2 ≠ c₂.2 ∧ ¬ (c₁ ≤ c₂) ∧ ¬ (c₂ ≤ c₁) := by
    intro c₁ hc1 c₂ hc2
    simp only [A₁, A₂, Finset.mem_filter, Finset.mem_sdiff, mem_cells] at hc1 hc2
    have hc1_col : D.rowLen i₀ - 1 ≤ c₁.2 := by
      have hnot : ¬ c₁.2 < ν.rowLen c₁.1 := fun hj => hc1.1.2 (mem_iff_lt_rowLen.mpr hj)
      have hanti := ν.rowLen_anti c₁.1 (i₀ - 1) (by omega)
      omega
    have hc2_col : c₂.2 < D.rowLen i₀ - 1 := by
      have hc2_lt := mem_iff_lt_rowLen.mp hc2.1.1
      rcases eq_or_lt_of_le hc2.2.1 with h1eq | h1lt
      · have hne2 : c₂.2 ≠ D.rowLen i₀ - 1 := fun h2eq =>
          hc2.2.2 (Prod.ext h1eq.symm h2eq)
        rw [← h1eq] at hc2_lt
        omega
      · have hanti := D.rowLen_anti (i₀ + 1) c₂.1 (by omega)
        omega
    refine ⟨by omega, by omega, ?_, ?_⟩
    · intro hle
      have : c₁.2 ≤ c₂.2 := hle.2
      omega
    · intro hle
      have : c₂.1 ≤ c₁.1 := hle.1
      omega
  have hcov : ∀ c ∈ D.cells \ ν.cells, c = x₀ ∨ c ∈ A₁ ∨ c ∈ A₂ := by
    intro c hc
    by_cases hcx : c = x₀
    · exact Or.inl hcx
    · by_cases hci : c.1 < i₀
      · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hc, hci⟩))
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hc, by omega, hcx⟩))
  -- Compute cardinalities `A₁.card ≥ s` and `A₂.card ≥ s`.
  have hA₁_card : A₁.card = D.betaNumber N a - (m + 1) := by
    rw [← hi₀_eq]
    exact card_skew_rows_lt_eq_sub_betaNumber h hab hai₀ hi₀b hbN
  have hA₁_ge : s ≤ A₁.card := by omega
  have htotal : (D.cells \ ν.cells).card = r := by
    have hsub : ν.cells ⊆ D.cells := show ν.cells ⊆ D.cells from h.le
    rw [Finset.card_sdiff_of_subset hsub]
    change D.card - ν.card = r
    omega
  have hA_union : D.cells \ ν.cells = insert x₀ (A₁ ∪ A₂) := by
    ext c
    simp only [Finset.mem_insert, Finset.mem_union]
    constructor
    · exact hcov c
    · rintro (rfl | h1 | h2)
      · exact hx₀_mem
      · exact hA₁_sub h1
      · exact hA₂_sub h2
  have hA₂_card : A₁.card + A₂.card + 1 = r := by
    have hnot_u : x₀ ∉ A₁ ∪ A₂ := by
      rw [Finset.mem_union]; tauto
    have hc := congrArg Finset.card hA_union
    rw [htotal, Finset.card_insert_of_notMem hnot_u, Finset.card_union_of_disjoint hdisj] at hc
    omega
  have hA₂_ge : s ≤ A₂.card := by omega
  have hchoose_le : (A₁.card + A₂.card).choose A₁.card ≤
      Fintype.card (TauCeti.SkewStandardYoungTableau ν D) := by
    have hnot_u : x₀ ∉ A₁ ∪ A₂ := by
      rw [Finset.mem_union]; tauto
    refine choose_le_card_skewSYT_of_split h.le A₁ A₂ x₀ hA_union hnot_u hdisj ?_ ?_
    · intro y hy hle_xy
      have hy_sdiff : y ∈ D.cells \ ν.cells := by
        rw [hA_union]; exact Finset.mem_insert_of_mem hy
      have hne : x₀ ≠ y := fun heq => hnot_u (heq ▸ hy)
      exact hx₀_max y hy_sdiff ⟨hle_xy.1, hle_xy.2, hne⟩
    · intro a₁ ha₁ a₂ ha₂
      have := hincomp a₁ ha₁ a₂ ha₂
      exact ⟨this.1, this.2.1⟩
  have h2s : (2 * s).choose s ≤ (A₁.card + A₂.card).choose A₁.card := by
    simpa [two_mul] using choose_add_mono hA₁_ge hA₂_ge
  exact (two_pow_le_centralBinom s).trans (h2s.trans hchoose_le)

/-- **Large-cycle abacus splitting inequality**: for every Young diagram `D` and positive integers
`1 ≤ s` with `2 * s ≤ r`,
`(rimHookWeight D [r] : ℝ) ≤ 2 * (rimHookWeight D [s] : ℝ) + (standardCount D : ℝ) / 2 ^ s`. -/
theorem rimHookWeight_large_cycle_le (D : YoungDiagram) {r s : ℕ} (hs : 1 ≤ s) (hr : 2 * s ≤ r) :
    (rimHookWeight D [r] : ℝ) ≤
      2 * (rimHookWeight D [s] : ℝ) + (TauCeti.standardCount D : ℝ) / (2 : ℝ) ^ s := by
  classical
  have hrs_pos : 0 < r - s := by omega
  set N := D.colLen 0
  let Sfac := (rimHookRemovals D r).filter fun ν =>
    ∃ μ ∈ rimHookRemovals D s, ν ∈ rimHookRemovals μ (r - s)
  let Srest := (rimHookRemovals D r).filter fun ν =>
    ¬ ∃ μ ∈ rimHookRemovals D s, ν ∈ rimHookRemovals μ (r - s)
  have hsplit_sum : rimHookWeight D [r] =
      (∑ ν ∈ Sfac, TauCeti.standardCount ν) + ∑ ν ∈ Srest, TauCeti.standardCount ν := by
    rw [rimHookWeight_cons]
    simp only [rimHookWeight_nil]
    exact (Finset.sum_filter_add_sum_filter_not (rimHookRemovals D r) _ _).symm
  -- Bound 1: `∑ ν ∈ Sfac, f^ν ≤ rimHookWeight D [s]`.
  have hfac_le : ∑ ν ∈ Sfac, TauCeti.standardCount ν ≤ rimHookWeight D [s] := by
    have hmid : ∀ ν ∈ Sfac, ∃ μ ∈ rimHookRemovals D s, ν ∈ rimHookRemovals μ (r - s) :=
      fun ν hν => (Finset.mem_filter.mp hν).2
    let g : YoungDiagram → Sigma fun _ : YoungDiagram => YoungDiagram :=
      fun ν => if h : ν ∈ Sfac then ⟨(hmid ν h).choose, ν⟩ else ⟨D, ν⟩
    have hginj : Set.InjOn g (Sfac : Set YoungDiagram) := by
      intro ν₁ h₁ ν₂ h₂ heq
      simp only [Finset.mem_coe] at h₁ h₂
      simp only [g, dite_eq_left h₁, dite_eq_left h₂, Sigma.mk.inj_iff] at heq
      exact eq_of_heq heq.2
    have hgsub : Sfac.image g ⊆
        (rimHookRemovals D s).sigma (fun μ => rimHookRemovals μ (r - s)) := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨ν, hν, rfl⟩
      simp only [g, dite_eq_left hν, Finset.mem_sigma]
      exact (hmid ν hν).choose_spec
    calc
      ∑ ν ∈ Sfac, TauCeti.standardCount ν
        = ∑ ν ∈ Sfac, TauCeti.standardCount (g ν).2 := by
          refine Finset.sum_congr rfl fun ν hν => ?_
          simp [g, dite_eq_left hν]
      _ = ∑ p ∈ Sfac.image g, TauCeti.standardCount p.2 :=
          (Finset.sum_image (f := fun p : Sigma fun _ : YoungDiagram => YoungDiagram =>
            TauCeti.standardCount p.2) (fun ν₁ h₁ ν₂ h₂ heq => hginj h₁ h₂ heq)).symm
      _ ≤ ∑ p ∈ (rimHookRemovals D s).sigma (fun μ => rimHookRemovals μ (r - s)),
            TauCeti.standardCount p.2 :=
          Finset.sum_le_sum_of_subset hgsub
      _ = ∑ μ ∈ rimHookRemovals D s, ∑ ν ∈ rimHookRemovals μ (r - s), TauCeti.standardCount ν :=
          Finset.sum_sigma _ _ _
      _ = ∑ μ ∈ rimHookRemovals D s, rimHookWeight μ [r - s] := by
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [rimHookWeight_cons]; simp [rimHookWeight_nil]
      _ ≤ ∑ μ ∈ rimHookRemovals D s, TauCeti.standardCount μ :=
          Finset.sum_le_sum fun μ _ => rimHookWeight_le_standardCount μ [r - s]
      _ = rimHookWeight D [s] := by
          rw [rimHookWeight_cons]; simp [rimHookWeight_nil]
  -- Bound 2: `2 ^ s * ∑ ν ∈ Srest, f^ν ≤ f^D`.
  have hrest_le : 2 ^ s * ∑ ν ∈ Srest, TauCeti.standardCount ν ≤ TauCeti.standardCount D := by
    have hsub_D : Srest ⊆ subdiagramsOfSub D r := by
      intro ν hν
      obtain ⟨hrim, hcard⟩ := mem_rimHookRemovals.mp (Finset.mem_filter.mp hν).1
      exact mem_subdiagramsOfSub.mpr ⟨hrim.le, hcard⟩
    by_cases hD : r ≤ D.card
    · calc
        2 ^ s * ∑ ν ∈ Srest, TauCeti.standardCount ν
          = ∑ ν ∈ Srest, 2 ^ s * TauCeti.standardCount ν := Finset.mul_sum _ _ _
        _ ≤ ∑ ν ∈ Srest, Fintype.card (TauCeti.SkewStandardYoungTableau ν D) *
              TauCeti.standardCount ν := by
            refine Finset.sum_le_sum fun ν hν => Nat.mul_le_mul_right _ ?_
            obtain ⟨hν_rem, hν_not⟩ := Finset.mem_filter.mp hν
            obtain ⟨hrim, hcard⟩ := mem_rimHookRemovals.mp hν_rem
            obtain ⟨a, b, _, hab⟩ := hrim.exists_rimHookRows_eq_Icc
            have hcard' : ν.card + ((r - s) + s) = D.card := by omega
            have h1 : ν.betaNumber N b + (r - s) ∈ betaSet D N := by
              by_contra hnot
              obtain ⟨μ, hDμ, hμcard, hμν, hνcard⟩ :=
                exists_mid_of_notMem_betaSet hrim hab le_rfl hcard' hrs_pos hs hnot
              exact hν_not ⟨μ, mem_rimHookRemovals.mpr ⟨hDμ, hμcard.symm⟩,
                mem_rimHookRemovals.mpr ⟨hμν, hνcard.symm⟩⟩
            have h2 : ν.betaNumber N b + s ∉ betaSet D N := by
              intro hocc
              obtain ⟨μ, hDμ, hμcard, hμν, hνcard⟩ :=
                exists_mid_of_mem_betaSet hrim hab le_rfl hcard' hrs_pos hs hocc
              exact hν_not ⟨μ, mem_rimHookRemovals.mpr ⟨hDμ, hμcard.symm⟩,
                mem_rimHookRemovals.mpr ⟨hμν, hνcard.symm⟩⟩
            exact two_pow_le_card_skewSYT_of_caseIII hrim hab hcard.symm hs hr h1 h2
        _ ≤ ∑ ν ∈ subdiagramsOfSub D r,
              Fintype.card (TauCeti.SkewStandardYoungTableau ν D) * TauCeti.standardCount ν :=
            Finset.sum_le_sum_of_subset hsub_D
        _ = TauCeti.standardCount D := (standardCount_eq_sum_skewSYT_mul r D hD).symm
    · have hempty : Srest = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro ν hν
        obtain ⟨_, hcard⟩ := mem_rimHookRemovals.mp (Finset.mem_filter.mp hν).1
        omega
      rw [hempty, Finset.sum_empty, mul_zero]
      exact Nat.zero_le _
  -- Combine Bound 1 and Bound 2 in `ℝ`.
  have h1R : (∑ ν ∈ Sfac, TauCeti.standardCount ν : ℝ) ≤ (rimHookWeight D [s] : ℝ) := by
    exact_mod_cast hfac_le
  have h2R : (2 : ℝ) ^ s * (∑ ν ∈ Srest, TauCeti.standardCount ν : ℝ) ≤
      (TauCeti.standardCount D : ℝ) := by
    exact_mod_cast hrest_le
  have h2R_div : (∑ ν ∈ Srest, TauCeti.standardCount ν : ℝ) ≤
      (TauCeti.standardCount D : ℝ) / (2 : ℝ) ^ s := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hsplitR : (rimHookWeight D [r] : ℝ) =
      (∑ ν ∈ Sfac, TauCeti.standardCount ν : ℝ) + (∑ ν ∈ Srest, TauCeti.standardCount ν : ℝ) := by
    exact_mod_cast hsplit_sum
  have hws_nn : (0 : ℝ) ≤ (rimHookWeight D [s] : ℝ) := Nat.cast_nonneg _
  linarith

end PaperLib.Roichman
