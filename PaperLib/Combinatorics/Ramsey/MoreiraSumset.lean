module

public import PaperLib.Dynamics.LinearDynamics.UpperDensity.Basic
public import PaperLib.Meta.Megatheorem
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Data.PNat.Basic

import PaperLib.Dynamics.Ergodic.ProgressiveCubeMeasure
import PaperLib.Dynamics.LinearDynamics.UpperDensity.Extraction
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Nth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Moreira--Richter--Robertson Sumset Theorem for Positive Upper Natural Density

This module proves the Moreira--Richter--Robertson sumset theorem (resolving Erdős's sumset
conjecture) for subsets of $\mathbb{N}$ of positive upper natural density on the canonical
`Dynamics.upperNaturalDensity` carrier as a `@[megatheorem_corollary]` consequence of the
Kra--Moreira--Richter--Robertson progressive cube measure theorem
(`MeasureTheory.kmrr_exists_folner_progressive_system`) and derives its positive-integer
corollary. The finite-coloring result, base cases and sharpness witnesses are proved separately
under standard Lean axioms.

## Main declarations

- `Combinatorics.ContainsInfiniteAddSubset`: universe-polymorphic predicate asserting that
  $A \subseteq \alpha$ contains $B + C$ for infinite subsets $B, C \subseteq \alpha$.
- `Combinatorics.moreira_richter_robertson_sumset`: `@[megatheorem_corollary]` theorem for the
  Moreira--Richter--Robertson sumset theorem on `Set ℕ`, deduced from
  `MeasureTheory.kmrr_exists_folner_progressive_system` at $k = 2$.
- `Combinatorics.moreira_richter_robertson_sumset_pos`,
  `Combinatorics.moreira_richter_robertson_sumset_pnat`:
  `@[megatheorem_corollary]` consequences on `Set ℕ` and `Set ℕ+`.
- `Combinatorics.exists_color_pos_upperNaturalDensity_and_infinite_add_subset`:
  finite-coloring result by positive-density refinement under standard Lean axioms.
- `Combinatorics.exists_infinite_add_subset_univ`,
  `Combinatorics.exists_infinite_add_subset_of_infinite_arithProg`,
  `Combinatorics.upperNaturalDensity_range_two_pow_eq_zero`,
  `Combinatorics.not_containsInfiniteAddSubset_range_two_pow`: unmarked base cases and
  `{2 ^ k}` sharpness witness under standard Lean axioms.

## References

* Sayan Goswami, *Monochromatic Polynomial sumset structures on $\mathbb{N}$: an ultrafilter
  proof*, arXiv:2404.08724 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Combinatorics

open Filter Set
open scoped Pointwise

section Defs

variable {α : Type*} [Add α]

/-- A subset $A \subseteq \alpha$ contains an infinite sumset if there exist infinite subsets
$B, C \subseteq \alpha$ such that $B + C \subseteq A$. -/
@[expose] def ContainsInfiniteAddSubset (A : Set α) : Prop :=
  ∃ B C : Set α, B.Infinite ∧ C.Infinite ∧ B + C ⊆ A

/-- Definitional equality for `Combinatorics.ContainsInfiniteAddSubset`. -/
lemma containsInfiniteAddSubset_def (A : Set α) :
    ContainsInfiniteAddSubset A = (∃ B C : Set α, B.Infinite ∧ C.Infinite ∧ B + C ⊆ A) :=
  rfl

/-- Characterization of `Combinatorics.ContainsInfiniteAddSubset`. -/
@[simp, grind =]
lemma containsInfiniteAddSubset_iff {A : Set α} :
    ContainsInfiniteAddSubset A ↔ ∃ B C : Set α, B.Infinite ∧ C.Infinite ∧ B + C ⊆ A :=
  Iff.rfl

/-- Monotonicity of `Combinatorics.ContainsInfiniteAddSubset` under inclusion. -/
theorem ContainsInfiniteAddSubset.mono {A A' : Set α} (hA : ContainsInfiniteAddSubset A)
    (hAA' : A ⊆ A') : ContainsInfiniteAddSubset A' :=
  let ⟨B, C, hB, hC, hBC⟩ := hA
  ⟨B, C, hB, hC, hBC.trans hAA'⟩

end Defs

section Pillar

section KmrrDerivation

open MeasureTheory

private lemma progressive_box_step
    {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {T : Y → Y} {Φ : ℕ → Finset ℕ} (hΦ : PaperLib.MeasureTheory.IsNatFolnerSeq Φ)
    {a : Y} {σ : Measure (Fin 3 → Y)} (hprob : IsProbabilityMeasure σ)
    (hfirst : σ {x : Fin 3 → Y | x 0 = a} = 1)
    (hprog : ∀ U : Fin 2 → Set Y, (∀ j : Fin 2, IsOpen (U j)) →
      0 < σ {x : Fin 3 → Y | ∀ j : Fin 2, x j.succ ∈ U j} →
      0 < Filter.liminf
        (fun N : ℕ ↦ ((Φ N).card : ℝ)⁻¹ * ∑ n ∈ Φ N,
          σ.real {x : Fin 3 → Y |
            (∀ j : Fin 2, x j.succ ∈ U j) ∧ ∀ j : Fin 2, T^[n] (x j.castSucc) ∈ U j})
        Filter.atTop)
    {E' U : Set Y} (hE' : IsOpen E') (hU : IsOpen U)
    (hpos : 0 < σ {x : Fin 3 → Y | x 1 ∈ U ∧ x 2 ∈ E'}) (M : ℕ) :
    ∃ n : ℕ, M < n ∧ 1 ≤ n ∧ T^[n] a ∈ U ∧
      0 < σ {x : Fin 3 → Y | x 1 ∈ U ∩ T^[n] ⁻¹' E' ∧ x 2 ∈ E'} := by
  let V : Fin 2 → Set Y := fun j ↦ if j = 0 then U else E'
  have hV_open : ∀ j : Fin 2, IsOpen (V j) := by
    rw [Fin.forall_fin_two]
    exact ⟨hU, hE'⟩
  have hV_set :
      {x : Fin 3 → Y | ∀ j : Fin 2, x j.succ ∈ V j} =
        {x : Fin 3 → Y | x 1 ∈ U ∧ x 2 ∈ E'} := by
    ext x
    simp [Fin.forall_fin_two, V]
  have hlim := hprog V hV_open (hV_set ▸ hpos)
  let O : ℕ → Set (Fin 3 → Y) := fun n ↦
    {x : Fin 3 → Y |
      (∀ j : Fin 2, x j.succ ∈ V j) ∧ ∀ j : Fin 2, T^[n] (x j.castSucc) ∈ V j}
  have hex_n : ∃ N : ℕ, ∃ n ∈ Φ N, M < n ∧ σ (O n) ≠ 0 := by
    by_contra hno
    push Not at hno
    have hle_seq : ∀ N : ℕ,
        ((Φ N).card : ℝ)⁻¹ * ∑ n ∈ Φ N, σ.real (O n) ≤
          ((M + 1 : ℕ) : ℝ) / ((Φ N).card : ℝ) := by
      intro N
      have hsplit :
          ∑ n ∈ Φ N, σ.real (O n) = ∑ n ∈ (Φ N).filter (· ≤ M), σ.real (O n) := by
        rw [← Finset.sum_filter_add_sum_filter_not (Φ N) (· ≤ M)]
        have hzero : ∑ n ∈ (Φ N).filter (fun n ↦ ¬ n ≤ M), σ.real (O n) = 0 :=
          Finset.sum_eq_zero fun n hn ↦ by
            rw [Finset.mem_filter] at hn
            simp [Measure.real, hno N n hn.1 (lt_of_not_ge hn.2)]
        rw [hzero, add_zero]
      have hsum_le : ∑ n ∈ Φ N, σ.real (O n) ≤ ((M + 1 : ℕ) : ℝ) := by
        rw [hsplit]
        calc ∑ _n ∈ (Φ N).filter (· ≤ M), σ.real (O _n)
            ≤ ∑ _n ∈ (Φ N).filter (· ≤ M), (1 : ℝ) :=
              Finset.sum_le_sum fun n _ ↦
                ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
          _ = (((Φ N).filter (· ≤ M)).card : ℝ) := by simp
          _ ≤ ((M + 1 : ℕ) : ℝ) := by
              exact_mod_cast
                ((Finset.card_le_card fun x hx ↦
                  Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hx).2)).trans_eq
                  (Finset.card_range (M + 1)))
      calc ((Φ N).card : ℝ)⁻¹ * ∑ n ∈ Φ N, σ.real (O n)
          ≤ ((Φ N).card : ℝ)⁻¹ * ((M + 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = ((M + 1 : ℕ) : ℝ) / ((Φ N).card : ℝ) := (div_eq_inv_mul _ _).symm
    have hg_lim :
        Tendsto (fun N : ℕ ↦ ((M + 1 : ℕ) : ℝ) / ((Φ N).card : ℝ)) atTop (nhds 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat ((M + 1 : ℕ) : ℝ)).comp hΦ.tendsto_card_atTop
    have hlim_le :
        Filter.liminf (fun N : ℕ ↦ ((Φ N).card : ℝ)⁻¹ * ∑ n ∈ Φ N, σ.real (O n)) Filter.atTop ≤
          Filter.liminf (fun N : ℕ ↦ ((M + 1 : ℕ) : ℝ) / ((Φ N).card : ℝ)) Filter.atTop :=
      Filter.liminf_le_liminf (Eventually.of_forall hle_seq)
        (Filter.isBoundedUnder_of ⟨0, fun N ↦ by positivity⟩)
        hg_lim.isCoboundedUnder_ge
    rw [hg_lim.liminf_eq] at hlim_le
    exact lt_irrefl (0 : ℝ) (hlim.trans_le hlim_le)
  obtain ⟨N, n, hn_mem, hMn, hOn_ne⟩ := hex_n
  have hn1 : 1 ≤ n := hΦ.one_le hn_mem
  let A0 : Set (Fin 3 → Y) := {x : Fin 3 → Y | x 0 = a}
  have hA0_compl : σ A0ᶜ = 0 :=
    (prob_compl_eq_zero_iff (isClosed_singleton.preimage (continuous_apply 0)).measurableSet).mpr
      hfirst
  have hinter_nonempty : (O n ∩ A0).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hOn_ne
      (measure_mono_null (Set.disjoint_iff_inter_eq_empty.mpr hemp).subset_compl_right hA0_compl)
  obtain ⟨x, hxOn, hxa⟩ := hinter_nonempty
  have hTa_mem : T^[n] a ∈ U := by
    have h0 := hxOn.2 0
    have hx0 : x 0 = a := hxa
    simpa [V, hx0] using h0
  have hO_sub :
      O n ⊆ {x : Fin 3 → Y | x 1 ∈ U ∩ T^[n] ⁻¹' E' ∧ x 2 ∈ E'} := by
    intro y hy
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simpa [V] using hy.1 0
    · simpa [V] using hy.2 1
    · simpa [V] using hy.1 1
  exact ⟨n, hMn, hn1, hTa_mem, (pos_iff_ne_zero.mpr hOn_ne).trans_le (measure_mono hO_sub)⟩

end KmrrDerivation

/-- **Moreira--Richter--Robertson Sumset Theorem** (Moreira, Richter, and Robertson 2019,
*Ann. of Math.* (2) 189(2), 605--652, Theorem 1.1). Every subset $A \subseteq \mathbb{N}$ with
positive upper natural density ($\overline{d}(A) > 0$) contains a sumset
$B + C = \{b + c \mid b \in B,\, c \in C\}$ for some infinite subsets $B, C \subseteq \mathbb{N}$
consisting of positive integers ($0 < b$ for $b \in B$ and $0 < c$ for $c \in C$). -/
@[megatheorem_corollary]
theorem moreira_richter_robertson_sumset :
    ∀ (A : Set ℕ), 0 < Dynamics.upperNaturalDensity A →
      ∃ B C : Set ℕ, B.Infinite ∧ C.Infinite ∧
        (∀ b ∈ B, 0 < b) ∧ (∀ c ∈ C, 0 < c) ∧ B + C ⊆ A := by
  intro A hA
  let A' : Set ℕ := A \ {0}
  have hA'_sub : A' ⊆ A := Set.sdiff_subset
  have hA'1 : ∀ n ∈ A', 1 ≤ n := fun n hn ↦
    Nat.pos_of_ne_zero (fun h0 ↦ hn.2 (by simp [h0]))
  have hA'_nat_dens : 0 < Dynamics.upperNaturalDensity A' := by
    rwa [Dynamics.upperNaturalDensity_diff_finite A (Set.finite_singleton 0)]
  have hA'_banach : 0 < Dynamics.upperBanachDensityNat A' :=
    lt_of_lt_of_le hA'_nat_dens (Dynamics.upperNaturalDensity_le_upperBanachDensityNat A')
  obtain ⟨Y, _, _, _, _, T, μ, _, a, E, Φ, hΦ, σ, hσ_prob, t, _, _, hA'_eq, hσ_a, hσ_t, hprog⟩ :=
    PaperLib.MeasureTheory.exists_folner_progressive_open_box_system
      hA'1 hA'_banach (by decide : 1 ≤ 2)
  let E' : Set Y := (T : Y → Y)^[t] ⁻¹' (E : Set Y)
  have hE'_open : IsOpen E' := E.isOpen.preimage (T.continuous.iterate t)
  have hσ_E' : 0 < σ {x : Fin 3 → Y | x 1 ∈ E' ∧ x 2 ∈ E'} := by
    have heq :
        {x : Fin 3 → Y | ∀ j : Fin 2, (T : Y → Y)^[t] (x j.succ) ∈ (E : Set Y)} =
          {x : Fin 3 → Y | x 1 ∈ E' ∧ x 2 ∈ E'} := by
      ext x
      simp [Fin.forall_fin_two, E']
    rwa [← heq]
  let State : Type :=
    {p : ℕ × Set Y //
      1 ≤ p.1 ∧ IsOpen p.2 ∧ p.2 ⊆ E' ∧ p.2 ⊆ (T : Y → Y)^[p.1] ⁻¹' E' ∧
        0 < σ {x : Fin 3 → Y | x 1 ∈ p.2 ∧ x 2 ∈ E'}}
  let baseEx :=
    progressive_box_step hΦ hσ_prob hσ_a hprog hE'_open hE'_open hσ_E' 0
  let s₀ : State :=
    ⟨(Classical.choose baseEx, E' ∩ (T : Y → Y)^[Classical.choose baseEx] ⁻¹' E'),
      (Classical.choose_spec baseEx).2.1,
      hE'_open.inter (hE'_open.preimage (T.continuous.iterate _)),
      Set.inter_subset_left,
      Set.inter_subset_right,
      (Classical.choose_spec baseEx).2.2.2⟩
  let step (s : State) : {s' : State // s'.val.1 > s.val.1 ∧ (T : Y → Y)^[s'.val.1] a ∈ s.val.2 ∧
      s'.val.2 ⊆ s.val.2} :=
    let hstep :=
      progressive_box_step hΦ hσ_prob hσ_a hprog hE'_open s.property.2.1 s.property.2.2.2.2 s.val.1
    let n' := Classical.choose hstep
    let hn' := Classical.choose_spec hstep
    ⟨⟨(n', s.val.2 ∩ (T : Y → Y)^[n'] ⁻¹' E'),
        hn'.2.1,
        s.property.2.1.inter (hE'_open.preimage (T.continuous.iterate n')),
        Set.inter_subset_left.trans s.property.2.2.1,
        Set.inter_subset_right,
        hn'.2.2.2⟩,
      hn'.1, hn'.2.2.1, Set.inter_subset_left⟩
  let seqState : ℕ → State := Nat.rec s₀ (fun _ s ↦ (step s).val)
  let seq : ℕ → ℕ := fun m ↦ (seqState m).val.1
  have hseq_strictMono : StrictMono seq :=
    strictMono_nat_of_lt_succ fun m ↦ (step (seqState m)).property.1
  have hseq_pos : ∀ m : ℕ, 1 ≤ seq m := fun m ↦ (seqState m).property.1
  have hopen_anti : Antitone (fun m : ℕ ↦ (seqState m).val.2) :=
    antitone_nat_of_succ_le fun m ↦ (step (seqState m)).property.2.2
  have hpair_mem : ∀ {i j : ℕ}, i < j → seq i + (seq j + t) ∈ A' := by
    intro i j hij
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k + 1 := ⟨j - 1, by omega⟩
    have hik : i ≤ k := Nat.lt_succ_iff.mp hij
    have hTa_mem : (T : Y → Y)^[seq (k + 1)] a ∈ (seqState k).val.2 :=
      (step (seqState k)).property.2.1
    have hsub_i : (seqState k).val.2 ⊆ (seqState i).val.2 := hopen_anti hik
    have hmem_pre : (T : Y → Y)^[seq (k + 1)] a ∈ (T : Y → Y)^[seq i] ⁻¹' E' :=
      (seqState i).property.2.2.2.1 (hsub_i hTa_mem)
    have hmem_E : (T : Y → Y)^[seq i + (seq (k + 1) + t)] a ∈ (E : Set Y) := by
      have h1 : (T : Y → Y)^[t + (seq i + seq (k + 1))] a ∈ (E : Set Y) := by
        rw [Function.iterate_add_apply, Function.iterate_add_apply]
        exact hmem_pre
      rwa [show t + (seq i + seq (k + 1)) = seq i + (seq (k + 1) + t) by omega] at h1
    rw [hA'_eq]
    exact ⟨by have := hseq_pos i; omega, hmem_E⟩
  let fB : ℕ → ℕ := fun m ↦ seq (2 * m)
  let fC : ℕ → ℕ := fun m ↦ seq (2 * m + 1) + t
  have hfB_inj : Function.Injective fB := fun m₁ m₂ h ↦ by
    have := hseq_strictMono.injective h
    omega
  have hfC_inj : Function.Injective fC := fun m₁ m₂ h ↦ by
    have hseq_eq : seq (2 * m₁ + 1) = seq (2 * m₂ + 1) := Nat.add_right_cancel h
    have hidx : 2 * m₁ + 1 = 2 * m₂ + 1 := hseq_strictMono.injective hseq_eq
    omega
  refine ⟨Set.range fB, Set.range fC, Set.infinite_range_of_injective hfB_inj,
    Set.infinite_range_of_injective hfC_inj, ?_, ?_, ?_⟩
  · rintro _ ⟨m, rfl⟩
    exact hseq_pos (2 * m)
  · rintro _ ⟨m, rfl⟩
    have hpos := hseq_pos (2 * m + 1)
    dsimp only [fC]
    omega
  · rintro _ ⟨_, ⟨m₁, rfl⟩, _, ⟨m₂, rfl⟩, rfl⟩
    change fB m₁ + fC m₂ ∈ A
    have hne : 2 * m₁ ≠ 2 * m₂ + 1 := by omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hA'_sub (hpair_mem hlt)
    · have hsum : fB m₁ + fC m₂ = seq (2 * m₂ + 1) + (seq (2 * m₁) + t) := by
        dsimp only [fB, fC]
        omega
      rw [hsum]
      exact hA'_sub (hpair_mem hgt)

/-- Every subset $A \subseteq \mathbb{N}$ of positive upper natural density satisfies
`Combinatorics.ContainsInfiniteAddSubset A`. -/
@[megatheorem_corollary]
theorem moreira_richter_robertson_sumset_pos {A : Set ℕ}
    (hA : 0 < Dynamics.upperNaturalDensity A) : ContainsInfiniteAddSubset A :=
  let ⟨B, C, hB, hC, _, _, hBC⟩ := moreira_richter_robertson_sumset A hA
  ⟨B, C, hB, hC, hBC⟩

/-- Positive-integer (`PNat`) form of the Moreira--Richter--Robertson sumset theorem: if
$A \subseteq \mathbb{N}^+$ has positive upper natural density in $\mathbb{N}$, then $A$ contains
$B + C$ for infinite subsets $B, C \subseteq \mathbb{N}^+$. -/
@[megatheorem_corollary]
theorem moreira_richter_robertson_sumset_pnat {A : Set ℕ+}
    (hA : 0 < Dynamics.upperNaturalDensity ((↑) '' A : Set ℕ)) :
    ContainsInfiniteAddSubset A := by
  obtain ⟨B, C, hB, hC, hBpos, hCpos, hBC⟩ := moreira_richter_robertson_sumset _ hA
  let B' : Set ℕ+ := {b : ℕ+ | (b : ℕ) ∈ B}
  let C' : Set ℕ+ := {c : ℕ+ | (c : ℕ) ∈ C}
  have hB'_img : ((↑) '' B' : Set ℕ) = B := by
    ext n
    refine ⟨?_, fun hn ↦ ⟨⟨n, hBpos n hn⟩, hn, rfl⟩⟩
    rintro ⟨b, hb, rfl⟩
    exact hb
  have hC'_img : ((↑) '' C' : Set ℕ) = C := by
    ext n
    refine ⟨?_, fun hn ↦ ⟨⟨n, hCpos n hn⟩, hn, rfl⟩⟩
    rintro ⟨c, hc, rfl⟩
    exact hc
  have hB'_inf : B'.Infinite := fun hfin ↦ hB (hB'_img ▸ hfin.image (fun b : ℕ+ ↦ (b : ℕ)))
  have hC'_inf : C'.Infinite := fun hfin ↦ hC (hC'_img ▸ hfin.image (fun c : ℕ+ ↦ (c : ℕ)))
  refine ⟨B', C', hB'_inf, hC'_inf, ?_⟩
  rintro x ⟨b, hb, c, hc, rfl⟩
  dsimp only
  have hmem : (b : ℕ) + (c : ℕ) ∈ ((↑) '' A : Set ℕ) :=
    hBC ⟨(b : ℕ), hb, (c : ℕ), hc, rfl⟩
  rcases hmem with ⟨a, haA, haeq⟩
  have hba : b + c = a := PNat.coe_injective (by simpa [PNat.add_coe] using haeq.symm)
  exact hba ▸ haA

end Pillar

section Coloring

open Dynamics

/-- In a finite partition of a positive-density set, some part still has positive upper
density. If all parts had upper density zero, their prefix bounds would hold simultaneously
for every sufficiently large prefix. -/
private lemma exists_pos_density_fiber {κ : Type*} [Finite κ] [Nonempty κ]
    (c : ℕ → κ) {S : Set ℕ} (hS : 0 < upperNaturalDensity S) :
    ∃ i : κ, 0 < upperNaturalDensity {n ∈ S | c n = i} := by
  classical
  let _ := Fintype.ofFinite κ
  let A (i : κ) := {n ∈ S | c n = i}
  let δ := upperNaturalDensity S / 2 / (Fintype.card κ : ℝ)
  have hr : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have hd : 0 < δ := div_pos (half_pos hS) hr
  by_contra! h
  have hsmall : ∀ᶠ n : ℕ in atTop, ∀ i : κ, (prefixCard (A i) n : ℝ) / n < δ := by
    refine eventually_all.mpr fun i ↦
      eventually_lt_of_limsup_lt ?_ (isBoundedUnder_prefixCard_div _)
    rw [← upperNaturalDensity_eq_limsup_prefixCard]
    exact lt_of_le_of_lt (h i) hd
  have hcover : S ⊆ ⋃ i ∈ (Finset.univ : Finset κ), A i := fun x hx ↦
    Set.mem_iUnion₂.mpr ⟨c x, Finset.mem_univ _, hx, rfl⟩
  apply (half_lt_self hS).not_ge
  refine upperNaturalDensity_le_of_eventually_le_const (hsmall.mono fun n hn ↦ ?_)
  calc
    (prefixCard S n : ℝ) / n ≤ ∑ i : κ, (prefixCard (A i) n : ℝ) / n := by
      rw [← Finset.sum_div, ← Nat.cast_sum]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
        ((prefixCard_mono hcover n).trans (prefixCard_biUnion_le _ A n))) (Nat.cast_nonneg n)
    _ ≤ ∑ _i : κ, δ := Finset.sum_le_sum fun i _ ↦ (hn i).le
    _ = upperNaturalDensity S / 2 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_div_cancel₀ _ hr.ne'

/-- Every finite coloring of $\mathbb{N}$ admits a color class of positive upper natural density
that contains an infinite sumset $B + C$ with $B, C \subseteq \mathbb{N}^+$. This coloring
case uses only successive refinements of positive-density sets and infinite pigeonhole. -/
theorem exists_color_pos_upperNaturalDensity_and_infinite_add_subset
    {κ : Type*} [Finite κ] [Nonempty κ] (c : ℕ → κ) :
    ∃ i : κ, 0 < Dynamics.upperNaturalDensity {n | c n = i} ∧
      ∃ B C : Set ℕ, B.Infinite ∧ C.Infinite ∧
        (∀ b ∈ B, 0 < b) ∧ (∀ c' ∈ C, 0 < c') ∧ B + C ⊆ {n | c n = i} := by
  classical
  let P := {S : Set ℕ // 0 < upperNaturalDensity S}
  -- Pick a point and retain a positive-density tail on which all sums with it have one color.
  have step : ∀ S : P, ∃ (x : ℕ) (j : κ) (T : P), x ∈ S.val ∧ 0 < x ∧
      0 < upperNaturalDensity {n | c n = j} ∧ ∀ y ∈ T.val, y ∈ S.val ∧ x < y ∧ c (x + y) = j := by
    intro S
    obtain ⟨x, hx, hx0⟩ := (infinite_of_upperNaturalDensity_pos S.property).exists_gt 0
    have htail : 0 < upperNaturalDensity (S.val \ Set.Iic x) := by
      rw [upperNaturalDensity_diff_finite _ (Set.finite_Iic _)]
      exact S.property
    obtain ⟨j, hj⟩ := exists_pos_density_fiber (fun y ↦ c (x + y)) htail
    refine ⟨x, j, ⟨_, hj⟩, hx, hx0, ?_, ?_⟩
    · rw [← upperNaturalDensity_preimage_add _ x]
      refine hj.trans_le (upperNaturalDensity_mono fun y hy ↦ ?_)
      change c (y + x) = j
      rw [add_comm]
      exact hy.2
    · exact fun _ hy ↦ ⟨hy.1.1, lt_of_not_ge hy.1.2, hy.2⟩
  choose x color refineTail hstep using step
  let start : P := ⟨Set.univ, by rw [upperNaturalDensity_univ]; exact zero_lt_one⟩
  let A : ℕ → P := fun n ↦ refineTail^[n] start
  have hs (n : ℕ) : A (n + 1) = refineTail (A n) := Function.iterate_succ_apply' refineTail n start
  have hanti : Antitone (fun n ↦ (A n).val) := by
    refine antitone_nat_of_succ_le fun n ↦ ?_
    rw [hs]
    exact fun y hy ↦ ((hstep (A n)).2.2.2 y hy).1
  have hpairs {m n : ℕ} (hmn : m < n) :
      x (A m) < x (A n) ∧ c (x (A m) + x (A n)) = color (A m) := by
    have hmem : x (A n) ∈ (A (m + 1)).val := hanti hmn (hstep (A n)).1
    rw [hs] at hmem
    exact ((hstep (A m)).2.2.2 _ hmem).2
  -- Keep an infinite set of steps of one color. Every earlier step fixes all later sums.
  obtain ⟨i, hi⟩ := Finite.exists_infinite_fiber (fun n ↦ color (A n))
  have hI : {n | color (A n) = i}.Infinite := Set.infinite_coe_iff.mp hi
  let q := Nat.nth (fun n ↦ color (A n) = i)
  have hq : StrictMono q := Nat.nth_strictMono hI
  have hcolor (n : ℕ) : color (A (q n)) = i := Nat.nth_mem_of_infinite hI n
  let a (n : ℕ) := x (A (q n))
  have ha : StrictMono a := fun _ _ h ↦ (hpairs (hq h)).1
  have hsum {m n : ℕ} (h : m < n) : c (a m + a n) = i :=
    (hpairs (hq h)).2.trans (hcolor m)
  refine ⟨i, ?_, Set.range (fun n ↦ a (2 * n)), Set.range (fun n ↦ a (2 * n + 1)),
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hcolor 0]
    exact (hstep (A (q 0))).2.2.1
  · exact Set.infinite_range_of_injective fun m n h ↦ by
      have := ha.injective h
      omega
  · exact Set.infinite_range_of_injective fun m n h ↦ by
      have := ha.injective h
      omega
  · rintro _ ⟨n, rfl⟩
    exact (hstep _).2.1
  · rintro _ ⟨n, rfl⟩
    exact (hstep _).2.1
  · rintro _ ⟨_, ⟨m, rfl⟩, _, ⟨n, rfl⟩, rfl⟩
    change c (a (2 * m) + a (2 * n + 1)) = i
    rcases le_or_gt m n with h | h
    · exact hsum (by omega)
    · rw [add_comm]
      exact hsum (by omega)

end Coloring

section BaseCasesAndSharpness

/-- Unconditional base case: $\mathbb{N}$ itself contains $B + C$ for infinite subsets of positive
integers $B, C \subseteq \mathbb{N}$. -/
theorem exists_infinite_add_subset_univ :
    ∃ B C : Set ℕ, B.Infinite ∧ C.Infinite ∧
      (∀ b ∈ B, 0 < b) ∧ (∀ c ∈ C, 0 < c) ∧ B + C ⊆ (Set.univ : Set ℕ) := by
  have hpos_inf : (Set.Ioi (0 : ℕ)).Infinite := by
    have hrange : Set.range Nat.succ = Set.Ioi (0 : ℕ) := by
      ext n
      exact ⟨by rintro ⟨k, rfl⟩; exact Nat.succ_pos k,
        fun hn ↦ ⟨n - 1, Nat.succ_pred_eq_of_pos hn⟩⟩
    rw [← hrange]
    exact Set.infinite_range_of_injective Nat.succ_injective
  exact ⟨Set.Ioi 0, Set.Ioi 0, hpos_inf, hpos_inf, fun _ hb ↦ hb, fun _ hc ↦ hc, Set.subset_univ _⟩

/-- Unconditional base case: any set $A \subseteq \mathbb{N}$ containing an infinite arithmetic
progression $\{a + d k \mid k \in \mathbb{N}\}$ ($d > 0$) contains $B + C$ for infinite subsets
of positive integers $B, C \subseteq \mathbb{N}$. -/
theorem exists_infinite_add_subset_of_infinite_arithProg {A : Set ℕ} {a d : ℕ} (hd : 0 < d)
    (hAP : ∀ k : ℕ, a + d * k ∈ A) :
    ∃ B C : Set ℕ, B.Infinite ∧ C.Infinite ∧
      (∀ b ∈ B, 0 < b) ∧ (∀ c ∈ C, 0 < c) ∧ B + C ⊆ A := by
  let f : ℕ → ℕ := fun k ↦ a + d * (k + 1)
  let g : ℕ → ℕ := fun k ↦ d * (k + 1)
  have hf_inj : Function.Injective f := fun k₁ k₂ h ↦ by
    have : d * (k₁ + 1) = d * (k₂ + 1) := Nat.add_left_cancel h
    have : k₁ + 1 = k₂ + 1 := Nat.mul_left_cancel hd this
    omega
  have hg_inj : Function.Injective g := fun k₁ k₂ h ↦ by
    have : k₁ + 1 = k₂ + 1 := Nat.mul_left_cancel hd h
    omega
  refine ⟨Set.range f, Set.range g, Set.infinite_range_of_injective hf_inj,
    Set.infinite_range_of_injective hg_inj, ?_, ?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    have hmul : 0 < d * (k + 1) := Nat.mul_pos hd (Nat.succ_pos k)
    change 0 < a + d * (k + 1)
    omega
  · rintro _ ⟨k, rfl⟩
    exact Nat.mul_pos hd (Nat.succ_pos k)
  · rintro _ ⟨_, ⟨k₁, rfl⟩, _, ⟨k₂, rfl⟩, rfl⟩
    change f k₁ + g k₂ ∈ A
    have heq : f k₁ + g k₂ = a + d * (k₁ + k₂ + 2) := by
      dsimp only [f, g]
      ring
    rw [heq]
    exact hAP (k₁ + k₂ + 2)

private lemma succ_sq_le_nine_mul_two_pow (m : ℕ) : (m + 1) ^ 2 ≤ 9 * 2 ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rcases m with _ | _ | m
    · norm_num
    · norm_num
    · have hstep : 2 * (m + 2) + 3 ≤ ((m + 2) + 1) ^ 2 := by nlinarith
      calc ((m + 2 + 1) + 1) ^ 2 = (m + 2 + 1) ^ 2 + (2 * (m + 2) + 3) := by ring
        _ ≤ 2 * (m + 2 + 1) ^ 2 := by omega
        _ ≤ 2 * (9 * 2 ^ (m + 2)) := Nat.mul_le_mul_left 2 ih
        _ = 9 * 2 ^ (m + 3) := by ring

private lemma two_pow_le_imp_le_log {k N : ℕ} (hk : 2 ^ k ≤ N) : k ≤ Nat.log 2 N := by
  by_contra hgt
  have hlt : Nat.log 2 N < k := Nat.lt_of_not_ge hgt
  have hNpos : N ≠ 0 := by
    have : 0 < 2 ^ k := Nat.two_pow_pos k
    omega
  have hNlt : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
  have hpow : 2 ^ (Nat.log 2 N + 1) ≤ 2 ^ k :=
    Nat.pow_le_pow_right (by decide : 1 ≤ 2) hlt
  omega

/-- The sparse infinite set $\{2^k \mid k \in \mathbb{N}\}$ has upper natural density $0$. -/
theorem upperNaturalDensity_range_two_pow_eq_zero :
    Dynamics.upperNaturalDensity (Set.range (fun k : ℕ ↦ 2 ^ k)) = 0 := by
  let P : Set ℕ := Set.range (fun k : ℕ ↦ 2 ^ k)
  refine le_antisymm ?_ (Dynamics.upperNaturalDensity_nonneg P)
  have hcard : ∀ N : ℕ, 1 ≤ N → Dynamics.prefixCardIcc P N ≤ Nat.log 2 N + 1 := by
    intro N hN
    classical
    rw [Dynamics.prefixCardIcc_eq_card_filter]
    have hsub : (Finset.Icc 1 N).filter (· ∈ P) ⊆
        (Finset.range (Nat.log 2 N + 1)).image (fun k : ℕ ↦ 2 ^ k) := by
      intro x hx
      rw [Finset.mem_filter, Finset.mem_Icc] at hx
      rcases hx.2 with ⟨k, rfl⟩
      exact Finset.mem_image.mpr
        ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le (two_pow_le_imp_le_log hx.1.2)), rfl⟩
    calc ((Finset.Icc 1 N).filter (· ∈ P)).card
        ≤ ((Finset.range (Nat.log 2 N + 1)).image (fun k : ℕ ↦ 2 ^ k)).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.range (Nat.log 2 N + 1)).card := Finset.card_image_le
      _ = Nat.log 2 N + 1 := Finset.card_range _
  have hlim : Tendsto (fun N : ℕ ↦ (Dynamics.prefixCardIcc P N : ℝ) / (N : ℝ))
      atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (9 / ε ^ 2)
    refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
    have hN1 : 1 ≤ N := le_trans (le_max_right N₀ 1) hN
    have hN0 : N₀ ≤ N := le_trans (le_max_left N₀ 1) hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have hnonneg : 0 ≤ (Dynamics.prefixCardIcc P N : ℝ) / (N : ℝ) :=
      Dynamics.prefixCardIcc_div_nonneg P N
    have hlog_pow : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
    have hsq_nat : (Nat.log 2 N + 1) ^ 2 ≤ 9 * N :=
      le_trans (succ_sq_le_nine_mul_two_pow (Nat.log 2 N)) (Nat.mul_le_mul_left 9 hlog_pow)
    have hsq_real : ((Dynamics.prefixCardIcc P N : ℝ) / (N : ℝ)) ^ 2 < ε ^ 2 := by
      have hc1 : (Dynamics.prefixCardIcc P N : ℝ) ≤ (Nat.log 2 N + 1 : ℕ) := by
        exact_mod_cast hcard N hN1
      have hc2 : ((Nat.log 2 N + 1 : ℕ) : ℝ) ^ 2 ≤ 9 * (N : ℝ) := by
        exact_mod_cast hsq_nat
      have hdiv_lt : (9 : ℝ) / (N : ℝ) < ε ^ 2 := by
        have hlt_real : (9 : ℝ) / ε ^ 2 < N := lt_of_lt_of_le hN₀ (by exact_mod_cast hN0)
        rw [div_lt_iff₀ hN_pos]
        rw [div_lt_iff₀ (sq_pos_of_pos hε)] at hlt_real
        linarith
      calc ((Dynamics.prefixCardIcc P N : ℝ) / (N : ℝ)) ^ 2
          = (Dynamics.prefixCardIcc P N : ℝ) ^ 2 / (N : ℝ) ^ 2 := by ring
        _ ≤ ((Nat.log 2 N + 1 : ℕ) : ℝ) ^ 2 / (N : ℝ) ^ 2 := by
            gcongr
        _ ≤ (9 * (N : ℝ)) / (N : ℝ) ^ 2 := by
            gcongr
        _ = 9 / (N : ℝ) := by field_simp
        _ < ε ^ 2 := hdiv_lt
    have hlt_eps : (Dynamics.prefixCardIcc P N : ℝ) / (N : ℝ) < ε := by
      nlinarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
    exact hlt_eps
  exact le_of_eq hlim.limsup_eq

/-- Sharpness counterexample: the infinite zero-density set $\{2^k \mid k \in \mathbb{N}\}$
contains no infinite sumset $B + C$, showing that positive upper natural density in
`Combinatorics.moreira_richter_robertson_sumset` cannot be weakened to infiniteness. -/
theorem not_containsInfiniteAddSubset_range_two_pow :
    ¬ ContainsInfiniteAddSubset (Set.range (fun k : ℕ ↦ 2 ^ k)) := by
  rintro ⟨B, C, hB, hC, hBC⟩
  obtain ⟨b₁, hb₁⟩ := hB.nonempty
  obtain ⟨b₂, hb₂, hb₁₂⟩ := hB.exists_gt b₁
  obtain ⟨c, hc, hgt⟩ := hC.exists_gt (b₂ - b₁)
  rcases hBC ⟨b₁, hb₁, c, hc, rfl⟩ with ⟨k₁, hk₁⟩
  rcases hBC ⟨b₂, hb₂, c, hc, rfl⟩ with ⟨k₂, hk₂⟩
  change 2 ^ k₁ = b₁ + c at hk₁
  change 2 ^ k₂ = b₂ + c at hk₂
  have hlt_pow : 2 ^ k₁ < 2 ^ k₂ := by omega
  have hlt_exp : k₁ < k₂ := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt_pow
  have hpow_le : 2 ^ (k₁ + 1) ≤ 2 ^ k₂ :=
    Nat.pow_le_pow_right (by decide : 1 ≤ 2) hlt_exp
  have h2pow : 2 ^ (k₁ + 1) = 2 * 2 ^ k₁ := by ring
  omega

end BaseCasesAndSharpness

end Combinatorics
