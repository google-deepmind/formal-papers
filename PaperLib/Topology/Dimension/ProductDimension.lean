/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Dimension.CoveringDimension

import PaperLib.Dynamics.Amenable.Widim
import Mathlib.Algebra.BigOperators.Fin

/-!
# Covering Dimension of Finite Products, Base Cases, and Unit-Cube Evaluations

Dimension theory for finite Cartesian products and Cartesian powers of compact metrizable spaces
under standard Lean axioms:
1. **Logarithmic subadditivity and slice bounds**:
   `PaperLib.HasCoveringDimLE.prod_of_compact_metrizable`,
   `PaperLib.HasFiniteCoveringDim.prod_of_compact_metrizable`,
   `PaperLib.Topology.coveringDim_prod_le_of_compact_metrizable`,
   `PaperLib.HasCoveringDimLE.pi_of_compact_metrizable`,
   `PaperLib.HasFiniteCoveringDim.pi_of_compact_metrizable`,
   `PaperLib.Topology.coveringDim_pi_le_of_compact_metrizable`,
   `PaperLib.Topology.coveringDim_fun_le_of_compact_metrizable`, coordinate-slice lower bounds on
   $T_1$ spaces, and natural-number dimension extraction on nonempty spaces of finite covering
   dimension.
2. **Base cases and unit-cube evaluations**: zero-dimensional compact metrizable powers
   (`PaperLib.Topology.hasCoveringDimLE_pi_zero_of_compact_metrizable`,
   `PaperLib.Topology.coveringDim_pi_zero_of_compact_metrizable`,
   `PaperLib.Topology.coveringDim_prod_zero_of_compact_metrizable`), exact covering dimensions of
   the unit interval and finite-dimensional unit cubes
   (`PaperLib.Topology.coveringDim_unitInterval`,
   `PaperLib.Topology.coveringDim_pi_unitInterval`,
   `PaperLib.Topology.coveringDim_pi_pi_unitInterval`,
   `PaperLib.Topology.coveringDim_prod_self_pi_unitInterval`), and empty-index and empty-space
   base cases (`PaperLib.Topology.coveringDim_fin_zero_arrow`,
   `PaperLib.Topology.coveringDim_fin_pos_empty`).

## Main results

- `PaperLib.HasCoveringDimLE.prod_of_compact_metrizable`,
  `PaperLib.HasFiniteCoveringDim.prod_of_compact_metrizable`,
  `PaperLib.Topology.coveringDim_prod_le_of_compact_metrizable`,
  `PaperLib.HasCoveringDimLE.pi_of_compact_metrizable`,
  `PaperLib.HasFiniteCoveringDim.pi_of_compact_metrizable`,
  `PaperLib.Topology.coveringDim_pi_le_of_compact_metrizable`,
  `PaperLib.Topology.coveringDim_fun_le_of_compact_metrizable`.
- `PaperLib.Topology.coveringDim_le_coveringDim_prod_left`,
  `PaperLib.Topology.coveringDim_le_coveringDim_prod_right`,
  `PaperLib.Topology.coveringDim_le_coveringDim_fun`,
  `PaperLib.Topology.coveringDim_fun_eq_top_of_coveringDim_eq_top`,
  `PaperLib.HasFiniteCoveringDim.exists_coveringDim_eq_natCast`,
  `PaperLib.HasFiniteCoveringDim.coe_toNat_unbotD_coveringDim`.
- `PaperLib.Topology.hasCoveringDimLE_pi_zero_of_compact_metrizable`,
  `PaperLib.Topology.coveringDim_pi_zero_of_compact_metrizable`,
  `PaperLib.Topology.coveringDim_prod_zero_of_compact_metrizable`,
  `PaperLib.Topology.coveringDim_pi_unitInterval`,
  `PaperLib.Topology.coveringDim_unitInterval`,
  `PaperLib.Topology.coveringDim_pi_pi_unitInterval`,
  `PaperLib.Topology.coveringDim_prod_self_pi_unitInterval`,
  `PaperLib.Topology.coveringDim_fin_zero_arrow`,
  `PaperLib.Topology.coveringDim_fin_pos_empty`.

## References

- R. Engelking, *Theory of Dimensions, Finite and Infinite*, Sigma Series in Pure Mathematics 10,
  Heldermann Verlag, Lemgo, 1995, ISBN 3-88538-010-2.
- W. Hurewicz and H. Wallman, *Dimension Theory*, Princeton Mathematical Series 4, Princeton
  University Press, Princeton, NJ, 1941, doi:10.1515/9781400875665.
- K. Morita, "On the Dimension of Product Spaces", *Amer. J. Math.* **75** (1953), 205–223,
  doi:10.2307/2372449.
- A. R. Pears, *Dimension Theory of General Spaces*, Cambridge University Press, Cambridge, 1975,
  ISBN 0-521-20515-8.
* Lei Jin, Yixiao Qiao, *Mean dimension of product spaces: a fundamental formula*,
  arXiv:2102.10358 (2021) (source licensed under CC BY 4.0).

## Tags

covering dimension, product dimension, compact metrizable space, unit cube
-/

open Function Order Set Topology TopologicalSpace
open scoped BigOperators

universe u v w

namespace PaperLib

public section

/-! ### Logarithmic subadditivity and slice bounds on compact metrizable products -/

section LogarithmicSubadditivity

private lemma withBot_enat_add_le_add {a₁ a₂ b₁ b₂ : WithBot ℕ∞}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) : a₁ + b₁ ≤ a₂ + b₂ := by
  cases a₁ using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe x₁ =>
    cases b₁ using WithBot.recBotCoe with
    | bot => rw [WithBot.add_bot]; exact bot_le
    | coe y₁ =>
      cases a₂ using WithBot.recBotCoe with
      | bot => exact False.elim ((not_lt_of_ge ha) (WithBot.bot_lt_coe x₁))
      | coe x₂ =>
        cases b₂ using WithBot.recBotCoe with
        | bot => exact False.elim ((not_lt_of_ge hb) (WithBot.bot_lt_coe y₁))
        | coe y₂ =>
          exact WithBot.coe_le_coe.mpr
            (add_le_add (WithBot.coe_le_coe.mp ha) (WithBot.coe_le_coe.mp hb))

private def piFinSuccHomeomorph {k : ℕ} (Y : Fin (k + 1) → Type u)
    [∀ j, TopologicalSpace (Y j)] :
    (∀ j : Fin (k + 1), Y j) ≃ₜ Y 0 × (∀ j : Fin k, Y j.succ) where
  toFun f := (f 0, fun j ↦ f j.succ)
  invFun p := Fin.cases p.1 p.2
  left_inv _ := funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j
  right_inv _ := Prod.ext rfl (funext fun _ ↦ rfl)
  continuous_toFun :=
    (continuous_apply 0).prodMk (continuous_pi fun j ↦ continuous_apply j.succ)
  continuous_invFun := continuous_pi fun j ↦
    Fin.cases continuous_fst (fun i ↦ (continuous_apply i).comp continuous_snd) j

private def finArrowFinArrowHomeomorph (n d : ℕ) (α : Type u) [TopologicalSpace α] :
    (Fin n → Fin d → α) ≃ₜ (Fin (n * d) → α) where
  toFun f k := f (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  invFun g i j := g (finProdFinEquiv (i, j))
  left_inv f := funext fun i ↦ funext fun j ↦
    congrArg₂ f (congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i, j)))
      (congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (i, j)))
  right_inv g := funext fun k ↦ congrArg g (finProdFinEquiv.apply_symm_apply k)
  continuous_toFun := continuous_pi fun k ↦
    (continuous_apply (finProdFinEquiv.symm k).2).comp
      (continuous_apply (finProdFinEquiv.symm k).1)
  continuous_invFun := continuous_pi fun i ↦ continuous_pi fun j ↦
    continuous_apply (finProdFinEquiv (i, j))

/-- **Logarithmic subadditivity of `HasCoveringDimLE` on binary products**: if $X$ and $Y$ are
compact metrizable spaces satisfying `HasCoveringDimLE X m` and `HasCoveringDimLE Y n`, then
`HasCoveringDimLE (X × Y) (m + n)` holds. -/
theorem HasCoveringDimLE.prod_of_compact_metrizable {X : Type u} {Y : Type v}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y]
    {m n : ℕ} (hX : HasCoveringDimLE X m) (hY : HasCoveringDimLE Y n) :
    HasCoveringDimLE (X × Y) (m + n) := by
  rcases isEmpty_or_nonempty X with _ | _
  · exact hasCoveringDimLT_of_isEmpty (X × Y) (m + n + 1)
  · rcases isEmpty_or_nonempty Y with _ | _
    · exact hasCoveringDimLT_of_isEmpty (X × Y) (m + n + 1)
    · obtain ⟨ρX, hρX⟩ := TopologicalSpace.exists_isCompatibleMetric X
      obtain ⟨ρY, hρY⟩ := TopologicalSpace.exists_isCompatibleMetric Y
      refine coveringDim_le_iff.mp ?_
      rw [← Dynamics.iSup_widimWith_eq_coveringDim (hρX.prod hρY)]
      refine iSup₂_le fun ε hε ↦ ?_
      have hXε : Dynamics.widimWith ρX ε ≤ (m : ℕ∞) :=
        WithBot.coe_le_coe.mp
          ((Dynamics.widimWith_le_coveringDim hρX hε).trans (coveringDim_le_iff.mpr hX))
      have hYε : Dynamics.widimWith ρY ε ≤ (n : ℕ∞) :=
        WithBot.coe_le_coe.mp
          ((Dynamics.widimWith_le_coveringDim hρY hε).trans (coveringDim_le_iff.mpr hY))
      have hprod : Dynamics.widimWith (fun p q : X × Y ↦ max (ρX p.1 q.1) (ρY p.2 q.2)) ε ≤
          ((m + n : ℕ) : ℕ∞) := by
        calc Dynamics.widimWith (fun p q : X × Y ↦ max (ρX p.1 q.1) (ρY p.2 q.2)) ε
            ≤ Dynamics.widimWith ρX ε + Dynamics.widimWith ρY ε :=
              Dynamics.widimWith_prod_le hρX hρY hε
          _ ≤ (m : ℕ∞) + (n : ℕ∞) := add_le_add hXε hYε
          _ = ((m + n : ℕ) : ℕ∞) := (Nat.cast_add m n).symm
      exact WithBot.coe_le_coe.mpr hprod

/-- Binary products of compact metrizable spaces preserve `HasFiniteCoveringDim`. -/
theorem HasFiniteCoveringDim.prod_of_compact_metrizable {X : Type u} {Y : Type v}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y]
    (hX : HasFiniteCoveringDim X) (hY : HasFiniteCoveringDim Y) :
    HasFiniteCoveringDim (X × Y) := by
  obtain ⟨m, hm⟩ := hX
  obtain ⟨n, hn⟩ := hY
  exact ⟨m + n, HasCoveringDimLE.prod_of_compact_metrizable hm hn⟩

/-- **Logarithmic subadditivity of Lebesgue covering dimension on binary products**: for compact
metrizable spaces $X$ and $Y$ (whether empty, finite-dimensional, or infinite-dimensional),
$\dim(X \times Y) \le \dim X + \dim Y$. -/
theorem Topology.coveringDim_prod_le_of_compact_metrizable {X : Type u} {Y : Type v}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y] :
    coveringDim (X × Y) ≤ coveringDim X + coveringDim Y := by
  rcases hdX : coveringDim X with _ | _ | m
  · have : IsEmpty X := coveringDim_eq_bot_iff.mp hdX
    simp
  · rcases hdY : coveringDim Y with _ | a
    · have : IsEmpty Y := coveringDim_eq_bot_iff.mp hdY
      simp
    · change coveringDim (X × Y) ≤ (↑(⊤ + a) : WithBot ℕ∞)
      rw [top_add]
      exact le_top
  · rcases hdY : coveringDim Y with _ | _ | n
    · have : IsEmpty Y := coveringDim_eq_bot_iff.mp hdY
      simp
    · change coveringDim (X × Y) ≤ (↑((m : ℕ∞) + ⊤) : WithBot ℕ∞)
      rw [add_top]
      exact le_top
    · have hm : HasCoveringDimLE X m := coveringDim_le_iff.mp hdX.le
      have hn : HasCoveringDimLE Y n := coveringDim_le_iff.mp hdY.le
      exact (coveringDim_le_iff.mpr
        (HasCoveringDimLE.prod_of_compact_metrizable hm hn)).trans_eq (Nat.cast_add m n)

private lemma hasCoveringDimLE_pi_fin_of_compact_metrizable :
    ∀ (k : ℕ) {Y : Fin k → Type u} [∀ j, TopologicalSpace (Y j)]
      [∀ j, CompactSpace (Y j)] [∀ j, TopologicalSpace.MetrizableSpace (Y j)]
      {d : Fin k → ℕ}, (∀ j, HasCoveringDimLE (Y j) (d j)) →
      HasCoveringDimLE (∀ j : Fin k, Y j) (∑ j : Fin k, d j)
  | 0, Y, _, _, _, _, _ => by
    have : Subsingleton (∀ j : Fin 0, Y j) := ⟨fun _ _ ↦ funext fun j ↦ j.elim0⟩
    simpa using hasCoveringDimLE_zero_of_subsingleton (∀ j : Fin 0, Y j)
  | k + 1, Y, _, _, _, d, hY => by
    have htail : HasCoveringDimLE (∀ j : Fin k, Y j.succ) (∑ j : Fin k, d j.succ) :=
      hasCoveringDimLE_pi_fin_of_compact_metrizable k (fun j ↦ hY j.succ)
    have hprod : HasCoveringDimLE (Y 0 × (∀ j : Fin k, Y j.succ))
        (d 0 + ∑ j : Fin k, d j.succ) :=
      HasCoveringDimLE.prod_of_compact_metrizable (hY 0) htail
    rw [Fin.sum_univ_succ]
    exact ((piFinSuccHomeomorph Y).hasCoveringDimLE _).mpr hprod

/-- **Logarithmic subadditivity of `HasCoveringDimLE` on finite indexed products**: for a finite
family $(X_i)_{i \in \iota}$ of compact metrizable spaces satisfying `HasCoveringDimLE (X i) (d i)`,
`HasCoveringDimLE (∀ i, X i) (∑ i, d i)` holds. -/
theorem HasCoveringDimLE.pi_of_compact_metrizable {ι : Type w} [Fintype ι]
    {X : ι → Type u} [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, TopologicalSpace.MetrizableSpace (X i)] {d : ι → ℕ}
    (hX : ∀ i, HasCoveringDimLE (X i) (d i)) :
    HasCoveringDimLE (∀ i, X i) (∑ i : ι, d i) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hfin : HasCoveringDimLE (∀ j : Fin (Fintype.card ι), X (e j))
      (∑ j : Fin (Fintype.card ι), d (e j)) :=
    hasCoveringDimLE_pi_fin_of_compact_metrizable (Fintype.card ι) (fun j ↦ hX (e j))
  rw [← e.sum_comp d]
  exact ((Homeomorph.piCongrLeft (Y := X) e).hasCoveringDimLE _).mp hfin

/-- Finite indexed products of compact metrizable spaces preserve `HasFiniteCoveringDim`. -/
theorem HasFiniteCoveringDim.pi_of_compact_metrizable {ι : Type w} [Finite ι]
    {X : ι → Type u} [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, TopologicalSpace.MetrizableSpace (X i)]
    (hX : ∀ i, HasFiniteCoveringDim (X i)) :
    HasFiniteCoveringDim (∀ i, X i) := by
  cases nonempty_fintype ι
  choose d hd using hX
  exact ⟨∑ i : ι, d i, HasCoveringDimLE.pi_of_compact_metrizable hd⟩

private lemma coveringDim_pi_fin_le_of_compact_metrizable :
    ∀ (k : ℕ) {Y : Fin k → Type u} [∀ j, TopologicalSpace (Y j)]
      [∀ j, CompactSpace (Y j)] [∀ j, TopologicalSpace.MetrizableSpace (Y j)],
      coveringDim (∀ j : Fin k, Y j) ≤ ∑ j : Fin k, coveringDim (Y j)
  | 0, Y, _, _, _ => by
    have : Nonempty (∀ j : Fin 0, Y j) := ⟨fun j ↦ j.elim0⟩
    have : Subsingleton (∀ j : Fin 0, Y j) := ⟨fun _ _ ↦ funext fun j ↦ j.elim0⟩
    rw [Fintype.sum_empty, coveringDim_eq_zero_of_hasCoveringDimLE_zero
      (hasCoveringDimLE_zero_of_subsingleton _)]
  | k + 1, Y, _, _, _ => by
    rw [(piFinSuccHomeomorph Y).coveringDim_congr, Fin.sum_univ_succ]
    exact Topology.coveringDim_prod_le_of_compact_metrizable.trans
      (withBot_enat_add_le_add le_rfl (coveringDim_pi_fin_le_of_compact_metrizable k))

/-- **Logarithmic subadditivity of Lebesgue covering dimension on finite indexed products**: for any
finite family $(X_i)_{i \in \iota}$ of compact metrizable spaces (including empty index types and
empty or infinite-dimensional factors),
$\dim\bigl(\prod_{i \in \iota} X_i\bigr) \le \sum_{i \in \iota} \dim X_i$. -/
theorem Topology.coveringDim_pi_le_of_compact_metrizable {ι : Type w} [Fintype ι]
    {X : ι → Type u} [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, TopologicalSpace.MetrizableSpace (X i)] :
    coveringDim (∀ i, X i) ≤ ∑ i : ι, coveringDim (X i) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  rw [← (Homeomorph.piCongrLeft (Y := X) e).coveringDim_congr,
    ← e.sum_comp (fun i ↦ coveringDim (X i))]
  exact coveringDim_pi_fin_le_of_compact_metrizable (Fintype.card ι)

/-- For any finite index type $\iota$ and compact metrizable space $K$,
$\dim(K^\iota) \le |\iota| \cdot \dim K$. -/
theorem Topology.coveringDim_fun_le_of_compact_metrizable {ι : Type w} [Fintype ι]
    {K : Type u} [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace.MetrizableSpace K] :
    coveringDim (ι → K) ≤ Fintype.card ι • coveringDim K := by
  simpa using Topology.coveringDim_pi_le_of_compact_metrizable (ι := ι) (X := fun _ ↦ K)

/-- Left coordinate-slice lower bound: if $Y$ is a nonempty $T_1$ space, then
$\dim X \le \dim(X \times Y)$ for every topological space $X$. -/
theorem Topology.coveringDim_le_coveringDim_prod_left {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [Nonempty Y] [T1Space Y] :
    coveringDim X ≤ coveringDim (X × Y) := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  let s : X → X × Y := fun x ↦ (x, y₀)
  have hs_cont : Continuous s := continuous_id.prodMk continuous_const
  have hs_ind : IsInducing s := IsInducing.of_comp hs_cont continuous_fst IsInducing.id
  have hs_range : range s = univ ×ˢ ({y₀} : Set Y) :=
    Set.ext fun ⟨x, y⟩ ↦ ⟨fun ⟨x', h⟩ ↦ ⟨mem_univ x, (Prod.ext_iff.mp h).2.symm⟩,
      fun ⟨_, hy⟩ ↦ ⟨x, Prod.ext rfl (mem_singleton_iff.mp hy).symm⟩⟩
  have hs_closed : IsClosedEmbedding s :=
    ⟨⟨hs_ind, fun _ _ h ↦ congrArg Prod.fst h⟩,
      hs_range ▸ isClosed_univ.prod isClosed_singleton⟩
  exact hs_closed.coveringDim_le

/-- Right coordinate-slice lower bound: if $X$ is a nonempty $T_1$ space, then
$\dim Y \le \dim(X \times Y)$ for every topological space $Y$. -/
theorem Topology.coveringDim_le_coveringDim_prod_right {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X] [T1Space X] :
    coveringDim Y ≤ coveringDim (X × Y) :=
  Topology.coveringDim_le_coveringDim_prod_left.trans_eq (Homeomorph.prodComm Y X).coveringDim_congr

/-- Coordinate-slice lower bound on function spaces: for any nonempty index type $\iota$ and any
$T_1$ space $K$, $\dim K \le \dim(K^\iota)$. -/
theorem Topology.coveringDim_le_coveringDim_fun {ι : Type w} [Nonempty ι]
    {K : Type u} [TopologicalSpace K] [T1Space K] :
    coveringDim K ≤ coveringDim (ι → K) := by
  rcases isEmpty_or_nonempty K with _ | ⟨⟨k₀⟩⟩
  · simp
  · classical
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    let s : K → (ι → K) := fun x i ↦ if i = i₀ then x else k₀
    have hs_cont : Continuous s := continuous_pi fun i ↦ by
      dsimp only [s]
      split_ifs <;> [exact continuous_id; exact continuous_const]
    have hleft : Function.LeftInverse (fun f : ι → K ↦ f i₀) s := fun x ↦ by simp [s]
    have hs_ind : IsInducing s :=
      IsInducing.of_comp hs_cont (continuous_apply i₀) (hleft.comp_eq_id ▸ IsInducing.id)
    have hs_range : range s = ⋂ (i : ι) (_ : i ≠ i₀), (fun f : ι → K ↦ f i) ⁻¹' {k₀} := by
      ext f
      simp only [mem_range, mem_iInter, mem_preimage, mem_singleton_iff]
      refine ⟨fun ⟨x, hx⟩ i hi ↦ ?_, fun hf ↦ ⟨f i₀, funext fun i ↦ ?_⟩⟩
      · rw [← hx]; simp [s, hi]
      · by_cases hi : i = i₀
        · subst hi; simp [s]
        · simp [s, hi, hf i hi]
    have hs_closed : IsClosedEmbedding s :=
      ⟨⟨hs_ind, hleft.injective⟩, hs_range ▸ isClosed_iInter fun i ↦
        isClosed_iInter fun _ ↦ isClosed_singleton.preimage (continuous_apply i)⟩
    exact hs_closed.coveringDim_le

/-- If $\iota$ is nonempty and $K$ is a $T_1$ space with $\dim K = \top$, then
$\dim(K^\iota) = \top$. -/
theorem Topology.coveringDim_fun_eq_top_of_coveringDim_eq_top {ι : Type w} [Nonempty ι]
    {K : Type u} [TopologicalSpace K] [T1Space K] (hK : coveringDim K = ⊤) :
    coveringDim (ι → K) = ⊤ :=
  top_unique (hK ▸ Topology.coveringDim_le_coveringDim_fun)

/-- Every nonempty topological space $X$ with `HasFiniteCoveringDim X` admits a natural number
$d \in \mathbb{N}$ such that `coveringDim X = (d : WithBot ℕ∞)`. -/
theorem HasFiniteCoveringDim.exists_coveringDim_eq_natCast {X : Type u} [TopologicalSpace X]
    [Nonempty X] (hX : HasFiniteCoveringDim X) :
    ∃ d : ℕ, coveringDim X = (d : WithBot ℕ∞) := by
  rcases hd : coveringDim X with _ | _ | d
  · exact False.elim ((coveringDim_eq_bot_iff.mp hd).false ‹Nonempty X›.some)
  · exact False.elim ((coveringDim_eq_top_iff.mp hd) hX)
  · exact ⟨d, rfl⟩

/-- On a nonempty topological space $X$ with `HasFiniteCoveringDim X`, casting
`((coveringDim X).unbotD 0).toNat` back into `WithBot ℕ∞` recovers `coveringDim X`. -/
theorem HasFiniteCoveringDim.coe_toNat_unbotD_coveringDim {X : Type u} [TopologicalSpace X]
    [Nonempty X] (hX : HasFiniteCoveringDim X) :
    (((coveringDim X).unbotD 0).toNat : WithBot ℕ∞) = coveringDim X := by
  obtain ⟨d, hd⟩ := HasFiniteCoveringDim.exists_coveringDim_eq_natCast hX
  rw [hd]
  rfl

end LogarithmicSubadditivity

/-! ### Base cases and unit-cube evaluations -/

namespace Topology

section UnconditionalBaseCases

/-- For any finite index type $\iota$ and compact metrizable space $K$ satisfying
`HasCoveringDimLE K 0`, the function space `ι → K` satisfies `HasCoveringDimLE (ι → K) 0`. -/
theorem hasCoveringDimLE_pi_zero_of_compact_metrizable {ι : Type w} [Finite ι]
    {K : Type u} [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace.MetrizableSpace K] (hK : HasCoveringDimLE K 0) :
    HasCoveringDimLE (ι → K) 0 := by
  cases nonempty_fintype ι
  simpa using HasCoveringDimLE.pi_of_compact_metrizable (ι := ι) (X := fun _ ↦ K)
    (d := fun _ ↦ 0) (fun _ ↦ hK)

/-- **Zero-dimensional self-product base case**: for any finite index type $\iota$ and nonempty
compact metrizable space $K$ with $\dim K = 0$, one has $\dim(K^\iota) = 0$. -/
theorem coveringDim_pi_zero_of_compact_metrizable {ι : Type w} [Finite ι]
    {K : Type u} [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace.MetrizableSpace K] [Nonempty K] (hK : coveringDim K = 0) :
    coveringDim (ι → K) = 0 := by
  obtain ⟨k₀⟩ := ‹Nonempty K›
  have : Nonempty (ι → K) := ⟨fun _ ↦ k₀⟩
  exact coveringDim_eq_zero_of_hasCoveringDimLE_zero
    (hasCoveringDimLE_pi_zero_of_compact_metrizable (coveringDim_le_iff.mp hK.le))

/-- For nonempty compact metrizable spaces $X$ and $Y$ with $\dim X = 0$ and $\dim Y = 0$, one has
$\dim(X \times Y) = 0$. -/
theorem coveringDim_prod_zero_of_compact_metrizable {X : Type u} {Y : Type v}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X] [Nonempty X]
    [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y] [Nonempty Y]
    (hX : coveringDim X = 0) (hY : coveringDim Y = 0) :
    coveringDim (X × Y) = 0 :=
  le_antisymm
    (coveringDim_prod_le_of_compact_metrizable.trans_eq (by rw [hX, hY, add_zero]))
    (coveringDim_nonneg_of_nonempty (X × Y))

/-- **Exact covering dimension of the $\ell^\infty$ unit cube**: for every $d \in \mathbb{N}$,
$\dim([0, 1]^d) = d$. -/
@[simp, grind =_]
theorem coveringDim_pi_unitInterval (d : ℕ) :
    coveringDim (Fin d → Set.Icc (0 : ℝ) 1) = (d : WithBot ℕ∞) := by
  have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  rw [← Metric.iSup_widim_eq_coveringDim]
  refine le_antisymm (iSup₂_le fun ε hε ↦ ?_) ?_
  · let δ : ℝ := min ε (1 / 2)
    have hδ_pos : 0 < δ := lt_min hε (by norm_num)
    have hδ_lt_one : δ < 1 := (min_le_right ε (1 / 2)).trans_lt (by norm_num)
    have hle : Metric.widim ε (Fin d → Set.Icc (0 : ℝ) 1) ≤ (d : ℕ∞) :=
      (Metric.widim_anti (min_le_left ε (1 / 2))).trans_eq
        (Metric.widim_pi_Icc_const hδ_pos hδ_lt_one d)
    exact WithBot.coe_le_coe.mpr hle
  · have hhalf : Metric.widim (1 / 2 : ℝ) (Fin d → Set.Icc (0 : ℝ) 1) = (d : ℕ∞) :=
      Metric.widim_pi_Icc_const (by norm_num) (by norm_num) d
    exact (WithBot.coe_le_coe.mpr hhalf.ge).trans
      (le_iSup₂ (f := fun (ε : ℝ) (_ : 0 < ε) ↦
        (Metric.widim ε (Fin d → Set.Icc (0 : ℝ) 1) : WithBot ℕ∞))
        (1 / 2 : ℝ) (by norm_num))

/-- **Exact covering dimension of the unit interval**: $\dim([0, 1]) = 1$. -/
theorem coveringDim_unitInterval :
    coveringDim (Set.Icc (0 : ℝ) 1) = 1 := by
  rw [← (Homeomorph.funUnique (Fin 1) (Set.Icc (0 : ℝ) 1)).coveringDim_congr,
    coveringDim_pi_unitInterval]
  rfl

/-- **Exact covering dimension of iterated unit-cube powers**: for all $n, d \in \mathbb{N}$,
$\dim\bigl(([0, 1]^d)^n\bigr) = n d$. -/
theorem coveringDim_pi_pi_unitInterval (n d : ℕ) :
    coveringDim (Fin n → (Fin d → Set.Icc (0 : ℝ) 1)) = ((n * d : ℕ) : WithBot ℕ∞) := by
  rw [(finArrowFinArrowHomeomorph n d (Set.Icc (0 : ℝ) 1)).coveringDim_congr,
    coveringDim_pi_unitInterval]

/-- **Exact covering dimension of the Cartesian square of the unit cube**: for every
$d \in \mathbb{N}$, $\dim([0, 1]^d \times [0, 1]^d) = 2 d$. -/
theorem coveringDim_prod_self_pi_unitInterval (d : ℕ) :
    coveringDim ((Fin d → Set.Icc (0 : ℝ) 1) × (Fin d → Set.Icc (0 : ℝ) 1)) =
      ((2 * d : ℕ) : WithBot ℕ∞) := by
  rw [← (Homeomorph.finTwoArrow (X := Fin d → Set.Icc (0 : ℝ) 1)).coveringDim_congr,
    coveringDim_pi_pi_unitInterval]

/-- For every topological space $X$, the $0$-th Cartesian power `Fin 0 → X` is a singleton and has
covering dimension $0$. -/
theorem coveringDim_fin_zero_arrow (X : Type u) [TopologicalSpace X] :
    coveringDim (Fin 0 → X) = 0 := by
  have : Nonempty (Fin 0 → X) := ⟨Fin.elim0⟩
  have : Subsingleton (Fin 0 → X) := ⟨fun _ _ ↦ funext fun j ↦ j.elim0⟩
  exact coveringDim_eq_zero_of_hasCoveringDimLE_zero
    (hasCoveringDimLE_zero_of_subsingleton (Fin 0 → X))

/-- For $0 < n$, the Cartesian power `Fin n → Empty` of the empty space is empty and has covering
dimension $\bot$. -/
theorem coveringDim_fin_pos_empty {n : ℕ} (hn : 0 < n) :
    coveringDim (Fin n → Empty) = ⊥ := by
  have : IsEmpty (Fin n → Empty) := ⟨fun f ↦ isEmptyElim (f ⟨0, hn⟩)⟩
  exact coveringDim_of_isEmpty (Fin n → Empty)

end UnconditionalBaseCases

end Topology

end

end PaperLib
