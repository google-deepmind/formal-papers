module

public import PaperLib.Dynamics.SymbolicDynamics.Subshift
public import PaperLib.Dynamics.Topological.Recurrence
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Instances.AddCircle.Defs

import PaperLib.Dynamics.SymbolicDynamics.UniqueErgodicity
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Set.Card
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Sequences

/-!
# Mechanical Sturmian Sequences and Sturmian Subshifts

This module develops mechanical Sturmian sequences, Sturmian subshifts for irrational rotations
`α ∈ (0, 1)`, their hull and circle-factor characterizations, minimality, and aperiodicity.

## Main declarations

- `Dynamics.sturmianSeq`, `Dynamics.sturmianUpperSeq`, `Dynamics.sturmianSubshift`: lower and upper
  mechanical Sturmian sequences on `ℤ → Bool` and `Subshift.hull {sturmianSeq α 0}`.
- `Dynamics.sturmianSubshift_eq_range_union`, `Dynamics.isMinimalSubset_sturmianSubshift`,
  `Dynamics.aperiodic_sturmianSubshift`, `Dynamics.infinite_sturmianSubshift`: hull
  characterization, minimality, aperiodicity, and infiniteness for irrational `α ∈ Set.Ioo 0 1`.
- `Dynamics.sturmianPhaseMap`, `Dynamics.continuous_sturmianPhaseMap`,
  `Dynamics.surjective_sturmianPhaseMap`, `Dynamics.semiconj_sturmianPhaseMap`,
  `Dynamics.subsingleton_preimage_sturmianPhaseMap_of_not_mem_zmultiples`,
  `Dynamics.preimage_sturmianPhaseMap_zero_eq_pair`: the canonical almost two-to-one factor map onto
  `AddCircle (1 : ℝ)` intertwining the unit shift with `((α : AddCircle 1) + ·)`.
- `Dynamics.exists_nontrivial_sturmianSubshift_minimal_aperiodic`: `[Nontrivial]` witness on `Bool`.

## References

* Damian Głodkowski, Jacek Miȩkisz, *Fast ergodicity of rotations on the circle and stability of
  one-dimensional non-periodic Sturmian ground states*, arXiv:2401.15736 (2024) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Function Set SymbolicDynamics.FullShift Topology

namespace Dynamics

/-! ### 1. Mechanical Sturmian Sequences and Subshift Definitions -/

section Definitions

/-- The lower mechanical Sturmian sequence with slope `α` and initial phase `x₀`, coding the
half-open arc `[0, α)` on the unit circle via `Int.fract (x₀ + n * α) < α`. -/
noncomputable def sturmianSeq (α x₀ : ℝ) : ℤ → Bool :=
  fun n ↦ decide (Int.fract (x₀ + (n : ℝ) * α) < α)

/-- Definitional expansion of `Dynamics.sturmianSeq`. -/
theorem sturmianSeq_def (α x₀ : ℝ) :
    sturmianSeq α x₀ = fun n : ℤ ↦ decide (Int.fract (x₀ + (n : ℝ) * α) < α) := by
  rfl

@[simp, grind =]
theorem sturmianSeq_apply (α x₀ : ℝ) (n : ℤ) :
    sturmianSeq α x₀ n = decide (Int.fract (x₀ + (n : ℝ) * α) < α) := by
  rfl

/-- Left-shifting `Dynamics.sturmianSeq α x₀` by `k : ℤ` advances the phase by `k * α`. -/
@[simp]
theorem shift_sturmianSeq (α x₀ : ℝ) (k : ℤ) :
    shift k (sturmianSeq α x₀) = sturmianSeq α (x₀ + (k : ℝ) * α) := by
  funext n
  change sturmianSeq α x₀ (k + n) = _
  simp only [sturmianSeq_apply, Int.cast_add]
  congr 2
  ring_nf

/-- `Dynamics.sturmianSeq` is `1`-periodic in the initial phase `x₀`. -/
theorem sturmianSeq_add_int (α x₀ : ℝ) (m : ℤ) :
    sturmianSeq α (x₀ + (m : ℝ)) = sturmianSeq α x₀ := by
  funext n
  simp only [sturmianSeq_apply]
  rw [show x₀ + (m : ℝ) + (n : ℝ) * α = (x₀ + (n : ℝ) * α) + (m : ℝ) by ring_nf,
    Int.fract_add_intCast]

/-- The upper mechanical Sturmian sequence with slope `α` and initial phase `x₀`, coding the
half-open arc `(0, α]` on the unit circle. -/
noncomputable def sturmianUpperSeq (α x₀ : ℝ) : ℤ → Bool :=
  fun n ↦
    decide (0 < Int.fract (x₀ + (n : ℝ) * α) ∧ Int.fract (x₀ + (n : ℝ) * α) ≤ α)

/-- Definitional expansion of `Dynamics.sturmianUpperSeq`. -/
theorem sturmianUpperSeq_def (α x₀ : ℝ) :
    sturmianUpperSeq α x₀ = fun n : ℤ ↦
      decide (0 < Int.fract (x₀ + (n : ℝ) * α) ∧
        Int.fract (x₀ + (n : ℝ) * α) ≤ α) := by
  rfl

@[simp, grind =]
theorem sturmianUpperSeq_apply (α x₀ : ℝ) (n : ℤ) :
    sturmianUpperSeq α x₀ n =
      decide (0 < Int.fract (x₀ + (n : ℝ) * α) ∧
        Int.fract (x₀ + (n : ℝ) * α) ≤ α) := by
  rfl

/-- Left-shifting `Dynamics.sturmianUpperSeq α x₀` by `k` advances the phase by `k * α`. -/
@[simp]
theorem shift_sturmianUpperSeq (α x₀ : ℝ) (k : ℤ) :
    shift k (sturmianUpperSeq α x₀) = sturmianUpperSeq α (x₀ + (k : ℝ) * α) := by
  funext n
  change sturmianUpperSeq α x₀ (k + n) = _
  simp only [sturmianUpperSeq_apply, Int.cast_add]
  congr 3 <;> ring_nf

/-- `Dynamics.sturmianUpperSeq` is `1`-periodic in the initial phase `x₀`. -/
theorem sturmianUpperSeq_add_int (α x₀ : ℝ) (m : ℤ) :
    sturmianUpperSeq α (x₀ + (m : ℝ)) = sturmianUpperSeq α x₀ := by
  funext n
  simp only [sturmianUpperSeq_apply]
  rw [show x₀ + (m : ℝ) + (n : ℝ) * α = (x₀ + (n : ℝ) * α) + (m : ℝ) by ring_nf,
    Int.fract_add_intCast]

/-- The Sturmian subshift of slope `α : ℝ`, defined as the orbit closure
`Subshift.hull {sturmianSeq α 0}` in `ℤ → Bool`. -/
noncomputable def sturmianSubshift (α : ℝ) : Subshift Bool ℤ :=
  Subshift.hull ({sturmianSeq α 0} : Set (ℤ → Bool))

/-- Definitional expansion of `Dynamics.sturmianSubshift`. -/
theorem sturmianSubshift_def (α : ℝ) :
    sturmianSubshift α = Subshift.hull ({sturmianSeq α 0} : Set (ℤ → Bool)) := by
  rfl

@[simp]
theorem sturmianSeq_zero_mem_sturmianSubshift (α : ℝ) :
    sturmianSeq α 0 ∈ sturmianSubshift α :=
  Subshift.subset_hull _ rfl

end Definitions

/-! ### 2. Hull Characterization and Circle Phase Map -/

section HullAndPhaseMap

private instance fact_zero_lt_one_real : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

private lemma fract_eq_of_coe_addCircle_eq {x y : ℝ}
    (h : (x : AddCircle (1 : ℝ)) = (y : AddCircle (1 : ℝ))) :
    Int.fract x = Int.fract y := by
  have h0 : ((x - y : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_sub, h, sub_self]
  rw [AddCircle.coe_eq_zero_iff] at h0
  rcases h0 with ⟨k, hk⟩
  rw [zsmul_one] at hk
  have hx : x = y + (k : ℝ) := by linarith
  rw [hx, Int.fract_add_intCast]

private lemma sturmianSeq_congr_addCircle {α x y : ℝ}
    (h : (x : AddCircle (1 : ℝ)) = (y : AddCircle (1 : ℝ))) :
    sturmianSeq α x = sturmianSeq α y := by
  funext n
  simp only [sturmianSeq_apply]
  have hadd : ((x + (n : ℝ) * α : ℝ) : AddCircle (1 : ℝ)) = (y + (n : ℝ) * α : ℝ) := by
    rw [AddCircle.coe_add, AddCircle.coe_add, h]
  rw [fract_eq_of_coe_addCircle_eq hadd]

private lemma sturmianUpperSeq_congr_addCircle {α x y : ℝ}
    (h : (x : AddCircle (1 : ℝ)) = (y : AddCircle (1 : ℝ))) :
    sturmianUpperSeq α x = sturmianUpperSeq α y := by
  funext n
  simp only [sturmianUpperSeq_apply]
  have hadd : ((x + (n : ℝ) * α : ℝ) : AddCircle (1 : ℝ)) = (y + (n : ℝ) * α : ℝ) := by
    rw [AddCircle.coe_add, AddCircle.coe_add, h]
  rw [fract_eq_of_coe_addCircle_eq hadd]

/-- Lower mechanical sequence indexed directly by `t : AddCircle (1 : ℝ)`. -/
noncomputable def sturmianCircleLower (α : ℝ) (t : AddCircle (1 : ℝ)) : ℤ → Bool :=
  sturmianSeq α (AddCircle.equivIco (1 : ℝ) 0 t : ℝ)

/-- Upper mechanical sequence indexed directly by `t : AddCircle (1 : ℝ)`. -/
noncomputable def sturmianCircleUpper (α : ℝ) (t : AddCircle (1 : ℝ)) : ℤ → Bool :=
  sturmianUpperSeq α (AddCircle.equivIco (1 : ℝ) 0 t : ℝ)

/-- Evaluation of `Dynamics.sturmianCircleLower` on a real representative. -/
@[simp]
theorem sturmianCircleLower_coe (α x : ℝ) :
    sturmianCircleLower α (x : AddCircle (1 : ℝ)) = sturmianSeq α x :=
  sturmianSeq_congr_addCircle AddCircle.coe_equivIco

/-- Evaluation of `Dynamics.sturmianCircleUpper` on a real representative. -/
@[simp]
theorem sturmianCircleUpper_coe (α x : ℝ) :
    sturmianCircleUpper α (x : AddCircle (1 : ℝ)) = sturmianUpperSeq α x :=
  sturmianUpperSeq_congr_addCircle AddCircle.coe_equivIco

/-- Shift equivariance of `Dynamics.sturmianCircleLower`. -/
theorem sturmianCircleLower_shift (α : ℝ) (t : AddCircle (1 : ℝ)) (k : ℤ) :
    shift k (sturmianCircleLower α t) =
      sturmianCircleLower α (t + k • (α : AddCircle (1 : ℝ))) := by
  rcases QuotientAddGroup.mk_surjective t with ⟨x, rfl⟩
  change shift k (sturmianCircleLower α (x : AddCircle (1 : ℝ))) =
    sturmianCircleLower α ((x : AddCircle (1 : ℝ)) + k • (α : AddCircle (1 : ℝ)))
  rw [sturmianCircleLower_coe, shift_sturmianSeq, ← AddCircle.coe_zsmul, zsmul_eq_mul,
    ← AddCircle.coe_add, sturmianCircleLower_coe]

/-- Shift equivariance of `Dynamics.sturmianCircleUpper`. -/
theorem sturmianCircleUpper_shift (α : ℝ) (t : AddCircle (1 : ℝ)) (k : ℤ) :
    shift k (sturmianCircleUpper α t) =
      sturmianCircleUpper α (t + k • (α : AddCircle (1 : ℝ))) := by
  rcases QuotientAddGroup.mk_surjective t with ⟨x, rfl⟩
  change shift k (sturmianCircleUpper α (x : AddCircle (1 : ℝ))) =
    sturmianCircleUpper α ((x : AddCircle (1 : ℝ)) + k • (α : AddCircle (1 : ℝ)))
  rw [sturmianCircleUpper_coe, shift_sturmianUpperSeq, ← AddCircle.coe_zsmul, zsmul_eq_mul,
    ← AddCircle.coe_add, sturmianCircleUpper_coe]

/-- Outside `AddSubgroup.zmultiples (α : AddCircle 1)`, the lower and upper mechanical sequences at
phase `t` coincide. -/
theorem sturmianCircleLower_eq_upper_of_not_mem_zmultiples {α : ℝ}
    {t : AddCircle (1 : ℝ)}
    (ht : t ∉ AddSubgroup.zmultiples (α : AddCircle (1 : ℝ))) :
    sturmianCircleLower α t = sturmianCircleUpper α t := by
  set x : ℝ := (AddCircle.equivIco (1 : ℝ) 0 t : ℝ)
  have hx_coe : (x : AddCircle (1 : ℝ)) = t := AddCircle.coe_equivIco
  funext n
  simp only [sturmianCircleLower, sturmianCircleUpper, sturmianSeq_apply, sturmianUpperSeq_apply]
  set r : ℝ := Int.fract (x + (n : ℝ) * α) with hr_def
  have hr_nn : 0 ≤ r := Int.fract_nonneg _
  have hr_ne0 : r ≠ 0 := by
    intro hr0
    apply ht
    have hcoe : ((x + (n : ℝ) * α : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [← AddCircle.coe_fract (x + (n : ℝ) * α), ← hr_def, hr0, AddCircle.coe_zero]
    rw [AddCircle.coe_add, hx_coe] at hcoe
    have h1 : t = -(((n : ℝ) * α : ℝ) : AddCircle (1 : ℝ)) := eq_neg_of_add_eq_zero_left hcoe
    have h2 : (((n : ℝ) * α : ℝ) : AddCircle (1 : ℝ)) =
        n • (α : AddCircle (1 : ℝ)) := by
      rw [← zsmul_eq_mul, AddCircle.coe_zsmul]
    rw [h1, h2, ← neg_zsmul]
    exact AddSubgroup.zsmul_mem_zmultiples _ (-n)
  have hr_neα : r ≠ α := by
    intro hrα
    have hcoe : ((x + (n : ℝ) * α : ℝ) : AddCircle (1 : ℝ)) =
        (α : AddCircle (1 : ℝ)) := by
      rw [← AddCircle.coe_fract (x + (n : ℝ) * α), ← hr_def, hrα]
    rw [AddCircle.coe_add, hx_coe] at hcoe
    have h2 : (((n : ℝ) * α : ℝ) : AddCircle (1 : ℝ)) =
        n • (α : AddCircle (1 : ℝ)) := by
      rw [← zsmul_eq_mul, AddCircle.coe_zsmul]
    have ht_eq : t = (1 - n) • (α : AddCircle (1 : ℝ)) := by
      rw [h2] at hcoe
      rw [sub_zsmul, one_zsmul]
      exact eq_sub_of_add_eq hcoe
    exact ht (ht_eq ▸ AddSubgroup.zsmul_mem_zmultiples _ _)
  have hr_pos : 0 < r := lt_of_le_of_ne hr_nn hr_ne0.symm
  by_cases hlt : r < α
  · simp [hr_pos, hlt, hlt.le]
  · have hle_not : ¬ r ≤ α := fun hle ↦ hlt (lt_of_le_of_ne hle hr_neα)
    simp [hlt, hle_not]

private lemma dense_irrational_nat_fract {α : ℝ} (hα_irr : Irrational α) :
    ∀ x ∈ Ico (0 : ℝ) 1, ∀ δ > (0 : ℝ),
      (∃ k : ℤ, x ≤ Int.fract ((k : ℝ) * α) ∧ Int.fract ((k : ℝ) * α) < x + δ) ∧
      (x > 0 → ∃ k : ℤ,
        x - δ < Int.fract ((k : ℝ) * α) ∧ Int.fract ((k : ℝ) * α) < x) := by
  have hdense : DenseRange (fun k : ℤ ↦ k • (α : AddCircle (1 : ℝ))) := by
    rw [AddCircle.denseRange_zsmul_coe_iff, div_one]
    exact hα_irr
  have hdense_real : Dense {y : ℝ | ∃ k m : ℤ, y = (k : ℝ) * α + (m : ℝ)} := by
    rw [DenseRange, ← QuotientAddGroup.dense_preimage_mk] at hdense
    refine hdense.mono ?_
    intro y hy
    rcases hy with ⟨k, hk⟩
    change ((k • (α : AddCircle (1 : ℝ))) : AddCircle (1 : ℝ)) =
      (y : AddCircle (1 : ℝ)) at hk
    have h0 : (((k : ℝ) * α - y : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [AddCircle.coe_sub, ← zsmul_eq_mul, AddCircle.coe_zsmul, hk, sub_self]
    rw [AddCircle.coe_eq_zero_iff] at h0
    rcases h0 with ⟨m, hm⟩
    rw [zsmul_one] at hm
    exact ⟨k, -m, by push_cast; linarith⟩
  intro x hx δ hδ
  constructor
  · set ε : ℝ := min δ (1 - x)
    have hε_pos : 0 < ε := lt_min hδ (by linarith [hx.2])
    rcases hdense_real.inter_open_nonempty (Ioo x (x + ε)) isOpen_Ioo
      ⟨x + ε / 2, by linarith, by linarith⟩ with ⟨y, hy_mem, k, m, rfl⟩
    have hy_Ico : (k : ℝ) * α + (m : ℝ) ∈ Ico (0 : ℝ) 1 :=
      ⟨by linarith [hx.1, hy_mem.1], by linarith [hy_mem.2, min_le_right δ (1 - x)]⟩
    have hfr : Int.fract ((k : ℝ) * α) = (k : ℝ) * α + (m : ℝ) := by
      rw [← Int.fract_add_intCast ((k : ℝ) * α) m]
      exact Int.fract_eq_iff.mpr ⟨hy_Ico.1, hy_Ico.2, ⟨0, by simp⟩⟩
    exact ⟨k, by linarith [hy_mem.1, hfr], by linarith [hy_mem.2, min_le_left δ (1 - x), hfr]⟩
  · intro hx_pos
    set ε : ℝ := min δ x
    have hε_pos : 0 < ε := lt_min hδ hx_pos
    rcases hdense_real.inter_open_nonempty (Ioo (x - ε) x) isOpen_Ioo
      ⟨x - ε / 2, by linarith, by linarith⟩ with ⟨y, hy_mem, k, m, rfl⟩
    have hy_Ico : (k : ℝ) * α + (m : ℝ) ∈ Ico (0 : ℝ) 1 :=
      ⟨by linarith [hy_mem.1, min_le_right δ x], by linarith [hy_mem.2, hx.2]⟩
    have hfr : Int.fract ((k : ℝ) * α) = (k : ℝ) * α + (m : ℝ) := by
      rw [← Int.fract_add_intCast ((k : ℝ) * α) m]
      exact Int.fract_eq_iff.mpr ⟨hy_Ico.1, hy_Ico.2, ⟨0, by simp⟩⟩
    exact ⟨k, by linarith [hy_mem.1, min_le_left δ x, hfr], by linarith [hy_mem.2, hfr]⟩

/-- Every lower mechanical Sturmian sequence of irrational slope `α` belongs to
`Dynamics.sturmianSubshift α`. -/
theorem sturmianSeq_mem_sturmianSubshift {α : ℝ} (hα_irr : Irrational α) (x₀ : ℝ) :
    sturmianSeq α x₀ ∈ sturmianSubshift α := by
  rw [sturmianSubshift_def, mem_hull_singleton_iff]
  intro a L
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact ⟨0, by simp⟩
  let F : Finset ℤ := Finset.Ico a (a + (L : ℤ))
  have hF_ne : F.Nonempty := ⟨a, Finset.mem_Ico.mpr ⟨le_refl a, by omega⟩⟩
  let gap : ℤ → ℝ := fun n ↦
    let r := Int.fract (x₀ + (n : ℝ) * α)
    if r < α then min (α - r) (1 - r) else 1 - r
  have hgap_pos : ∀ n ∈ F, 0 < gap n := by
    intro n _
    dsimp [gap]
    have h1 := Int.fract_lt_one (x₀ + (n : ℝ) * α)
    split_ifs with hlt
    · exact lt_min (by linarith) (by linarith)
    · linarith
  obtain ⟨n₀, hn₀F, hmin⟩ := F.exists_min_image gap hF_ne
  set δ : ℝ := gap n₀
  have hδ_pos : 0 < δ := hgap_pos n₀ hn₀F
  set u : ℝ := Int.fract x₀ with hu_def
  have hu_Ico : u ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg x₀, Int.fract_lt_one x₀⟩
  obtain ⟨⟨k, hk_lo, hk_hi⟩, _⟩ := dense_irrational_nat_fract hα_irr u hu_Ico δ hδ_pos
  set η : ℝ := Int.fract ((k : ℝ) * α) - u
  have hη_nn : 0 ≤ η := by dsimp [η]; linarith
  have hη_lt : η < δ := by dsimp [η]; linarith
  refine ⟨k + a, ?_⟩
  apply List.ext_getElem (by simp)
  intro j hj _
  rw [InfiniteWord.length_biSlice] at hj
  rw [InfiniteWord.getElem_biSlice, InfiniteWord.getElem_biSlice]
  set n : ℤ := a + (j : ℤ)
  have hnF : n ∈ F := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hδ_le : δ ≤ gap n := hmin n hnF
  have hfr_eq : Int.fract (0 + ((k + a + (j : ℤ) : ℤ) : ℝ) * α) =
      Int.fract (Int.fract (x₀ + (n : ℝ) * α) + η) := by
    have hcoe : ((0 + ((k + a + (j : ℤ) : ℤ) : ℝ) * α : ℝ) : AddCircle (1 : ℝ)) =
        ((Int.fract (x₀ + (n : ℝ) * α) + η : ℝ) : AddCircle (1 : ℝ)) := by
      have hreal : 0 + ((k + a + (j : ℤ) : ℤ) : ℝ) * α =
          (x₀ + (n : ℝ) * α) + ((k : ℝ) * α - x₀) := by
        dsimp [n]; push_cast; ring_nf
      have hη_coe : (η : AddCircle (1 : ℝ)) =
          (((k : ℝ) * α : ℝ) : AddCircle (1 : ℝ)) - (x₀ : AddCircle (1 : ℝ)) := by
        change ((Int.fract ((k : ℝ) * α) - Int.fract x₀ : ℝ) : AddCircle (1 : ℝ)) = _
        rw [AddCircle.coe_sub, AddCircle.coe_fract, AddCircle.coe_fract]
      rw [hreal, AddCircle.coe_add, AddCircle.coe_sub, ← AddCircle.coe_fract (x₀ + (n : ℝ) * α),
        AddCircle.coe_add, hη_coe]
    exact fract_eq_of_coe_addCircle_eq hcoe
  change sturmianSeq α 0 (k + a + (j : ℤ)) = sturmianSeq α x₀ n
  simp only [sturmianSeq_apply, hfr_eq]
  set r : ℝ := Int.fract (x₀ + (n : ℝ) * α) with hr_def
  have hr_nn : 0 ≤ r := Int.fract_nonneg _
  dsimp [gap] at hδ_le
  rw [← hr_def] at hδ_le
  by_cases hlt : r < α
  · simp only [hlt, ↓reduceIte] at hδ_le
    have h1 : r + η < α := by linarith [min_le_left (α - r) (1 - r)]
    have h2 : r + η < 1 := by linarith [min_le_right (α - r) (1 - r)]
    have hfr2 : Int.fract (r + η) = r + η :=
      Int.fract_eq_iff.mpr ⟨by linarith, h2, ⟨0, by simp⟩⟩
    simp [hlt, hfr2, h1]
  · simp only [hlt, ↓reduceIte] at hδ_le
    have h2 : r + η < 1 := by linarith
    have hfr2 : Int.fract (r + η) = r + η :=
      Int.fract_eq_iff.mpr ⟨by linarith, h2, ⟨0, by simp⟩⟩
    have hge : ¬ r + η < α := by linarith
    simp [hlt, hfr2, hge]

/-- Every upper mechanical Sturmian sequence of irrational slope `α ∈ (0, 1)` belongs to
`Dynamics.sturmianSubshift α`. -/
theorem sturmianUpperSeq_mem_sturmianSubshift {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hα_irr : Irrational α) (x₀ : ℝ) :
    sturmianUpperSeq α x₀ ∈ sturmianSubshift α := by
  rw [sturmianSubshift_def, mem_hull_singleton_iff]
  intro a L
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact ⟨0, by simp⟩
  let F : Finset ℤ := Finset.Ico a (a + (L : ℤ))
  have hF_ne : F.Nonempty := ⟨a, Finset.mem_Ico.mpr ⟨le_refl a, by omega⟩⟩
  let gap : ℤ → ℝ := fun n ↦
    let r := Int.fract (x₀ + (n : ℝ) * α)
    if r = 0 then 1 - α else if r ≤ α then r else min (r - α) r
  have hgap_pos : ∀ n ∈ F, 0 < gap n := by
    intro n _
    dsimp [gap]
    have h0 := Int.fract_nonneg (x₀ + (n : ℝ) * α)
    split_ifs with hzero hle
    · linarith [hα.2]
    · exact lt_of_le_of_ne h0 (Ne.symm hzero)
    · exact lt_min (by linarith) (lt_of_le_of_ne h0 (Ne.symm hzero))
  obtain ⟨n₀, hn₀F, hmin⟩ := F.exists_min_image gap hF_ne
  set δ : ℝ := gap n₀
  have hδ_pos : 0 < δ := hgap_pos n₀ hn₀F
  set u : ℝ := Int.fract x₀ with hu_def
  have hu_Ico : u ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg x₀, Int.fract_lt_one x₀⟩
  have hex_k : ∃ (k : ℤ) (η : ℝ), 0 < η ∧ η < δ ∧
      (((k : ℝ) * α : ℝ) : AddCircle (1 : ℝ)) =
        ((x₀ - η : ℝ) : AddCircle (1 : ℝ)) := by
    by_cases hu0 : u = 0
    · set δ' : ℝ := min δ (1 / 2)
      have hδ'_pos : 0 < δ' := lt_min hδ_pos (by norm_num)
      have hδ'_le : δ' ≤ 1 / 2 := min_le_right δ (1 / 2)
      obtain ⟨_, hleft⟩ := dense_irrational_nat_fract hα_irr (1 - δ' / 2)
        ⟨by linarith, by linarith⟩ (δ' / 2) (by linarith)
      obtain ⟨k, hk1, hk2⟩ := hleft (by linarith)
      set η : ℝ := 1 - Int.fract ((k : ℝ) * α)
      refine ⟨k, η, by dsimp [η]; linarith [Int.fract_lt_one ((k : ℝ) * α)],
        by dsimp [η]; linarith [min_le_left δ (1 / 2)], ?_⟩
      rw [← AddCircle.coe_fract ((k : ℝ) * α)]
      have hcoe : ((x₀ : ℝ) : AddCircle (1 : ℝ)) = 0 := by
        rw [← AddCircle.coe_fract x₀, ← hu_def, hu0, AddCircle.coe_zero]
      rw [AddCircle.coe_sub, hcoe, zero_sub]
      have hη_coe : ((η : ℝ) : AddCircle (1 : ℝ)) =
          0 - ((Int.fract ((k : ℝ) * α) : ℝ) : AddCircle (1 : ℝ)) := by
        change ((1 - Int.fract ((k : ℝ) * α) : ℝ) : AddCircle (1 : ℝ)) = _
        rw [AddCircle.coe_sub, AddCircle.coe_period]
      rw [hη_coe, zero_sub, neg_neg]
    · have hu_pos : 0 < u := lt_of_le_of_ne hu_Ico.1 (Ne.symm hu0)
      obtain ⟨_, hleft⟩ := dense_irrational_nat_fract hα_irr u hu_Ico δ hδ_pos
      obtain ⟨k, hk1, hk2⟩ := hleft hu_pos
      set η : ℝ := u - Int.fract ((k : ℝ) * α)
      refine ⟨k, η, by dsimp [η]; linarith, by dsimp [η]; linarith, ?_⟩
      rw [← AddCircle.coe_fract ((k : ℝ) * α)]
      have hη_coe : ((x₀ - η : ℝ) : AddCircle (1 : ℝ)) =
          ((x₀ : ℝ) : AddCircle (1 : ℝ)) -
            (((x₀ : ℝ) : AddCircle (1 : ℝ)) -
              ((Int.fract ((k : ℝ) * α) : ℝ) : AddCircle (1 : ℝ))) := by
        change ((x₀ - (Int.fract x₀ - Int.fract ((k : ℝ) * α)) : ℝ) : AddCircle (1 : ℝ)) = _
        rw [AddCircle.coe_sub, AddCircle.coe_sub, AddCircle.coe_fract]
      rw [hη_coe, sub_sub_cancel]
  obtain ⟨k, η, hη_pos, hη_lt, hk_coe⟩ := hex_k
  refine ⟨k + a, ?_⟩
  apply List.ext_getElem (by simp)
  intro j hj _
  rw [InfiniteWord.length_biSlice] at hj
  rw [InfiniteWord.getElem_biSlice, InfiniteWord.getElem_biSlice]
  set n : ℤ := a + (j : ℤ)
  have hnF : n ∈ F := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hδ_le : δ ≤ gap n := hmin n hnF
  have hfr_eq : Int.fract (0 + ((k + a + (j : ℤ) : ℤ) : ℝ) * α) =
      Int.fract (Int.fract (x₀ + (n : ℝ) * α) - η) := by
    have hcoe : ((0 + ((k + a + (j : ℤ) : ℤ) : ℝ) * α : ℝ) : AddCircle (1 : ℝ)) =
        ((Int.fract (x₀ + (n : ℝ) * α) - η : ℝ) : AddCircle (1 : ℝ)) := by
      have hreal : 0 + ((k + a + (j : ℤ) : ℤ) : ℝ) * α =
          (k : ℝ) * α + (n : ℝ) * α := by
        dsimp [n]; push_cast; ring_nf
      rw [hreal, AddCircle.coe_add, hk_coe, ← AddCircle.coe_add,
        show x₀ - η + (n : ℝ) * α = (x₀ + (n : ℝ) * α) - η by ring_nf,
        AddCircle.coe_sub, ← AddCircle.coe_fract (x₀ + (n : ℝ) * α), ← AddCircle.coe_sub]
    exact fract_eq_of_coe_addCircle_eq hcoe
  change sturmianSeq α 0 (k + a + (j : ℤ)) = sturmianUpperSeq α x₀ n
  simp only [sturmianUpperSeq_apply, sturmianSeq_apply, hfr_eq]
  set r : ℝ := Int.fract (x₀ + (n : ℝ) * α) with hr_def
  have hr_nn : 0 ≤ r := Int.fract_nonneg _
  have hr_lt1 : r < 1 := Int.fract_lt_one _
  dsimp [gap] at hδ_le
  rw [← hr_def] at hδ_le
  by_cases hr0 : r = 0
  · simp only [hr0, ↓reduceIte] at hδ_le
    have hfr2 : Int.fract (0 - η) = 1 - η := by
      rw [zero_sub]
      exact Int.fract_eq_iff.mpr ⟨by linarith [hα.1], by linarith, ⟨-1, by push_cast; ring_nf⟩⟩
    have hge : ¬ 1 - η < α := by linarith
    rw [hr0, hfr2]
    simp [hge]
  · simp only [hr0, ↓reduceIte] at hδ_le
    have hr_pos : 0 < r := lt_of_le_of_ne hr_nn (Ne.symm hr0)
    by_cases hle : r ≤ α
    · simp only [hle, ↓reduceIte] at hδ_le
      have hfr2 : Int.fract (r - η) = r - η :=
        Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⟨0, by simp⟩⟩
      have hlt2 : r - η < α := by linarith
      simp [hr_pos, hle, hfr2, hlt2]
    · simp only [hle, ↓reduceIte] at hδ_le
      have hfr2 : Int.fract (r - η) = r - η :=
        Int.fract_eq_iff.mpr
          ⟨by linarith [min_le_right (r - α) r], by linarith, ⟨0, by simp⟩⟩
      have hge2 : ¬ r - η < α := by linarith [min_le_left (r - α) r]
      simp [hle, hfr2, hge2]

/-- Every `sturmianCircleLower α t` belongs to `Dynamics.sturmianSubshift α` for irrational `α`. -/
theorem sturmianCircleLower_mem_sturmianSubshift {α : ℝ} (hα_irr : Irrational α)
    (t : AddCircle (1 : ℝ)) :
    sturmianCircleLower α t ∈ sturmianSubshift α :=
  sturmianSeq_mem_sturmianSubshift hα_irr _

/-- Every `sturmianCircleUpper α t` belongs to `Dynamics.sturmianSubshift α` for irrational
`α ∈ (0, 1)`. -/
theorem sturmianCircleUpper_mem_sturmianSubshift {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hα_irr : Irrational α) (t : AddCircle (1 : ℝ)) :
    sturmianCircleUpper α t ∈ sturmianSubshift α :=
  sturmianUpperSeq_mem_sturmianSubshift hα hα_irr _

private lemma tendsto_sturmian_left {α x₀ : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    {xs : ℕ → ℝ} (bs : ℕ → Bool)
    (hlim : Tendsto xs atTop (𝓝 x₀)) (hlt : ∀ k : ℕ, xs k < x₀) :
    Tendsto (fun k : ℕ ↦ if bs k then sturmianSeq α (xs k) else sturmianUpperSeq α (xs k))
      atTop (𝓝 (sturmianUpperSeq α x₀)) := by
  rw [tendsto_pi_nhds]
  intro n
  rw [nhds_discrete, tendsto_pure]
  set r : ℝ := Int.fract (x₀ + (n : ℝ) * α) with hr_def
  have hr_nn : 0 ≤ r := Int.fract_nonneg _
  have hr_lt1 : r < 1 := Int.fract_lt_one _
  have hdiff_zero : Tendsto (fun k : ℕ ↦ x₀ - xs k) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := x₀)).sub hlim
    rwa [sub_self] at h
  have hfr_eq : ∀ k : ℕ,
      Int.fract (xs k + (n : ℝ) * α) = Int.fract (r - (x₀ - xs k)) := fun k ↦ by
    apply fract_eq_of_coe_addCircle_eq
    have hreal : r - (x₀ - xs k) = r + (xs k + (n : ℝ) * α - (x₀ + (n : ℝ) * α)) := by ring_nf
    rw [hreal, AddCircle.coe_add (1 : ℝ) r, AddCircle.coe_sub,
      ← AddCircle.coe_fract (x₀ + (n : ℝ) * α), ← hr_def]
    abel
  by_cases hr0 : r = 0
  · have htarget : 0 < 1 - α := by linarith [hα.2]
    filter_upwards [hdiff_zero.eventually (gt_mem_nhds htarget)] with k hk
    have hpos : 0 < x₀ - xs k := sub_pos.mpr (hlt k)
    have hfr : Int.fract (xs k + (n : ℝ) * α) = 1 - (x₀ - xs k) := by
      rw [hfr_eq k, hr0, zero_sub]
      exact Int.fract_eq_iff.mpr ⟨by linarith [hα.1], by linarith, ⟨-1, by push_cast; ring_nf⟩⟩
    have hge : ¬ 1 - (x₀ - xs k) < α := by linarith
    have hle_not : ¬ 1 - (x₀ - xs k) ≤ α := by linarith
    cases bs k <;>
      simp [sturmianSeq_apply, sturmianUpperSeq_apply, ← hr_def, hfr, hr0, hge, hle_not]
  · have hr_pos : 0 < r := lt_of_le_of_ne hr_nn (Ne.symm hr0)
    by_cases hle : r ≤ α
    · filter_upwards [hdiff_zero.eventually (gt_mem_nhds hr_pos)] with k hk
      have hpos : 0 < x₀ - xs k := sub_pos.mpr (hlt k)
      have hfr : Int.fract (xs k + (n : ℝ) * α) = r - (x₀ - xs k) :=
        (hfr_eq k).trans (Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⟨0, by simp⟩⟩)
      have hlt_a : r - (x₀ - xs k) < α := by linarith
      have hpos_r : 0 < r - (x₀ - xs k) := by linarith
      cases bs k <;>
        simp [sturmianSeq_apply, sturmianUpperSeq_apply, ← hr_def, hfr, hr_pos, hle, hlt_a,
          hlt_a.le, hpos_r]
    · have htarget : 0 < min (r - α) r := lt_min (by linarith) hr_pos
      filter_upwards [hdiff_zero.eventually (gt_mem_nhds htarget)] with k hk
      have hpos : 0 < x₀ - xs k := sub_pos.mpr (hlt k)
      have hfr : Int.fract (xs k + (n : ℝ) * α) = r - (x₀ - xs k) :=
        (hfr_eq k).trans (Int.fract_eq_iff.mpr
          ⟨by linarith [min_le_right (r - α) r], by linarith, ⟨0, by simp⟩⟩)
      have hge_a : ¬ r - (x₀ - xs k) < α := by linarith [min_le_left (r - α) r]
      have hle_not : ¬ r - (x₀ - xs k) ≤ α := by linarith [min_le_left (r - α) r]
      cases bs k <;>
        simp [sturmianSeq_apply, sturmianUpperSeq_apply, ← hr_def, hfr, hle, hge_a, hle_not]

private lemma tendsto_sturmian_right (α : ℝ) {x₀ : ℝ}
    {xs : ℕ → ℝ} (bs : ℕ → Bool)
    (hlim : Tendsto xs atTop (𝓝 x₀)) (hgt : ∀ k : ℕ, x₀ < xs k) :
    Tendsto (fun k : ℕ ↦ if bs k then sturmianSeq α (xs k) else sturmianUpperSeq α (xs k))
      atTop (𝓝 (sturmianSeq α x₀)) := by
  rw [tendsto_pi_nhds]
  intro n
  rw [nhds_discrete, tendsto_pure]
  set r : ℝ := Int.fract (x₀ + (n : ℝ) * α) with hr_def
  have hr_nn : 0 ≤ r := Int.fract_nonneg _
  have hr_lt1 : r < 1 := Int.fract_lt_one _
  have hdiff_zero : Tendsto (fun k : ℕ ↦ xs k - x₀) atTop (𝓝 0) := by
    have h := hlim.sub (tendsto_const_nhds (x := x₀))
    rwa [sub_self] at h
  have hfr_eq : ∀ k : ℕ,
      Int.fract (xs k + (n : ℝ) * α) = Int.fract (r + (xs k - x₀)) := fun k ↦ by
    apply fract_eq_of_coe_addCircle_eq
    have hreal : r + (xs k - x₀) = r + (xs k + (n : ℝ) * α - (x₀ + (n : ℝ) * α)) := by ring_nf
    rw [hreal, AddCircle.coe_add (1 : ℝ) r, AddCircle.coe_sub,
      ← AddCircle.coe_fract (x₀ + (n : ℝ) * α), ← hr_def]
    abel
  by_cases hlt_r : r < α
  · have htarget : 0 < min (α - r) (1 - r) := lt_min (by linarith) (by linarith)
    filter_upwards [hdiff_zero.eventually (gt_mem_nhds htarget)] with k hk
    have hpos : 0 < xs k - x₀ := sub_pos.mpr (hgt k)
    have hfr : Int.fract (xs k + (n : ℝ) * α) = r + (xs k - x₀) :=
      (hfr_eq k).trans (Int.fract_eq_iff.mpr
        ⟨by linarith, by linarith [min_le_right (α - r) (1 - r)], ⟨0, by simp⟩⟩)
    have hlt_a : r + (xs k - x₀) < α := by linarith [min_le_left (α - r) (1 - r)]
    have hpos_r : 0 < r + (xs k - x₀) := by linarith
    cases bs k <;>
      simp [sturmianSeq_apply, sturmianUpperSeq_apply, ← hr_def, hfr, hlt_r, hlt_a, hlt_a.le,
        hpos_r]
  · have htarget : 0 < 1 - r := by linarith
    filter_upwards [hdiff_zero.eventually (gt_mem_nhds htarget)] with k hk
    have hpos : 0 < xs k - x₀ := sub_pos.mpr (hgt k)
    have hfr : Int.fract (xs k + (n : ℝ) * α) = r + (xs k - x₀) :=
      (hfr_eq k).trans (Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⟨0, by simp⟩⟩)
    have hge_a : ¬ r + (xs k - x₀) < α := by linarith
    have hgt_a : ¬ r + (xs k - x₀) ≤ α := by linarith
    cases bs k <;>
      simp [sturmianSeq_apply, sturmianUpperSeq_apply, ← hr_def, hfr, hlt_r, hge_a, hgt_a]

private lemma isClosed_range_sturmianCircle_union {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    IsClosed (Set.range (sturmianCircleLower α) ∪ Set.range (sturmianCircleUpper α)) := by
  refine IsCompact.isClosed (isCompact_iff_isSeqCompact.mpr ?_)
  intro y hy
  have hchoose : ∀ k : ℕ, ∃ (x : ℝ) (b : Bool), x ∈ Icc (0 : ℝ) 1 ∧
      y k = if b then sturmianSeq α x else sturmianUpperSeq α x := by
    intro k
    rcases hy k with ⟨t, ht⟩ | ⟨t, ht⟩
    · refine ⟨(AddCircle.equivIco (1 : ℝ) 0 t : ℝ), true, ?_, ht.symm⟩
      have h := (AddCircle.equivIco (1 : ℝ) 0 t).property
      exact ⟨h.1, by linarith [h.2]⟩
    · refine ⟨(AddCircle.equivIco (1 : ℝ) 0 t : ℝ), false, ?_, ht.symm⟩
      have h := (AddCircle.equivIco (1 : ℝ) 0 t).property
      exact ⟨h.1, by linarith [h.2]⟩
  choose xs bs hxs hy_eq using hchoose
  obtain ⟨x₀, _, φ₁, hφ₁_mono, hφ₁_lim⟩ := isCompact_Icc.tendsto_subseq hxs
  have hex_sign : (∃ᶠ k in atTop, xs (φ₁ k) < x₀) ∨
      (∃ᶠ k in atTop, x₀ < xs (φ₁ k)) ∨ (∀ᶠ k in atTop, xs (φ₁ k) = x₀) := by
    by_cases h1 : ∃ᶠ k in atTop, xs (φ₁ k) < x₀
    · exact Or.inl h1
    · by_cases h2 : ∃ᶠ k in atTop, x₀ < xs (φ₁ k)
      · exact Or.inr (Or.inl h2)
      · refine Or.inr (Or.inr ?_)
        rw [Filter.not_frequently] at h1 h2
        filter_upwards [h1, h2] with k hk1 hk2 using le_antisymm (not_lt.mp hk2) (not_lt.mp hk1)
  rcases hex_sign with hlt_freq | hgt_freq | heq_ev
  · obtain ⟨ψ, hψ_mono, hψ_lt⟩ := Filter.extraction_of_frequently_atTop hlt_freq
    refine ⟨sturmianCircleUpper α (x₀ : AddCircle (1 : ℝ)), Or.inr ⟨_, rfl⟩,
      φ₁ ∘ ψ, hφ₁_mono.comp hψ_mono, ?_⟩
    rw [sturmianCircleUpper_coe]
    have hfun : y ∘ (φ₁ ∘ ψ) = fun k ↦
        if bs (φ₁ (ψ k)) then sturmianSeq α (xs (φ₁ (ψ k)))
        else sturmianUpperSeq α (xs (φ₁ (ψ k))) :=
      funext fun k ↦ hy_eq (φ₁ (ψ k))
    rw [hfun]
    exact tendsto_sturmian_left hα (fun k ↦ bs (φ₁ (ψ k)))
      (hφ₁_lim.comp hψ_mono.tendsto_atTop) hψ_lt
  · obtain ⟨ψ, hψ_mono, hψ_gt⟩ := Filter.extraction_of_frequently_atTop hgt_freq
    refine ⟨sturmianCircleLower α (x₀ : AddCircle (1 : ℝ)), Or.inl ⟨_, rfl⟩,
      φ₁ ∘ ψ, hφ₁_mono.comp hψ_mono, ?_⟩
    rw [sturmianCircleLower_coe]
    have hfun : y ∘ (φ₁ ∘ ψ) = fun k ↦
        if bs (φ₁ (ψ k)) then sturmianSeq α (xs (φ₁ (ψ k)))
        else sturmianUpperSeq α (xs (φ₁ (ψ k))) :=
      funext fun k ↦ hy_eq (φ₁ (ψ k))
    rw [hfun]
    exact tendsto_sturmian_right α (fun k ↦ bs (φ₁ (ψ k)))
      (hφ₁_lim.comp hψ_mono.tendsto_atTop) hψ_gt
  · by_cases hb : ∃ᶠ k in atTop, bs (φ₁ k) = true
    · obtain ⟨ψ, hψ_mono, hψ_b⟩ :=
        Filter.extraction_of_frequently_atTop (hb.and_eventually heq_ev)
      refine ⟨sturmianCircleLower α (x₀ : AddCircle (1 : ℝ)), Or.inl ⟨_, rfl⟩,
        φ₁ ∘ ψ, hφ₁_mono.comp hψ_mono, ?_⟩
      rw [sturmianCircleLower_coe]
      refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun k ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [hy_eq (φ₁ (ψ k)), (hψ_b k).1, (hψ_b k).2]
      rfl
    · rw [Filter.not_frequently] at hb
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hb.and heq_ev)
      refine ⟨sturmianCircleUpper α (x₀ : AddCircle (1 : ℝ)), Or.inr ⟨_, rfl⟩,
        fun k ↦ φ₁ (k + N), hφ₁_mono.comp fun a b hab ↦ Nat.add_lt_add_right hab N, ?_⟩
      rw [sturmianCircleUpper_coe]
      refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun k ↦ ?_)
      dsimp only [Function.comp_apply]
      have hk := hN (k + N) (Nat.le_add_left N k)
      have hbf : bs (φ₁ (k + N)) = false := Bool.eq_false_iff.mpr hk.1
      rw [hy_eq (φ₁ (k + N)), hbf, hk.2]
      rfl

/-- For irrational `α ∈ (0, 1)`, the Sturmian subshift equals the union of all lower and upper
mechanical sequences parameterized by `AddCircle (1 : ℝ)`. -/
theorem sturmianSubshift_eq_range_union {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hα_irr : Irrational α) :
    (sturmianSubshift α : Set (ℤ → Bool)) =
      Set.range (sturmianCircleLower α) ∪ Set.range (sturmianCircleUpper α) := by
  apply Subset.antisymm
  · let Y : Subshift Bool ℤ :=
      ⟨Set.range (sturmianCircleLower α) ∪ Set.range (sturmianCircleUpper α),
        isClosed_range_sturmianCircle_union hα, fun g z hz ↦ by
          rcases hz with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · exact Or.inl ⟨t + g • (α : AddCircle (1 : ℝ)),
              (sturmianCircleLower_shift α t g).symm⟩
          · exact Or.inr ⟨t + g • (α : AddCircle (1 : ℝ)),
              (sturmianCircleUpper_shift α t g).symm⟩⟩
    have hle : sturmianSubshift α ≤ Y := by
      rw [sturmianSubshift_def, Subshift.hull_le_iff]
      rintro z hz
      rw [mem_singleton_iff.mp hz]
      exact Or.inl ⟨0, by rw [← AddCircle.coe_zero, sturmianCircleLower_coe]⟩
    exact hle
  · rintro z (⟨t, rfl⟩ | ⟨t, rfl⟩)
    · exact sturmianCircleLower_mem_sturmianSubshift hα_irr t
    · exact sturmianCircleUpper_mem_sturmianSubshift hα hα_irr t

/-- By Kronecker's theorem, the asymptotic frequency of `true` in `sturmianCircleLower α t` or
`sturmianCircleUpper α t` is uniquely determined; more directly, distinct phases `t₁ ≠ t₂` in
`AddCircle (1 : ℝ)` produce distinct mechanical sequences! -/
private lemma eq_circle_phase_of_sturmian_eq {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hα_irr : Irrational α) {t₁ t₂ : AddCircle (1 : ℝ)} {b₁ b₂ : Bool}
    (hEq : (if b₁ then sturmianCircleLower α t₁ else sturmianCircleUpper α t₁) =
           (if b₂ then sturmianCircleLower α t₂ else sturmianCircleUpper α t₂)) :
    t₁ = t₂ := by
  by_contra hne
  rcases QuotientAddGroup.mk_surjective t₁ with ⟨x₁, rfl⟩
  rcases QuotientAddGroup.mk_surjective t₂ with ⟨x₂, rfl⟩
  set u₁ : ℝ := Int.fract x₁ with hu₁_def
  set u₂ : ℝ := Int.fract x₂ with hu₂_def
  have hu₁_Ico : u₁ ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg x₁, Int.fract_lt_one x₁⟩
  have hu₂_Ico : u₂ ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg x₂, Int.fract_lt_one x₂⟩
  have hu_ne : u₁ ≠ u₂ := by
    intro hu
    apply hne
    change (x₁ : AddCircle (1 : ℝ)) = (x₂ : AddCircle (1 : ℝ))
    rw [← AddCircle.coe_fract x₁, ← AddCircle.coe_fract x₂, ← hu₁_def, ← hu₂_def, hu]
  set d : ℝ := Int.fract (u₂ - u₁) with hd_def
  have hd_nn : 0 ≤ d := Int.fract_nonneg _
  have hd_lt1 : d < 1 := Int.fract_lt_one _
  have hd_pos : 0 < d := by
    by_contra hd0
    have hd_z : d = 0 := le_antisymm (not_lt.mp hd0) hd_nn
    have hcoe : ((u₂ - u₁ : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [← AddCircle.coe_fract (u₂ - u₁), ← hd_def, hd_z, AddCircle.coe_zero]
    rw [AddCircle.coe_eq_zero_iff] at hcoe
    rcases hcoe with ⟨k, hk⟩
    rw [zsmul_one] at hk
    have hk0 : k = 0 := by
      by_contra hkne
      rcases lt_or_gt_of_ne hkne with hlt | hgt
      · have hle : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        linarith [hu₁_Ico.2, hu₂_Ico.1]
      · have hge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
        linarith [hu₁_Ico.1, hu₂_Ico.2]
    rw [hk0, Int.cast_zero] at hk
    exact hu_ne (by linarith)
  set ε : ℝ := min (min α (1 - α)) (min d (1 - d)) / 2
  have hε_pos : 0 < ε := by
    dsimp [ε]
    have h1 : 0 < min α (1 - α) := lt_min hα.1 (by linarith [hα.2])
    have h2 : 0 < min d (1 - d) := lt_min hd_pos (by linarith)
    linarith [lt_min h1 h2]
  have htarget_Ico : Int.fract (1 - ε - u₁) ∈ Ico (0 : ℝ) 1 :=
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  obtain ⟨⟨n, hn_lo, hn_hi⟩, _⟩ :=
    dense_irrational_nat_fract hα_irr (Int.fract (1 - ε - u₁))
      htarget_Ico (ε / 2) (by linarith)
  set η : ℝ := Int.fract ((n : ℝ) * α) - Int.fract (1 - ε - u₁)
  have hη_nn : 0 ≤ η := by dsimp [η]; linarith
  have hη_lt : η < ε / 2 := by dsimp [η]; linarith
  have hr1_eq : Int.fract (x₁ + (n : ℝ) * α) = 1 - ε + η := by
    have hcoe : ((x₁ + (n : ℝ) * α : ℝ) : AddCircle (1 : ℝ)) =
        ((1 - ε + η : ℝ) : AddCircle (1 : ℝ)) := by
      have hη_coe : (η : AddCircle (1 : ℝ)) =
          (((n : ℝ) * α : ℝ) : AddCircle (1 : ℝ)) -
            (((1 : ℝ) : AddCircle (1 : ℝ)) - (ε : AddCircle (1 : ℝ)) -
              (x₁ : AddCircle (1 : ℝ))) := by
        change ((Int.fract ((n : ℝ) * α) - Int.fract (1 - ε - Int.fract x₁) : ℝ) :
          AddCircle (1 : ℝ)) = _
        rw [AddCircle.coe_sub, AddCircle.coe_fract, AddCircle.coe_fract, AddCircle.coe_sub,
          AddCircle.coe_sub, AddCircle.coe_fract]
      rw [AddCircle.coe_add (1 : ℝ) x₁, AddCircle.coe_add (1 : ℝ) (1 - ε), AddCircle.coe_sub,
        hη_coe]
      abel
    rw [fract_eq_of_coe_addCircle_eq hcoe]
    have hle1 : ε ≤ (1 - α) / 2 := by
      dsimp [ε]; linarith [min_le_left (min α (1 - α)) (min d (1 - d)), min_le_right α (1 - α)]
    exact Int.fract_eq_iff.mpr ⟨by linarith [hα.1], by linarith, ⟨0, by simp⟩⟩
  have hr2_eq : Int.fract (x₂ + (n : ℝ) * α) = d - ε + η := by
    have hcoe : ((x₂ + (n : ℝ) * α : ℝ) : AddCircle (1 : ℝ)) =
        ((d - ε + η : ℝ) : AddCircle (1 : ℝ)) := by
      have hd_coe : (d : AddCircle (1 : ℝ)) =
          (x₂ : AddCircle (1 : ℝ)) - (x₁ : AddCircle (1 : ℝ)) := by
        change ((Int.fract (Int.fract x₂ - Int.fract x₁) : ℝ) : AddCircle (1 : ℝ)) = _
        rw [AddCircle.coe_fract, AddCircle.coe_sub, AddCircle.coe_fract, AddCircle.coe_fract]
      have hη_coe : (η : AddCircle (1 : ℝ)) =
          (((n : ℝ) * α : ℝ) : AddCircle (1 : ℝ)) -
            (((1 : ℝ) : AddCircle (1 : ℝ)) - (ε : AddCircle (1 : ℝ)) -
              (x₁ : AddCircle (1 : ℝ))) := by
        change ((Int.fract ((n : ℝ) * α) - Int.fract (1 - ε - Int.fract x₁) : ℝ) :
          AddCircle (1 : ℝ)) = _
        rw [AddCircle.coe_sub, AddCircle.coe_fract, AddCircle.coe_fract, AddCircle.coe_sub,
          AddCircle.coe_sub, AddCircle.coe_fract]
      rw [AddCircle.coe_add (1 : ℝ) x₂, AddCircle.coe_add (1 : ℝ) (d - ε), AddCircle.coe_sub,
        hd_coe, hη_coe, AddCircle.coe_period, zero_sub]
      abel
    rw [fract_eq_of_coe_addCircle_eq hcoe]
    have hle_d : ε ≤ d / 2 := by
      dsimp [ε]; linarith [min_le_right (min α (1 - α)) (min d (1 - d)), min_le_left d (1 - d)]
    have hle_1d : ε ≤ (1 - d) / 2 := by
      dsimp [ε]; linarith [min_le_right (min α (1 - α)) (min d (1 - d)), min_le_right d (1 - d)]
    exact Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⟨0, by simp⟩⟩
  have hval := congrFun hEq n
  change (if b₁ then sturmianCircleLower α (x₁ : AddCircle (1 : ℝ))
      else sturmianCircleUpper α (x₁ : AddCircle (1 : ℝ))) n =
    (if b₂ then sturmianCircleLower α (x₂ : AddCircle (1 : ℝ))
      else sturmianCircleUpper α (x₂ : AddCircle (1 : ℝ))) n at hval
  rw [sturmianCircleLower_coe, sturmianCircleUpper_coe,
    sturmianCircleLower_coe, sturmianCircleUpper_coe] at hval
  have h1_false : (if b₁ then sturmianSeq α x₁ else sturmianUpperSeq α x₁) n = false := by
    have hle_1a : ε ≤ (1 - α) / 2 := by
      dsimp [ε]; linarith [min_le_left (min α (1 - α)) (min d (1 - d)), min_le_right α (1 - α)]
    have hgt_a : α < 1 - ε + η := by linarith
    cases b₁ <;> simp [sturmianSeq_apply, sturmianUpperSeq_apply, hr1_eq,
      not_lt.mpr hgt_a.le, not_le.mpr hgt_a]
  by_cases hd_le : d ≤ α
  · have hle_d : ε ≤ d / 2 := by
      dsimp [ε]; linarith [min_le_right (min α (1 - α)) (min d (1 - d)), min_le_left d (1 - d)]
    have hpos_r2 : 0 < d - ε + η := by linarith
    have hlt_r2 : d - ε + η < α := by linarith
    have h2_true : (if b₂ then sturmianSeq α x₂ else sturmianUpperSeq α x₂) n = true := by
      cases b₂ <;> simp [sturmianSeq_apply, sturmianUpperSeq_apply, hr2_eq,
        hpos_r2, hlt_r2, hlt_r2.le]
    rw [h1_false, h2_true] at hval
    cases hval
  · push Not at hd_le
    set ε' : ℝ := min (min α (1 - α)) (min (d - α) (1 - d)) / 2
    have hε'_pos : 0 < ε' := by
      dsimp [ε']
      have h1 : 0 < min α (1 - α) := lt_min hα.1 (by linarith [hα.2])
      have h2 : 0 < min (d - α) (1 - d) := lt_min (by linarith) (by linarith)
      linarith [lt_min h1 h2]
    have ht_Ico : Int.fract (ε' - u₁) ∈ Ico (0 : ℝ) 1 :=
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    obtain ⟨⟨m, hm_lo, hm_hi⟩, _⟩ :=
      dense_irrational_nat_fract hα_irr (Int.fract (ε' - u₁)) ht_Ico (ε' / 2) (by linarith)
    set η' : ℝ := Int.fract ((m : ℝ) * α) - Int.fract (ε' - u₁)
    have hη'_nn : 0 ≤ η' := by dsimp [η']; linarith
    have hη'_lt : η' < ε' / 2 := by dsimp [η']; linarith
    have hm1_eq : Int.fract (x₁ + (m : ℝ) * α) = ε' + η' := by
      have hcoe : ((x₁ + (m : ℝ) * α : ℝ) : AddCircle (1 : ℝ)) =
          ((ε' + η' : ℝ) : AddCircle (1 : ℝ)) := by
        have hη'_coe : (η' : AddCircle (1 : ℝ)) =
            (((m : ℝ) * α : ℝ) : AddCircle (1 : ℝ)) -
              ((ε' : AddCircle (1 : ℝ)) - (x₁ : AddCircle (1 : ℝ))) := by
          change ((Int.fract ((m : ℝ) * α) - Int.fract (ε' - Int.fract x₁) : ℝ) :
            AddCircle (1 : ℝ)) = _
          rw [AddCircle.coe_sub, AddCircle.coe_fract, AddCircle.coe_fract, AddCircle.coe_sub,
            AddCircle.coe_fract]
        rw [AddCircle.coe_add (1 : ℝ) x₁, AddCircle.coe_add (1 : ℝ) ε', hη'_coe]
        abel
      rw [fract_eq_of_coe_addCircle_eq hcoe]
      have hle_a : ε' ≤ α / 2 := by
        dsimp [ε']
        linarith [min_le_left (min α (1 - α)) (min (d - α) (1 - d)), min_le_left α (1 - α)]
      exact Int.fract_eq_iff.mpr ⟨by linarith, by linarith [hα.2], ⟨0, by simp⟩⟩
    have hm2_eq : Int.fract (x₂ + (m : ℝ) * α) = d + ε' + η' := by
      have hcoe : ((x₂ + (m : ℝ) * α : ℝ) : AddCircle (1 : ℝ)) =
          ((d + ε' + η' : ℝ) : AddCircle (1 : ℝ)) := by
        have hd_coe : (d : AddCircle (1 : ℝ)) =
            (x₂ : AddCircle (1 : ℝ)) - (x₁ : AddCircle (1 : ℝ)) := by
          change ((Int.fract (Int.fract x₂ - Int.fract x₁) : ℝ) : AddCircle (1 : ℝ)) = _
          rw [AddCircle.coe_fract, AddCircle.coe_sub, AddCircle.coe_fract, AddCircle.coe_fract]
        have hη'_coe : (η' : AddCircle (1 : ℝ)) =
            (((m : ℝ) * α : ℝ) : AddCircle (1 : ℝ)) -
              ((ε' : AddCircle (1 : ℝ)) - (x₁ : AddCircle (1 : ℝ))) := by
          change ((Int.fract ((m : ℝ) * α) - Int.fract (ε' - Int.fract x₁) : ℝ) :
            AddCircle (1 : ℝ)) = _
          rw [AddCircle.coe_sub, AddCircle.coe_fract, AddCircle.coe_fract, AddCircle.coe_sub,
            AddCircle.coe_fract]
        rw [AddCircle.coe_add (1 : ℝ) x₂, AddCircle.coe_add (1 : ℝ) (d + ε'),
          AddCircle.coe_add (1 : ℝ) d, hd_coe, hη'_coe]
        abel
      rw [fract_eq_of_coe_addCircle_eq hcoe]
      have hle_1d : ε' ≤ (1 - d) / 2 := by
        dsimp [ε']
        linarith [min_le_right (min α (1 - α)) (min (d - α) (1 - d)),
          min_le_right (d - α) (1 - d)]
      exact Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⟨0, by simp⟩⟩
    have hval_m := congrFun hEq m
    change (if b₁ then sturmianCircleLower α (x₁ : AddCircle (1 : ℝ))
        else sturmianCircleUpper α (x₁ : AddCircle (1 : ℝ))) m =
      (if b₂ then sturmianCircleLower α (x₂ : AddCircle (1 : ℝ))
        else sturmianCircleUpper α (x₂ : AddCircle (1 : ℝ))) m at hval_m
    rw [sturmianCircleLower_coe, sturmianCircleUpper_coe,
      sturmianCircleLower_coe, sturmianCircleUpper_coe] at hval_m
    have hle_a : ε' ≤ α / 2 := by
      dsimp [ε']
      linarith [min_le_left (min α (1 - α)) (min (d - α) (1 - d)), min_le_left α (1 - α)]
    have hm1_pos : 0 < ε' + η' := by linarith
    have hm1_lt : ε' + η' < α := by linarith
    have hm1_true : (if b₁ then sturmianSeq α x₁ else sturmianUpperSeq α x₁) m = true := by
      cases b₁ <;> simp [sturmianSeq_apply, sturmianUpperSeq_apply, hm1_eq,
        hm1_pos, hm1_lt, hm1_lt.le]
    have hm2_gt : α < d + ε' + η' := by linarith
    have hm2_false :
        (if b₂ then sturmianSeq α x₂ else sturmianUpperSeq α x₂) m = false := by
      cases b₂ <;> simp [sturmianSeq_apply, sturmianUpperSeq_apply, hm2_eq,
        not_lt.mpr hm2_gt.le, not_le.mpr hm2_gt]
    rw [hm1_true, hm2_false] at hval_m
    cases hval_m

private lemma exists_phase_sturmianSubshift {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hα_irr : Irrational α) (z : sturmianSubshift α) :
    ∃ t : AddCircle (1 : ℝ),
      z.val = sturmianCircleLower α t ∨ z.val = sturmianCircleUpper α t := by
  have hz : z.val ∈ Set.range (sturmianCircleLower α) ∪ Set.range (sturmianCircleUpper α) :=
    (sturmianSubshift_eq_range_union hα hα_irr) ▸ z.property
  rcases hz with ⟨t, ht⟩ | ⟨t, ht⟩
  · exact ⟨t, Or.inl ht.symm⟩
  · exact ⟨t, Or.inr ht.symm⟩

/-- The canonical circle phase factor map `ρ : sturmianSubshift α → AddCircle (1 : ℝ)` for
irrational `α ∈ (0, 1)`, sending both `sturmianCircleLower α t` and `sturmianCircleUpper α t`
to their common phase `t` (totalized to `0` outside the irrational `(0, 1)` regime). -/
noncomputable def sturmianPhaseMap (α : ℝ) (z : sturmianSubshift α) : AddCircle (1 : ℝ) := by
  classical
  exact if h : α ∈ Ioo (0 : ℝ) 1 ∧ Irrational α then
    (exists_phase_sturmianSubshift h.1 h.2 z).choose
  else 0

/-- Every point of `Dynamics.sturmianSubshift α` (for irrational `α ∈ (0, 1)`) equals either the
lower or the upper mechanical sequence at its phase `sturmianPhaseMap α z`. -/
theorem sturmianPhaseMap_spec {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hα_irr : Irrational α)
    (z : sturmianSubshift α) :
    z.val = sturmianCircleLower α (sturmianPhaseMap α z) ∨
      z.val = sturmianCircleUpper α (sturmianPhaseMap α z) := by
  classical
  have h : α ∈ Ioo (0 : ℝ) 1 ∧ Irrational α := ⟨hα, hα_irr⟩
  have hdef : sturmianPhaseMap α z = (exists_phase_sturmianSubshift h.1 h.2 z).choose := by
    simp [sturmianPhaseMap, h]
  rw [hdef]
  exact (exists_phase_sturmianSubshift h.1 h.2 z).choose_spec

@[simp]
theorem sturmianPhaseMap_lower {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hα_irr : Irrational α)
    (t : AddCircle (1 : ℝ)) :
    sturmianPhaseMap α ⟨sturmianCircleLower α t,
      sturmianCircleLower_mem_sturmianSubshift hα_irr t⟩ = t := by
  rcases sturmianPhaseMap_spec hα hα_irr ⟨sturmianCircleLower α t,
      sturmianCircleLower_mem_sturmianSubshift hα_irr t⟩ with h | h
  · exact (eq_circle_phase_of_sturmian_eq hα hα_irr (b₁ := true) (b₂ := true) h).symm
  · exact (eq_circle_phase_of_sturmian_eq hα hα_irr (b₁ := true) (b₂ := false) h).symm

@[simp]
theorem sturmianPhaseMap_upper {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hα_irr : Irrational α)
    (t : AddCircle (1 : ℝ)) :
    sturmianPhaseMap α ⟨sturmianCircleUpper α t,
      sturmianCircleUpper_mem_sturmianSubshift hα hα_irr t⟩ = t := by
  rcases sturmianPhaseMap_spec hα hα_irr ⟨sturmianCircleUpper α t,
      sturmianCircleUpper_mem_sturmianSubshift hα hα_irr t⟩ with h | h
  · exact (eq_circle_phase_of_sturmian_eq hα hα_irr (b₁ := false) (b₂ := true) h).symm
  · exact (eq_circle_phase_of_sturmian_eq hα hα_irr (b₁ := false) (b₂ := false) h).symm

/-- `Dynamics.sturmianPhaseMap α` is surjective for irrational `α ∈ (0, 1)`. -/
theorem surjective_sturmianPhaseMap {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hα_irr : Irrational α) :
    Surjective (sturmianPhaseMap α) := fun t ↦
  ⟨⟨sturmianCircleLower α t, sturmianCircleLower_mem_sturmianSubshift hα_irr t⟩,
    sturmianPhaseMap_lower hα hα_irr t⟩

/-- `Dynamics.sturmianPhaseMap α` intertwines the unit left shift on `sturmianSubshift α` with
rotation `((α : AddCircle 1) + ·)` on `AddCircle (1 : ℝ)`. -/
theorem semiconj_sturmianPhaseMap {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hα_irr : Irrational α) :
    Semiconj (sturmianPhaseMap α) ((sturmianSubshift α).restrictShift (1 : ℤ))
      ((α : AddCircle (1 : ℝ)) + ·) := by
  intro z
  set t := sturmianPhaseMap α z
  rcases sturmianPhaseMap_spec hα hα_irr z with hz | hz
  · have hshift : ((sturmianSubshift α).restrictShift (1 : ℤ) z) =
        ⟨sturmianCircleLower α (t + (1 : ℤ) • (α : AddCircle (1 : ℝ))),
          sturmianCircleLower_mem_sturmianSubshift hα_irr _⟩ := by
      apply Subtype.ext
      change shift 1 z.val = _
      rw [hz, sturmianCircleLower_shift]
    rw [hshift, sturmianPhaseMap_lower hα hα_irr, one_zsmul, add_comm]
  · have hshift : ((sturmianSubshift α).restrictShift (1 : ℤ) z) =
        ⟨sturmianCircleUpper α (t + (1 : ℤ) • (α : AddCircle (1 : ℝ))),
          sturmianCircleUpper_mem_sturmianSubshift hα hα_irr _⟩ := by
      apply Subtype.ext
      change shift 1 z.val = _
      rw [hz, sturmianCircleUpper_shift]
    rw [hshift, sturmianPhaseMap_upper hα hα_irr, one_zsmul, add_comm]

/-- `Dynamics.sturmianPhaseMap α` is continuous for irrational `α ∈ (0, 1)`. -/
theorem continuous_sturmianPhaseMap {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hα_irr : Irrational α) :
    Continuous (sturmianPhaseMap α) := by
  rw [continuous_iff_seqContinuous]
  intro zs z₀ hzs
  by_contra hnot
  have hnot_ev : ∃ U ∈ 𝓝 (sturmianPhaseMap α z₀),
      ∃ᶠ k in atTop, sturmianPhaseMap α (zs k) ∉ U := by
    rw [Filter.Tendsto, Filter.not_le] at hnot
    rcases hnot with ⟨U, hU, hnot_mem⟩
    rw [Filter.mem_map] at hnot_mem
    exact ⟨U, hU, Filter.not_eventually.mp hnot_mem⟩
  rcases hnot_ev with ⟨U, hU, hfreq⟩
  obtain ⟨ψ, hψ_mono, hψ_not⟩ := Filter.extraction_of_frequently_atTop hfreq
  let xs : ℕ → ℝ := fun k ↦
    (AddCircle.equivIco (1 : ℝ) 0 (sturmianPhaseMap α (zs (ψ k))) : ℝ)
  have hxs_mem : ∀ k : ℕ, xs k ∈ Icc (0 : ℝ) 1 := fun k ↦ by
    have h := (AddCircle.equivIco (1 : ℝ) 0 (sturmianPhaseMap α (zs (ψ k)))).property
    exact ⟨h.1, by linarith [h.2]⟩
  obtain ⟨x_lim, _, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq hxs_mem
  have hcoe_lim : Tendsto (fun k : ℕ ↦ sturmianPhaseMap α (zs (ψ (φ k))))
      atTop (𝓝 (x_lim : AddCircle (1 : ℝ))) := by
    have hEq : (fun k : ℕ ↦ sturmianPhaseMap α (zs (ψ (φ k)))) =
        (fun x : ℝ ↦ (x : AddCircle (1 : ℝ))) ∘ (xs ∘ φ) :=
      funext fun k ↦ AddCircle.coe_equivIco.symm
    rw [hEq]
    exact (QuotientAddGroup.continuous_mk.tendsto x_lim).comp hφ_lim
  have hchoose_b : ∀ k : ℕ, ∃ b : Bool,
      (zs (ψ (φ k))).val =
        if b then sturmianSeq α (xs (φ k)) else sturmianUpperSeq α (xs (φ k)) := by
    intro k
    rcases sturmianPhaseMap_spec hα hα_irr (zs (ψ (φ k))) with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  choose bs hbs using hchoose_b
  have hz_seq : Tendsto (fun k : ℕ ↦ (zs (ψ (φ k))).val) atTop (𝓝 z₀.val) :=
    (continuous_subtypeVal.tendsto z₀).comp
      (hzs.comp (hψ_mono.comp hφ_mono).tendsto_atTop)
  have hfun : (fun k : ℕ ↦ (zs (ψ (φ k))).val) = fun k ↦
      if bs k then sturmianSeq α (xs (φ k)) else sturmianUpperSeq α (xs (φ k)) :=
    funext hbs
  rw [hfun] at hz_seq
  have hex_sign : (∃ᶠ k in atTop, xs (φ k) < x_lim) ∨
      (∃ᶠ k in atTop, x_lim < xs (φ k)) ∨ (∀ᶠ k in atTop, xs (φ k) = x_lim) := by
    by_cases h1 : ∃ᶠ k in atTop, xs (φ k) < x_lim
    · exact Or.inl h1
    · by_cases h2 : ∃ᶠ k in atTop, x_lim < xs (φ k)
      · exact Or.inr (Or.inl h2)
      · refine Or.inr (Or.inr ?_)
        rw [Filter.not_frequently] at h1 h2
        filter_upwards [h1, h2] with k hk1 hk2 using le_antisymm (not_lt.mp hk2) (not_lt.mp hk1)
  have hz₀_phase : sturmianPhaseMap α z₀ = (x_lim : AddCircle (1 : ℝ)) := by
    rcases hex_sign with hlt_f | hgt_f | heq_ev
    · obtain ⟨ξ, hξ_mono, hξ_lt⟩ := Filter.extraction_of_frequently_atTop hlt_f
      have h1 := tendsto_sturmian_left hα (bs ∘ ξ) (hφ_lim.comp hξ_mono.tendsto_atTop) hξ_lt
      have h2 := hz_seq.comp hξ_mono.tendsto_atTop
      have hz₀_eq : z₀.val = sturmianCircleUpper α (x_lim : AddCircle (1 : ℝ)) :=
        (tendsto_nhds_unique h2 h1).trans (sturmianCircleUpper_coe α x_lim).symm
      have hz₀_sub : z₀ = ⟨sturmianCircleUpper α (x_lim : AddCircle (1 : ℝ)),
          sturmianCircleUpper_mem_sturmianSubshift hα hα_irr _⟩ := Subtype.ext hz₀_eq
      rw [hz₀_sub, sturmianPhaseMap_upper hα hα_irr]
    · obtain ⟨ξ, hξ_mono, hξ_gt⟩ := Filter.extraction_of_frequently_atTop hgt_f
      have h1 := tendsto_sturmian_right α (bs ∘ ξ) (hφ_lim.comp hξ_mono.tendsto_atTop) hξ_gt
      have h2 := hz_seq.comp hξ_mono.tendsto_atTop
      have hz₀_eq : z₀.val = sturmianCircleLower α (x_lim : AddCircle (1 : ℝ)) :=
        (tendsto_nhds_unique h2 h1).trans (sturmianCircleLower_coe α x_lim).symm
      have hz₀_sub : z₀ = ⟨sturmianCircleLower α (x_lim : AddCircle (1 : ℝ)),
          sturmianCircleLower_mem_sturmianSubshift hα_irr _⟩ := Subtype.ext hz₀_eq
      rw [hz₀_sub, sturmianPhaseMap_lower hα hα_irr]
    · by_cases hb : ∃ᶠ k in atTop, bs k = true
      · obtain ⟨ξ, hξ_mono, hξ_b⟩ :=
          Filter.extraction_of_frequently_atTop (hb.and_eventually heq_ev)
        have h1 : Tendsto (fun k ↦ if bs (ξ k) then sturmianSeq α (xs (φ (ξ k)))
            else sturmianUpperSeq α (xs (φ (ξ k)))) atTop (𝓝 (sturmianSeq α x_lim)) :=
          tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun k ↦ by
            change _ = if bs (ξ k) then sturmianSeq α (xs (φ (ξ k)))
              else sturmianUpperSeq α (xs (φ (ξ k)))
            rw [(hξ_b k).1, (hξ_b k).2]
            rfl)
        have hz₀_eq : z₀.val = sturmianCircleLower α (x_lim : AddCircle (1 : ℝ)) :=
          (tendsto_nhds_unique (hz_seq.comp hξ_mono.tendsto_atTop) h1).trans
            (sturmianCircleLower_coe α x_lim).symm
        have hz₀_sub : z₀ = ⟨sturmianCircleLower α (x_lim : AddCircle (1 : ℝ)),
            sturmianCircleLower_mem_sturmianSubshift hα_irr _⟩ := Subtype.ext hz₀_eq
        rw [hz₀_sub, sturmianPhaseMap_lower hα hα_irr]
      · rw [Filter.not_frequently] at hb
        have h1 : Tendsto (fun k ↦ if bs k then sturmianSeq α (xs (φ k))
            else sturmianUpperSeq α (xs (φ k))) atTop (𝓝 (sturmianUpperSeq α x_lim)) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hb, heq_ev] with k hk1 hk2
          rw [Bool.eq_false_iff.mpr hk1, hk2]
          rfl
        have hz₀_eq : z₀.val = sturmianCircleUpper α (x_lim : AddCircle (1 : ℝ)) :=
          (tendsto_nhds_unique hz_seq h1).trans (sturmianCircleUpper_coe α x_lim).symm
        have hz₀_sub : z₀ = ⟨sturmianCircleUpper α (x_lim : AddCircle (1 : ℝ)),
            sturmianCircleUpper_mem_sturmianSubshift hα hα_irr _⟩ := Subtype.ext hz₀_eq
        rw [hz₀_sub, sturmianPhaseMap_upper hα hα_irr]
  rw [← hz₀_phase] at hcoe_lim
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hcoe_lim.eventually hU)
  exact hψ_not (φ K) (hK K le_rfl)

/-- Outside the `ℤ`-orbit of `α` on `AddCircle (1 : ℝ)`, every fiber of
`sturmianPhaseMap α` is a singleton. -/
theorem subsingleton_preimage_sturmianPhaseMap_of_not_mem_zmultiples
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hα_irr : Irrational α)
    {t : AddCircle (1 : ℝ)} (ht : t ∉ AddSubgroup.zmultiples (α : AddCircle (1 : ℝ))) :
    (sturmianPhaseMap α ⁻¹' {t}).Subsingleton := by
  intro z₁ hz₁ z₂ hz₂
  rw [mem_preimage, mem_singleton_iff] at hz₁ hz₂
  have hlu := sturmianCircleLower_eq_upper_of_not_mem_zmultiples ht
  have h1 : z₁.val = sturmianCircleLower α t := by
    rcases sturmianPhaseMap_spec hα hα_irr z₁ with h | h
    · rwa [hz₁] at h
    · rwa [hz₁, ← hlu] at h
  have h2 : z₂.val = sturmianCircleLower α t := by
    rcases sturmianPhaseMap_spec hα hα_irr z₂ with h | h
    · rwa [hz₂] at h
    · rwa [hz₂, ← hlu] at h
  exact Subtype.ext (h1.trans h2.symm)

/-- Over `0 : AddCircle (1 : ℝ)`, the fiber of `sturmianPhaseMap α` consists of the two distinct
points `sturmianCircleLower α 0` and `sturmianCircleUpper α 0` (so its cardinality is `2`). -/
theorem preimage_sturmianPhaseMap_zero_eq_pair {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hα_irr : Irrational α) :
    let z_pos : sturmianSubshift α :=
      ⟨sturmianCircleLower α 0, sturmianCircleLower_mem_sturmianSubshift hα_irr 0⟩
    let z_neg : sturmianSubshift α :=
      ⟨sturmianCircleUpper α 0, sturmianCircleUpper_mem_sturmianSubshift hα hα_irr 0⟩
    z_pos ≠ z_neg ∧ sturmianPhaseMap α ⁻¹' {0} = {z_pos, z_neg} := by
  intro z_pos z_neg
  refine ⟨?_, ?_⟩
  · intro hEq
    have h0 := congrFun (congrArg Subtype.val hEq) 0
    change sturmianCircleLower α ((0 : ℝ) : AddCircle (1 : ℝ)) 0 =
      sturmianCircleUpper α ((0 : ℝ) : AddCircle (1 : ℝ)) 0 at h0
    rw [sturmianCircleLower_coe, sturmianCircleUpper_coe] at h0
    simp [sturmianSeq_apply, sturmianUpperSeq_apply, hα.1] at h0
  · ext z
    simp only [mem_preimage, mem_singleton_iff, mem_insert_iff]
    constructor
    · intro hz
      rcases sturmianPhaseMap_spec hα hα_irr z with h | h
      · rw [hz] at h
        exact Or.inl (Subtype.ext h)
      · rw [hz] at h
        exact Or.inr (Subtype.ext h)
    · rintro (rfl | rfl)
      · exact sturmianPhaseMap_lower hα hα_irr 0
      · exact sturmianPhaseMap_upper hα hα_irr 0

/-- The fiber of `Dynamics.sturmianPhaseMap α` over `0` has cardinality `2`. -/
theorem preimage_sturmianPhaseMap_zero_ncard {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hα_irr : Irrational α) :
    (sturmianPhaseMap α ⁻¹' {(0 : AddCircle (1 : ℝ))}).ncard = 2 := by
  obtain ⟨hne, hpair⟩ := preimage_sturmianPhaseMap_zero_eq_pair hα hα_irr
  rw [hpair, Set.ncard_pair hne]

end HullAndPhaseMap

/-! ### 3. Minimality, Aperiodicity, and Infiniteness -/

section DynamicalProperties

/-- For irrational `α ∈ (0, 1)`, `Dynamics.sturmianSubshift α` is minimal. -/
theorem isMinimalSubset_sturmianSubshift {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hα_irr : Irrational α) :
    IsMinimalSubset ((sturmianSubshift α).restrictShift (1 : ℤ)) Set.univ := by
  rw [Subshift.isMinimalSubset_restrictShift_iff_forall_subshift]
  refine ⟨⟨sturmianSeq α 0, sturmianSeq_zero_mem_sturmianSubshift α⟩,
    fun Y hY_ne hY_le ↦ ?_⟩
  rcases hY_ne with ⟨y, hyY⟩
  set zy : sturmianSubshift α := ⟨y, hY_le hyY⟩
  have hhull : sturmianSubshift α ≤ Y := by
    rw [sturmianSubshift_def, Subshift.hull_le_iff]
    rintro _ rfl
    change sturmianSeq α 0 ∈ Y.carrier
    rw [← Y.isClosed.closure_eq, mem_closure_iff]
    intro U hU hz0U
    let x_y : ℝ := (AddCircle.equivIco (1 : ℝ) 0 (sturmianPhaseMap α zy) : ℝ)
    have hxy_coe : (x_y : AddCircle (1 : ℝ)) = sturmianPhaseMap α zy := AddCircle.coe_equivIco
    have hseq : ∃ ks : ℕ → ℤ,
        Tendsto (fun j : ℕ ↦ Int.fract (x_y + (ks j : ℝ) * α)) atTop (𝓝 0) ∧
        ∀ j : ℕ, 0 < Int.fract (x_y + (ks j : ℝ) * α) := by
      have hex : ∀ j : ℕ, ∃ k : ℤ,
          0 < Int.fract (x_y + (k : ℝ) * α) ∧
            Int.fract (x_y + (k : ℝ) * α) < 1 / ((j : ℝ) + 2) := by
        intro j
        set δ : ℝ := 1 / (2 * ((j : ℝ) + 2))
        have hδ_pos : 0 < δ := by positivity
        have ht_Ico : Int.fract (δ - x_y) ∈ Ico (0 : ℝ) 1 :=
          ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
        obtain ⟨⟨k, hk1, hk2⟩, _⟩ := dense_irrational_nat_fract hα_irr _ ht_Ico δ hδ_pos
        set η : ℝ := Int.fract ((k : ℝ) * α) - Int.fract (δ - x_y)
        have hη_nn : 0 ≤ η := by dsimp [η]; linarith
        have hη_lt : η < δ := by dsimp [η]; linarith
        have h2δ : 2 * δ = 1 / ((j : ℝ) + 2) := by
          dsimp [δ]
          have hne : ((j : ℝ) + 2) ≠ 0 := by positivity
          field_simp [hne]
        have hfr : Int.fract (x_y + (k : ℝ) * α) = δ + η := by
          have hcoe : ((x_y + (k : ℝ) * α : ℝ) : AddCircle (1 : ℝ)) =
              ((δ + η : ℝ) : AddCircle (1 : ℝ)) := by
            have hη_coe : (η : AddCircle (1 : ℝ)) =
                (((k : ℝ) * α : ℝ) : AddCircle (1 : ℝ)) -
                  ((δ : AddCircle (1 : ℝ)) - (x_y : AddCircle (1 : ℝ))) := by
              change ((Int.fract ((k : ℝ) * α) - Int.fract (δ - x_y) : ℝ) :
                AddCircle (1 : ℝ)) = _
              rw [AddCircle.coe_sub, AddCircle.coe_fract, AddCircle.coe_fract, AddCircle.coe_sub]
            rw [AddCircle.coe_add (1 : ℝ) x_y, AddCircle.coe_add (1 : ℝ) δ, hη_coe]
            abel
          rw [fract_eq_of_coe_addCircle_eq hcoe]
          have hlt1 : 1 / ((j : ℝ) + 2) < 1 := by
            rw [div_lt_one (by positivity)]; linarith
          exact Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⟨0, by simp⟩⟩
        exact ⟨k, by linarith, by linarith⟩
      choose ks hks using hex
      refine ⟨ks, squeeze_zero (fun j ↦ (hks j).1.le) (fun j ↦ (hks j).2.le) ?_,
        fun j ↦ (hks j).1⟩
      have h1 : Tendsto (fun j : ℕ ↦ (j : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact (tendsto_inv_atTop_zero.comp h1).congr fun j ↦ (one_div ((j : ℝ) + 2)).symm
    obtain ⟨ks, hks_lim, hks_pos⟩ := hseq
    have hshift_eq : ∀ j : ℕ, ∃ b : Bool,
        shift (ks j) y =
          if b then sturmianSeq α (Int.fract (x_y + (ks j : ℝ) * α))
          else sturmianUpperSeq α (Int.fract (x_y + (ks j : ℝ) * α)) := by
      intro j
      have hcoe_j : ((Int.fract (x_y + (ks j : ℝ) * α) : ℝ) : AddCircle (1 : ℝ)) =
          sturmianPhaseMap α zy + (ks j) • (α : AddCircle (1 : ℝ)) := by
        rw [AddCircle.coe_fract, AddCircle.coe_add, hxy_coe, ← zsmul_eq_mul, AddCircle.coe_zsmul]
      rcases sturmianPhaseMap_spec hα hα_irr zy with hy_eq | hy_eq
      · refine ⟨true, ?_⟩
        change shift (ks j) zy.val = sturmianSeq α _
        rw [hy_eq, sturmianCircleLower_shift, ← hcoe_j, sturmianCircleLower_coe]
      · refine ⟨false, ?_⟩
        change shift (ks j) zy.val = sturmianUpperSeq α _
        rw [hy_eq, sturmianCircleUpper_shift, ← hcoe_j, sturmianCircleUpper_coe]
    choose bs hbs using hshift_eq
    have htend : Tendsto (fun j : ℕ ↦ shift (ks j) y) atTop (𝓝 (sturmianSeq α 0)) := by
      rw [funext hbs]
      exact tendsto_sturmian_right α bs hks_lim hks_pos
    obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp (htend.eventually (hU.mem_nhds hz0U))
    exact ⟨shift (ks J) y, hJ J le_rfl, Y.mapsTo (ks J) hyY⟩
  exact le_antisymm hY_le hhull

/-- Every configuration in `Dynamics.sturmianSubshift α` (for irrational `α ∈ (0, 1)`) is
aperiodic. -/
theorem aperiodic_sturmianSubshift {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hα_irr : Irrational α) {z : sturmianSubshift α} {q : ℕ} (hq : 0 < q) :
    ∃ n : ℤ, z.val (n + (q : ℤ)) ≠ z.val n := by
  by_contra hall
  push Not at hall
  have hshift_z : ((sturmianSubshift α).restrictShift (q : ℤ)) z = z := by
    apply Subtype.ext
    funext n
    change z.val ((q : ℤ) + n) = z.val n
    rw [add_comm]
    exact hall n
  have hiter : (((sturmianSubshift α).restrictShift (1 : ℤ))^[q]) z = z := by
    have hq_iter : ∀ k : ℕ,
        (((sturmianSubshift α).restrictShift (1 : ℤ))^[k]) z =
          ((sturmianSubshift α).restrictShift (k : ℤ)) z := fun k ↦ by
      induction k with
      | zero =>
        apply Subtype.ext
        change z.val = shift 0 z.val
        exact (shift_zero z.val).symm
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih]
        apply Subtype.ext
        change shift 1 (shift (k : ℤ) z.val) = shift ((k + 1 : ℕ) : ℤ) z.val
        rw [← shift_add, Nat.cast_add, Nat.cast_one, add_comm]
    rw [hq_iter q, hshift_z]
  have hsemi := (semiconj_sturmianPhaseMap hα hα_irr).iterate_right q z
  rw [hiter] at hsemi
  have hrot : ∀ k : ℕ, (((α : AddCircle (1 : ℝ)) + ·)^[k]) (sturmianPhaseMap α z) =
      sturmianPhaseMap α z + k • (α : AddCircle (1 : ℝ)) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, succ_nsmul,
        add_comm (α : AddCircle (1 : ℝ)), add_assoc]
  rw [hrot q] at hsemi
  have hzero : q • (α : AddCircle (1 : ℝ)) = 0 := by
    have h1 : sturmianPhaseMap α z + 0 =
        sturmianPhaseMap α z + q • (α : AddCircle (1 : ℝ)) := by
      simpa using hsemi
    exact (add_left_cancel h1).symm
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, AddCircle.coe_eq_zero_iff] at hzero
  rcases hzero with ⟨m, hm⟩
  rw [zsmul_one] at hm
  have hrat : α = ((m : ℚ) / (q : ℚ) : ℚ) := by
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    push_cast
    rw [eq_div_iff hq_ne]
    linarith [hm]
  exact hα_irr ⟨(m : ℚ) / (q : ℚ), hrat.symm⟩

/-- Every Sturmian subshift of irrational slope `α ∈ (0, 1)` is infinite. -/
theorem infinite_sturmianSubshift {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hα_irr : Irrational α) :
    Infinite (sturmianSubshift α) := by
  have : Infinite (AddCircle (1 : ℝ)) := by
    refine Infinite.of_injective (fun n : ℕ ↦ n • (α : AddCircle (1 : ℝ))) ?_
    intro n₁ n₂ hEq
    dsimp only at hEq
    by_contra hne
    wlog hlt : n₁ < n₂ generalizing n₁ n₂
    · exact this hEq.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    have hsub : (n₂ - n₁) • (α : AddCircle (1 : ℝ)) = 0 := by
      have h1 : ((n₂ - n₁) + n₁) • (α : AddCircle (1 : ℝ)) =
          n₁ • (α : AddCircle (1 : ℝ)) := by
        rw [Nat.sub_add_cancel hlt.le]
        exact hEq.symm
      rw [add_nsmul] at h1
      exact add_right_cancel (h1.trans (zero_add _).symm)
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul, AddCircle.coe_eq_zero_iff] at hsub
    rcases hsub with ⟨m, hm⟩
    rw [zsmul_one] at hm
    have hpos : (0 : ℝ) < ((n₂ - n₁ : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hlt)
    have hrat : α = ((m : ℚ) / ((n₂ - n₁ : ℕ) : ℚ) : ℚ) := by
      push_cast
      rw [eq_div_iff hpos.ne']
      linarith [hm]
    exact hα_irr ⟨(m : ℚ) / ((n₂ - n₁ : ℕ) : ℚ), hrat.symm⟩
  exact Infinite.of_surjective (sturmianPhaseMap α) (surjective_sturmianPhaseMap hα hα_irr)

end DynamicalProperties

/-! ### 4. `[Nontrivial]` Witnesses -/

section Witnesses

/-- `[Nontrivial]` witness: the Sturmian subshift of slope `√2 - 1 ∈ (0, 1)` is nontrivial,
minimal, and aperiodic. -/
theorem exists_nontrivial_sturmianSubshift_minimal_aperiodic :
    ∃ α ∈ Ioo (0 : ℝ) 1, Irrational α ∧ Nontrivial (sturmianSubshift α) ∧
      IsMinimalSubset ((sturmianSubshift α).restrictShift (1 : ℤ)) Set.univ ∧
      (∀ z : sturmianSubshift α, ∀ q : ℕ, 0 < q →
        ∃ n : ℤ, z.val (n + (q : ℤ)) ≠ z.val n) := by
  set α : ℝ := Real.sqrt 2 - 1
  have hsqrt_gt1 : 1 < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt_lt2 : Real.sqrt 2 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt ((2 : ℝ) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hα : α ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp [α]; linarith, by dsimp [α]; linarith⟩
  have hα_irr : Irrational α := by
    simpa [α] using irrational_sqrt_two.sub_natCast 1
  have : Infinite (sturmianSubshift α) := infinite_sturmianSubshift hα hα_irr
  exact ⟨α, hα, hα_irr, inferInstance, isMinimalSubset_sturmianSubshift hα hα_irr,
    fun z q hq ↦ aperiodic_sturmianSubshift hα hα_irr (z := z) hq⟩

end Witnesses

end Dynamics

