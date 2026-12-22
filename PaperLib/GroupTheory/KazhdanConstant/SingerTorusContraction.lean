module

public import PaperLib.GroupTheory.KazhdanConstant.Basic
public import PaperLib.GroupTheory.KazhdanConstant.UnboundedRankLinear
public import Mathlib.FieldTheory.Finite.GaloisField
public import TauCeti.RepresentationTheory.Symmetric.Specht.Complex

import PaperLib.GroupTheory.KazhdanConstant.MatrixRingGeneration
import PaperLib.GroupTheory.KazhdanConstant.RimHookRatio
import PaperLib.GroupTheory.KazhdanConstant.SpechtCubeEmbedding
import PaperLib.GroupTheory.KazhdanConstant.SymmetricLargeDepth
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Combinatorics.Young.Partitions
import TauCeti.GroupTheory.Perm.Partition
import TauCeti.RepresentationTheory.Continuous.Invariants

/-!
# Singer Torus Invariant Bounds and Intermediate-Depth Specht Contraction

This module constructs the block-diagonal linear subgroup `SL(3r', ZMod 2)^(2^(69r'))` and its
Singer torus `((GF(2^(3r')))ˣ)^(2^(69r'))` inside `Equiv.Perm (Fin (2 ^ (72 * r')))`, proves
exponential moment bounds on short cycles and `2^(-(r'-8)D)` invariant-subspace decay via the
Pascal Murnaghan–Nakayama character bound, and deduces uniform `158`-element Hilbert displacement
across all intermediate-depth Specht modules `2 ^ (24 * r' - 3) < D ≤ 2 ^ (60 * r')`.

## Main declarations

* `Equiv.Perm.exists_conjugates_intermediate_of_subgroup`
* `Equiv.Perm.exists_intermediate_regime_generators_of_field`
* `Equiv.Perm.exists_intermediate_regime_generators`

## References

* Sean Eberhard, Luca Sabatini, *Expanding groups with large diameter*, arXiv:2602.13582 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators InnerProductSpace Matrix

namespace Equiv.Perm

private theorem multiset_filter_finset_sum {ι α : Type*} (s : Finset ι) (f : ι → Multiset α)
    (P : α → Prop) [DecidablePred P] :
    (∑ i ∈ s, f i).filter P = ∑ i ∈ s, (f i).filter P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Multiset.filter_add, ih, Finset.sum_insert ha]

private theorem multiset_sum_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Multiset ℕ) :
    (∑ i ∈ s, f i).sum = ∑ i ∈ s, (f i).sum := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Multiset.sum_add, ih, Finset.sum_insert ha]

private theorem real_exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
    linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have h2 : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
    calc
      (1 / 4 : ℝ) = (1 / 2) * (1 / 2) := by norm_num
      _ ≤ Real.exp (-1 / 2) * Real.exp (-1 / 2) :=
        mul_le_mul h1 h1 (by positivity) (by positivity)
      _ = Real.exp (-1) := by
        rw [← Real.exp_add]
        norm_num
  rw [Real.exp_neg] at h2
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hmul := mul_le_mul_of_nonneg_right h2 hexp_pos.le
  rw [inv_mul_cancel₀ hexp_pos.ne'] at hmul
  linarith

private theorem norm_intCast_complex (z : ℤ) : ‖(z : ℂ)‖ = (z.natAbs : ℝ) := by
  rcases z.natAbs_eq with h | h
  · rw [h, Int.cast_natCast, Complex.norm_natCast, Int.natAbs_natCast]
  · rw [h, Int.cast_neg, Int.cast_natCast, norm_neg, Complex.norm_natCast, Int.natAbs_neg,
      Int.natAbs_natCast]

private theorem multiset_filter_sum_le (ms : Multiset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (ms.filter P).sum ≤ ms.sum := by
  induction ms using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.sum_cons]
    by_cases hP : P a
    · rw [Multiset.filter_cons_of_pos _ hP, Multiset.sum_cons]
      exact Nat.add_le_add_left ih a
    · rw [Multiset.filter_cons_of_neg _ hP]
      exact ih.trans (Nat.le_add_left t.sum a)

private theorem exp_gap_reg1 {r' D : ℕ} (hr' : 100 ≤ r') (hD : 60 * r' + 5 ≤ D) :
    (72 * r' * D + D + 3) + (60 * r' + 2) ≤ 80 * (r' - 8) * D := by
  have h1 : 72 * r' + 3 ≤ 80 * (r' - 8) := by omega
  calc
    (72 * r' * D + D + 3) + (60 * r' + 2) ≤ 72 * r' * D + D + D + D := by omega
    _ = (72 * r' + 3) * D := by ring
    _ ≤ 80 * (r' - 8) * D := Nat.mul_le_mul_right D h1

private theorem nat_le_two_pow (m : ℕ) : m ≤ 2 ^ m := m.lt_two_pow_self.le

private theorem nat_choose_le_pow (m q : ℕ) : m.choose q ≤ m ^ q := by
  have h1 : q.factorial * m.choose q ≤ m ^ q :=
    Nat.descFactorial_eq_factorial_mul_choose m q ▸ Nat.descFactorial_le_pow m q
  exact (Nat.le_mul_of_pos_left _ (Nat.factorial_pos q)).trans h1

private theorem two_pow_mul_half_pow_add (a b : ℕ) :
    (2 : ℝ) ^ a * (1 / 2 : ℝ) ^ (a + b) = (1 / 2 : ℝ) ^ b := by
  rw [pow_add, ← mul_assoc, ← mul_pow, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_pow, one_mul]

/-- Fiberwise depth summation and `80`-conjugate projection contraction across all
intermediate-depth Specht modules `2 ^ (24 * r' - 3) < D ≤ 2 ^ (60 * r')`. -/
theorem exists_conjugates_intermediate_of_subgroup {r' N : ℕ} (hr' : 100 ≤ r')
    (hN_def : N = 2 ^ (72 * r'))
    {Γ H' : Subgroup (Equiv.Perm (Fin N))} (hH'_le_Γ : H' ≤ Γ)
    {S_Γ : Finset Γ} (hSΓ_card : S_Γ.card ≤ 78)
    (hSΓ_kaz : Group.elementaryThreeKazhdanBound 3 33 ≤ Group.kazhdanConstant Γ (S_Γ : Set Γ))
    (hinv_ratio_bound :
      ∀ (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℂ U]
        [FiniteDimensional ℂ U] [Nontrivial U]
        (π : ContRepresentation ℂ (Equiv.Perm (Fin N)) U),
        π.IsUnitary →
        ∀ μ : N.Partition,
        (∀ σ, LinearMap.trace ℂ U (π σ).toLinearMap = (TauCeti.spechtChar μ σ : ℂ)) →
        Module.finrank ℂ U = TauCeti.standardCount (YoungDiagram.ofPartition μ) →
        let D := N -
          max ((YoungDiagram.ofPartition μ).rowLen 0) ((YoungDiagram.ofPartition μ).colLen 0)
        1 ≤ D → D ≤ 2 ^ (60 * r') →
        (Module.finrank ℂ ((π.restrict H'.subtype).invariants) : ℝ) / (Module.finrank ℂ U : ℝ) ≤
          (1 / 2 : ℝ) ^ ((r' - 8) * D)) :
    ∃ T_mid : Finset (Equiv.Perm (Fin N)),
      T_mid.card ≤ 158 ∧
      ∀ (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℂ U]
        [FiniteDimensional ℂ U] [Nontrivial U]
        (π : ContRepresentation ℂ (Equiv.Perm (Fin N)) U),
        π.IsUnitary →
        (∀ W : Submodule ℂ U, (∀ g, ∀ w ∈ W, π g w ∈ W) → W = ⊥ ∨ W = ⊤) →
        ∀ μ : N.Partition,
        (∀ σ, LinearMap.trace ℂ U (π σ).toLinearMap = (TauCeti.spechtChar μ σ : ℂ)) →
        Module.finrank ℂ U = TauCeti.standardCount (YoungDiagram.ofPartition μ) →
        let D := N -
          max ((YoungDiagram.ofPartition μ).rowLen 0) ((YoungDiagram.ofPartition μ).colLen 0)
        2 ^ (24 * r' - 3) < D → D ≤ 2 ^ (60 * r') →
        ∀ u : U, ‖u‖ = 1 →
          ∃ g ∈ T_mid, Group.elementaryThreeKazhdanBound 3 33 / 480 ≤ ‖π g u - u‖ := by
  classical
  let depthOf (μ : N.Partition) : ℕ :=
    N - max ((YoungDiagram.ofPartition μ).rowLen 0) ((YoungDiagram.ofPartition μ).colLen 0)
  let I_reg1 := {μ : N.Partition //
    2 ^ (24 * r' - 3) < depthOf μ ∧ depthOf μ ≤ 2 ^ (60 * r') ∧
    ∃ (U : Type) (_ : NormedAddCommGroup U) (_ : InnerProductSpace ℂ U)
      (_ : FiniteDimensional ℂ U) (_ : Nontrivial U)
      (π : ContRepresentation ℂ (Equiv.Perm (Fin N)) U),
      π.IsUnitary ∧
      (∀ W : Submodule ℂ U, (∀ g, ∀ w ∈ W, π g w ∈ W) → W = ⊥ ∨ W = ⊤) ∧
      (∀ σ, LinearMap.trace ℂ U (π σ).toLinearMap = (TauCeti.spechtChar μ σ : ℂ)) ∧
      Module.finrank ℂ U = TauCeti.standardCount (YoungDiagram.ofPartition μ)}
  let U_fam (i : I_reg1) : Type := Classical.choose i.property.2.2
  let instNACG (i : I_reg1) : NormedAddCommGroup (U_fam i) :=
    Classical.choose (Classical.choose_spec i.property.2.2)
  let instIPS (i : I_reg1) : InnerProductSpace ℂ (U_fam i) :=
    Classical.choose (Classical.choose_spec (Classical.choose_spec i.property.2.2))
  let instFD (i : I_reg1) : FiniteDimensional ℂ (U_fam i) :=
    Classical.choose (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec i.property.2.2)))
  let instNT (i : I_reg1) : Nontrivial (U_fam i) :=
    Classical.choose (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec i.property.2.2))))
  let restSpec (i : I_reg1) :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec i.property.2.2))))
  let π_fam (i : I_reg1) : ContRepresentation ℂ (Equiv.Perm (Fin N)) (U_fam i) :=
    Classical.choose (restSpec i)
  have hπ_fam (i : I_reg1) : (π_fam i).IsUnitary := (Classical.choose_spec (restSpec i)).1
  have hirr_fam (i : I_reg1) :
      ∀ W : Submodule ℂ (U_fam i), (∀ g, ∀ w ∈ W, π_fam i g w ∈ W) → W = ⊥ ∨ W = ⊤ :=
    (Classical.choose_spec (restSpec i)).2.1
  have hchar_fam (i : I_reg1) :
      ∀ σ, LinearMap.trace ℂ (U_fam i) (π_fam i σ).toLinearMap =
        (TauCeti.spechtChar i.val σ : ℂ) :=
    (Classical.choose_spec (restSpec i)).2.2.1
  have hdim_fam (i : I_reg1) :
      Module.finrank ℂ (U_fam i) = TauCeti.standardCount (YoungDiagram.ofPartition i.val) :=
    (Classical.choose_spec (restSpec i)).2.2.2
  have hsum_lt_one :
      (∑ i : I_reg1, 4 * (Module.finrank ℂ (U_fam i) : ℝ) *
        ((Module.finrank ℂ (((π_fam i).restrict H'.subtype).invariants) : ℝ) /
          (Module.finrank ℂ (U_fam i) : ℝ)) ^ 80) < 1 := by
    let term (i : I_reg1) : ℝ :=
      4 * (Module.finrank ℂ (U_fam i) : ℝ) *
        ((Module.finrank ℂ (((π_fam i).restrict H'.subtype).invariants) : ℝ) /
          (Module.finrank ℂ (U_fam i) : ℝ)) ^ 80
    let D_set := Finset.Ioc (2 ^ (24 * r' - 3)) (2 ^ (60 * r'))
    have hmaps : ∀ i ∈ (Finset.univ : Finset I_reg1), depthOf i.val ∈ D_set :=
      fun i _ ↦ Finset.mem_Ioc.mpr ⟨i.property.1, i.property.2.1⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps term]
    have hper_D : ∀ D ∈ D_set,
        (∑ i ∈ Finset.univ.filter (fun i : I_reg1 ↦ depthOf i.val = D), term i) ≤
          (1 / 2 : ℝ) ^ (60 * r' + 2) := by
      intro D hD_mem
      obtain ⟨hD_lo, hD_hi⟩ := Finset.mem_Ioc.mp hD_mem
      have hD1 : 1 ≤ D := Nat.one_le_two_pow.trans hD_lo.le
      have hterm_D : ∀ i ∈ Finset.univ.filter (fun i : I_reg1 ↦ depthOf i.val = D),
          term i ≤ 4 * (2 : ℝ) ^ (72 * r' * D) * (1 / 2 : ℝ) ^ (80 * (r' - 8) * D) := by
        intro i hi
        have hDi : depthOf i.val = D := (Finset.mem_filter.mp hi).2
        have hDi' : N - max ((YoungDiagram.ofPartition i.val).rowLen 0)
            ((YoungDiagram.ofPartition i.val).colLen 0) = D := hDi
        have hrat := hinv_ratio_bound (U_fam i) (π_fam i) (hπ_fam i) i.val (hchar_fam i)
          (hdim_fam i) (hDi'.symm ▸ hD1) (hDi'.symm ▸ hD_hi)
        change (Module.finrank ℂ (((π_fam i).restrict H'.subtype).invariants) : ℝ) /
          (Module.finrank ℂ (U_fam i) : ℝ) ≤ (1 / 2 : ℝ) ^ ((r' - 8) * depthOf i.val) at hrat
        rw [hDi] at hrat
        have hdim_le : Module.finrank ℂ (U_fam i) ≤ 2 ^ (72 * r' * D) := by
          rw [hdim_fam i]
          have hNP : N ^ D = 2 ^ (72 * r' * D) := by rw [hN_def, ← pow_mul]
          have hDN_le : D ≤ N :=
            hD_hi.trans (hN_def ▸ Nat.pow_le_pow_right (by omega) (by omega))
          rw [← hNP]
          rcases le_total ((YoungDiagram.ofPartition i.val).rowLen 0)
              ((YoungDiagram.ofPartition i.val).colLen 0) with hle | hle
          · have hcol_eq : (YoungDiagram.ofPartition i.val).colLen 0 = N - D := by
              have hm := max_eq_right hle
              have hcN : (YoungDiagram.ofPartition i.val).colLen 0 ≤ N := by
                have h := PaperLib.YoungDiagram.mul_rowLen_le_card
                  (YoungDiagram.ofPartition i.val.conjugate) 0
                simpa [YoungDiagram.ofPartition_conjugate, YoungDiagram.rowLen_transpose,
                  YoungDiagram.card_ofPartition i.val.conjugate] using h
              dsimp only [depthOf] at hDi
              omega
            have hrow_c : (YoungDiagram.ofPartition i.val.conjugate).rowLen 0 =
                (YoungDiagram.ofPartition i.val.conjugate).card - D := by
              rw [YoungDiagram.card_ofPartition, YoungDiagram.ofPartition_conjugate,
                YoungDiagram.rowLen_transpose, hcol_eq]
            have hsub_eq : (YoungDiagram.ofPartition i.val.conjugate).card -
                (YoungDiagram.ofPartition i.val.conjugate).rowLen 0 = D := by
              rw [hrow_c, Nat.sub_sub_self (by rwa [YoungDiagram.card_ofPartition])]
            have hsc := PaperLib.YoungDiagram.standardCount_le_pow_sub_rowLen_zero
              (YoungDiagram.ofPartition i.val.conjugate)
            rw [hsub_eq] at hsc
            simpa [YoungDiagram.ofPartition_conjugate, TauCeti.standardCount_transpose,
              YoungDiagram.card_ofPartition] using hsc
          · have hrow_eq : (YoungDiagram.ofPartition i.val).rowLen 0 =
                (YoungDiagram.ofPartition i.val).card - D := by
              have hm := max_eq_left hle
              have hrN : (YoungDiagram.ofPartition i.val).rowLen 0 ≤ N := by
                simpa [YoungDiagram.card_ofPartition i.val] using
                  PaperLib.YoungDiagram.mul_rowLen_le_card (YoungDiagram.ofPartition i.val) 0
              rw [YoungDiagram.card_ofPartition]
              dsimp only [depthOf] at hDi
              omega
            have hsub_eq : (YoungDiagram.ofPartition i.val).card -
                (YoungDiagram.ofPartition i.val).rowLen 0 = D := by
              rw [hrow_eq, Nat.sub_sub_self (by rwa [YoungDiagram.card_ofPartition])]
            have hsc := PaperLib.YoungDiagram.standardCount_le_pow_sub_rowLen_zero
              (YoungDiagram.ofPartition i.val)
            rw [hsub_eq] at hsc
            rwa [YoungDiagram.card_ofPartition] at hsc
        have hpow80 : ((Module.finrank ℂ (((π_fam i).restrict H'.subtype).invariants) : ℝ) /
            (Module.finrank ℂ (U_fam i) : ℝ)) ^ 80 ≤ (1 / 2 : ℝ) ^ (80 * (r' - 8) * D) :=
          (pow_le_pow_left₀ (by positivity) hrat 80).trans_eq
            ((pow_mul (1 / 2 : ℝ) ((r' - 8) * D) 80).symm.trans
              (congrArg ((1 / 2 : ℝ) ^ ·) (by ring)))
        have hdim_cast : (Module.finrank ℂ (U_fam i) : ℝ) ≤ (2 : ℝ) ^ (72 * r' * D) := by
          exact_mod_cast hdim_le
        dsimp only [term]
        exact mul_le_mul (by linarith) hpow80 (by positivity) (by positivity)
      have hcard_fib : (Finset.univ.filter (fun i : I_reg1 ↦ depthOf i.val = D)).card ≤
          2 * 2 ^ D := by
        let S_row := (Finset.univ : Finset N.Partition).filter
          fun μ ↦ (YoungDiagram.ofPartition μ).rowLen 0 = N - D
        let S_col := (Finset.univ : Finset N.Partition).filter
          fun μ ↦ (YoungDiagram.ofPartition μ).colLen 0 = N - D
        have hsub : (Finset.univ.filter (fun i : I_reg1 ↦ depthOf i.val = D)).image Subtype.val ⊆
            S_row ∪ S_col := fun μ hμ ↦ by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hμ
          have hDi : depthOf i.val = D := (Finset.mem_filter.mp hi).2
          have hrN : (YoungDiagram.ofPartition i.val).rowLen 0 ≤ N := by
            simpa [YoungDiagram.card_ofPartition i.val] using
              PaperLib.YoungDiagram.mul_rowLen_le_card (YoungDiagram.ofPartition i.val) 0
          have hcN : (YoungDiagram.ofPartition i.val).colLen 0 ≤ N := by
            have h := PaperLib.YoungDiagram.mul_rowLen_le_card
              (YoungDiagram.ofPartition i.val.conjugate) 0
            simpa [YoungDiagram.ofPartition_conjugate, YoungDiagram.rowLen_transpose,
              YoungDiagram.card_ofPartition i.val.conjugate] using h
          rw [Finset.mem_union]
          rcases le_total ((YoungDiagram.ofPartition i.val).rowLen 0)
              ((YoungDiagram.ofPartition i.val).colLen 0) with hle | hle
          · right
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hm := max_eq_right hle
            dsimp only [depthOf] at hDi
            omega
          · left
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hm := max_eq_left hle
            dsimp only [depthOf] at hDi
            omega
        have hDN_lt : D < N := by
          rw [hN_def]
          exact hD_hi.trans_lt (Nat.pow_lt_pow_right (by omega) (by omega))
        have hS_row_le : S_row.card ≤ 2 ^ D :=
          PaperLib.Nat.Partition.card_partition_rowLen_zero_eq_le hDN_lt.le
        have hS_col_le : S_col.card ≤ 2 ^ D := by
          have hinj : Set.InjOn Nat.Partition.conjugate (S_col : Set N.Partition) :=
            fun a _ b _ hab ↦ by simpa using congrArg Nat.Partition.conjugate hab
          have hmaps_c : ∀ μ ∈ S_col, μ.conjugate ∈ S_row := fun μ hμ ↦ by
            rw [Finset.mem_filter] at hμ ⊢
            refine ⟨Finset.mem_univ _, ?_⟩
            rw [YoungDiagram.ofPartition_conjugate, YoungDiagram.rowLen_transpose, hμ.2]
          exact (Finset.card_le_card_of_injOn _ hmaps_c hinj).trans hS_row_le
        calc
          (Finset.univ.filter (fun i : I_reg1 ↦ depthOf i.val = D)).card =
              ((Finset.univ.filter
                (fun i : I_reg1 ↦ depthOf i.val = D)).image Subtype.val).card :=
            (Finset.card_image_of_injective _ Subtype.val_injective).symm
          _ ≤ (S_row ∪ S_col).card := Finset.card_le_card hsub
          _ ≤ S_row.card + S_col.card := Finset.card_union_le _ _
          _ ≤ 2 * 2 ^ D := by omega
      have hD_big : 60 * r' + 5 ≤ D := by
        have h1 : 60 * r' + 5 ≤ 2 ^ (24 * r' - 3) :=
          calc
            60 * r' + 5 ≤ 64 * r' := by omega
            _ ≤ 2 ^ 6 * 2 ^ r' := Nat.mul_le_mul_left 64 (nat_le_two_pow r')
            _ = 2 ^ (r' + 6) := (pow_add 2 6 r').symm.trans (congrArg (2 ^ ·) (by omega))
            _ ≤ 2 ^ (24 * r' - 3) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hexp_gap := exp_gap_reg1 hr' hD_big
      have hhalf_nn : (0 : ℝ) ≤ 1 / 2 := by norm_num
      have hhalf_le1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
      calc
        (∑ i ∈ Finset.univ.filter (fun i : I_reg1 ↦ depthOf i.val = D), term i) ≤
            ∑ _i ∈ Finset.univ.filter (fun i : I_reg1 ↦ depthOf i.val = D),
              4 * (2 : ℝ) ^ (72 * r' * D) * (1 / 2 : ℝ) ^ (80 * (r' - 8) * D) :=
          Finset.sum_le_sum hterm_D
        _ = ((Finset.univ.filter (fun i : I_reg1 ↦ depthOf i.val = D)).card : ℝ) *
              (4 * (2 : ℝ) ^ (72 * r' * D) * (1 / 2 : ℝ) ^ (80 * (r' - 8) * D)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((2 * 2 ^ D : ℕ) : ℝ) *
              (4 * (2 : ℝ) ^ (72 * r' * D) * (1 / 2 : ℝ) ^ (80 * (r' - 8) * D)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_fib) (by positivity)
        _ = (2 : ℝ) ^ (72 * r' * D + D + 3) * (1 / 2 : ℝ) ^ (80 * (r' - 8) * D) := by
          push_cast
          rw [pow_add, pow_add]
          ring
        _ ≤ (2 : ℝ) ^ (72 * r' * D + D + 3) *
              (1 / 2 : ℝ) ^ ((72 * r' * D + D + 3) + (60 * r' + 2)) :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one hhalf_nn hhalf_le1 hexp_gap) (by positivity)
        _ = (1 / 2 : ℝ) ^ (60 * r' + 2) :=
          two_pow_mul_half_pow_add (72 * r' * D + D + 3) (60 * r' + 2)
    have hD_card : D_set.card ≤ 2 ^ (60 * r') := by
      dsimp only [D_set]
      rw [Nat.card_Ioc]
      exact Nat.sub_le _ _
    calc
      (∑ D ∈ D_set, ∑ i ∈ Finset.univ.filter (fun i : I_reg1 ↦ depthOf i.val = D), term i) ≤
          ∑ _D ∈ D_set, (1 / 2 : ℝ) ^ (60 * r' + 2) := Finset.sum_le_sum hper_D
      _ = (D_set.card : ℝ) * (1 / 2 : ℝ) ^ (60 * r' + 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ (60 * r') * (1 / 2 : ℝ) ^ (60 * r' + 2) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hD_card) (by positivity)
      _ = (1 / 2 : ℝ) ^ 2 := two_pow_mul_half_pow_add (60 * r') 2
      _ < 1 := by norm_num
  obtain ⟨W_conj, hW_card, hW_disp⟩ :=
    ContRepresentation.exists_conjugates_displacement_of_sum_lt_one hH'_le_Γ
      (Group.elementaryThreeKazhdanBound_pos 3 33) hSΓ_kaz (m := 80) (by norm_num)
      π_fam hπ_fam hirr_fam hsum_lt_one
  refine ⟨S_Γ.image Subtype.val ∪ W_conj, ?_, ?_⟩
  · exact (Finset.card_union_le _ _).trans
      ((Nat.add_le_add (Finset.card_image_le.trans hSΓ_card) hW_card).trans (by norm_num))
  · intro U _ _ _ _ π hπ hirr μ hchar hdim D hD_lo hD_hi u hu1
    let i₀ : I_reg1 := ⟨μ, hD_lo, hD_hi,
      ⟨U, inferInstance, inferInstance, inferInstance, inferInstance, π, hπ, hirr, hchar, hdim⟩⟩
    obtain ⟨Φ, hΦ_eqv⟩ := ContRepresentation.exists_linearIsometry_of_irreducible_char_eq
      π hπ hirr (π_fam i₀) (hπ_fam i₀) fun g ↦ (hchar g).trans (hchar_fam i₀ g).symm
    have hΦu1 : ‖Φ u‖ = 1 := by rw [Φ.norm_map, hu1]
    obtain ⟨g, hg_mem, hg_disp⟩ := hW_disp i₀ (Φ u) hΦu1
    refine ⟨g, hg_mem, ?_⟩
    have heq_norm : ‖π_fam i₀ g (Φ u) - Φ u‖ = ‖π g u - u‖ := by
      rw [← hΦ_eqv g u, ← map_sub, Φ.norm_map]
    rw [show (6 * (80 : ℕ) : ℝ) = 480 by norm_num] at hg_disp
    exact hg_disp.trans_eq heq_norm

/-- Uniform `158`-element Hilbert displacement across all intermediate-depth Specht modules
of `Equiv.Perm (Fin (2 ^ (72 * r')))` given a finite field `F` of order `2 ^ (3 * r')`. -/
theorem exists_intermediate_regime_generators_of_field {r' : ℕ} (hr' : 100 ≤ r')
    {F : Type} [Field F] [Algebra (ZMod 2) F] [FiniteDimensional (ZMod 2) F] [Fintype F]
    (hcard_F : Fintype.card F = 2 ^ (3 * r'))
    (hfinrank_F : Module.finrank (ZMod 2) F = 3 * r') :
    ∃ T_mid : Finset (Equiv.Perm (Fin (2 ^ (72 * r')))),
      T_mid.card ≤ 158 ∧
      ∀ (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℂ U]
        [FiniteDimensional ℂ U] [Nontrivial U]
        (π : ContRepresentation ℂ (Equiv.Perm (Fin (2 ^ (72 * r')))) U),
        π.IsUnitary →
        (∀ W : Submodule ℂ U, (∀ g, ∀ w ∈ W, π g w ∈ W) → W = ⊥ ∨ W = ⊤) →
        ∀ μ : (2 ^ (72 * r')).Partition,
        (∀ σ, LinearMap.trace ℂ U (π σ).toLinearMap = (TauCeti.spechtChar μ σ : ℂ)) →
        Module.finrank ℂ U = TauCeti.standardCount (YoungDiagram.ofPartition μ) →
        let D := 2 ^ (72 * r') -
          max ((YoungDiagram.ofPartition μ).rowLen 0) ((YoungDiagram.ofPartition μ).colLen 0)
        2 ^ (24 * r' - 3) < D → D ≤ 2 ^ (60 * r') →
        ∀ u : U, ‖u‖ = 1 →
          ∃ g ∈ T_mid, Group.elementaryThreeKazhdanBound 3 33 / 480 ≤ ‖π g u - u‖ := by
  classical
  set N : ℕ := 2 ^ (72 * r') with hN_def
  let M' : ℕ := 2 ^ (69 * r')
  let V' := Fin 3 × Fin r' → ZMod 2
  let SL' := Matrix.SpecialLinearGroup (Fin 3 × Fin r') (ZMod 2)
  have hcard_V' : Fintype.card V' = 2 ^ (3 * r') := by simp [V', ZMod.card, mul_comm]
  have hcard_MV : Fintype.card (Fin M' × V') = N := by
    rw [Fintype.card_prod, Fintype.card_fin, hcard_V']
    dsimp only [M', N]
    rw [← pow_add]
    congr 1
    omega
  let e_MV : (Fin M' × V') ≃ Fin N := Fintype.equivOfCardEq (by rw [hcard_MV, Fintype.card_fin])
  let φ_MV : Equiv.Perm (Fin M' × V') ≃* Equiv.Perm (Fin N) :=
    { e_MV.permCongr with
      map_mul' σ τ := by
        ext x
        simp [Equiv.Perm.mul_def] }
  let slPermHom : SL' →* Equiv.Perm V' :=
    { toFun A :=
        { toFun v := (A : Matrix (Fin 3 × Fin r') (Fin 3 × Fin r') (ZMod 2)) *ᵥ v
          invFun v := ((A⁻¹ : SL') : Matrix (Fin 3 × Fin r') (Fin 3 × Fin r') (ZMod 2)) *ᵥ v
          left_inv v := by
            dsimp only
            rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
              Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]
          right_inv v := by
            dsimp only
            rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
              Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec] }
      map_one' := by
        ext v i
        change (((1 : SL') : Matrix (Fin 3 × Fin r') (Fin 3 × Fin r') (ZMod 2)) *ᵥ v) i = v i
        rw [Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]
      map_mul' A B := by
        ext v i
        change (((A * B : SL') : Matrix (Fin 3 × Fin r') (Fin 3 × Fin r') (ZMod 2)) *ᵥ v) i =
          ((A : Matrix (Fin 3 × Fin r') (Fin 3 × Fin r') (ZMod 2)) *ᵥ
            ((B : Matrix (Fin 3 × Fin r') (Fin 3 × Fin r') (ZMod 2)) *ᵥ v)) i
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mulVec_mulVec] }
  have hslPerm_inj : Function.Injective slPermHom := fun A B hAB ↦
    Subtype.ext (Matrix.mulVecLin_injective (LinearMap.ext fun v ↦ by
      rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply]
      exact Equiv.congr_fun hAB v))
  let blockSLHom : (Fin M' → SL') →* Equiv.Perm (Fin M' × V') :=
    { toFun A :=
        { toFun p := (p.1, slPermHom (A p.1) p.2)
          invFun p := (p.1, (slPermHom (A p.1)).symm p.2)
          left_inv p := Prod.ext rfl ((slPermHom (A p.1)).symm_apply_apply p.2)
          right_inv p := Prod.ext rfl ((slPermHom (A p.1)).apply_symm_apply p.2) }
      map_one' := Equiv.ext fun ⟨b, v⟩ ↦ Prod.ext rfl (by
        change slPermHom 1 v = v
        rw [map_one]
        rfl)
      map_mul' A B := Equiv.ext fun ⟨b, v⟩ ↦ Prod.ext rfl (by
        change slPermHom (A b * B b) v = slPermHom (A b) (slPermHom (B b) v)
        rw [map_mul]
        rfl) }
  have hblock_inj : Function.Injective blockSLHom := fun A B hAB ↦ funext fun b ↦
    hslPerm_inj (Equiv.ext fun v ↦ congrArg Prod.snd (Equiv.congr_fun hAB (b, v)))
  let emb_Γ : (Fin M' → SL') →* Equiv.Perm (Fin N) := φ_MV.toMonoidHom.comp blockSLHom
  have hemb_Γ_inj : Function.Injective emb_Γ := φ_MV.injective.comp hblock_inj
  let Γ : Subgroup (Equiv.Perm (Fin N)) := emb_Γ.range
  let iso_Γ : (Fin M' → SL') ≃* Γ := MonoidHom.ofInjective hemb_Γ_inj
  have hM'_le : Fintype.card (Fin M') ≤ 2 ^ (r' ^ 2) := by
    rw [Fintype.card_fin]
    exact Nat.pow_le_pow_right (by omega) (by nlinarith)
  obtain ⟨C_mid, hC_mid⟩ :=
    (Matrix.exists_sepMat_subring_closure_eq_top_iff (ι := Fin M') (by omega : 1 ≤ r')).mpr hM'_le
  let gen_mid : Fin 3 → Fin M' → Matrix (Fin r') (Fin r') (ZMod 2) :=
    ![Matrix.shiftMat (Fin M') r', Matrix.unitZeroMat (Fin M') r', Matrix.sepMat C_mid]
  have hgen_mid_set : insert (1 : Fin M' → Matrix (Fin r') (Fin r') (ZMod 2))
      (Set.range gen_mid) =
      {1, Matrix.shiftMat (Fin M') r', Matrix.unitZeroMat (Fin M') r', Matrix.sepMat C_mid} := by
    ext M
    simp only [Set.mem_insert_iff, Set.mem_range, Set.mem_singleton_iff, gen_mid]
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨i, rfl⟩)
      · exact Or.inl rfl
      · fin_cases i
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr ⟨0, rfl⟩
      · exact Or.inr ⟨1, rfl⟩
      · exact Or.inr ⟨2, rfl⟩
  have hgen_mid : Subring.closure
      (insert (1 : Fin M' → Matrix (Fin r') (Fin r') (ZMod 2)) (Set.range gen_mid)) = ⊤ := by
    rwa [hgen_mid_set]
  have _ : Nonempty (Fin M') := ⟨⟨0, Nat.pos_of_ne_zero (by positivity)⟩⟩
  have hkaz_SL := Matrix.SpecialLinearGroup.kazhdanConstant_pi_fin_three_zmod_two_ge
    (ι := Fin M') (r := fun _ ↦ r') (fun _ ↦ by omega) gen_mid hgen_mid
    exists_piBlockTransvection_thirty_three
  let S_SL := Group.elementaryWordTwoFinset gen_mid
    (Matrix.SpecialLinearGroup.piBlockTransvection (r := fun _ : Fin M' ↦ r'))
  let S_Γ : Finset Γ := S_SL.map iso_Γ.toEquiv.toEmbedding
  have hSΓ_card : S_Γ.card ≤ 78 :=
    (Finset.card_map _).trans_le
      ((Group.card_elementaryWordTwoFinset_le gen_mid _).trans (by norm_num))
  have hSΓ_kaz : Group.elementaryThreeKazhdanBound 3 33 ≤
      Group.kazhdanConstant Γ (S_Γ : Set Γ) := by
    have hcoe : (S_Γ : Set Γ) = iso_Γ '' (S_SL : Set (Fin M' → SL')) := by simp [S_Γ]
    rw [hcoe, MulEquiv.kazhdanConstant_image_of_finite iso_Γ]
    exact hkaz_SL.1
  have hfinrank_eq_FV : Module.finrank (ZMod 2) F = Module.finrank (ZMod 2) V' := by
    rw [hfinrank_F, Module.finrank_pi (ZMod 2), Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
  let e_FV : F ≃ₗ[ZMod 2] V' := LinearEquiv.ofFinrankEq F V' hfinrank_eq_FV
  let mulLin (α : Fˣ) : F →ₗ[ZMod 2] F :=
    { toFun x := (α : F) * x
      map_add' x y := mul_add (α : F) x y
      map_smul' c x := by
        simp only [RingHom.id_apply, Algebra.smul_def]
        ring }
  let vLin (α : Fˣ) : V' →ₗ[ZMod 2] V' :=
    e_FV.toLinearMap.comp ((mulLin α).comp e_FV.symm.toLinearMap)
  have hvLin_one : vLin 1 = LinearMap.id := LinearMap.ext fun v ↦ by
    simp [vLin, mulLin]
  have hvLin_mul (α β : Fˣ) : vLin (α * β) = (vLin α).comp (vLin β) := LinearMap.ext fun v ↦ by
    simp [vLin, mulLin, mul_assoc]
  let vMat (α : Fˣ) : Matrix (Fin 3 × Fin r') (Fin 3 × Fin r') (ZMod 2) :=
    Matrix.toLin'.symm (vLin α)
  have hvMat_one : vMat 1 = 1 := Matrix.toLin'.injective (LinearMap.ext fun v ↦ by
    rw [Matrix.toLin'.apply_symm_apply, hvLin_one, Matrix.toLin'_apply', Matrix.mulVecLin_apply,
      Matrix.one_mulVec, LinearMap.id_apply])
  have hvMat_mul (α β : Fˣ) : vMat (α * β) = vMat α * vMat β :=
    Matrix.toLin'.injective (LinearMap.ext fun v ↦ by
      rw [Matrix.toLin'.apply_symm_apply, hvLin_mul, LinearMap.comp_apply, Matrix.toLin'_apply',
        Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVecLin_apply,
        ← Matrix.toLin'_apply', Matrix.toLin'.apply_symm_apply, ← Matrix.mulVecLin_apply,
        ← Matrix.toLin'_apply', Matrix.toLin'.apply_symm_apply])
  have hvMat_det (α : Fˣ) : (vMat α).det = 1 := by
    have h1 : (vMat α).det * (vMat α⁻¹).det = 1 := by
      rw [← Matrix.det_mul, ← hvMat_mul, mul_inv_cancel, hvMat_one, Matrix.det_one]
    have hd : ∀ x y : ZMod 2, x * y = 1 → x = 1 := by decide
    exact hd _ _ h1
  let singerUnitHom : Fˣ →* SL' :=
    { toFun α := ⟨vMat α, hvMat_det α⟩
      map_one' := Subtype.ext hvMat_one
      map_mul' α β := Subtype.ext (hvMat_mul α β) }
  let singerPiHom : (Fin M' → Fˣ) →* (Fin M' → SL') :=
    { toFun f b := singerUnitHom (f b)
      map_one' := funext fun _ ↦ map_one singerUnitHom
      map_mul' f g := funext fun b ↦ map_mul singerUnitHom (f b) (g b) }
  let emb_H' : (Fin M' → Fˣ) →* Equiv.Perm (Fin N) := emb_Γ.comp singerPiHom
  let mulPerm (α : Fˣ) : Equiv.Perm F :=
    { toFun x := (α : F) * x
      invFun x := ((α⁻¹ : Fˣ) : F) * x
      left_inv x := by
        dsimp only
        rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      right_inv x := by
        dsimp only
        rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul] }
  let rawSingerPerm (u : Fin M' → Fˣ) : Equiv.Perm (Fin M' × F) :=
    { toFun p := (p.1, mulPerm (u p.1) p.2)
      invFun p := (p.1, (mulPerm (u p.1)).symm p.2)
      left_inv p := Prod.ext rfl ((mulPerm (u p.1)).symm_apply_apply p.2)
      right_inv p := Prod.ext rfl ((mulPerm (u p.1)).apply_symm_apply p.2) }
  have hemb_H'_eq (u : Fin M' → Fˣ) :
      emb_H' u = e_MV.permCongr (((Equiv.refl (Fin M')).prodCongr e_FV.toEquiv).permCongr
        (rawSingerPerm u)) := by
    have hblk : blockSLHom (singerPiHom u) =
        ((Equiv.refl (Fin M')).prodCongr e_FV.toEquiv).permCongr (rawSingerPerm u) :=
      Equiv.ext fun ⟨b, v⟩ ↦ Prod.ext rfl (by
        change vMat (u b) *ᵥ v = e_FV ((u b : F) * e_FV.symm v)
        rw [← Matrix.mulVecLin_apply, ← Matrix.toLin'_apply', Matrix.toLin'.apply_symm_apply]
        rfl)
    change e_MV.permCongr (blockSLHom (singerPiHom u)) = _
    rw [hblk]
  have hemb_H'_inj : Function.Injective emb_H' := fun u₁ u₂ h12 ↦ funext fun b ↦ by
    have hraw : rawSingerPerm u₁ = rawSingerPerm u₂ :=
      ((Equiv.refl (Fin M')).prodCongr e_FV.toEquiv).permCongr.injective
        (e_MV.permCongr.injective (by rwa [hemb_H'_eq, hemb_H'_eq] at h12))
    have hb1 := congrArg Prod.snd (Equiv.congr_fun hraw (b, 1))
    change (u₁ b : F) * 1 = (u₂ b : F) * 1 at hb1
    rw [mul_one, mul_one] at hb1
    exact Units.ext hb1
  let H' : Subgroup (Equiv.Perm (Fin N)) := emb_H'.range
  have hH'_le_Γ : H' ≤ Γ := fun _ ⟨u, hu⟩ ↦ ⟨singerPiHom u, hu⟩
  let iso_H' : (Fin M' → Fˣ) ≃* H' := MonoidHom.ofInjective hemb_H'_inj
  let L : ℕ := 2 ^ r'
  have hL_ge2 : 2 ≤ L :=
    calc (2 : ℕ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ r' := Nat.pow_le_pow_right (by omega) (by omega)
  have hmulPerm_good {α : Fˣ} (hα : L ≤ orderOf α) :
      ((mulPerm α).partition.parts.filter (· < L)).sum ≤ 1 := by
    have hmulPerm_pow : ∀ (m : ℕ) (x : F), ((mulPerm α) ^ m) x = (α : F) ^ m * x := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        intro x
        rw [pow_succ', Equiv.Perm.mul_apply, ih x]
        change (α : F) * ((α : F) ^ m * x) = (α : F) ^ (m + 1) * x
        ring
    have hcyc_nil : ((mulPerm α).cycleType.filter (· < L)) = 0 :=
      Multiset.filter_eq_nil.mpr fun k hk hlt ↦ by
        rw [Equiv.Perm.cycleType_def, Multiset.mem_map] at hk
        obtain ⟨c, hc_val, rfl⟩ := hk
        have hc : c ∈ (mulPerm α).cycleFactorsFinset := hc_val
        obtain ⟨hc_cyc, hc_eq⟩ := Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc
        obtain ⟨x, hx⟩ := hc_cyc.nonempty_supportFinset
        have hagree : ∀ m : ℕ,
            (c ^ m) x ∈ c.supportFinset ∧ (c ^ m) x = ((mulPerm α) ^ m) x := by
          intro m
          induction m with
          | zero => exact ⟨hx, rfl⟩
          | succ m ih =>
            have hm_in : c ((c ^ m) x) ∈ c.supportFinset :=
              Equiv.Perm.apply_mem_supportFinset.mpr ih.1
            have hm_step : c ((c ^ m) x) = (mulPerm α) ((c ^ m) x) := hc_eq _ ih.1
            rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply]
            exact ⟨hm_in, hm_step.trans (congrArg (mulPerm α) ih.2)⟩
        have hx_ne0 : x ≠ 0 := fun h0 ↦ by
          have hmv : c x ≠ x := Equiv.Perm.mem_supportFinset_iff.mp hx
          rw [hc_eq x hx, h0] at hmv
          exact hmv (mul_zero (α : F))
        have hord_c : (c ^ c.supportFinset.card) x = x := by
          rw [← hc_cyc.orderOf, pow_orderOf_eq_one, Equiv.Perm.one_apply]
        have hα_pow : (α : F) ^ c.supportFinset.card * x = x := by
          rw [← hmulPerm_pow, ← (hagree c.supportFinset.card).2, hord_c]
        have hunit_pow : α ^ c.supportFinset.card = 1 := Units.ext <| by
          rw [Units.val_pow_eq_pow_val, Units.val_one]
          exact mul_right_cancel₀ hx_ne0 (hα_pow.trans (one_mul x).symm)
        have hdvd : orderOf α ∣ c.supportFinset.card := orderOf_dvd_of_pow_eq_one hunit_pow
        have hk_pos : 0 < c.supportFinset.card := Finset.card_pos.mpr ⟨x, hx⟩
        exact hlt.not_ge (hα.trans (Nat.le_of_dvd hk_pos hdvd))
    have hα_ne1 : (α : F) ≠ 1 := fun h1 ↦ by
      have hu1 : α = 1 := Units.ext h1
      rw [hu1, orderOf_one] at hα
      omega
    have hsupp_eq : (mulPerm α).supportFinset = Finset.univ.erase 0 := by
      ext x
      simp only [Equiv.Perm.mem_supportFinset_iff, Finset.mem_erase, Finset.mem_univ, and_true]
      change (α : F) * x ≠ x ↔ x ≠ 0
      refine ⟨fun hne h0 ↦ hne (by rw [h0, mul_zero]), fun hx0 heq ↦ hα_ne1 ?_⟩
      exact mul_right_cancel₀ hx0 (heq.trans (one_mul x).symm)
    have hfix_one : Fintype.card F - (mulPerm α).supportFinset.card = 1 := by
      rw [hsupp_eq, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
      have hc_pos : 2 ≤ Fintype.card F := by
        rw [hcard_F]
        exact hL_ge2.trans (Nat.pow_le_pow_right (by omega) (by omega))
      omega
    rw [Equiv.Perm.parts_partition, Multiset.filter_add, hcyc_nil, zero_add, hfix_one,
      Multiset.replicate_one, Multiset.filter_singleton]
    split_ifs
    · simp
    · simp
  have hmulPerm_any (α : Fˣ) :
      ((mulPerm α).partition.parts.filter (· < L)).sum ≤ 2 ^ (3 * r') := by
    calc
      ((mulPerm α).partition.parts.filter (· < L)).sum ≤ (mulPerm α).partition.parts.sum :=
        multiset_filter_sum_le _ _
      _ = Fintype.card F := (mulPerm α).partition.parts_sum
      _ = 2 ^ (3 * r') := hcard_F
  let badCount (u : Fin M' → Fˣ) : ℕ :=
    (Finset.univ.filter fun b : Fin M' ↦ orderOf (u b) < L).card
  have hparts_u (u : Fin M' → Fˣ) :
      ((emb_H' u).partition.parts.filter (· < L)).sum ≤ M' + 2 ^ (3 * r') * badCount u := by
    have hperm_eq : (emb_H' u).partition.parts = (rawSingerPerm u).partition.parts := by
      rw [hemb_H'_eq, Equiv.Perm.parts_partition_permCongr, Equiv.Perm.parts_partition_permCongr]
    have hfib_decomp : (rawSingerPerm u).partition.parts =
        ∑ b : Fin M', (mulPerm (u b)).partition.parts := by
      rw [← Equiv.Perm.fullCycleType_def,
        Equiv.Perm.fullCycleType_eq_sum_subtypePerm (rawSingerPerm u) Prod.fst (fun _ ↦ rfl)]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      let e_b : F ≃ {p : Fin M' × F // p.1 = b} :=
        { toFun x := ⟨(b, x), rfl⟩
          invFun q := q.val.2
          left_inv _ := rfl
          right_inv := fun ⟨⟨b', x⟩, hb⟩ ↦ Subtype.ext (Prod.ext hb.symm rfl) }
      refine Eq.trans ?_ (Equiv.Perm.fullCycleType_def (mulPerm (u b)))
      convert Equiv.Perm.fullCycleType_permCongr e_b (mulPerm (u b)) using 2
      refine Equiv.ext fun ⟨⟨b', x⟩, hb⟩ ↦ Subtype.ext ?_
      change b' = b at hb
      subst hb
      rfl
    rw [hperm_eq, hfib_decomp, multiset_filter_finset_sum, multiset_sum_finset_sum]
    calc
      (∑ b : Fin M', ((mulPerm (u b)).partition.parts.filter (· < L)).sum) ≤
          ∑ b : Fin M', (1 + if orderOf (u b) < L then 2 ^ (3 * r') else 0) :=
        Finset.sum_le_sum fun b _ ↦ by
          by_cases hb : orderOf (u b) < L
          · simp only [hb, ↓reduceIte]
            exact (hmulPerm_any (u b)).trans (Nat.le_add_left _ 1)
          · simp only [hb, ↓reduceIte, add_zero]
            exact hmulPerm_good (Nat.le_of_not_lt hb)
      _ = M' + 2 ^ (3 * r') * badCount u := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_one, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
  let badUnit : Finset Fˣ := Finset.univ.filter fun α : Fˣ ↦ orderOf α < L
  have hbadUnit_le : badUnit.card ≤ 2 ^ (2 * r') := by
    let RootsSigma :=
      Σ d : Finset.Ico 1 L, ((Polynomial.X ^ d.val - 1 : Polynomial F).roots.toFinset)
    have hpoly_ne (d : Finset.Ico 1 L) : (Polynomial.X ^ d.val - 1 : Polynomial F) ≠ 0 := by
      have hd_pos : 0 < d.val := (Finset.mem_Ico.mp d.property).1
      simpa using Polynomial.X_pow_sub_C_ne_zero hd_pos (1 : F)
    let f_root : {α : Fˣ // α ∈ badUnit} → RootsSigma := fun ⟨α, hα⟩ ↦
      have hlt : orderOf α < L := (Finset.mem_filter.mp hα).2
      have hpos : 1 ≤ orderOf α := orderOf_pos α
      let d₀ : Finset.Ico 1 L := ⟨orderOf α, Finset.mem_Ico.mpr ⟨hpos, hlt⟩⟩
      ⟨d₀, ⟨(α : F), Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hpoly_ne d₀)).mpr (by
        rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_one, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one,
          sub_self]))⟩⟩
    have hf_inj : Function.Injective f_root := fun ⟨α, hα⟩ ⟨β, hβ⟩ h ↦ by
      have hv : (f_root ⟨α, hα⟩).2.val = (f_root ⟨β, hβ⟩).2.val := by rw [h]
      exact Subtype.ext (Units.ext hv)
    have hcard_sig : Fintype.card RootsSigma ≤ L * L := by
      rw [Fintype.card_sigma]
      calc
        (∑ d : Finset.Ico 1 L,
            Fintype.card ((Polynomial.X ^ d.val - 1 : Polynomial F).roots.toFinset))
            ≤ ∑ _d : Finset.Ico 1 L, L := Finset.sum_le_sum fun d _ ↦ by
          rw [Fintype.card_coe]
          have h1 : (Polynomial.X ^ d.val - 1 : Polynomial F).roots.toFinset.card ≤
              Multiset.card (Polynomial.X ^ d.val - 1 : Polynomial F).roots :=
            Multiset.toFinset_card_le _
          have h2 := Polynomial.card_roots' (Polynomial.X ^ d.val - 1 : Polynomial F)
          have h3 : (Polynomial.X ^ d.val - 1 : Polynomial F).natDegree ≤ d.val :=
            (Polynomial.natDegree_sub_le _ _).trans
              (max_le (Polynomial.natDegree_X_pow_le d.val) (by simp))
          have hdL : d.val < L := (Finset.mem_Ico.mp d.property).2
          omega
        _ = (Finset.Ico 1 L).card * L := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
        _ ≤ L * L := Nat.mul_le_mul_right L (by
            rw [Nat.card_Ico]
            omega)
    calc
      badUnit.card = Fintype.card {α : Fˣ // α ∈ badUnit} := (Fintype.card_coe _).symm
      _ ≤ Fintype.card RootsSigma := Fintype.card_le_of_injective f_root hf_inj
      _ ≤ L * L := hcard_sig
      _ = 2 ^ (2 * r') := by
        dsimp only [L]
        rw [← pow_add, two_mul]
  let B_bad : ℕ := 2 ^ (68 * r' + 3)
  have hbad_tail :
      (((Finset.univ : Finset (Fin M' → Fˣ)).filter fun u ↦ B_bad ≤ badCount u).card : ℝ) ≤
        (1 / 2 : ℝ) ^ (2 ^ (68 * r' + 2)) * (Fintype.card (Fin M' → Fˣ) : ℝ) := by
    have hF_units_ge : 2 ^ (3 * r' - 1) ≤ Fintype.card Fˣ := by
      rw [Fintype.card_units, hcard_F]
      have hpow_split : 2 ^ (3 * r') = 2 ^ (3 * r' - 1) + 2 ^ (3 * r' - 1) := by
        conv_lhs => rw [show 3 * r' = (3 * r' - 1) + 1 by omega, pow_succ, mul_two]
      have h1_le : 1 ≤ 2 ^ (3 * r' - 1) := Nat.one_le_two_pow
      omega
    have hprod_sum : (∑ u : Fin M' → Fˣ, (2 : ℝ) ^ badCount u) =
        ((Fintype.card Fˣ : ℝ) + (badUnit.card : ℝ)) ^ M' := by
      have hterm (u : Fin M' → Fˣ) : (2 : ℝ) ^ badCount u =
          ∏ b : Fin M', (if orderOf (u b) < L then (2 : ℝ) else 1) := by
        dsimp only [badCount]
        rw [Finset.card_filter, ← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_congr rfl fun b _ ↦ ?_
        split_ifs
        · norm_num
        · norm_num
      simp_rw [hterm]
      rw [← Fintype.prod_sum fun (_ : Fin M') (α : Fˣ) ↦ if orderOf α < L then (2 : ℝ) else 1]
      have hfactor : (∑ α : Fˣ, if orderOf α < L then (2 : ℝ) else 1) =
          (Fintype.card Fˣ : ℝ) + (badUnit.card : ℝ) := by
        have hsplit (α : Fˣ) : (if orderOf α < L then (2 : ℝ) else 1) =
            1 + (if orderOf α < L then (1 : ℝ) else 0) := by
          split_ifs
          · norm_num
          · norm_num
        simp_rw [hsplit]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
          Finset.sum_boole]
      simp_rw [hfactor]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hF_pos : (0 : ℝ) < (Fintype.card Fˣ : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) hF_units_ge)
    let K_exp : ℕ := 2 ^ (68 * r' + 1)
    have hmom_le : ((Fintype.card Fˣ : ℝ) + (badUnit.card : ℝ)) ^ M' ≤
        (2 : ℝ) ^ (2 * K_exp) * (Fintype.card (Fin M' → Fˣ) : ℝ) := by
      have hcard_pi : (Fintype.card (Fin M' → Fˣ) : ℝ) = (Fintype.card Fˣ : ℝ) ^ M' := by
        rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
      rw [hcard_pi]
      have hratio_le : 1 + (badUnit.card : ℝ) / (Fintype.card Fˣ : ℝ) ≤
          Real.exp ((K_exp : ℝ) / (M' : ℝ)) := by
        have hfrac : (badUnit.card : ℝ) / (Fintype.card Fˣ : ℝ) ≤ (K_exp : ℝ) / (M' : ℝ) := by
          have hM_pos : (0 : ℝ) < (M' : ℝ) := by positivity
          rw [div_le_div_iff₀ hF_pos hM_pos]
          have hnat : badUnit.card * M' ≤ K_exp * Fintype.card Fˣ := by
            calc
              badUnit.card * M' ≤ 2 ^ (2 * r') * 2 ^ (69 * r') :=
                Nat.mul_le_mul hbadUnit_le le_rfl
              _ = 2 ^ (68 * r' + 1) * 2 ^ (3 * r' - 1) := by
                rw [← pow_add, ← pow_add]
                congr 1
                omega
              _ ≤ K_exp * Fintype.card Fˣ := Nat.mul_le_mul_left K_exp hF_units_ge
          exact_mod_cast hnat
        have he1 := Real.add_one_le_exp ((badUnit.card : ℝ) / (Fintype.card Fˣ : ℝ))
        have he2 := Real.exp_le_exp.mpr hfrac
        linarith
      have hpow_le : (1 + (badUnit.card : ℝ) / (Fintype.card Fˣ : ℝ)) ^ M' ≤
          (2 : ℝ) ^ (2 * K_exp) := by
        calc
          (1 + (badUnit.card : ℝ) / (Fintype.card Fˣ : ℝ)) ^ M' ≤
              (Real.exp ((K_exp : ℝ) / (M' : ℝ))) ^ M' :=
            pow_le_pow_left₀ (by positivity) hratio_le M'
          _ = Real.exp ((M' : ℝ) * ((K_exp : ℝ) / (M' : ℝ))) := (Real.exp_natCast_mul M' _).symm
          _ = Real.exp ((K_exp : ℝ) * 1) := by
            congr 1
            have hM_ne : (M' : ℝ) ≠ 0 := by positivity
            field_simp [hM_ne]
          _ = (Real.exp 1) ^ K_exp := Real.exp_natCast_mul K_exp 1
          _ ≤ (4 : ℝ) ^ K_exp := pow_le_pow_left₀ (Real.exp_pos 1).le real_exp_one_le_four K_exp
          _ = (2 : ℝ) ^ (2 * K_exp) := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
      have hrew : (Fintype.card Fˣ : ℝ) + (badUnit.card : ℝ) =
          (1 + (badUnit.card : ℝ) / (Fintype.card Fˣ : ℝ)) * (Fintype.card Fˣ : ℝ) := by
        field_simp [hF_pos.ne']
      rw [hrew, mul_pow]
      exact mul_le_mul_of_nonneg_right hpow_le (by positivity)
    let S_bad := (Finset.univ : Finset (Fin M' → Fˣ)).filter fun u ↦ B_bad ≤ badCount u
    have hmarkov :
        (2 : ℝ) ^ B_bad * (S_bad.card : ℝ) ≤ ∑ u : Fin M' → Fˣ, (2 : ℝ) ^ badCount u := by
      calc
        (2 : ℝ) ^ B_bad * (S_bad.card : ℝ) = ∑ _u ∈ S_bad, (2 : ℝ) ^ B_bad := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ u ∈ S_bad, (2 : ℝ) ^ badCount u :=
          Finset.sum_le_sum fun u hu ↦
            pow_le_pow_right₀ (by norm_num) (Finset.mem_filter.mp hu).2
        _ ≤ ∑ u : Fin M' → Fˣ, (2 : ℝ) ^ badCount u :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
    have h2K_eq : 2 * K_exp = 2 ^ (68 * r' + 2) := by
      dsimp only [K_exp]
      rw [← pow_succ']
    have hB_split : (2 : ℝ) ^ B_bad = (2 : ℝ) ^ (2 ^ (68 * r' + 2)) *
        (2 : ℝ) ^ (2 ^ (68 * r' + 2)) := by
      rw [← pow_add]
      congr 1
      dsimp only [B_bad]
      rw [show 68 * r' + 3 = (68 * r' + 2) + 1 by omega, pow_succ, mul_two]
    have hcomb : (2 : ℝ) ^ B_bad * (S_bad.card : ℝ) ≤
        (2 : ℝ) ^ (2 ^ (68 * r' + 2)) * (Fintype.card (Fin M' → Fˣ) : ℝ) := by
      rw [hprod_sum] at hmarkov
      rw [h2K_eq] at hmom_le
      exact hmarkov.trans hmom_le
    rw [hB_split, mul_assoc] at hcomb
    have hpos_p : (0 : ℝ) < (2 : ℝ) ^ (2 ^ (68 * r' + 2)) := by positivity
    have hle1 := le_of_mul_le_mul_left hcomb hpos_p
    have hinv_pow : ((2 : ℝ) ^ (2 ^ (68 * r' + 2)))⁻¹ = (1 / 2 : ℝ) ^ (2 ^ (68 * r' + 2)) := by
      rw [one_div, inv_pow]
    have hmul_inv := mul_le_mul_of_nonneg_left hle1 (inv_nonneg.mpr hpos_p.le)
    rwa [inv_mul_cancel_left₀ hpos_p.ne', hinv_pow] at hmul_inv
  have hinv_ratio_bound :
      ∀ (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℂ U]
        [FiniteDimensional ℂ U] [Nontrivial U]
        (π : ContRepresentation ℂ (Equiv.Perm (Fin N)) U),
        π.IsUnitary →
        ∀ μ : N.Partition,
        (∀ σ, LinearMap.trace ℂ U (π σ).toLinearMap = (TauCeti.spechtChar μ σ : ℂ)) →
        Module.finrank ℂ U = TauCeti.standardCount (YoungDiagram.ofPartition μ) →
        let D := N - max ((YoungDiagram.ofPartition μ).rowLen 0)
          ((YoungDiagram.ofPartition μ).colLen 0)
        1 ≤ D → D ≤ 2 ^ (60 * r') →
        (Module.finrank ℂ ((π.restrict H'.subtype).invariants) : ℝ) / (Module.finrank ℂ U : ℝ) ≤
          (1 / 2 : ℝ) ^ ((r' - 8) * D) := by
    intro U _ _ _ _ π hπ μ hchar hdim D hD1 hD_hi
    have hrow_le_N : (YoungDiagram.ofPartition μ).rowLen 0 ≤ N := by
      simpa [YoungDiagram.card_ofPartition μ] using
        PaperLib.YoungDiagram.mul_rowLen_le_card (YoungDiagram.ofPartition μ) 0
    have hcol_le_N : (YoungDiagram.ofPartition μ).colLen 0 ≤ N := by
      have h := PaperLib.YoungDiagram.mul_rowLen_le_card (YoungDiagram.ofPartition μ.conjugate) 0
      simpa [YoungDiagram.ofPartition_conjugate, YoungDiagram.rowLen_transpose,
        YoungDiagram.card_ofPartition μ.conjugate] using h
    have hdepth_or : (YoungDiagram.ofPartition μ).rowLen 0 = N - D ∨
        (YoungDiagram.ofPartition μ).colLen 0 = N - D := by
      rcases le_total ((YoungDiagram.ofPartition μ).rowLen 0)
          ((YoungDiagram.ofPartition μ).colLen 0) with hle | hle
      · right
        have hm : max ((YoungDiagram.ofPartition μ).rowLen 0)
            ((YoungDiagram.ofPartition μ).colLen 0) = (YoungDiagram.ofPartition μ).colLen 0 :=
          max_eq_right hle
        dsimp only [D]
        omega
      · left
        have hm : max ((YoungDiagram.ofPartition μ).rowLen 0)
            ((YoungDiagram.ofPartition μ).colLen 0) = (YoungDiagram.ofPartition μ).rowLen 0 :=
          max_eq_left hle
        dsimp only [D]
        omega
    let f_good : ℕ := M' + 2 ^ (3 * r') * B_bad
    have hf_good_le : max D f_good ≤ 2 ^ (71 * r' + 4) := by
      have hf1 : f_good ≤ 2 ^ (71 * r' + 4) := by
        dsimp only [f_good, M', B_bad]
        have hle_m : 2 ^ (69 * r') ≤ 2 ^ (71 * r' + 3) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have hle_b : 2 ^ (3 * r') * 2 ^ (68 * r' + 3) = 2 ^ (71 * r' + 3) :=
          (pow_add 2 (3 * r') (68 * r' + 3)).symm.trans (congrArg (2 ^ ·) (by omega))
        have h24 : 2 ^ (71 * r' + 3) + 2 ^ (71 * r' + 3) = 2 ^ (71 * r' + 4) := by
          rw [← mul_two, ← pow_succ]
        exact (Nat.add_le_add hle_m hle_b.le).trans_eq h24
      exact max_le (hD_hi.trans (Nat.pow_le_pow_right (by omega) (by omega))) hf1
    have h4D_le_N : 4 * D ≤ N := by
      rw [hN_def]
      calc
        4 * D ≤ 2 ^ 2 * 2 ^ (60 * r') := Nat.mul_le_mul_left 4 hD_hi
        _ = 2 ^ (60 * r' + 2) := (pow_add 2 2 (60 * r')).symm.trans (congrArg (2 ^ ·) (by omega))
        _ ≤ 2 ^ (72 * r') := Nat.pow_le_pow_right (by omega) (by omega)
    have h2D_le_half : 2 ^ (72 * r' - 1) ≤ N - 2 * D := by
      have hN_split : N = 2 ^ (72 * r' - 1) + 2 ^ (72 * r' - 1) := by
        conv_lhs => rw [hN_def, show 72 * r' = (72 * r' - 1) + 1 by omega, pow_succ, mul_two]
      omega
    have hchoose_DL : (N + D / L).choose (D / L) * D ^ (D / L) ≤ 2 ^ D := by
      set q := D / L
      have hbase_le : (N + q) * D ≤ 2 ^ L := by
        have hNq : N + q ≤ 2 ^ (72 * r' + 1) := by
          have hqN : q ≤ N := (Nat.div_le_self D L).trans (hD_hi.trans
            (Nat.pow_le_pow_right (by omega) (by omega)))
          dsimp only [N] at hqN ⊢
          rw [pow_succ, mul_two]
          omega
        have hprod1 : (N + q) * D ≤ 2 ^ (132 * r' + 1) := by
          calc
            (N + q) * D ≤ 2 ^ (72 * r' + 1) * 2 ^ (60 * r') := Nat.mul_le_mul hNq hD_hi
            _ = 2 ^ (132 * r' + 1) :=
              (pow_add 2 (72 * r' + 1) (60 * r')).symm.trans (congrArg (2 ^ ·) (by omega))
        refine hprod1.trans (Nat.pow_le_pow_right (by omega) ?_)
        dsimp only [L]
        have hr_pow : r' ≤ 2 ^ (r' - 8) := by
          have hsub_pow := nat_le_two_pow (r' - 9)
          have h8_pow : 9 ≤ 2 ^ (r' - 9) :=
            calc (9 : ℕ) ≤ 2 ^ 4 := by norm_num
              _ ≤ 2 ^ (r' - 9) := Nat.pow_le_pow_right (by omega) (by omega)
          calc
            r' = (r' - 9) + 9 := by omega
            _ ≤ 2 ^ (r' - 9) + 2 ^ (r' - 9) := Nat.add_le_add hsub_pow h8_pow
            _ = 2 ^ (r' - 8) := by
              rw [show r' - 8 = (r' - 9) + 1 by omega, pow_succ, mul_two]
        calc
          132 * r' + 1 ≤ 256 * r' := by omega
          _ ≤ 2 ^ 8 * 2 ^ (r' - 8) := Nat.mul_le_mul_left 256 hr_pow
          _ = 2 ^ r' := (pow_add 2 8 (r' - 8)).symm.trans (congrArg (2 ^ ·) (by omega))
      calc
        (N + q).choose q * D ^ q ≤ (N + q) ^ q * D ^ q :=
          Nat.mul_le_mul_right _ (nat_choose_le_pow (N + q) q)
        _ = ((N + q) * D) ^ q := (Nat.mul_pow (N + q) D q).symm
        _ ≤ (2 ^ L) ^ q := Nat.pow_le_pow_left hbase_le q
        _ = 2 ^ (L * (D / L)) := (pow_mul 2 L q).symm
        _ ≤ 2 ^ D := Nat.pow_le_pow_right (by omega) (Nat.mul_div_le D L)
    let d_μ := TauCeti.standardCount (YoungDiagram.ofPartition μ)
    have hd_pos : 0 < (d_μ : ℝ) := by
      have hm_pos : 0 < Module.finrank ℂ U := Module.finrank_pos
      rw [hdim] at hm_pos
      exact_mod_cast hm_pos
    have hgood_bound : ∀ u : Fin M' → Fˣ, badCount u < B_bad →
        ‖LinearMap.trace ℂ U (π (emb_H' u)).toLinearMap‖ ≤
          (1 / 2 : ℝ) ^ ((r' - 7) * D) * (d_μ : ℝ) := by
      intro u hu_good
      have hparts_le : ((emb_H' u).partition.parts.filter (· < L)).sum ≤ f_good :=
        (hparts_u u).trans (Nat.add_le_add_left
          (Nat.mul_le_mul_left _ hu_good.le) M')
      have h2D_N : 2 * D ≤ N := by omega
      have hpmn := natAbs_spechtChar_mul_pow_le_of_sum_parts_lt (by omega : 1 ≤ L) h2D_N
        hdepth_or hparts_le
      have hnum_le : (N + D / L).choose (D / L) * D ^ (D / L) * (N * max D f_good) ^ D ≤
          2 ^ ((143 * r' + 5) * D) := by
        calc
          (N + D / L).choose (D / L) * D ^ (D / L) * (N * max D f_good) ^ D ≤
              2 ^ D * (2 ^ (72 * r') * 2 ^ (71 * r' + 4)) ^ D :=
            Nat.mul_le_mul hchoose_DL (Nat.pow_le_pow_left
              (Nat.mul_le_mul_left N hf_good_le) D)
          _ = 2 ^ ((143 * r' + 5) * D) := by
            rw [← pow_add, ← pow_mul, ← pow_add]
            exact congrArg (2 ^ ·) (by ring)
      have hden_ge : 2 ^ ((144 * r' - 2) * D) ≤ (N - 2 * D) ^ (2 * D) := by
        obtain ⟨r0, hr0⟩ : ∃ r0, r' = r0 + 100 := ⟨r' - 100, by omega⟩
        calc
          2 ^ ((144 * r' - 2) * D) = (2 ^ (72 * r' - 1)) ^ (2 * D) := by
            rw [← pow_mul]
            refine congrArg (2 ^ ·) ?_
            have h1 : 144 * r' - 2 = 144 * r0 + 14398 := by omega
            have h2 : 72 * r' - 1 = 72 * r0 + 7199 := by omega
            rw [h1, h2]
            ring
          _ ≤ (N - 2 * D) ^ (2 * D) := Nat.pow_le_pow_left h2D_le_half (2 * D)
      have hnat_ineq : (TauCeti.spechtChar μ (emb_H' u)).natAbs * 2 ^ ((144 * r' - 2) * D) ≤
          2 ^ ((143 * r' + 5) * D) * d_μ :=
        (Nat.mul_le_mul_left _ hden_ge).trans (hpmn.trans (Nat.mul_le_mul_right d_μ hnum_le))
      have hreal_ineq : ((TauCeti.spechtChar μ (emb_H' u)).natAbs : ℝ) *
          (2 : ℝ) ^ ((144 * r' - 2) * D) ≤ (2 : ℝ) ^ ((143 * r' + 5) * D) * (d_μ : ℝ) := by
        exact_mod_cast hnat_ineq
      have hpow_split : (2 : ℝ) ^ ((144 * r' - 2) * D) =
          (2 : ℝ) ^ ((143 * r' + 5) * D) * (2 : ℝ) ^ ((r' - 7) * D) := by
        obtain ⟨r0, hr0⟩ : ∃ r0, r' = r0 + 100 := ⟨r' - 100, by omega⟩
        rw [← pow_add]
        refine congrArg ((2 : ℝ) ^ ·) ?_
        have h1 : 144 * r' - 2 = 144 * r0 + 14398 := by omega
        have h2 : r' - 7 = r0 + 93 := by omega
        rw [h1, h2, hr0]
        ring
      have hnorm_tr : ‖LinearMap.trace ℂ U (π (emb_H' u)).toLinearMap‖ =
          ((TauCeti.spechtChar μ (emb_H' u)).natAbs : ℝ) := by
        rw [hchar (emb_H' u), norm_intCast_complex]
      rw [hnorm_tr]
      rw [hpow_split] at hreal_ineq
      have hp1 : (0 : ℝ) < (2 : ℝ) ^ ((143 * r' + 5) * D) := by positivity
      have hp2 : (0 : ℝ) < (2 : ℝ) ^ ((r' - 7) * D) := by positivity
      have hcancel : ((TauCeti.spechtChar μ (emb_H' u)).natAbs : ℝ) * (2 : ℝ) ^ ((r' - 7) * D) ≤
          (d_μ : ℝ) :=
        le_of_mul_le_mul_left (by linarith) hp1
      have hm_inv := mul_le_mul_of_nonneg_right hcancel (inv_nonneg.mpr hp2.le)
      rw [mul_assoc, mul_inv_cancel₀ hp2.ne', mul_one, mul_comm (d_μ : ℝ),
        show ((2 : ℝ) ^ ((r' - 7) * D))⁻¹ = (1 / 2 : ℝ) ^ ((r' - 7) * D) by
          rw [one_div, inv_pow]] at hm_inv
      exact hm_inv
    have havg := ContRepresentation.finrank_invariants_le_avg_norm_trace π hπ H'
    have hsum_H' : (∑ h : H', ‖LinearMap.trace ℂ U (π h.val).toLinearMap‖) =
        ∑ u : Fin M' → Fˣ, ‖LinearMap.trace ℂ U (π (emb_H' u)).toLinearMap‖ :=
      (Equiv.sum_comp iso_H'.toEquiv fun h : H' ↦
        ‖LinearMap.trace ℂ U (π h.val).toLinearMap‖).symm
    let S_good := (Finset.univ : Finset (Fin M' → Fˣ)).filter fun u ↦ badCount u < B_bad
    let S_bad := (Finset.univ : Finset (Fin M' → Fˣ)).filter fun u ↦ ¬ badCount u < B_bad
    have hbad_eq : S_bad =
        (Finset.univ : Finset (Fin M' → Fˣ)).filter fun u ↦ B_bad ≤ badCount u := by
      ext u
      simp [S_bad]
    have hsum_le : (∑ u : Fin M' → Fˣ, ‖LinearMap.trace ℂ U (π (emb_H' u)).toLinearMap‖) ≤
        2 * (1 / 2 : ℝ) ^ ((r' - 7) * D) * (d_μ : ℝ) * (Fintype.card (Fin M' → Fˣ) : ℝ) := by
      have huniv_split : (Finset.univ : Finset (Fin M' → Fˣ)) = S_good ∪ S_bad := by
        ext u
        simp only [S_good, S_bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          true_iff]
        exact em _
      rw [huniv_split, Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)]
      have hsg : (∑ u ∈ S_good, ‖LinearMap.trace ℂ U (π (emb_H' u)).toLinearMap‖) ≤
          (1 / 2 : ℝ) ^ ((r' - 7) * D) * (d_μ : ℝ) * (Fintype.card (Fin M' → Fˣ) : ℝ) := by
        calc
          (∑ u ∈ S_good, ‖LinearMap.trace ℂ U (π (emb_H' u)).toLinearMap‖) ≤
              ∑ _u ∈ S_good, (1 / 2 : ℝ) ^ ((r' - 7) * D) * (d_μ : ℝ) :=
            Finset.sum_le_sum fun u hu ↦ hgood_bound u (Finset.mem_filter.mp hu).2
          _ = (S_good.card : ℝ) * ((1 / 2 : ℝ) ^ ((r' - 7) * D) * (d_μ : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (Fintype.card (Fin M' → Fˣ) : ℝ) *
                ((1 / 2 : ℝ) ^ ((r' - 7) * D) * (d_μ : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (by exact_mod_cast S_good.card_le_univ) (by positivity)
          _ = (1 / 2 : ℝ) ^ ((r' - 7) * D) * (d_μ : ℝ) *
                (Fintype.card (Fin M' → Fˣ) : ℝ) := by ring
      have hsb : (∑ u ∈ S_bad, ‖LinearMap.trace ℂ U (π (emb_H' u)).toLinearMap‖) ≤
          (1 / 2 : ℝ) ^ ((r' - 7) * D) * (d_μ : ℝ) * (Fintype.card (Fin M' → Fˣ) : ℝ) := by
        have htr_deg (u : Fin M' → Fˣ) :
            ‖LinearMap.trace ℂ U (π (emb_H' u)).toLinearMap‖ ≤ (d_μ : ℝ) := by
          rw [hchar (emb_H' u), norm_intCast_complex]
          exact_mod_cast PaperLib.Equiv.Perm.natAbs_spechtChar_le_standardCount μ (emb_H' u)
        have hexp_le : (r' - 7) * D ≤ 2 ^ (68 * r' + 2) := by
          calc
            (r' - 7) * D ≤ 2 ^ r' * 2 ^ (60 * r') :=
              Nat.mul_le_mul ((Nat.sub_le r' 7).trans (nat_le_two_pow r')) hD_hi
            _ = 2 ^ (61 * r') := (pow_add 2 r' (60 * r')).symm.trans (congrArg (2 ^ ·) (by omega))
            _ ≤ 2 ^ (68 * r' + 2) := Nat.pow_le_pow_right (by omega) (by omega)
        have hhalf_mono : (1 / 2 : ℝ) ^ (2 ^ (68 * r' + 2)) ≤ (1 / 2 : ℝ) ^ ((r' - 7) * D) :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) hexp_le
        calc
          (∑ u ∈ S_bad, ‖LinearMap.trace ℂ U (π (emb_H' u)).toLinearMap‖) ≤
              ∑ _u ∈ S_bad, (d_μ : ℝ) := Finset.sum_le_sum fun u _ ↦ htr_deg u
          _ = (S_bad.card : ℝ) * (d_μ : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((1 / 2 : ℝ) ^ (2 ^ (68 * r' + 2)) * (Fintype.card (Fin M' → Fˣ) : ℝ)) *
                (d_μ : ℝ) := by
            rw [hbad_eq]
            exact mul_le_mul_of_nonneg_right hbad_tail hd_pos.le
          _ ≤ ((1 / 2 : ℝ) ^ ((r' - 7) * D) * (Fintype.card (Fin M' → Fˣ) : ℝ)) * (d_μ : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hhalf_mono (by positivity)) hd_pos.le
          _ = (1 / 2 : ℝ) ^ ((r' - 7) * D) * (d_μ : ℝ) *
                (Fintype.card (Fin M' → Fˣ) : ℝ) := by ring
      linarith
    have hcard_H'_eq : (Fintype.card H' : ℝ) = (Fintype.card (Fin M' → Fˣ) : ℝ) := by
      exact_mod_cast (Fintype.card_congr iso_H'.toEquiv).symm
    have hcard_H'_pos : (0 : ℝ) < (Fintype.card (Fin M' → Fˣ) : ℝ) := by
      rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
      have hF_pos : 0 < Fintype.card Fˣ := by
        rw [Fintype.card_units, hcard_F]
        have : 2 ≤ 2 ^ (3 * r') :=
          calc (2 : ℕ) = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (3 * r') := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      positivity
    rw [hsum_H', hcard_H'_eq] at havg
    have hcomb := havg.trans hsum_le
    have htwo_pow : 2 * (1 / 2 : ℝ) ^ ((r' - 7) * D) ≤ (1 / 2 : ℝ) ^ ((r' - 8) * D) := by
      have hexp : (r' - 7) * D = ((r' - 8) * D + (D - 1)) + 1 := by
        obtain ⟨r0, hr0⟩ : ∃ r0, r' = r0 + 100 := ⟨r' - 100, by omega⟩
        have h1 : r' - 7 = r0 + 93 := by omega
        have h2 : r' - 8 = r0 + 92 := by omega
        have hmul : (r' - 7) * D = (r' - 8) * D + D := by
          rw [h1, h2]
          ring
        omega
      rw [hexp, pow_succ', show 2 * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ ((r' - 8) * D + (D - 1))) =
        (1 / 2 : ℝ) ^ ((r' - 8) * D + (D - 1)) by ring]
      exact pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_add_right _ _)
    rw [hdim, div_le_iff₀ hd_pos]
    have h1 : (Module.finrank ℂ ((π.restrict H'.subtype).invariants) : ℝ) ≤
        2 * (1 / 2 : ℝ) ^ ((r' - 7) * D) * (d_μ : ℝ) :=
      le_of_mul_le_mul_right (by linarith) hcard_H'_pos
    exact h1.trans (mul_le_mul_of_nonneg_right htwo_pow hd_pos.le)
  exact exists_conjugates_intermediate_of_subgroup hr' hN_def hH'_le_Γ hSΓ_card hSΓ_kaz
    hinv_ratio_bound

/-- Uniform `158`-element Hilbert displacement across all intermediate-depth Specht modules
`2 ^ (24 * r' - 3) < D ≤ 2 ^ (60 * r')` of `Equiv.Perm (Fin (2 ^ (72 * r')))` (`100 ≤ r'`). -/
theorem exists_intermediate_regime_generators {r' : ℕ} (hr' : 100 ≤ r') :
    ∃ T_mid : Finset (Equiv.Perm (Fin (2 ^ (72 * r')))),
      T_mid.card ≤ 158 ∧
      ∀ (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℂ U]
        [FiniteDimensional ℂ U] [Nontrivial U]
        (π : ContRepresentation ℂ (Equiv.Perm (Fin (2 ^ (72 * r')))) U),
        π.IsUnitary →
        (∀ W : Submodule ℂ U, (∀ g, ∀ w ∈ W, π g w ∈ W) → W = ⊥ ∨ W = ⊤) →
        ∀ μ : (2 ^ (72 * r')).Partition,
        (∀ σ, LinearMap.trace ℂ U (π σ).toLinearMap = (TauCeti.spechtChar μ σ : ℂ)) →
        Module.finrank ℂ U = TauCeti.standardCount (YoungDiagram.ofPartition μ) →
        let D := 2 ^ (72 * r') -
          max ((YoungDiagram.ofPartition μ).rowLen 0) ((YoungDiagram.ofPartition μ).colLen 0)
        2 ^ (24 * r' - 3) < D → D ≤ 2 ^ (60 * r') →
        ∀ u : U, ‖u‖ = 1 →
          ∃ g ∈ T_mid, Group.elementaryThreeKazhdanBound 3 33 / 480 ≤ ‖π g u - u‖ := by
  let _ : Fintype (GaloisField 2 (3 * r')) := Fintype.ofFinite (GaloisField 2 (3 * r'))
  have hcard_F : Fintype.card (GaloisField 2 (3 * r')) = 2 ^ (3 * r') := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 (3 * r') (by omega)]
  exact exists_intermediate_regime_generators_of_field hr' hcard_F
    (GaloisField.finrank 2 (by omega))

end Equiv.Perm

end
