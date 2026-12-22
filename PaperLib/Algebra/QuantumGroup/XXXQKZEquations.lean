module

public import PaperLib.Algebra.QuantumGroup.XXXQKZSubchain
public import Mathlib.Analysis.Calculus.FDeriv.Defs

import PaperLib.Algebra.QuantumGroup.XXXQKZLatticeShift
import PaperLib.Algebra.QuantumGroup.XXXMonodromyTrace
import PaperLib.Algebra.QuantumGroup.XXXQKZAnalyticity
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Logic.Equiv.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Rational XXX qKZ Difference Equations, Transfer Matrix Properties, and Analyticity

Main dynamical, integrability, and analytic properties of `offShellBetheQKZ` and `transferOp` on
`QuantumInformation.QubitSpace N`:

1. **Cyclic shift equation**: `offShellBetheQKZ_cyclic`.
2. **qKZ transport operators and difference equations**: `qkzTransportOp`, `qkzTransportOp_comm`,
   and `offShellBetheQKZ_solves_qkz`.
3. **Transfer matrix integrability and evaluation**: `transferOp_comm` and
   `transferOp_eval_eq_prod_xxxRMatrix`.
4. **Spin weight, witnesses, and analyticity**: `totalSpinZ_offShellBetheQKZ`,
   `offShellBetheQKZ_zero`, `offShellBetheQKZ_fin_two_witness`, and
   `differentiableAt_offShellBetheQKZ`.

## Formalization notes

None.

## References

* Parameshwar R. Pasnoori, *Quantum Knizhnik-Zamolodchikov Equations and Integrability of
  Quantum Field Theories with Time-dependent Interaction Strength*, arXiv:2510.14764 (2025)
  (source licensed under CC BY 4.0).
-/

public section

namespace XXXSpinChain

open QuantumInformation
open scoped BigOperators Topology

section CyclicShiftEquation

/-- **Babujian--Karowski cyclic shift equation**: left cyclic shift transforms `offShellBetheQKZ`
at `w` into `offShellBetheQKZ` at `wRot = (w₁, ..., w_N, w₀ - 1)`. -/
theorem offShellBetheQKZ_cyclic {N M : ℕ} (w : Fin (N + 1) → ℂ) (uTilde : Fin M → ℂ) (c : ℂ)
    (hc : c.re < 0) (hNM : 2 * (M - 1) < N + 1)
    (hwu : ∀ (i : Fin (N + 1)) (β : Fin M) (n : ℤ), w i - uTilde β + n ≠ 0)
    (hwuc : ∀ (i : Fin (N + 1)) (β : Fin M) (n : ℤ), w i - uTilde β - c + n ≠ 0)
    (huu_nz : ∀ β γ : Fin M, β ≠ γ → ∀ n : ℤ, uTilde γ - uTilde β + n ≠ 0)
    (huuc : ∀ β γ : Fin M, β ≠ γ → ∀ n : ℤ, uTilde γ - uTilde β - c + n ≠ 0)
    (huuc1 : ∀ i j : Fin M, i < j → ∀ n : ℤ, uTilde i - uTilde j - c + n ≠ 0)
    (huuc2 : ∀ i j : Fin M, i < j → ∀ n : ℤ, uTilde i - uTilde j + c + 1 + n ≠ 0) :
    let wRot : Fin (N + 1) → ℂ := Fin.snoc (fun k : Fin N ↦ w k.succ) (w 0 - 1)
    cycShiftLeftOp (N + 1) (offShellBetheQKZ w uTilde c) = offShellBetheQKZ wRot uTilde c := by
  intro wRot
  have hwuc_rot : ∀ (i : Fin (N + 1)) (β : Fin M) (n : ℤ), wRot i - uTilde β - c + n ≠ 0 :=
    fun i β n ↦ i.lastCases (by
      rw [show wRot (Fin.last N) - uTilde β - c + n = w 0 - uTilde β - c + ((n - 1 : ℤ) : ℂ) by
        simp [wRot]; ring]; exact hwuc 0 β (n - 1)) fun k ↦ by simpa [wRot] using hwuc k.succ β n
  have hndTail := (List.nodup_finRange N).map (Fin.succ_injective N)
  have hndInit := (List.nodup_finRange N).map (Fin.castSucc_injective N)
  let T0 : (Fin M → ℤ) → QubitSpace (N + 1) := fun l ↦
    let u : Fin M → ℂ := fun β ↦ uTilde β - (l β : ℂ)
    offShellBetheScalar w u c • subBProd w u c ((List.finRange N).map Fin.succ) hndTail
      Finset.univ (fun _ _ _ _ hne ↦ lattice_sub_ne_c uTilde c huuc l hne) refVacuum
  let T : Fin M → (Fin M → ℤ) → QubitSpace (N + 1) := fun β l ↦
    let u : Fin M → ℂ := fun γ ↦ uTilde γ - (l γ : ℂ)
    offShellBetheScalar w u c • spinLoweringOp 0
      (((((-c) / (w 0 - u β - c)) * (∏ k : Fin N, (w k.succ - u β) / (w k.succ - u β - c)) *
        ∏ γ ∈ Finset.univ.erase β, (u γ - u β - c) / (u γ - u β))) •
        subBProd w u c ((List.finRange N).map Fin.succ) hndTail (Finset.univ.erase β)
          (fun _ _ _ _ hne ↦ lattice_sub_ne_c uTilde c huuc l hne) refVacuum)
  let R0 : (Fin M → ℤ) → QubitSpace (N + 1) := fun l ↦
    let u : Fin M → ℂ := fun β ↦ uTilde β - (l β : ℂ)
    (offShellBetheScalar wRot u c *
      ∏ γ : Fin M, (wRot (Fin.last N) - u γ) / (wRot (Fin.last N) - u γ - c)) •
      subBProd wRot u c ((List.finRange N).map Fin.castSucc) hndInit Finset.univ
        (fun _ _ _ _ hne ↦ lattice_sub_ne_c uTilde c huuc l hne) refVacuum
  let R : Fin M → (Fin M → ℤ) → QubitSpace (N + 1) := fun β l ↦
    let u : Fin M → ℂ := fun γ ↦ uTilde γ - (l γ : ℂ)
    offShellBetheScalar wRot u c • spinLoweringOp (Fin.last N)
      (((((-c) / (wRot (Fin.last N) - u β - c)) *
        ∏ γ ∈ Finset.univ.erase β, ((wRot (Fin.last N) - u γ) /
          (wRot (Fin.last N) - u γ - c)) * ((u γ - u β + c) / (u γ - u β)))) •
        subBProd wRot u c ((List.finRange N).map Fin.castSucc) hndInit (Finset.univ.erase β)
          (fun _ _ _ _ hne ↦ lattice_sub_ne_c uTilde c huuc l hne) refVacuum)
  have hT0_sum : Summable T0 := summable_tail_zero_term w uTilde c hc hNM hwu hwuc huuc huuc1 huuc2
  have hT_sum : ∀ β, Summable (T β) :=
    summable_tail_magnon_term w uTilde c hc hNM hwu hwuc huu_nz huuc huuc1 huuc2
  let CL := LinearMap.toContinuousLinearMap (cycShiftLeftOp (N + 1))
  have hCL_T0_sum : Summable (fun l ↦ CL (T0 l)) := CL.summable hT0_sum
  have hCL_T_sum : ∀ β, Summable (fun l ↦ CL (T β l)) := fun β ↦ CL.summable (hT_sum β)
  have hR0_eq : ∀ l, CL (T0 l) = R0 l := fun l ↦ by
    let u : Fin M → ℂ := fun β ↦ uTilde β - (l β : ℂ)
    have hgam := cyclic_gamma_zero_eq w u c
      (fun β ↦ by rw [show w 0 - 1 - u β = w 0 - uTilde β + ((l β - 1 : ℤ) : ℂ) by
        dsimp [u]; push_cast; ring]; exact hwu 0 β (l β - 1))
      (fun β ↦ by rw [show w 0 - 1 - u β - c = w 0 - uTilde β - c + ((l β - 1 : ℤ) : ℂ) by
        dsimp [u]; push_cast; ring]; exact hwuc 0 β (l β - 1))
    have hc_sub := cycShiftLeftOp_subBProd_tail w wRot u c (fun k ↦ by simp [wRot]) Finset.univ
      (fun _ _ _ _ hne ↦ lattice_sub_ne_c uTilde c huuc l hne)
    dsimp only [CL, T0, R0]
    rw [LinearMap.coe_toContinuousLinearMap', map_smul, hc_sub, ← hgam]
  have hR_eq : ∀ β l, R β (l + Pi.single β 1) = CL (T β l) := fun β l ↦ by
    let l' := l + Pi.single β 1
    let u : Fin M → ℂ := fun γ ↦ uTilde γ - (l γ : ℂ)
    let u' : Fin M → ℂ := fun γ ↦ uTilde γ - (l' γ : ℂ)
    have hsc := cyclic_magnon_scalar_eq w uTilde c hwu hwuc huu_nz huuc huuc1 huuc2 β l
    have hc_sub := cycShiftLeftOp_subBProd_tail w wRot u c (fun k ↦ by simp [wRot])
      (Finset.univ.erase β) (fun _ _ _ _ hne ↦ lattice_sub_ne_c uTilde c huuc l hne)
    have hcong : subBProd wRot u' c ((List.finRange N).map Fin.castSucc) hndInit
        (Finset.univ.erase β) (fun _ _ _ _ hne ↦ lattice_sub_ne_c uTilde c huuc l' hne) =
        subBProd wRot u c ((List.finRange N).map Fin.castSucc) hndInit (Finset.univ.erase β)
          (fun _ _ _ _ hne ↦ lattice_sub_ne_c uTilde c huuc l hne) :=
      subBProd_congr_u wRot c _ hndInit _ (fun γ hγ ↦ by
        simp [u', u, l', Finset.ne_of_mem_erase hγ]) _ _
    have hspin : cycShiftLeftOp (N + 1) (spinLoweringOp 0
        (subBProd w u c ((List.finRange N).map Fin.succ) hndTail (Finset.univ.erase β)
          (fun _ _ _ _ hne ↦ lattice_sub_ne_c uTilde c huuc l hne) refVacuum)) =
        spinLoweringOp (Fin.last N) (subBProd wRot u c ((List.finRange N).map Fin.castSucc)
          hndInit (Finset.univ.erase β)
          (fun _ _ _ _ hne ↦ lattice_sub_ne_c uTilde c huuc l hne) refVacuum) := by
      have hm := cycShiftLeftOp_mul_spinLoweringOp (N := N + 1) 0
      rw [cycSuccPerm_symm_zero] at hm
      rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, hm, Module.End.mul_eq_comp,
        LinearMap.comp_apply, hc_sub]
    dsimp only [CL, R, T]
    rw [LinearMap.coe_toContinuousLinearMap', map_smul, map_smul, map_smul, map_smul,
      smul_smul, smul_smul, hcong, hspin, hsc]
  have hR0_sum : Summable R0 := hCL_T0_sum.congr hR0_eq
  have hR_sum : ∀ β, Summable (R β) := fun β ↦
    (Equiv.summable_iff (Equiv.addRight (Pi.single β 1))).mp
      ((hCL_T_sum β).congr fun l ↦ (hR_eq β l).symm)
  have hT_split : ∀ l, offShellBetheTerm w uTilde c l = T0 l + ∑ β : Fin M, T β l := fun l ↦ by
    let u : Fin M → ℂ := fun β ↦ uTilde β - (l β : ℂ)
    have h_ab := abaBSetProd_eq_tail w u c (lattice_inj_of_ne_int uTilde huu_nz l)
      (fun _ _ hne ↦ lattice_sub_ne_c uTilde c huuc l hne)
      (fun i β ↦ lattice_w_sub_ne_c w uTilde c hwuc l i β) Finset.univ
    rw [offShellBetheTerm_def, abaBProd_eq_abaBSetProd_univ, h_ab, smul_add, map_sum,
      Finset.smul_sum]
  have hR_split : ∀ l, offShellBetheTerm wRot uTilde c l = R0 l + ∑ β : Fin M, R β l := fun l ↦ by
    let u : Fin M → ℂ := fun β ↦ uTilde β - (l β : ℂ)
    have h_ab := abaBSetProd_eq_init wRot u c (lattice_inj_of_ne_int uTilde huu_nz l)
      (fun _ _ hne ↦ lattice_sub_ne_c uTilde c huuc l hne)
      (fun i β ↦ lattice_w_sub_ne_c wRot uTilde c hwuc_rot l i β) Finset.univ
    rw [offShellBetheTerm_def, abaBProd_eq_abaBSetProd_univ, h_ab, smul_add, smul_smul, map_sum,
      Finset.smul_sum]
  have hs_w := offShellBetheTerm_summable w uTilde c hc hNM hwu hwuc huuc1 huuc2
  rw [offShellBetheQKZ_def, offShellBetheQKZ_def]
  change CL (∑' l, offShellBetheTerm w uTilde c l) = ∑' l, offShellBetheTerm wRot uTilde c l
  rw [CL.map_tsum hs_w, tsum_congr fun l ↦ by rw [hT_split l, map_add, map_sum],
    tsum_congr hR_split, Summable.tsum_add hCL_T0_sum (summable_sum fun β _ ↦ hCL_T_sum β),
    Summable.tsum_add hR0_sum (summable_sum fun β _ ↦ hR_sum β),
    Summable.tsum_finsetSum (fun β _ ↦ hCL_T_sum β), Summable.tsum_finsetSum (fun β _ ↦ hR_sum β)]
  congr 1
  · exact tsum_congr hR0_eq
  · refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [← Equiv.tsum_eq (Equiv.addRight (Pi.single β 1)) (R β)]
    exact tsum_congr fun l ↦ (hR_eq β l).symm

end CyclicShiftEquation

section QKZTransportAndDifferenceEquation

/-- Rational XXX quantum Knizhnik--Zamolodchikov (qKZ) transport operator $Z_j(w; c)$ on
`QubitSpace N`:
$Z_j(w; c) = \prod_{k > j}^{\longrightarrow} R_{j,k}(w_k - w_j + 1, c)\,
\prod_{k < j}^{\longrightarrow} R_{j,k}(w_k - w_j, c)$. -/
noncomputable def qkzTransportOp {N : ℕ} (w : Fin N → ℂ) (c : ℂ) (j : Fin N) :
    Module.End ℂ (QubitSpace N) :=
  ((List.finRange N).drop (j.val + 1)).foldl
      (fun T k ↦ T * xxxRMatrix (w k - w j + 1) c j k) 1 *
    ((List.finRange N).take j.val).foldl (fun T k ↦ T * xxxRMatrix (w k - w j) c j k) 1

lemma qkzTransportOp_def {N : ℕ} (w : Fin N → ℂ) (c : ℂ) (j : Fin N) :
    qkzTransportOp w c j =
      ((List.finRange N).drop (j.val + 1)).foldl
          (fun T k ↦ T * xxxRMatrix (w k - w j + 1) c j k) 1 *
        ((List.finRange N).take j.val).foldl (fun T k ↦ T * xxxRMatrix (w k - w j) c j k) 1 := by
  rfl

private lemma rLegProd_comm_disjoint_map {N : ℕ} (c : ℂ) {j k : Fin N} (hjk : j ≠ k)
    (ms₁ ms₂ : List (Fin N)) (f g : Fin N → ℂ)
    (hs₁ : ∀ m ∈ ms₁, m ≠ j ∧ m ≠ k) (hs₂ : ∀ m ∈ ms₂, m ≠ j ∧ m ≠ k)
    (hdisj : ∀ m ∈ ms₁, m ∉ ms₂) :
    rLegProd j c (ms₁.map fun m ↦ (m, f m)) * rLegProd k c (ms₂.map fun m ↦ (m, g m)) =
      rLegProd k c (ms₂.map fun m ↦ (m, g m)) * rLegProd j c (ms₁.map fun m ↦ (m, f m)) :=
  rLegProd_comm_disjoint c hjk _ _
    (fun _ hp ↦ by rcases List.mem_map.mp hp with ⟨m, hm, rfl⟩; exact (hs₁ m hm).1)
    (fun _ hp ↦ by rcases List.mem_map.mp hp with ⟨m, hm, rfl⟩; exact (hs₁ m hm).2)
    (fun _ hp ↦ by rcases List.mem_map.mp hp with ⟨m, hm, rfl⟩; exact (hs₂ m hm).1)
    fun _ hp₁ _ hp₂ heq ↦ by
      rcases List.mem_map.mp hp₁ with ⟨m₁, hm₁, rfl⟩
      rcases List.mem_map.mp hp₂ with ⟨m₂, hm₂, rfl⟩
      dsimp only at heq; rw [heq] at hm₁; exact hdisj m₂ hm₁ hm₂

private lemma qkzTransportOp_comm_lt {N : ℕ} (w : Fin N → ℂ) (c : ℂ) {j k : Fin N}
    (hlt : j < k) (h1 : w k - w j ≠ c) (h2 : w k - w j ≠ -c)
    (h3 : w k - w j + 1 ≠ c) (h4 : w k - w j + 1 ≠ -c) :
    qkzTransportOp (Function.update w k (w k - 1)) c j * qkzTransportOp w c k =
      qkzTransportOp (Function.update w j (w j - 1)) c k * qkzTransportOp w c j := by
  have hjk := ne_of_lt hlt
  let L := (List.finRange N).take j.val
  let A := ((List.finRange N).take k.val).drop (j.val + 1)
  let U := (List.finRange N).drop (k.val + 1)
  obtain ⟨hTk, hDj⟩ := finRange_split_lt hlt
  have hL_lt : ∀ m ∈ L, m < j := fun m hm ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
    rw [List.length_take, List.length_finRange, Nat.min_eq_left j.isLt.le] at hi
    rw [Fin.lt_def]; simp only [L, List.getElem_take, List.getElem_finRange]; change i < j.val;
        omega
  have hA_bt : ∀ m ∈ A, j < m ∧ m < k := fun m hm ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
    rw [List.length_drop, List.length_take, List.length_finRange, Nat.min_eq_left k.isLt.le] at hi
    rw [Fin.lt_def, Fin.lt_def]
    simp only [A, List.getElem_drop, List.getElem_take, List.getElem_finRange]
    exact ⟨by change j.val < j.val + 1 + i; omega, by change j.val + 1 + i < k.val; omega⟩
  have hU_gt : ∀ m ∈ U, k < m := fun m hm ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
    rw [List.length_drop, List.length_finRange] at hi; rw [Fin.lt_def]
    simp only [U, List.getElem_drop, List.getElem_finRange]; change k.val < k.val + 1 + i; omega
  have hA_ne : ∀ m ∈ A, m ≠ j ∧ m ≠ k := fun m hm ↦
    ⟨ne_of_gt (hA_bt m hm).1, ne_of_lt (hA_bt m hm).2⟩
  have hUL_ne : ∀ m ∈ U ++ L, m ≠ j ∧ m ≠ k := fun m hm ↦ (List.mem_append.mp hm).elim
    (fun hmU ↦ ⟨ne_of_gt (lt_trans hlt (hU_gt m hmU)), ne_of_gt (hU_gt m hmU)⟩)
    (fun hmL ↦ ⟨ne_of_lt (hL_lt m hmL), ne_of_lt (lt_trans (hL_lt m hmL) hlt)⟩)
  have hANodup : A.Nodup := (List.nodup_finRange N).take.drop
  have hULNodup : (U ++ L).Nodup := List.nodup_append.mpr
    ⟨(List.nodup_finRange N).drop, (List.nodup_finRange N).take, fun m hmU n hmL heq ↦
      absurd (lt_trans (hL_lt n hmL) (lt_trans hlt (hU_gt m hmU)))
        (by subst heq; exact lt_irrefl m)⟩
  have hA_disj : ∀ m ∈ A, m ∉ U ++ L := fun m hmA hmUL ↦ (List.mem_append.mp hmUL).elim
    (fun hmU ↦ lt_asymm (hA_bt m hmA).2 (hU_gt m hmU))
      (fun hmL ↦ lt_asymm (hA_bt m hmA).1 (hL_lt m hmL))
  let a : Fin N → ℂ := fun m ↦ if j < m then w m - w j + 1 else w m - w j
  let b : Fin N → ℂ := fun m ↦ if k < m then w m - w k + 1 else w m - w k
  have hrf : ∀ (s : Fin N) (f : Fin N → ℂ) (ms : List (Fin N)),
      ms.foldl (fun T m ↦ T * xxxRMatrix (f m) c s m) 1 = rLegProd s c (ms.map fun m ↦ (m, f m)) :=
    fun s f ms ↦ by simp [rLegProd_def, List.foldl_map]
  have hZj_wk : qkzTransportOp (Function.update w k (w k - 1)) c j =
      rLegProd j c (A.map fun m ↦ (m, a m)) * xxxRMatrix (w k - w j) c j k *
        rLegProd j c ((U ++ L).map fun m ↦ (m, a m)) := by
    rw [qkzTransportOp_def, hDj, hrf, hrf, List.map_append, List.map_cons, rLegProd_append,
      rLegProd_cons, List.map_append, rLegProd_append]
    dsimp only; rw [Function.update_of_ne hjk, Function.update_self,
      show w k - 1 - w j + 1 = w k - w j by ring,
      rLegProd_map_congr (g := a) j c A (fun m hm ↦ by
        rw [Function.update_of_ne (hA_ne m hm).2]; simp [a, (hA_bt m hm).1]),
      rLegProd_map_congr (g := a) j c U (fun m hm ↦ by
        rw [Function.update_of_ne (ne_of_gt (hU_gt m hm))]; simp [a, lt_trans hlt (hU_gt m hm)]),
      rLegProd_map_congr (g := a) j c L (fun m hm ↦ by
        rw [Function.update_of_ne (ne_of_lt (lt_trans (hL_lt m hm) hlt))]
        simp [a, not_lt.mpr (le_of_lt (hL_lt m hm))])]
    simp only [mul_assoc]
  have hZk_w : qkzTransportOp w c k = rLegProd k c ((U ++ L).map fun m ↦ (m, b m)) *
      xxxRMatrix (-(w k - w j)) c k j * rLegProd k c (A.map fun m ↦ (m, b m)) := by
    rw [qkzTransportOp_def, hTk, hrf, hrf, List.map_append, List.map_cons, rLegProd_append,
      rLegProd_cons, List.map_append, rLegProd_append]
    dsimp only; rw [rLegProd_map_congr (g := b) k c U (fun m hm ↦ by simp [b, hU_gt m hm]),
      rLegProd_map_congr (g := b) k c L (fun m hm ↦ by
        simp [b, not_lt.mpr (le_of_lt (lt_trans (hL_lt m hm) hlt))]),
      rLegProd_map_congr (g := b) k c A (fun m hm ↦ by
        simp [b, not_lt.mpr (le_of_lt (hA_bt m hm).2)]),
      show w j - w k = -(w k - w j) by ring]; simp only [mul_assoc]
  have hZk_wj : qkzTransportOp (Function.update w j (w j - 1)) c k =
      rLegProd k c ((U ++ L).map fun m ↦ (m, b m)) * xxxRMatrix (w j - 1 - w k) c k j *
        rLegProd k c (A.map fun m ↦ (m, b m)) := by
    rw [qkzTransportOp_def, hTk, hrf, hrf, List.map_append, List.map_cons, rLegProd_append,
      rLegProd_cons, List.map_append, rLegProd_append]
    dsimp only; rw [Function.update_of_ne hjk.symm, Function.update_self,
      rLegProd_map_congr (g := b) k c U (fun m hm ↦ by
        rw [Function.update_of_ne (ne_of_gt (lt_trans hlt (hU_gt m hm)))]; simp [b, hU_gt m hm]),
      rLegProd_map_congr (g := b) k c L (fun m hm ↦ by
        rw [Function.update_of_ne (ne_of_lt (hL_lt m hm))]
        simp [b, not_lt.mpr (le_of_lt (lt_trans (hL_lt m hm) hlt))]),
      rLegProd_map_congr (g := b) k c A (fun m hm ↦ by
        rw [Function.update_of_ne (hA_ne m hm).1]; simp [b, not_lt.mpr (le_of_lt (hA_bt m hm).2)])]
    simp only [mul_assoc]
  have hZj_w : qkzTransportOp w c j = rLegProd j c (A.map fun m ↦ (m, a m)) *
      xxxRMatrix (-(w j - 1 - w k)) c j k * rLegProd j c ((U ++ L).map fun m ↦ (m, a m)) := by
    rw [qkzTransportOp_def, hDj, hrf, hrf, List.map_append, List.map_cons, rLegProd_append,
      rLegProd_cons, List.map_append, rLegProd_append]
    dsimp only; rw [rLegProd_map_congr (g := a) j c A (fun m hm ↦ by simp [a, (hA_bt m hm).1]),
      rLegProd_map_congr (g := a) j c U (fun m hm ↦ by simp [a, lt_trans hlt (hU_gt m hm)]),
      rLegProd_map_congr (g := a) j c L (fun m hm ↦ by
        simp [a, not_lt.mpr (le_of_lt (hL_lt m hm))]),
      show -(w j - 1 - w k) = w k - w j + 1 by ring]; simp only [mul_assoc]
  have hslide_UL := rLegProd_ybe_slide c hjk (U ++ L) hULNodup hUL_ne a b (w k - w j) fun m hm ↦ by
    rcases List.mem_append.mp hm with hmU | hmL
    · simp only [a, b, hU_gt m hmU, lt_trans hlt (hU_gt m hmU), ↓reduceIte]; ring
    · simp only [a, b, not_lt.mpr (le_of_lt (hL_lt m hmL)),
        not_lt.mpr (le_of_lt (lt_trans (hL_lt m hmL) hlt)), ↓reduceIte]; ring
  have hslide_A := rLegProd_ybe_slide c hjk.symm A hANodup (fun m hm ↦ (hA_ne m hm).symm)
    b a (w j - 1 - w k) fun m hm ↦ by
      simp only [a, b, (hA_bt m hm).1, not_lt.mpr (le_of_lt (hA_bt m hm).2), ↓reduceIte]; ring
  have hcomm_A_UL := rLegProd_comm_disjoint_map c hjk A (U ++ L) a b hA_ne hUL_ne hA_disj
  have hcomm_UL_A := rLegProd_comm_disjoint_map c hjk (U ++ L) A a b hUL_ne hA_ne
    (fun m hmUL hmA ↦ hA_disj m hmA hmUL)
  have hunit1 : xxxRMatrix (w k - w j) c j k * xxxRMatrix (-(w k - w j)) c k j = 1 := by
    rw [xxxRMatrix_comm_indices (-(w k - w j)) c k j]; exact xxxRMatrix_mul_neg h1 h2 j k
  have hunit2 : xxxRMatrix (w j - 1 - w k) c k j * xxxRMatrix (-(w j - 1 - w k)) c j k = 1 := by
    rw [xxxRMatrix_comm_indices (w j - 1 - w k) c k j]
    exact xxxRMatrix_mul_neg (fun h ↦ h4 (by linear_combination -h))
      (fun h ↦ h3 (by linear_combination -h)) j k
  calc qkzTransportOp (Function.update w k (w k - 1)) c j * qkzTransportOp w c k
      = rLegProd j c (A.map fun m ↦ (m, a m)) *
          (xxxRMatrix (w k - w j) c j k * rLegProd j c ((U ++ L).map fun m ↦ (m, a m)) *
            rLegProd k c ((U ++ L).map fun m ↦ (m, b m))) *
          xxxRMatrix (-(w k - w j)) c k j * rLegProd k c (A.map fun m ↦ (m, b m)) := by
        rw [hZj_wk, hZk_w]; simp only [mul_assoc]
    _ = rLegProd j c (A.map fun m ↦ (m, a m)) * rLegProd k c ((U ++ L).map fun m ↦ (m, b m)) *
          rLegProd j c ((U ++ L).map fun m ↦ (m, a m)) *
          (xxxRMatrix (w k - w j) c j k * xxxRMatrix (-(w k - w j)) c k j) *
          rLegProd k c (A.map fun m ↦ (m, b m)) := by rw [hslide_UL]; simp only [mul_assoc]
    _ = (rLegProd j c (A.map fun m ↦ (m, a m)) * rLegProd k c ((U ++ L).map fun m ↦ (m, b m))) *
          (rLegProd j c ((U ++ L).map fun m ↦ (m, a m)) *
            rLegProd k c (A.map fun m ↦ (m, b m))) := by
        rw [hunit1, mul_one]; simp only [mul_assoc]
    _ = rLegProd k c ((U ++ L).map fun m ↦ (m, b m)) *
          ((rLegProd j c (A.map fun m ↦ (m, a m)) * rLegProd k c (A.map fun m ↦ (m, b m))) *
            (xxxRMatrix (w j - 1 - w k) c k j * xxxRMatrix (-(w j - 1 - w k)) c j k)) *
          rLegProd j c ((U ++ L).map fun m ↦ (m, a m)) := by
        rw [hcomm_A_UL, hcomm_UL_A, hunit2, mul_one]; simp only [mul_assoc]
    _ = rLegProd k c ((U ++ L).map fun m ↦ (m, b m)) *
          (xxxRMatrix (w j - 1 - w k) c k j * rLegProd k c (A.map fun m ↦ (m, b m)) *
            rLegProd j c (A.map fun m ↦ (m, a m))) *
          xxxRMatrix (-(w j - 1 - w k)) c j k * rLegProd j c ((U ++ L).map fun m ↦ (m, a m)) := by
        simp only [← mul_assoc]; congr 2; simp only [mul_assoc, ← hslide_A]
    _ = _ := by rw [hZk_wj, hZj_w]; simp only [mul_assoc]

/-- Discrete zero-curvature (qKZ consistency) relation for `qkzTransportOp`: for distinct sites
`j ≠ k` away from the $R$-matrix poles, shifting $w_k$ by $-1$ then applying $Z_j$ equals shifting
$w_j$ by $-1$ then applying $Z_k$. -/
theorem qkzTransportOp_comm {N : ℕ} (w : Fin N → ℂ) (c : ℂ) {j k : Fin N} (hjk : j ≠ k)
    (h1 : w k - w j ≠ c) (h2 : w k - w j ≠ -c)
    (h3 : j < k → w k - w j + 1 ≠ c ∧ w k - w j + 1 ≠ -c)
    (h4 : k < j → w j - w k + 1 ≠ c ∧ w j - w k + 1 ≠ -c) :
    qkzTransportOp (Function.update w k (w k - 1)) c j * qkzTransportOp w c k =
      qkzTransportOp (Function.update w j (w j - 1)) c k * qkzTransportOp w c j := by
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · exact qkzTransportOp_comm_lt w c hlt h1 h2 (h3 hlt).1 (h3 hlt).2
  · exact (qkzTransportOp_comm_lt w c hgt (fun h ↦ h2 (by linear_combination -h))
      (fun h ↦ h1 (by linear_combination -h)) (h4 hgt).1 (h4 hgt).2).symm

private def shiftStepVec {N : ℕ} (w : Fin (N + 1) → ℂ) (m : ℕ) (hm : m ≤ N) :
    Fin (N + 1) → ℂ := fun i ↦
  if h : i.val < m then w ⟨i.val + 1, by omega⟩ else if i.val = m then w 0 - 1 else w i

private lemma offShellBetheQKZ_solves_qkz_zero {N M : ℕ} (w : Fin (N + 1) → ℂ)
    (uTilde : Fin M → ℂ) (c : ℂ) (hc : c.re < 0) (hNM : 2 * (M - 1) < N + 1)
    (hwu : ∀ (i : Fin (N + 1)) (β : Fin M) (n : ℤ), w i - uTilde β + n ≠ 0)
    (hwuc : ∀ (i : Fin (N + 1)) (β : Fin M) (n : ℤ), w i - uTilde β - c + n ≠ 0)
    (huu_nz : ∀ β γ : Fin M, β ≠ γ → ∀ n : ℤ, uTilde γ - uTilde β + n ≠ 0)
    (huuc : ∀ β γ : Fin M, β ≠ γ → ∀ n : ℤ, uTilde γ - uTilde β - c + n ≠ 0)
    (huuc1 : ∀ i j : Fin M, i < j → ∀ n : ℤ, uTilde i - uTilde j - c + n ≠ 0)
    (huuc2 : ∀ i j : Fin M, i < j → ∀ n : ℤ, uTilde i - uTilde j + c + 1 + n ≠ 0)
    (hw_diff : ∀ k : Fin (N + 1), k ≠ 0 → w k - w 0 + 1 ≠ c ∧ w k - w 0 + 1 ≠ -c) :
    offShellBetheQKZ (Function.update w 0 (w 0 - 1)) uTilde c =
      qkzTransportOp w c 0 (offShellBetheQKZ w uTilde c) := by
  have hstep_wu : ∀ (m : ℕ) (hm : m ≤ N) (i : Fin (N + 1)) (β : Fin M) (n : ℤ),
      shiftStepVec w m hm i - uTilde β + n ≠ 0 := fun m hm i β n ↦ by
    dsimp [shiftStepVec]; split_ifs
    · exact hwu ⟨i.val + 1, by omega⟩ β n
    · rw [show w 0 - 1 - uTilde β + n = w 0 - uTilde β + ((n - 1 : ℤ) : ℂ) by push_cast; ring]
      exact hwu 0 β (n - 1)
    · exact hwu i β n
  have hstep_wuc : ∀ (m : ℕ) (hm : m ≤ N) (i : Fin (N + 1)) (β : Fin M) (n : ℤ),
      shiftStepVec w m hm i - uTilde β - c + n ≠ 0 := fun m hm i β n ↦ by
    dsimp [shiftStepVec]; split_ifs
    · exact hwuc ⟨i.val + 1, by omega⟩ β n
    · rw [show w 0 - 1 - uTilde β - c + n =
        w 0 - uTilde β - c + ((n - 1 : ℤ) : ℂ) by push_cast; ring]
      exact hwuc 0 β (n - 1)
    · exact hwuc i β n
  have hslide : ∀ (r : ℕ) (hr : r ≤ N) (k : Fin (N + 1)), r < k.val → ∀ u : ℂ,
      ((List.finRange r).foldl (fun T (i : Fin r) ↦
          T * siteSwapOp ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩) (1 : Module.End ℂ (QubitSpace (N +
            1)))) *
          xxxRMatrix u c ⟨r, by omega⟩ k =
        xxxRMatrix u c 0 k * ((List.finRange r).foldl (fun T (i : Fin r) ↦
          T * siteSwapOp ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩) (1 : Module.End ℂ (QubitSpace (N +
            1)))) := by
    intro r hr k hrk u; induction r with
    | zero => simp
    | succ r ih =>
      rw [List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp only [List.foldl_map, Fin.val_castSucc, Fin.val_last]
      have hsw := siteSwapOp_mul_xxxRMatrix
        (i := ⟨r + 1, by omega⟩) (j := ⟨r, by omega⟩) (k := k)
        (Fin.ne_of_val_ne (by dsimp; omega))
        (Fin.ne_of_val_ne (by dsimp; omega))
        (Fin.ne_of_val_ne (by dsimp; omega)) u c
      rw [siteSwapOp_comm_indices ⟨r + 1, by omega⟩ ⟨r, by omega⟩] at hsw
      rw [mul_assoc, hsw, ← mul_assoc, ih (by omega) (by omega), mul_assoc]
  have hmain : ∀ (m : ℕ) (hm : m ≤ N),
      offShellBetheQKZ (Function.update w 0 (w 0 - 1)) uTilde c =
        (((List.finRange m).foldl (fun T (i : Fin m) ↦
            T * xxxRMatrix (w ⟨i.val + 1, by omega⟩ - w 0 + 1) c 0 ⟨i.val + 1, by omega⟩)
            (1 : Module.End ℂ (QubitSpace (N + 1)))) *
          ((List.finRange m).foldl (fun T (i : Fin m) ↦
            T * siteSwapOp ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩)
            (1 : Module.End ℂ (QubitSpace (N + 1)))))
          (offShellBetheQKZ (shiftStepVec w m hm) uTilde c) := by
    intro m hm; induction m with
    | zero =>
      have h0 : shiftStepVec w 0 (Nat.zero_le N) = Function.update w 0 (w 0 - 1) := by
        ext i; dsimp [shiftStepVec]
        by_cases hi : i = 0
        · subst hi; simp
        · simp [hi]
      rw [h0]; simp
    | succ m ih =>
      have hm0 : m ≤ N := Nat.le_of_lt hm
      let i : Fin (N + 1) := ⟨m, by omega⟩; let k : Fin (N + 1) := ⟨m + 1, by omega⟩
      have hk0 : k ≠ 0 := Fin.ne_of_val_ne (by dsimp [k]; omega)
      have hnext : shiftStepVec w (m + 1) hm = (shiftStepVec w m hm0) ∘ Equiv.swap i k := by
        ext x; dsimp [shiftStepVec, Function.comp_apply]
        by_cases hx1 : x.val < m
        · rw [Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by dsimp [i]; omega))
            (Fin.ne_of_val_ne (by dsimp [k]; omega))]; simp [hx1, show x.val < m + 1 by omega]
        · by_cases hx2 : x.val = m
          · rw [show x = i from Fin.ext hx2, Equiv.swap_apply_left]
            simp [i, k, show ¬ m + 1 < m by omega]
          · by_cases hx3 : x.val = m + 1
            · rw [show x = k from Fin.ext hx3, Equiv.swap_apply_right]; simp [i, k]
            · rw [Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by dsimp [i]; omega))
                (Fin.ne_of_val_ne (by dsimp [k]; omega))]
              simp [hx1, hx2, hx3, show ¬ x.val < m + 1 by omega]
      have hvi : shiftStepVec w m hm0 i = w 0 - 1 := by simp [shiftStepVec, i]
      have hvk : shiftStepVec w m hm0 k = w k := by simp [shiftStepVec, k]
      have hd1 : shiftStepVec w m hm0 i - shiftStepVec w m hm0 k ≠ c := by
        rw [hvi, hvk]; exact fun h ↦ (hw_diff k hk0).2 (by linear_combination -h)
      have hi1 : i.val + 1 < N + 1 := by dsimp [i]; omega
      have hsw := xxxRMatrix_mul_offShellBetheQKZ (shiftStepVec w m hm0) uTilde c i hi1
        hc hNM hd1 (hstep_wu m hm0) (hstep_wuc m hm0) huuc1 huuc2
      dsimp only at hsw
      rw [show (⟨i.val + 1, hi1⟩ : Fin (N + 1)) = k from rfl, hvi, hvk, ← hnext] at hsw
      have hmul : offShellBetheQKZ (shiftStepVec w m hm0) uTilde c =
          (xxxRMatrix (w k - w 0 + 1) c i k * siteSwapOp i k)
            (offShellBetheQKZ (shiftStepVec w (m + 1) hm) uTilde c) := by
        have h1 := congrArg (xxxRMatrix (w k - w 0 + 1) c i k) hsw
        have hinv : xxxRMatrix (w k - w 0 + 1) c i k * xxxRMatrix (w 0 - 1 - w k) c i k = 1 := by
          rw [show w 0 - 1 - w k = -(w k - w 0 + 1) by ring]
          exact xxxRMatrix_mul_neg (hw_diff k hk0).1 (hw_diff k hk0).2 i k
        rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, hinv, Module.End.one_eq_id,
          LinearMap.id_apply] at h1; exact h1
      rw [ih hm0, hmul, ← LinearMap.comp_apply, ← Module.End.mul_eq_comp]; congr 1
      have hdrop_r : (List.finRange (m + 1)).foldl (fun T (x : Fin (m + 1)) ↦
            T * xxxRMatrix (w ⟨x.val + 1, by omega⟩ - w 0 + 1) c 0 ⟨x.val + 1, by omega⟩)
            (1 : Module.End ℂ (QubitSpace (N + 1))) =
          (List.finRange m).foldl (fun T (x : Fin m) ↦
            T * xxxRMatrix (w ⟨x.val + 1, by omega⟩ - w 0 + 1) c 0 ⟨x.val + 1, by omega⟩)
            (1 : Module.End ℂ (QubitSpace (N + 1))) * xxxRMatrix (w k - w 0 + 1) c 0 k := by
        rw [List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_map]; rfl
      have hdrop_s : (List.finRange (m + 1)).foldl (fun T (x : Fin (m + 1)) ↦
            T * siteSwapOp ⟨x.val, by omega⟩ ⟨x.val + 1, by omega⟩)
            (1 : Module.End ℂ (QubitSpace (N + 1))) =
          (List.finRange m).foldl (fun T (x : Fin m) ↦
            T * siteSwapOp ⟨x.val, by omega⟩ ⟨x.val + 1, by omega⟩)
            (1 : Module.End ℂ (QubitSpace (N + 1))) * siteSwapOp i k := by
        rw [List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_map]; rfl
      rw [hdrop_r, hdrop_s]
      have hsl := hslide m hm0 k (by simp [k]) (w k - w 0 + 1)
      rw [show (⟨m, hm0.trans_lt (Nat.lt_succ_self N)⟩ : Fin (N + 1)) = i from rfl] at hsl
      let Fr := (List.finRange m).foldl (fun T (x : Fin m) ↦
        T * xxxRMatrix (w ⟨x.val + 1, by omega⟩ - w 0 + 1) c 0 ⟨x.val + 1, by omega⟩)
        (1 : Module.End ℂ (QubitSpace (N + 1)))
      let Fs := (List.finRange m).foldl (fun T (x : Fin m) ↦
        T * siteSwapOp ⟨x.val, by omega⟩ ⟨x.val +
            1, by omega⟩) (1 : Module.End ℂ (QubitSpace (N + 1)))
      change Fr * Fs * (xxxRMatrix (w k - w 0 + 1) c i k * siteSwapOp i k) =
        (Fr * xxxRMatrix (w k - w 0 + 1) c 0 k) * (Fs * siteSwapOp i k)
      calc Fr * Fs * (xxxRMatrix (w k - w 0 + 1) c i k * siteSwapOp i k)
          = Fr * (Fs * xxxRMatrix (w k - w 0 + 1) c i k) * siteSwapOp i k := by
            simp only [mul_assoc]
        _ = _ := by rw [hsl]; simp only [mul_assoc]; dsimp only [Fr, Fs]
  have hN := hmain N le_rfl
  have hcyc : ((List.finRange N).foldl (fun T (i : Fin N) ↦
        T * siteSwapOp ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩)
        (1 : Module.End ℂ (QubitSpace (N + 1)))) = cycShiftRightOp (N + 1) := by
    rw [show (fun T (i : Fin N) ↦ T * siteSwapOp ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩) =
      (fun T (i : Fin N) ↦ T * siteSwapOp i.castSucc i.succ) from funext fun _ ↦ funext fun _ ↦ rfl,
      prod_adjacent_siteSwapOp_eq_cycShiftRightOp N]
  have hwrot : shiftStepVec w N le_rfl = Fin.snoc (fun k : Fin N ↦ w k.succ) (w 0 - 1) := by
    ext i; refine i.lastCases (by simp [shiftStepVec]) fun k ↦ by
      simp only [shiftStepVec, Fin.snoc_castSucc, Fin.val_castSucc, k.isLt, ↓reduceDIte]
      exact congrArg w (Fin.ext rfl)
  have hq : ((List.finRange N).foldl (fun T (i : Fin N) ↦
        T * xxxRMatrix (w ⟨i.val + 1, by omega⟩ - w 0 + 1) c 0 ⟨i.val + 1, by omega⟩)
        (1 : Module.End ℂ (QubitSpace (N + 1)))) = qkzTransportOp w c 0 := by
    rw [qkzTransportOp_def, Fin.val_zero, List.take_zero, List.foldl_nil, mul_one,
      show (List.finRange (N + 1)).drop 1 = (List.finRange N).map Fin.succ by
        rw [List.finRange_succ, List.drop_succ_cons, List.drop_zero], List.foldl_map]; rfl
  have hcyc_eq := offShellBetheQKZ_cyclic w uTilde c hc hNM hwu hwuc huu_nz huuc huuc1 huuc2
  dsimp only at hcyc_eq
  have hlr : cycShiftRightOp (N + 1) (cycShiftLeftOp (N + 1) (offShellBetheQKZ w uTilde c)) =
      offShellBetheQKZ w uTilde c := by
    rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, cycShiftRightOp_mul_cycShiftLeftOp,
      Module.End.one_eq_id, LinearMap.id_apply]
  rw [hq, hcyc, hwrot, Module.End.mul_eq_comp, LinearMap.comp_apply, ← hcyc_eq, hlr] at hN; exact hN

/-- **Babujian--Karowski theorem**: for $\mathrm{Re}(c) < 0$, $2(M - 1) < N$, and non-resonant
$(w, \tilde{u}, c)$, `offShellBetheQKZ w uTilde c` solves the rational XXX qKZ difference system
at every site $j \in \{0, \dots, N - 1\}$. -/
theorem offShellBetheQKZ_solves_qkz {N M : ℕ} (w : Fin N → ℂ) (uTilde : Fin M → ℂ) (c : ℂ)
    (j : Fin N) (hc : c.re < 0) (hNM : 2 * (M - 1) < N)
    (hwu : ∀ (i : Fin N) (β : Fin M) (n : ℤ), w i - uTilde β + n ≠ 0)
    (hwuc : ∀ (i : Fin N) (β : Fin M) (n : ℤ), w i - uTilde β - c + n ≠ 0)
    (huu_nz : ∀ β γ : Fin M, β ≠ γ → ∀ n : ℤ, uTilde γ - uTilde β + n ≠ 0)
    (huuc : ∀ β γ : Fin M, β ≠ γ → ∀ n : ℤ, uTilde γ - uTilde β - c + n ≠ 0)
    (huuc1 : ∀ i j : Fin M, i < j → ∀ n : ℤ, uTilde i - uTilde j - c + n ≠ 0)
    (huuc2 : ∀ i j : Fin M, i < j → ∀ n : ℤ, uTilde i - uTilde j + c + 1 + n ≠ 0)
    (hw_diff : ∀ k : Fin N, k ≠ j →
      w k - w j ≠ c ∧ w k - w j ≠ -c ∧ w k - w j + 1 ≠ c ∧ w k - w j + 1 ≠ -c) :
    offShellBetheQKZ (Function.update w j (w j - 1)) uTilde c =
      qkzTransportOp w c j (offShellBetheQKZ w uTilde c) := by
  cases N with
  | zero => exact Fin.elim0 j
  | succ N =>
    suffices hgen : ∀ (m : ℕ) (w : Fin (N + 1) → ℂ) (j : Fin (N + 1)), j.val = m →
        (∀ (i : Fin (N + 1)) (β : Fin M) (n : ℤ), w i - uTilde β + n ≠ 0) →
        (∀ (i : Fin (N + 1)) (β : Fin M) (n : ℤ), w i - uTilde β - c + n ≠ 0) →
        (∀ k : Fin (N + 1), k ≠ j →
          w k - w j ≠ c ∧ w k - w j ≠ -c ∧ w k - w j + 1 ≠ c ∧ w k - w j + 1 ≠ -c) →
        offShellBetheQKZ (Function.update w j (w j - 1)) uTilde c =
          qkzTransportOp w c j
              (offShellBetheQKZ w uTilde c) from hgen j.val w j rfl hwu hwuc hw_diff
    intro m; induction m with
    | zero =>
      intro w j hj hwu' hwuc' hdiff'; have hj0 : j = 0 := Fin.ext hj; subst hj0
      exact offShellBetheQKZ_solves_qkz_zero w uTilde c hc hNM hwu' hwuc' huu_nz huuc
        huuc1 huuc2 fun k hk ↦ ⟨(hdiff' k hk).2.2.1, (hdiff' k hk).2.2.2⟩
    | succ m ih =>
      intro w j hj hwu' hwuc' hdiff'
      let m' : Fin (N + 1) := ⟨m, by omega⟩
      have hmj : m' ≠ j := fun e ↦ by have := congrArg Fin.val e; simp [m'] at this; omega
      have hj_eq : (⟨m'.val + 1, by dsimp [m']; omega⟩ : Fin (N + 1)) = j := Fin.ext hj.symm
      let w' : Fin (N + 1) → ℂ := w ∘ Equiv.swap m' j
      have hwu_up : ∀ (i : Fin (N + 1)) (β : Fin M) (n : ℤ),
          Function.update w j (w j - 1) i - uTilde β + n ≠ 0 := fun i β n ↦ by
        by_cases hi : i = j
        · rw [hi, Function.update_self,
            show w j - 1 - uTilde β + n = w j - uTilde β + ((n - 1 : ℤ) : ℂ) by push_cast; ring]
          exact hwu' j β (n - 1)
        · rw [Function.update_of_ne hi]; exact hwu' i β n
      have hwuc_up : ∀ (i : Fin (N + 1)) (β : Fin M) (n : ℤ),
          Function.update w j (w j - 1) i - uTilde β - c + n ≠ 0 := fun i β n ↦ by
        by_cases hi : i = j
        · rw [hi, Function.update_self, show w j - 1 - uTilde β - c + n =
            w j - uTilde β - c + ((n - 1 : ℤ) : ℂ) by push_cast; ring]
          exact hwuc' j β (n - 1)
        · rw [Function.update_of_ne hi]; exact hwuc' i β n
      have hswap_w := xxxRMatrix_mul_offShellBetheQKZ w uTilde c m' (by dsimp [m']; omega) hc hNM
        (by rw [hj_eq]; exact (hdiff' m' hmj).1) hwu' hwuc' huuc1 huuc2
      dsimp only at hswap_w; rw [hj_eq] at hswap_w
      have hu_eq : Function.update w j (w j - 1) ∘ Equiv.swap m' j =
          Function.update w' m' (w' m' - 1) := by
        ext i; by_cases hi : i = m'
        · subst hi; simp [w', Function.comp_apply]
        · by_cases hij : i = j
          · subst hij; simp [w', Function.comp_apply, hmj.symm, Function.update_of_ne hmj]
          · simp [w', Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hi hij,
              Function.update_of_ne hij, Function.update_of_ne hi]
      have hswap_u := xxxRMatrix_mul_offShellBetheQKZ (Function.update w' m' (w' m' - 1)) uTilde c
        m' (by dsimp [m']; omega) hc hNM (by
          rw [hj_eq, Function.update_self, Function.update_of_ne hmj.symm]
          dsimp [w']; simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
          exact fun h ↦ (hdiff' m' hmj).2.2.2 (by linear_combination -h))
        (fun i ↦ by rw [← hu_eq]; exact hwu_up (Equiv.swap m' j i))
        (fun i ↦ by rw [← hu_eq]; exact hwuc_up (Equiv.swap m' j i)) huuc1 huuc2
      have hcomp : (Function.update w j (w j - 1) ∘ Equiv.swap m' j) ∘ Equiv.swap m' j =
          Function.update w j (w j - 1) := by ext x; simp
      dsimp only at hswap_u; rw [hj_eq, ← hu_eq, hcomp] at hswap_u
      have hih := ih w' m' rfl (fun i ↦ hwu' (Equiv.swap m' j i))
        (fun i ↦ hwuc' (Equiv.swap m' j i)) fun k hk ↦ by
          dsimp [w']; simp only [Equiv.swap_apply_left]
          by_cases hkj : k = j
          · subst hkj; simp only [Equiv.swap_apply_right]; exact hdiff' m' hmj
          · rw [Equiv.swap_apply_of_ne_of_ne hk hkj]; exact hdiff' k hkj
      have hw'm : w' m' = w j := by simp [w']
      have hw'j : w' j = w m' := by simp [w']
      have hleft : offShellBetheQKZ (Function.update w j (w j - 1)) uTilde c =
          (siteSwapOp m' j * xxxRMatrix (w j - 1 - w m') c m' j * qkzTransportOp w' c m' *
            siteSwapOp m' j * xxxRMatrix (w m' - w j) c m' j) (offShellBetheQKZ w uTilde c) := by
        have h1 := congrArg (siteSwapOp m' j) hswap_u
        conv_rhs at h1 => rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp,
          siteSwapOp_mul_self, Module.End.one_eq_id, LinearMap.id_apply]
        rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp] at h1
        simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
          Function.update_self, Function.update_of_ne hmj] at h1
        have h2 := congrArg (siteSwapOp m' j) hswap_w
        conv_rhs at h2 => rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp,
          siteSwapOp_mul_self, Module.End.one_eq_id, LinearMap.id_apply]
        rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp] at h2
        rw [← h1, hu_eq, hih, ← h2]; simp only [Module.End.mul_eq_comp, LinearMap.comp_apply]
      rw [hleft]; congr 1
      have hdrop_m' : (List.finRange (N + 1)).drop (m'.val + 1) =
          j :: (List.finRange (N + 1)).drop (j.val + 1) := by
        have hmj1 : m'.val + 1 = j.val := by dsimp [m']; omega
        rw [← hmj1, List.drop_eq_getElem_cons (i := m'.val + 1) (l := List.finRange (N + 1)) (by
          simp only [List.length_finRange, m']; omega), List.getElem_finRange]
        exact congrArg (· :: _) (Fin.ext hmj1)
      have htake_j : (List.finRange (N + 1)).take j.val =
          (List.finRange (N + 1)).take m'.val ++ [m'] := by
        rw [hj, show m + 1 = m'.val + 1 by rfl,
          List.take_succ_eq_append_getElem (by simp only [List.length_finRange, m']; omega),
          List.getElem_finRange]; rfl
      have hD_conj : ∀ (ks : List (Fin (N + 1))) (_ : ∀ k ∈ ks, k ≠ m' ∧ k ≠ j) (f : Fin (N + 1) →
        ℂ),
          siteSwapOp m' j * ks.foldl (fun T k ↦ T * xxxRMatrix (f k) c m' k) 1 =
            ks.foldl (fun T k ↦ T * xxxRMatrix (f k) c j k) 1 * siteSwapOp m' j := by
        intro ks hk_ne f; induction ks using List.reverseRecOn with
        | nil => simp
        | append_singleton ks k ih_ks =>
          have hkn := hk_ne k (List.mem_append_right ks List.mem_cons_self)
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_append,
            List.foldl_cons, List.foldl_nil, ← mul_assoc,
            ih_ks (fun x hx ↦ hk_ne x (List.mem_append_left [k] hx)), mul_assoc,
            siteSwapOp_mul_xxxRMatrix hmj hkn.1.symm hkn.2.symm, ← mul_assoc]
      have hD_ne : ∀ k ∈ (List.finRange (N + 1)).drop (j.val + 1), k ≠ m' ∧ k ≠ j := fun k hk ↦ by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hk
        simp only [List.length_drop, List.length_finRange] at hi
        simp only [List.getElem_drop, List.getElem_finRange]
        exact ⟨fun e ↦ by have : j.val + 1 + i = m := congrArg Fin.val e; omega,
          fun e ↦ by have : j.val + 1 + i = j.val := congrArg Fin.val e; omega⟩
      have hT_ne : ∀ k ∈ (List.finRange (N + 1)).take m'.val, k ≠ m' ∧ k ≠ j := fun k hk ↦ by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hk
        rw [List.length_take, List.length_finRange, Nat.min_eq_left (by dsimp [m']; omega)] at hi
        simp only [List.getElem_take, List.getElem_finRange]
        exact ⟨fun e ↦ by have : i = m := congrArg Fin.val e; dsimp [m'] at hi; omega,
          fun e ↦ by have : i = j.val := congrArg Fin.val e; dsimp [m'] at hi; omega⟩
      have hcongr_fold : ∀ (ks : List (Fin (N + 1))) (f g : Fin (N + 1) → ℂ),
          (∀ k ∈ ks, f k = g k) →
          ks.foldl (fun T k ↦ T * xxxRMatrix (f k) c m' k) 1 =
            ks.foldl (fun T k ↦ T * xxxRMatrix (g k) c m' k) 1 := fun ks f g hfg ↦ by
        have h := rLegProd_map_congr m' c (f := f) (g := g) ks hfg
        simpa only [rLegProd_def, List.foldl_map] using h
      have hD_congr := hcongr_fold ((List.finRange (N + 1)).drop (j.val + 1))
        (fun k ↦ w' k - w' m' + 1) (fun k ↦ w k - w j + 1) fun k hk ↦ by
          have hne := hD_ne k hk; rw [hw'm]; simp [w', Equiv.swap_apply_of_ne_of_ne hne.1 hne.2]
      have hT_congr := hcongr_fold ((List.finRange (N + 1)).take m'.val)
        (fun k ↦ w' k - w' m') (fun k ↦ w k - w j) fun k hk ↦ by
          have hne := hT_ne k hk; rw [hw'm]; simp [w', Equiv.swap_apply_of_ne_of_ne hne.1 hne.2]
      have hunit : xxxRMatrix (w j - 1 - w m') c m' j * xxxRMatrix (w' j - w' m' + 1) c m' j =
          1 := by
        rw [hw'm, hw'j, show w j - 1 - w m' = -(w m' - w j + 1) by ring]
        simpa [neg_neg] using xxxRMatrix_mul_neg (u := -(w m' - w j + 1))
          (fun h ↦ (hdiff' m' hmj).2.2.2 (by linear_combination -h))
          (fun h ↦ (hdiff' m' hmj).2.2.1 (by linear_combination -h)) m' j
      rw [qkzTransportOp_def, hdrop_m', List.foldl_cons, one_mul, list_foldl_mul_op, hD_congr,
        hT_congr, qkzTransportOp_def, htake_j, List.foldl_append, List.foldl_cons, List.foldl_nil]
      let FD := ((List.finRange (N + 1)).drop (j.val + 1)).foldl
        (fun T k ↦ T * xxxRMatrix (w k - w j + 1) c m' k) 1
      let FT := ((List.finRange (N + 1)).take m'.val).foldl
        (fun T k ↦ T * xxxRMatrix (w k - w j) c m' k) 1
      let FD' := ((List.finRange (N + 1)).drop (j.val + 1)).foldl
        (fun T k ↦ T * xxxRMatrix (w k - w j + 1) c j k) 1
      let FT' := ((List.finRange (N + 1)).take m'.val).foldl
        (fun T k ↦ T * xxxRMatrix (w k - w j) c j k) 1
      change siteSwapOp m' j * xxxRMatrix (w j - 1 - w m') c m' j *
          (xxxRMatrix (w' j - w' m' + 1) c m' j * FD * FT) *
          siteSwapOp m' j * xxxRMatrix (w m' - w j) c m' j =
            FD' * (FT' * xxxRMatrix (w m' - w j) c j m')
      calc _ = siteSwapOp m' j * (xxxRMatrix (w j - 1 - w m') c m' j *
              xxxRMatrix (w' j - w' m' + 1) c m' j) * FD * FT * siteSwapOp m' j *
              xxxRMatrix (w m' - w j) c m' j := by simp only [mul_assoc]
        _ = (siteSwapOp m' j * FD) * FT * siteSwapOp m' j *
              xxxRMatrix (w m' - w j) c m' j := by rw [hunit, mul_one]
        _ = FD' * (siteSwapOp m' j * FT) * siteSwapOp m' j *
              xxxRMatrix (w m' - w j) c m' j := by
            rw [hD_conj _ hD_ne]; simp only [mul_assoc]; dsimp only [FD', FT]
        _ = FD' * FT' * (siteSwapOp m' j * siteSwapOp m' j) *
              xxxRMatrix (w m' - w j) c m' j := by
            rw [hD_conj _ hT_ne]; simp only [mul_assoc]; dsimp only [FD', FT']
        _ = _ := by rw [siteSwapOp_mul_self, mul_one,
          xxxRMatrix_comm_indices]; simp only [mul_assoc]

end QKZTransportAndDifferenceEquation

section TransferMatrixProperties

private lemma transferOp_comm_of_ne {N : ℕ} (w : Fin N → ℂ) (u v c : ℂ)
    (hv1 : v - u ≠ c) (hv2 : v - u ≠ -c) :
    transferOp w u c * transferOp w v c = transferOp w v c * transferOp w u c := by
  let Tu := monodromyMatrix w u c
  let Tv := monodromyMatrix w v c
  have hL : (c ^ 2 - (v - u) ^ 2) • (kronLeft Tu * kronRight Tv).trace =
      (auxRPoly (-(v - u)) c * (auxRPoly (v - u) c * (kronLeft Tu * kronRight Tv))).trace := by
    rw [← mul_assoc, auxRPoly_mul_neg, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul]
  have hR : (c ^ 2 - (v - u) ^ 2) • (kronRight Tv * kronLeft Tu).trace =
      (auxRPoly (v - u) c * (auxRPoly (-(v - u)) c * (kronRight Tv * kronLeft Tu))).trace := by
    conv_rhs => arg 1; arg 1; arg 1; rw [show v - u = -(-(v - u)) by ring]
    rw [← mul_assoc, auxRPoly_mul_neg (-(v - u)) c, Matrix.smul_mul, Matrix.one_mul,
      Matrix.trace_smul, neg_sq]
  have htr : (kronLeft Tu * kronRight Tv).trace = (kronRight Tv * kronLeft Tu).trace := by
    have hnz : c ^ 2 - (v - u) ^ 2 ≠ 0 := by
      intro h
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp h).symm with h' | h'
      · exact hv1 h'
      · exact hv2 h'
    refine (smul_right_inj hnz).mp ?_
    rw [hL, hR, rtt_monodromy_poly, ← mul_assoc, trace_mul_auxRPoly]
  rw [transferOp_eq_trace, transferOp_eq_trace, ← trace_kronLeft_mul_kronRight Tu Tv, htr,
    trace_kronRight_mul_kronLeft]

/-- Commutativity of rational XXX transfer matrices at arbitrary spectral parameters:
`transferOp w u c * transferOp w v c = transferOp w v c * transferOp w u c`. -/
theorem transferOp_comm {N : ℕ} (w : Fin N → ℂ) (u v c : ℂ) :
    transferOp w u c * transferOp w v c = transferOp w v c * transferOp w u c := by
  by_cases hpole : ∃ k : Fin N, w k - v - c = 0
  · obtain ⟨k, hk⟩ := hpole
    have hm : monodromyMatrix w v c = 0 := by
      rw [← subMono_finRange]
      exact subMono_eq_zero_of_exists w v c (List.finRange N) ⟨k, List.mem_finRange k, hk⟩
    have ht : transferOp w v c = 0 := by rw [transferOp_eq_trace, hm, Matrix.trace_zero]
    rw [ht, mul_zero, zero_mul]
  · push Not at hpole
    have hcont : ∀ (ψ : QubitSpace N) (x : Fin N → Bool),
        ContinuousAt (fun v' ↦ (transferOp w v' c ψ).ofLp x) v := fun ψ x ↦ by
      have h0 := subMono_continuousAt_entry w v c (List.finRange N)
        (fun k _ ↦ hpole k) ψ 0 0 x
      have h1 := subMono_continuousAt_entry w v c (List.finRange N)
        (fun k _ ↦ hpole k) ψ 1 1 x
      simp_rw [subMono_finRange] at h0 h1
      have heq : (fun v' ↦ (transferOp w v' c ψ).ofLp x) = fun v' ↦
          (monodromyMatrix w v' c 0 0 ψ).ofLp x + (monodromyMatrix w v' c 1 1 ψ).ofLp x := by
        ext v'
        simp [transferOp_eq_trace, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
      rw [heq]; exact h0.add h1
    ext φ x
    have hL : ContinuousAt (fun v' ↦ ((transferOp w u c * transferOp w v' c) φ).ofLp x) v := by
      have hexp : ∀ ψ : QubitSpace N, ψ = ∑ y : Fin N → Bool, ψ.ofLp y • ket y := fun ψ ↦ by
        ext z; simp [WithLp.ofLp_sum, ket_apply]
      have heq : (fun v' ↦ ((transferOp w u c * transferOp w v' c) φ).ofLp x) =
          fun v' ↦ ∑ y : Fin N → Bool,
            (transferOp w v' c φ).ofLp y * (transferOp w u c (ket y)).ofLp x := by
        ext v'
        rw [Module.End.mul_eq_comp, LinearMap.comp_apply]
        conv_lhs => rw [hexp (transferOp w v' c φ)]
        simp only [map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
          smul_eq_mul]
      have hsum : ∀ s : Finset (Fin N → Bool), ContinuousAt (fun v' ↦ ∑ y ∈ s,
          (transferOp w v' c φ).ofLp y * (transferOp w u c (ket y)).ofLp x) v := fun s ↦ by
        classical
        induction s using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; exact continuousAt_const
        | insert y s hy ih =>
          simp only [Finset.sum_insert hy]
          exact ((hcont φ y).mul continuousAt_const).add ih
      rw [heq]; exact hsum Finset.univ
    have hR : ContinuousAt (fun v' ↦ ((transferOp w v' c * transferOp w u c) φ).ofLp x) v := by
      simpa [Module.End.mul_eq_comp, LinearMap.comp_apply] using hcont (transferOp w u c φ) x
    have hne : ∀ a : ℂ, ∀ᶠ v' : ℂ in 𝓝[≠] v, v' ≠ a := fun a ↦ by
      by_cases hva : v = a
      · subst hva; exact self_mem_nhdsWithin
      · exact nhdsWithin_le_nhds (eventually_ne_nhds hva)
    have hev : (fun v' ↦ ((transferOp w u c * transferOp w v' c) φ).ofLp x) =ᶠ[𝓝[≠] v]
        fun v' ↦ ((transferOp w v' c * transferOp w u c) φ).ofLp x := by
      filter_upwards [(hne (u + c)).and (hne (u - c))] with v' ⟨h1, h2⟩
      have hv1 : v' - u ≠ c := fun h ↦ h1 (by linear_combination h)
      have hv2 : v' - u ≠ -c := fun h ↦ h2 (by linear_combination h)
      rw [transferOp_comm_of_ne w u v' c hv1 hv2]
    exact tendsto_nhds_unique (hL.continuousWithinAt.congr' hev) hR.continuousWithinAt

/-- Evaluation of the rational XXX transfer matrix at an inhomogeneity $u = w_j$ ($c \neq 0$)
gives the ordered product of $R$-matrices radiating from site $j$. -/
theorem transferOp_eval_eq_prod_xxxRMatrix {N : ℕ} (w : Fin N → ℂ) (c : ℂ) (j : Fin N)
    (hc : c ≠ 0) :
    transferOp w (w j) c =
      ((List.finRange N).drop (j.val + 1)).foldl (fun T k ↦ T * xxxRMatrix (w k - w j) c j k) 1 *
        ((List.finRange N).take j.val).foldl (fun T k ↦ T * xxxRMatrix (w k - w j) c j k) 1 := by
  let ksT := (List.finRange N).take j.val
  let ksD := (List.finRange N).drop (j.val + 1)
  have hfr : List.finRange N = ksT ++ j :: ksD := by
    have ht := (List.take_append_drop j.val (List.finRange N)).symm
    have hd : (List.finRange N).drop j.val = j :: ksD := by
      simpa [ksD, List.getElem_finRange] using
        List.drop_eq_getElem_cons (i := j.val) (l := List.finRange N) (by simp)
    rwa [hd] at ht
  have hnd : (ksT ++ j :: ksD).Nodup := hfr ▸ List.nodup_finRange N
  rw [List.nodup_append, List.nodup_cons] at hnd
  have hjT : j ∉ ksT := fun h ↦ hnd.2.2 j h j List.mem_cons_self rfl
  have hjD : j ∉ ksD := hnd.2.1.1
  have hdisj : ∀ k ∈ ksD, k ∉ ksT := fun k hkD hkT ↦
    hnd.2.2 k hkT k (List.mem_cons_of_mem j hkD) rfl
  have hD_sweep : ∀ (ks : List (Fin N)) (_ : j ∉ ks) (b c' : Fin 2),
      ∑ d : Fin 2, laxMatrix (w j) (w j) c j b d * subMono w (w j) c ks d c' =
        (ks.foldl (fun A k ↦ A * xxxRMatrix (w k - w j) c j k) 1) *
          laxMatrix (w j) (w j) c j b c' := by
    intro ks hks; induction ks with
    | nil =>
      intro b c'
      fin_cases b <;> fin_cases c' <;> simp [subMono_nil, Matrix.one_apply]
    | cons k ks ih =>
      intro b c'
      have hjk : j ≠ k := fun e ↦ hks (e ▸ List.mem_cons_self)
      have hks' : j ∉ ks := fun h ↦ hks (List.mem_cons_of_mem k h)
      simp_rw [subMono_cons, Matrix.mul_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      have h1 : ∀ e : Fin 2, ∑ d : Fin 2,
          laxMatrix (w j) (w j) c j b d *
            (laxMatrix (w k) (w j) c k d e * subMono w (w j) c ks e c') =
          xxxRMatrix (w k - w j) c j k *
            (laxMatrix (w j) (w j) c j b e * subMono w (w j) c ks e c') := fun e ↦ by
        simp_rw [← mul_assoc, ← Finset.sum_mul]
        rw [laxMatrix_self_mul_ne (w j) c hc hjk (w k) b e, mul_assoc]
      simp_rw [h1, ← Finset.mul_sum, ih hks' b c', ← mul_assoc]
      have hf : (k :: ks).foldl (fun A m ↦ A * xxxRMatrix (w m - w j) c j m) 1 =
          xxxRMatrix (w k - w j) c j k *
            ks.foldl (fun A m ↦ A * xxxRMatrix (w m - w j) c j m) 1 := by
        rw [List.foldl_cons, one_mul, list_foldl_mul_op]
      rw [hf]
  have hT_sweep : ∀ (ks : List (Fin N)) (_ : j ∉ ks) (b c' : Fin 2),
      ∑ d : Fin 2, subMono w (w j) c ks b d * laxMatrix (w j) (w j) c j d c' =
        laxMatrix (w j) (w j) c j b c' *
          ks.foldl (fun A k ↦ A * xxxRMatrix (w k - w j) c j k) 1 := by
    intro ks hks; induction ks with
    | nil =>
      intro b c'
      fin_cases b <;> fin_cases c' <;> simp [subMono_nil, Matrix.one_apply]
    | cons k ks ih =>
      intro b c'
      have hjk : j ≠ k := fun e ↦ hks (e ▸ List.mem_cons_self)
      have hks' : j ∉ ks := fun h ↦ hks (List.mem_cons_of_mem k h)
      simp_rw [subMono_cons, Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      have h1 : ∀ e : Fin 2, ∑ d : Fin 2,
          laxMatrix (w k) (w j) c k b e * subMono w (w j) c ks e d *
            laxMatrix (w j) (w j) c j d c' =
          (laxMatrix (w k) (w j) c k b e * laxMatrix (w j) (w j) c j e c') *
            ks.foldl (fun A m ↦ A * xxxRMatrix (w m - w j) c j m) 1 := fun e ↦ by
        simp_rw [mul_assoc, ← Finset.mul_sum, ih hks' e c']
      simp_rw [h1, ← Finset.sum_mul, laxMatrix_ne_mul_self (w j) c hc hjk (w k) b c',
        mul_assoc]
      have hf : (k :: ks).foldl (fun A m ↦ A * xxxRMatrix (w m - w j) c j m) 1 =
          xxxRMatrix (w k - w j) c j k *
            ks.foldl (fun A m ↦ A * xxxRMatrix (w m - w j) c j m) 1 := by
        rw [List.foldl_cons, one_mul, list_foldl_mul_op]
      rw [hf]
  let RD := ksD.foldl (fun A k ↦ A * xxxRMatrix (w k - w j) c j k) 1
  let RT := ksT.foldl (fun A k ↦ A * xxxRMatrix (w k - w j) c j k) 1
  have hcomm_T_RD : ∀ (ks : List (Fin N)) (hks : ∀ k ∈ ks, k ∉ ksT ∧ k ≠ j) (a d : Fin 2),
      subMono w (w j) c ksT a d * ks.foldl (fun A k ↦ A * xxxRMatrix (w k - w j) c j k) 1 =
        ks.foldl (fun A k ↦ A * xxxRMatrix (w k - w j) c j k) 1 * subMono w (w j) c ksT a d := by
    intro ks hks a d; induction ks using List.reverseRecOn with
    | nil => simp
    | append_singleton ks k ih =>
      have hk := hks k (List.mem_append_right ks List.mem_cons_self)
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ← mul_assoc,
        ih (fun x hx ↦ hks x (List.mem_append_left [k] hx)), mul_assoc,
        subMono_comm_xxxRMatrix w (w j) (w k - w j) c ksT hjT hk.1 a d, ← mul_assoc]
  have hT_RD : ∀ a d : Fin 2, subMono w (w j) c ksT a d * RD = RD * subMono w (w j) c ksT a d :=
    hcomm_T_RD ksD fun k hk ↦ ⟨hdisj k hk, fun e ↦ hjD (e ▸ hk)⟩
  have htr : transferOp w (w j) c =
      (subMono w (w j) c ksT * (laxMatrix (w j) (w j) c j * subMono w (w j) c ksD)).trace := by
    rw [transferOp_eq_trace, ← subMono_finRange, hfr, subMono_append, subMono_cons]
  rw [htr]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have hstep1 : ∀ a : Fin 2,
      ∑ d : Fin 2, subMono w (w j) c ksT a d *
        (∑ e : Fin 2, laxMatrix (w j) (w j) c j d e * subMono w (w j) c ksD e a) =
      RD * ∑ d : Fin 2, subMono w (w j) c ksT a d * laxMatrix (w j) (w j) c j d a := fun a ↦ by
    have hsum : ∑ d : Fin 2, subMono w (w j) c ksT a d *
          (∑ e : Fin 2, laxMatrix (w j) (w j) c j d e * subMono w (w j) c ksD e a) =
        ∑ d : Fin 2, RD * (subMono w (w j) c ksT a d * laxMatrix (w j) (w j) c j d a) :=
      Finset.sum_congr rfl fun d _ ↦ by
        rw [hD_sweep ksD hjD d a, ← mul_assoc, hT_RD a d, mul_assoc]
    rw [hsum, ← Finset.mul_sum]
  simp_rw [hstep1, hT_sweep ksT hjT _ _, ← Finset.mul_sum, ← Finset.sum_mul, Fin.sum_univ_two]
  have hE := laxMatrix_self_entry (w j) c hc j
  rw [hE.1, hE.2.2.2, spinProjUpOp_add_spinProjDownOp j, one_mul]

end TransferMatrixProperties

section SpinWeightAndAnalyticity

/-- Spin-weight conservation: `offShellBetheQKZ w uTilde c` is an eigenvector of `totalSpinZ N`
with eigenvalue $N / 2 - M$. -/
theorem totalSpinZ_offShellBetheQKZ {N M : ℕ} (w : Fin N → ℂ) (uTilde : Fin M → ℂ) (c : ℂ)
    (hc : c.re < 0) (hNM : 2 * (M - 1) < N)
    (hwu : ∀ (i : Fin N) (β : Fin M) (n : ℤ), w i - uTilde β + n ≠ 0)
    (hwuc : ∀ (i : Fin N) (β : Fin M) (n : ℤ), w i - uTilde β - c + n ≠ 0)
    (huuc1 : ∀ i j : Fin M, i < j → ∀ n : ℤ, uTilde i - uTilde j - c + n ≠ 0)
    (huuc2 : ∀ i j : Fin M, i < j → ∀ n : ℤ, uTilde i - uTilde j + c + 1 + n ≠ 0) :
    totalSpinZ N (offShellBetheQKZ w uTilde c) =
      ((N : ℂ) / 2 - (M : ℂ)) • offShellBetheQKZ w uTilde c := by
  have hs := offShellBetheTerm_summable w uTilde c hc hNM hwu hwuc huuc1 huuc2
  let TZ := LinearMap.toContinuousLinearMap (totalSpinZ N)
  rw [offShellBetheQKZ_def]
  change TZ (∑' l, offShellBetheTerm w uTilde c l) =
    ((N : ℂ) / 2 - (M : ℂ)) • ∑' l, offShellBetheTerm w uTilde c l
  rw [TZ.map_tsum hs, ← hs.tsum_const_smul ((N : ℂ) / 2 - (M : ℂ))]
  refine tsum_congr fun l ↦ ?_
  simp only [TZ, LinearMap.coe_toContinuousLinearMap', offShellBetheTerm_def, map_smul,
    totalSpinZ_abaBProd]
  rw [smul_comm]

/-- In the zero-magnon sector $M = 0$, `offShellBetheQKZ w uTilde c` reduces to the reference
vacuum `refVacuum`. -/
theorem offShellBetheQKZ_zero {N : ℕ} (w : Fin N → ℂ) (uTilde : Fin 0 → ℂ) (c : ℂ) :
    offShellBetheQKZ w uTilde c = refVacuum := by
  rw [offShellBetheQKZ_def,
    tsum_eq_single (0 : Fin 0 → ℤ) fun l hl ↦ absurd (Subsingleton.elim l 0) hl]
  simp [offShellBetheTerm_def, offShellBetheScalar_def, abaBProd_zero]

private lemma norm_inv_mul_three_le_tel {a b c : ℂ} {x y z : ℝ} (hx : ‖a‖ = x) (hy : ‖b‖ = y)
    (hz : ‖c‖ = z) (k : ℕ) (hkx : (k : ℝ) + 1 ≤ x) (hky : (k : ℝ) + 2 ≤ y) (hkz : 1 ≤ z) :
    ‖(a * b * c)⁻¹‖ ≤ 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) := by
  rw [norm_inv, norm_mul, norm_mul, hx, hy, hz, show 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) =
    (((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹ by field_simp; ring]
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := by linarith
  exact inv_anti₀ (by positivity) ((mul_le_mul hkx hky (by positivity) hx0).trans
    (le_mul_of_one_le_right (mul_nonneg hx0 hy0) hkz))

/-- Non-vacuous witness on $N = 2$ sites with $M = 1$ magnon: at $w = (1/10, 1/5)$,
$\tilde{u} = 0$, $c = -1$, the state `offShellBetheQKZ w uTilde c` is nonzero and satisfies the
rational XXX qKZ difference equations at both sites $j \in \{0, 1\}$. -/
theorem offShellBetheQKZ_fin_two_witness :
    let w : Fin 2 → ℂ := ![1 / 10, 1 / 5]
    let uTilde : Fin 1 → ℂ := fun _ ↦ 0
    let c : ℂ := -1
    offShellBetheQKZ w uTilde c ≠ 0 ∧
      ∀ j : Fin 2, offShellBetheQKZ (Function.update w j (w j - 1)) uTilde c =
        qkzTransportOp w c j (offShellBetheQKZ w uTilde c) := by
  intro w uTilde c
  have hc : c.re < 0 := by norm_num [c]
  have hNM : 2 * ((1 : ℕ) - 1) < 2 := by norm_num
  have hnonint : ∀ (q : ℝ), 0 < q → q < 1 → ∀ n : ℤ, (q : ℂ) + n ≠ 0 := fun q hq0 hq1 n h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.intCast_re, Complex.zero_re] at hre
    by_cases hn : 0 ≤ n
    · have : (0 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
      linarith
  have hwu : ∀ (i : Fin 2) (β : Fin 1) (n : ℤ), w i - uTilde β + n ≠ 0 := fun i _ n ↦ by
    fin_cases i
    · simpa [w, uTilde] using hnonint (1 / 10) (by norm_num) (by norm_num) n
    · simpa [w, uTilde] using hnonint (1 / 5) (by norm_num) (by norm_num) n
  have hwuc : ∀ (i : Fin 2) (β : Fin 1) (n : ℤ), w i - uTilde β - c + n ≠ 0 := fun i β n ↦ by
    rw [show w i - uTilde β - c + n = w i - uTilde β + ((n + 1 : ℤ) : ℂ) by
      dsimp [c]; push_cast; ring]
    exact hwu i β (n + 1)
  have huu_nz : ∀ β γ : Fin 1, β ≠ γ → ∀ n : ℤ, uTilde γ - uTilde β + n ≠ 0 :=
    fun β γ h ↦ absurd (Subsingleton.elim β γ) h
  have huuc : ∀ β γ : Fin 1, β ≠ γ → ∀ n : ℤ, uTilde γ - uTilde β - c + n ≠ 0 :=
    fun β γ h ↦ absurd (Subsingleton.elim β γ) h
  have huuc1 : ∀ i j : Fin 1, i < j → ∀ n : ℤ, uTilde i - uTilde j - c + n ≠ 0 :=
    fun _ _ h ↦ absurd h (by omega)
  have huuc2 : ∀ i j : Fin 1, i < j → ∀ n : ℤ, uTilde i - uTilde j + c + 1 + n ≠ 0 :=
    fun _ _ h ↦ absurd h (by omega)
  refine ⟨?_, fun j ↦ offShellBetheQKZ_solves_qkz w uTilde c j hc hNM hwu hwuc huu_nz huuc
    huuc1 huuc2 fun k hk ↦ by fin_cases j <;> fin_cases k <;> simp at hk <;> norm_num [w, c]⟩
  have hs := offShellBetheTerm_summable w uTilde c hc hNM hwu hwuc huuc1 huuc2
  let x₀ : Fin 2 → Bool := ![true, false]
  let π := PiLp.proj (𝕜 := ℂ) (2 : ENNReal) (fun _ : Fin 2 → Bool ↦ ℂ) x₀
  have hgam : ∀ (i : Fin 2) (n : ℤ), Complex.gammaShiftRatio (w i + n) c = (w i + n)⁻¹ :=
    fun i n ↦ by
      have hnz : w i + n ≠ 0 := by simpa [uTilde] using hwu i 0 n
      have hgm : ∀ m : ℕ, w i + n ≠ -(m : ℂ) := fun m h ↦
        hwu i 0 (n + m) (by simp only [uTilde, sub_zero]; push_cast; linear_combination h)
      rw [Complex.gammaShiftRatio_def, show w i + n - c = w i + n + 1 by dsimp [c]; ring,
        Complex.Gamma_add_one _ hnz, div_mul_cancel_right₀ (Complex.Gamma_ne_zero hgm)]
  let f : ℤ → ℂ := fun n ↦ ((w 0 + n) * (w 0 + n + 1) * (w 1 + n + 1))⁻¹
  have hcomp : ∀ l : Fin 1 → ℤ, π (offShellBetheTerm w uTilde c l) = f (l 0) := fun l ↦ by
    let n : ℤ := l 0
    have hl : (fun β : Fin 1 ↦ uTilde β - (l β : ℂ)) = fun _ ↦ -(n : ℂ) := by
      ext β; rw [Subsingleton.elim β 0]; simp [uTilde, n]
    have hw_nz : ∀ i : Fin 2, w i + n ≠ 0 ∧ w i + n + 1 ≠ 0 := fun i ↦
      ⟨by simpa [uTilde] using hwu i 0 n, fun e ↦ by
        have h := hwuc i 0 n; simp only [uTilde, sub_zero, c, sub_neg_eq_add] at h
        exact h (by linear_combination e)⟩
    have hab : abaBProd w (fun _ : Fin 1 ↦ -(n : ℂ)) c refVacuum =
        abaB w (-(n : ℂ)) c refVacuum := by rw [abaBProd_def]; simp [List.finRange_succ]
    have hab_ref := abaB_apply_refVacuum w (u := -(n : ℂ)) (c := c) fun k e ↦
      (hw_nz k).2 (by dsimp [c] at e; linear_combination e)
    have hcoeff : (abaB w (-(n : ℂ)) c refVacuum).ofLp x₀ =
        (w 0 + n + 1)⁻¹ * ((w 1 + n) / (w 1 + n + 1)) := by
      rw [hab_ref, WithLp.ofLp_sum, Finset.sum_apply, Fin.sum_univ_two]
      have h0 : ((spinLoweringOp (0 : Fin 2) refVacuum).ofLp x₀) = 1 := by
        have hx : bitFlip (0 : Fin 2) x₀ = fun _ ↦ false := by ext i; fin_cases i <;> rfl
        simp only [spinLoweringOp_apply, refVacuum_apply, hx, ↓reduceIte]; rfl
      have h1 : ((spinLoweringOp (1 : Fin 2) refVacuum).ofLp x₀) = 0 := by
        simp [spinLoweringOp_apply, x₀]
      have hIoi0 : Finset.Ioi (0 : Fin 2) = {1} := by ext i; fin_cases i <;> simp
      simp only [PiLp.smul_apply, smul_eq_mul, h0, h1, mul_one, mul_zero, add_zero, hIoi0,
        Finset.prod_singleton, c]; ring_nf
    have hsc : offShellBetheScalar w (fun _ : Fin 1 ↦ -(n : ℂ)) c =
        (w 0 + n)⁻¹ * (w 1 + n)⁻¹ := by simp [offShellBetheScalar_def, hgam]; ring
    simp only [π, PiLp.proj_apply, offShellBetheTerm_def, hl, PiLp.smul_apply, smul_eq_mul,
      hab, hcoeff, hsc]
    dsimp only [n] at hw_nz; dsimp [f, n]
    field_simp [(hw_nz 0).1, (hw_nz 0).2, (hw_nz 1).1, (hw_nz 1).2]
  have hpi : π (offShellBetheQKZ w uTilde c) = ∑' n : ℤ, f n := by
    rw [offShellBetheQKZ_def, π.map_tsum hs]; simp_rw [hcomp]
    exact Equiv.tsum_eq (Equiv.funUnique (Fin 1) ℤ) f
  have hf_sum : Summable f :=
    ((Equiv.summable_iff (Equiv.funUnique (Fin 1) ℤ).symm).mpr (hs.map _ π.continuous)).congr
      fun n ↦ hcomp fun _ ↦ n
  have hsplit := hf_sum.tsum_eq_add_tsum_ite (-1 : ℤ)
  have hf_m1 : ‖f (-1)‖ = 500 / 9 := by
    rw [show f (-1) = -500 / 9 by norm_num [f, w], norm_div, norm_neg, Complex.norm_ofNat,
      Complex.norm_ofNat]
  let g : ℤ → ℝ := fun n ↦ ‖ite (n = -1) 0 (f n)‖
  have hpos0 : g 0 ≤ 8 := by
    have hne0 : (0 : ℤ) ≠ -1 := by decide
    simp only [g, hne0, ↓reduceIte, f, norm_inv]
    rw [show (w 0 + (0 : ℤ)) * (w 0 + (0 : ℤ) + 1) * (w 1 + (0 : ℤ) + 1) = (33 / 250 : ℂ) by
      norm_num [w]]; norm_num
  have hpos_k : ∀ k : ℕ, g ((k + 1 : ℕ) : ℤ) ≤ 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) :=
    fun k ↦ by
      have hnek : ((k + 1 : ℕ) : ℤ) ≠ -1 := by omega
      simp only [g, hnek, ↓reduceIte, f]
      refine norm_inv_mul_three_le_tel
        (x := (k : ℝ) + 11 / 10) (y := (k : ℝ) + 21 / 10) (z := (k : ℝ) + 11 / 5)
        (by rw [show w 0 + ((k + 1 : ℕ) : ℤ) = (((k : ℝ) + 11 / 10 : ℝ) : ℂ) by
          norm_num [w]; ring, Complex.norm_of_nonneg (by positivity)])
        (by rw [show w 0 + ((k + 1 : ℕ) : ℤ) + 1 = (((k : ℝ) + 21 / 10 : ℝ) : ℂ) by
          norm_num [w]; ring, Complex.norm_of_nonneg (by positivity)])
        (by rw [show w 1 + ((k + 1 : ℕ) : ℤ) + 1 = (((k : ℝ) + 11 / 5 : ℝ) : ℂ) by
          norm_num [w]; ring, Complex.norm_of_nonneg (by positivity)])
        k (by linarith) (by linarith) (by linarith)
  have hneg0 : g (Int.negSucc 0) = 0 := by simp [g]
  have hneg1 : g (Int.negSucc 1) ≤ 1 := by
    have hne1 : Int.negSucc 1 ≠ -1 := by decide
    simp only [g, hne1, ↓reduceIte, f, norm_inv]
    rw [show (w 0 + (Int.negSucc 1 : ℤ)) * (w 0 + (Int.negSucc 1 : ℤ) + 1) *
        (w 1 + (Int.negSucc 1 : ℤ) + 1) = (-171 / 125 : ℂ) by norm_num [w]]; norm_num
  have hneg_k : ∀ j : ℕ, g (Int.negSucc (j + 2)) ≤ 1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2) :=
    fun j ↦ by
      have hnej : Int.negSucc (j + 2) ≠ -1 := by omega
      simp only [g, hnej, ↓reduceIte]
      rw [show f (Int.negSucc (j + 2)) = ((w 0 + (Int.negSucc (j + 2) : ℤ) + 1) *
          (w 0 + (Int.negSucc (j + 2) : ℤ)) * (w 1 + (Int.negSucc (j + 2) : ℤ) + 1))⁻¹ by
        dsimp [f]; ring]
      refine norm_inv_mul_three_le_tel
        (x := (j : ℝ) + 19 / 10) (y := (j : ℝ) + 29 / 10) (z := (j : ℝ) + 9 / 5)
        (by rw [show w 0 + (Int.negSucc (j + 2) : ℤ) + 1 = (-(((j : ℝ) + 19 / 10 : ℝ) : ℂ)) by
          norm_num [w]; ring, norm_neg, Complex.norm_of_nonneg (by positivity)])
        (by rw [show w 0 + (Int.negSucc (j + 2) : ℤ) = (-(((j : ℝ) + 29 / 10 : ℝ) : ℂ)) by
          norm_num [w]; ring, norm_neg, Complex.norm_of_nonneg (by positivity)])
        (by rw [show w 1 + (Int.negSucc (j + 2) : ℤ) + 1 = (-(((j : ℝ) + 9 / 5 : ℝ) : ℂ)) by
          norm_num [w]; ring, norm_neg, Complex.norm_of_nonneg (by positivity)])
        j (by linarith) (by linarith) (by linarith)
  have htel : ∀ (h : ℕ → ℝ) (m : ℕ),
      (∀ k, h k ≤ 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) →
      ∑ k ∈ Finset.range m, h k ≤ 1 := fun h m hh ↦ by
    calc ∑ k ∈ Finset.range m, h k
        ≤ ∑ k ∈ Finset.range m, (1 / ((k : ℝ) + 1) - 1 / (((k + 1 : ℕ) : ℝ) + 1)) :=
          Finset.sum_le_sum fun k _ ↦ (hh k).trans_eq (by push_cast; ring_nf)
      _ = 1 - 1 / ((m : ℝ) + 1) := by
          simpa using Finset.sum_range_sub' (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) m
      _ ≤ 1 := sub_le_self _ (by positivity)
  have hsum_pos : ∀ m : ℕ, ∑ k ∈ Finset.range m, g k ≤ 9 := fun m ↦ by
    rcases m with _ | m
    · norm_num
    · rw [Finset.sum_range_succ']; have h0' : g ((0 : ℕ) : ℤ) ≤ 8 := by simpa using hpos0
      linarith [h0', htel (fun k ↦ g ((k + 1 : ℕ) : ℤ)) m hpos_k]
  have hsum_neg : ∀ m : ℕ, ∑ k ∈ Finset.range m, g (Int.negSucc k) ≤ 2 := fun m ↦ by
    rcases m with _ | _ | m
    · norm_num
    · rw [Finset.sum_range_one, hneg0]; norm_num
    · rw [Finset.sum_range_succ', Finset.sum_range_succ']; linarith [hneg0, hneg1, htel _ m hneg_k]
  obtain ⟨hg_sum, hg_bd⟩ := tsum_int_nonneg_le_of_sum_range_le g (fun _ ↦ norm_nonneg _)
    hsum_pos hsum_neg
  have hrem_bd : ‖∑' n : ℤ, ite (n = -1) 0 (f n)‖ ≤ 11 :=
    (norm_tsum_le_tsum_norm hg_sum).trans (hg_bd.trans (by norm_num))
  have hne : π (offShellBetheQKZ w uTilde c) ≠ 0 := fun hz ↦ by
    rw [hpi, hsplit] at hz; have heq := congrArg norm (eq_neg_of_add_eq_zero_left hz)
    rw [norm_neg] at heq; linarith [hf_m1, hrem_bd]
  exact fun h ↦ hne (by rw [h, map_zero])

/-- Analyticity (complex differentiability) of `offShellBetheQKZ w uTilde c` with respect to the
inhomogeneity parameters $w \in \mathbb{C}^N$ away from lattice singularities. -/
theorem differentiableAt_offShellBetheQKZ {N M : ℕ} (w₀ : Fin N → ℂ) (uTilde : Fin M → ℂ)
    (c : ℂ) (hc : c.re < 0) (hNM : 2 * (M - 1) < N)
    (hwu : ∀ (i : Fin N) (β : Fin M) (n : ℤ), w₀ i - uTilde β + n ≠ 0)
    (hwuc : ∀ (i : Fin N) (β : Fin M) (n : ℤ), w₀ i - uTilde β - c + n ≠ 0)
    (huuc1 : ∀ i j : Fin M, i < j → ∀ n : ℤ, uTilde i - uTilde j - c + n ≠ 0)
    (huuc2 : ∀ i j : Fin M, i < j → ∀ n : ℤ, uTilde i - uTilde j + c + 1 + n ≠ 0) :
    DifferentiableAt ℂ (fun w ↦ offShellBetheQKZ w uTilde c) w₀ := by
  obtain ⟨ρ, B, hρ, hB, hball⟩ := exists_nonresonant_ball_radius w₀ uTilde c hwu hwuc
  exact (differentiableOn_offShellBetheQKZ_ball w₀ uTilde c hc hNM huuc1 huuc2 hρ
    (by positivity) hball).differentiableAt (Metric.ball_mem_nhds w₀ hρ)

end SpinWeightAndAnalyticity

end XXXSpinChain

end
