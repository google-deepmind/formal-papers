module

public import PaperLib.Algebra.QuantumGroup.XXXBetheAnsatz
public import PaperLib.Analysis.SpecialFunctions.GammaDifference

import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Data.Finset.NoncommProd
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Rational XXX Quantum Knizhnik--Zamolodchikov Basis, Intertwining, and Off-Shell Bethe Series

Foundational operators, $R$-matrix intertwining, and convergent Babujian--Karowski off-shell
algebraic Bethe ansatz series for the rational isotropic $\mathfrak{sl}_2$ (XXX) quantum
Knizhnik--Zamolodchikov (qKZ) equations on `QuantumInformation.QubitSpace N`:

1. **Checked $R$-matrices and cyclic shifts**: `xxxRCheck`, `xxxRPolyCheck`, `cycSuccPerm`,
   `cycShiftLeftOp`, `cycShiftRightOp`, cyclic conjugation of spin, swap, and `xxxRMatrix`
   operators, and adjacent-swap cyclic decomposition
   (`prod_adjacent_siteSwapOp_eq_cycShiftRightOp`).
2. **Local lattice $R$-intertwining and multi-magnon swap**: `xxxRPolyCheck_lax_pair`,
   `xxxRCheck_lax_pair`, `xxxRCheck_mul_monodromyMatrix`, `xxxRCheck_mul_abaB`, and
   `xxxRMatrix_abaBProd_swap`.
3. **Off-shell Bethe qKZ series, convergence, and adjacent exchange**: `offShellBetheScalar`,
   `offShellBetheTerm`, `offShellBetheQKZ`, multidimensional $\mathbb{Z}^M$-lattice summability
   under $\mathrm{Re}(c) < 0$ and $2(M - 1) < N$ (`offShellBetheTerm_summable`), and
   `xxxRMatrix_mul_offShellBetheQKZ`.

(The cyclic shift identity, qKZ transport operators, Babujian--Karowski difference equations,
transport compatibility, total-$S^z$ weight, and non-vacuity witnesses are developed in
`PaperLib.Algebra.QuantumGroup.XXXQKZEquations`.)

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

section RCheckAndCyclicShift

/-- Checked rational $R$-matrix $\check{R}_{ij}(u, c) = P_{ij} R_{ij}(u, c)$ on `QubitSpace N`. -/
noncomputable def xxxRCheck {N : ℕ} (u c : ℂ) (i j : Fin N) : Module.End ℂ (QubitSpace N) :=
  siteSwapOp i j * xxxRMatrix u c i j

lemma xxxRCheck_def {N : ℕ} (u c : ℂ) (i j : Fin N) :
    xxxRCheck u c i j = siteSwapOp i j * xxxRMatrix u c i j := by rfl

@[simp, grind =] lemma xxxRCheck_apply {N : ℕ} (u c : ℂ) (i j : Fin N) (ψ : QubitSpace N) :
    xxxRCheck u c i j ψ = siteSwapOp i j (xxxRMatrix u c i j ψ) := by rfl

/-- Polynomial checked $R$-matrix $\widetilde{\check{R}}_{ij}(u, c) = u P_{ij} - c I$. -/
def xxxRPolyCheck {N : ℕ} (u c : ℂ) (i j : Fin N) : Module.End ℂ (QubitSpace N) :=
  u • siteSwapOp i j - c • (1 : Module.End ℂ (QubitSpace N))

lemma xxxRPolyCheck_def {N : ℕ} (u c : ℂ) (i j : Fin N) :
    xxxRPolyCheck u c i j = u • siteSwapOp i j - c • (1 : Module.End ℂ (QubitSpace N)) := by rfl

/-- Normalization relation between `xxxRCheck` and `xxxRPolyCheck`. -/
theorem xxxRCheck_eq_smul_xxxRPolyCheck {N : ℕ} (u c : ℂ) (i j : Fin N) :
    xxxRCheck u c i j = (u - c)⁻¹ • xxxRPolyCheck u c i j := by
  rw [xxxRCheck_def, xxxRMatrix_def, xxxRPoly_def, xxxRPolyCheck_def, mul_smul_comm,
    mul_sub, mul_smul_comm, mul_smul_comm, mul_one, siteSwapOp_mul_self]

/-- Action of `xxxRCheck u c i j` on a symmetric basis ket (`u ≠ c`, `x i = x j`). -/
theorem xxxRCheck_apply_ket_same {N : ℕ} {u c : ℂ} (huc : u ≠ c) {i j : Fin N}
    {x : Fin N → Bool} (hx : x i = x j) : xxxRCheck u c i j (ket x) = ket x := by
  rw [xxxRCheck_apply, xxxRMatrix_apply_ket_same huc hx, siteSwapOp_ket]
  congr 1; ext m; simp only [bitSwap_apply, Equiv.swap_apply_def]; split_ifs with h1 h2
  · rw [h1, hx]
  · rw [h2, ← hx]
  · rfl

/-- Vacuum invariance under `xxxRCheck u c i j` for `u ≠ c`. -/
theorem xxxRCheck_refVacuum {N : ℕ} {u c : ℂ} (huc : u ≠ c) (i j : Fin N) :
    xxxRCheck u c i j refVacuum = refVacuum := by
  rw [refVacuum_def]
  exact xxxRCheck_apply_ket_same huc rfl

/-- Left-cyclic permutation `i ↦ (i + 1) mod N` on `Fin N`. -/
def cycSuccPerm (N : ℕ) : Equiv.Perm (Fin N) :=
  match N with
  | 0 => Equiv.refl _
  | _ + 1 => finRotate _

lemma cycSuccPerm_apply {N : ℕ} (i : Fin (N + 1)) :
    cycSuccPerm (N + 1) i = finRotate (N + 1) i := by rfl

@[simp] lemma cycSuccPerm_last {N : ℕ} :
    cycSuccPerm (N + 1) (Fin.last N) = 0 := finRotate_last

@[simp] lemma cycSuccPerm_castSucc {N : ℕ} (k : Fin N) :
    cycSuccPerm (N + 1) k.castSucc = k.succ := by
  rw [cycSuccPerm_apply, finRotate_succ]
  simp only [Equiv.trans_apply, finCongr_apply, Fin.ext_iff, Fin.val_cast, Fin.val_succ]
  simp [finAddFlip]; omega

@[simp] lemma cycSuccPerm_symm_zero {N : ℕ} :
    (cycSuccPerm (N + 1)).symm 0 = Fin.last N :=
  (Equiv.symm_apply_eq _).mpr cycSuccPerm_last.symm

@[simp] lemma cycSuccPerm_symm_succ {N : ℕ} (k : Fin N) :
    (cycSuccPerm (N + 1)).symm k.succ = k.castSucc :=
  (Equiv.symm_apply_eq _).mpr (cycSuccPerm_castSucc k).symm

/-- Cyclic left-shift operator $C_L$ mapping $|s_0, s_1, \dots, s_{N-1}\rangle \mapsto
|s_1, \dots, s_{N-1}, s_0\rangle$ on `QubitSpace N`. -/
def cycShiftLeftOp (N : ℕ) : Module.End ℂ (QubitSpace N) where
  toFun ψ := WithLp.toLp 2 (fun x ↦ ψ.ofLp (fun k ↦ x ((cycSuccPerm N).symm k)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] lemma cycShiftLeftOp_apply (N : ℕ) (ψ : QubitSpace N) (x : Fin N → Bool) :
    (cycShiftLeftOp N ψ).ofLp x = ψ.ofLp (fun k ↦ x ((cycSuccPerm N).symm k)) := by rfl

/-- Cyclic right-shift operator $C_R = C_L^{-1}$ mapping $|s_0, \dots, s_{N-2}, s_{N-1}\rangle
\mapsto |s_{N-1}, s_0, \dots, s_{N-2}\rangle$ on `QubitSpace N`. -/
def cycShiftRightOp (N : ℕ) : Module.End ℂ (QubitSpace N) where
  toFun ψ := WithLp.toLp 2 (fun x ↦ ψ.ofLp (fun k ↦ x (cycSuccPerm N k)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] lemma cycShiftRightOp_apply (N : ℕ) (ψ : QubitSpace N) (x : Fin N → Bool) :
    (cycShiftRightOp N ψ).ofLp x = ψ.ofLp (fun k ↦ x (cycSuccPerm N k)) := by rfl

@[simp] theorem cycShiftLeftOp_mul_cycShiftRightOp (N : ℕ) :
    cycShiftLeftOp N * cycShiftRightOp N = 1 := by
  ext ψ x; simp [Module.End.mul_eq_comp]

@[simp] theorem cycShiftRightOp_mul_cycShiftLeftOp (N : ℕ) :
    cycShiftRightOp N * cycShiftLeftOp N = 1 := by
  ext ψ x; simp [Module.End.mul_eq_comp]

@[simp] theorem cycShiftLeftOp_refVacuum (N : ℕ) :
    cycShiftLeftOp N refVacuum = refVacuum := by
  ext x
  have hp : (fun k ↦ x ((cycSuccPerm N).symm k)) = (fun _ ↦ false) ↔ x = fun _ ↦ false :=
    ⟨fun h ↦ funext fun k ↦ by simpa using congrFun h (cycSuccPerm N k),
     fun h ↦ funext fun _ ↦ congrFun h _⟩
  simp only [cycShiftLeftOp_apply, refVacuum_apply, hp]

@[simp] theorem cycShiftRightOp_refVacuum (N : ℕ) :
    cycShiftRightOp N refVacuum = refVacuum := by
  ext x
  have hp : (fun k ↦ x (cycSuccPerm N k)) = (fun _ ↦ false) ↔ x = fun _ ↦ false :=
    ⟨fun h ↦ funext fun k ↦ by simpa using congrFun h ((cycSuccPerm N).symm k),
     fun h ↦ funext fun _ ↦ congrFun h _⟩
  simp only [cycShiftRightOp_apply, refVacuum_apply, hp]

private lemma bitFlip_comp_perm {N : ℕ} (σ : Equiv.Perm (Fin N)) (i : Fin N) (x : Fin N → Bool) :
    (fun k ↦ bitFlip i x (σ k)) = bitFlip (σ.symm i) (fun k ↦ x (σ k)) := by
  ext k; by_cases hk : σ k = i
  · have hk' : k = σ.symm i := (Equiv.eq_symm_apply _).mpr hk
    simp [hk']
  · have hk' : k ≠ σ.symm i := fun h ↦ hk ((Equiv.eq_symm_apply _).mp h)
    simp [bitFlip_apply, hk, hk']

private lemma bitSwap_comp_perm {N : ℕ} (σ : Equiv.Perm (Fin N)) (i j : Fin N)
    (x : Fin N → Bool) :
    (fun k ↦ bitSwap i j x (σ k)) = bitSwap (σ.symm i) (σ.symm j) (fun k ↦ x (σ k)) := by
  ext k
  simp only [bitSwap_apply, Equiv.swap_apply_def, Equiv.eq_symm_apply]
  split_ifs <;> simp_all

/-- Cyclic left shift conjugates site-$j$ spin lowering to `(cycSuccPerm N).symm j`. -/
theorem cycShiftLeftOp_mul_spinLoweringOp {N : ℕ} (j : Fin N) :
    cycShiftLeftOp N * spinLoweringOp j =
      spinLoweringOp ((cycSuccPerm N).symm j) * cycShiftLeftOp N := by
  ext ψ x
  simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, cycShiftLeftOp_apply,
    spinLoweringOp_apply]
  split_ifs <;> simp [bitFlip_comp_perm]

/-- Cyclic left shift conjugates site-$j$ spin raising to `(cycSuccPerm N).symm j`. -/
theorem cycShiftLeftOp_mul_spinRaisingOp {N : ℕ} (j : Fin N) :
    cycShiftLeftOp N * spinRaisingOp j =
      spinRaisingOp ((cycSuccPerm N).symm j) * cycShiftLeftOp N := by
  ext ψ x
  simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, cycShiftLeftOp_apply,
    spinRaisingOp_apply]
  split_ifs <;> simp [bitFlip_comp_perm]

/-- Cyclic left shift conjugates site-$j$ spin-up projector to `(cycSuccPerm N).symm j`. -/
theorem cycShiftLeftOp_mul_spinProjUpOp {N : ℕ} (j : Fin N) :
    cycShiftLeftOp N * spinProjUpOp j =
      spinProjUpOp ((cycSuccPerm N).symm j) * cycShiftLeftOp N := by
  ext ψ x
  simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, cycShiftLeftOp_apply,
    spinProjUpOp_apply]

/-- Cyclic left shift conjugates site-$j$ spin-down projector to `(cycSuccPerm N).symm j`. -/
theorem cycShiftLeftOp_mul_spinProjDownOp {N : ℕ} (j : Fin N) :
    cycShiftLeftOp N * spinProjDownOp j =
      spinProjDownOp ((cycSuccPerm N).symm j) * cycShiftLeftOp N := by
  ext ψ x
  simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, cycShiftLeftOp_apply,
    spinProjDownOp_apply]

/-- Cyclic left shift conjugates `laxMatrix` entries by shifting the site backward. -/
theorem cycShiftLeftOp_mul_laxMatrix {N : ℕ} (w u c : ℂ) (j : Fin N) (a b : Fin 2) :
    cycShiftLeftOp N * laxMatrix w u c j a b =
      laxMatrix w u c ((cycSuccPerm N).symm j) a b * cycShiftLeftOp N := by
  obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
  all_goals obtain rfl | rfl : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  · simp only [laxMatrix_apply, laxPolyMatrix_apply_zero_zero, mul_smul_comm, smul_mul_assoc,
      mul_sub, sub_mul, mul_one, one_mul, cycShiftLeftOp_mul_spinProjUpOp]
  · simp only [laxMatrix_apply, laxPolyMatrix_apply_zero_one, mul_smul_comm, smul_mul_assoc,
      cycShiftLeftOp_mul_spinLoweringOp]
  · simp only [laxMatrix_apply, laxPolyMatrix_apply_one_zero, mul_smul_comm, smul_mul_assoc,
      cycShiftLeftOp_mul_spinRaisingOp]
  · simp only [laxMatrix_apply, laxPolyMatrix_apply_one_one, mul_smul_comm, smul_mul_assoc,
      mul_sub, sub_mul, mul_one, one_mul, cycShiftLeftOp_mul_spinProjDownOp]

/-- Conjugating `siteSwapOp i j` by `cycShiftLeftOp N` shifts both site indices backward. -/
theorem cycShiftLeftOp_mul_siteSwapOp {N : ℕ} (i j : Fin N) :
    cycShiftLeftOp N * siteSwapOp i j =
      siteSwapOp ((cycSuccPerm N).symm i) ((cycSuccPerm N).symm j) * cycShiftLeftOp N := by
  ext ψ x
  simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, cycShiftLeftOp_apply, siteSwapOp_apply]
  have h := bitSwap_comp_perm (cycSuccPerm N).symm ((cycSuccPerm N).symm i)
    ((cycSuccPerm N).symm j) x
  simp only [Equiv.symm_symm, Equiv.apply_symm_apply] at h
  rw [h]

/-- Conjugating `xxxRMatrix u c i j` by `cycShiftLeftOp N` shifts both site indices backward. -/
theorem cycShiftLeftOp_mul_xxxRMatrix {N : ℕ} (u c : ℂ) (i j : Fin N) :
    cycShiftLeftOp N * xxxRMatrix u c i j =
      xxxRMatrix u c ((cycSuccPerm N).symm i) ((cycSuccPerm N).symm j) * cycShiftLeftOp N := by
  rw [xxxRMatrix_def, xxxRPoly_def, xxxRMatrix_def, xxxRPoly_def, mul_smul_comm, smul_mul_assoc,
    mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
    mul_one, one_mul, cycShiftLeftOp_mul_siteSwapOp]

/-- Conjugating `xxxRMatrix u c i j` by `cycShiftRightOp N` shifts both site indices forward. -/
theorem cycShiftRightOp_mul_xxxRMatrix {N : ℕ} (u c : ℂ) (i j : Fin N) :
    cycShiftRightOp N * xxxRMatrix u c i j =
      xxxRMatrix u c (cycSuccPerm N i) (cycSuccPerm N j) * cycShiftRightOp N := by
  have h := cycShiftLeftOp_mul_xxxRMatrix u c (cycSuccPerm N i) (cycSuccPerm N j)
  simp only [Equiv.symm_apply_apply] at h
  calc cycShiftRightOp N * xxxRMatrix u c i j
      = cycShiftRightOp N * (xxxRMatrix u c i j * cycShiftLeftOp N) * cycShiftRightOp N := by
        simp [mul_assoc]
    _ = cycShiftRightOp N *
          (cycShiftLeftOp N * xxxRMatrix u c (cycSuccPerm N i) (cycSuccPerm N j)) *
          cycShiftRightOp N := by rw [← h]
    _ = xxxRMatrix u c (cycSuccPerm N i) (cycSuccPerm N j) * cycShiftRightOp N := by
        simp only [← mul_assoc, cycShiftRightOp_mul_cycShiftLeftOp, one_mul]

/-- Cyclic right-rotation decomposition into adjacent site swaps on `Fin (N + 1)`:
`siteSwapOp 0 1 * ... * siteSwapOp (N-1) N = cycShiftRightOp (N + 1)`. -/
theorem prod_adjacent_siteSwapOp_eq_cycShiftRightOp (N : ℕ) :
    (List.finRange N).foldl
      (fun T k ↦ T * siteSwapOp k.castSucc k.succ) (1 : Module.End ℂ (QubitSpace (N + 1))) =
      cycShiftRightOp (N + 1) := by
  ext ψ x
  have hfold : ∀ (m : ℕ) (hm : m ≤ N) (φ : QubitSpace (N + 1)) (y : Fin (N + 1) → Bool),
      (((List.finRange m).foldl (fun T (k : Fin m) ↦
        T * siteSwapOp ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩)
          (1 : Module.End ℂ (QubitSpace (N + 1)))) φ).ofLp y =
        φ.ofLp (fun i : Fin (N + 1) ↦
          if h1 : i.val < m then y ⟨i.val + 1, by omega⟩
          else if i.val = m then y 0
          else y i) := by
    intro m hm φ y
    induction m generalizing φ y with
    | zero =>
      simp only [List.finRange_zero, List.foldl_nil, Module.End.one_eq_id, LinearMap.id_apply]
      refine congrArg φ.ofLp (funext fun i ↦ ?_)
      split_ifs with hlt heq
      · omega
      · exact congrArg y (Fin.ext heq)
      · rfl
    | succ m ih =>
      have hm' : m ≤ N := by omega
      rw [List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp only [List.foldl_map, Fin.val_castSucc, Fin.val_last]
      rw [Module.End.mul_eq_comp, LinearMap.comp_apply, ih hm', siteSwapOp_apply]
      refine congrArg φ.ofLp (funext fun i ↦ ?_)
      rw [bitSwap_apply]
      by_cases hlt : i.val < m
      · have hne1 : i ≠ ⟨m, by omega⟩ := fun e ↦ by
          have := congrArg Fin.val e; simp at this; omega
        have hne2 : i ≠ ⟨m + 1, by omega⟩ := fun e ↦ by
          have := congrArg Fin.val e; simp at this; omega
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]; simp [hlt, show i.val < m + 1 by omega]
      · by_cases heqm : i.val = m
        · have him : i = ⟨m, by omega⟩ := Fin.ext heqm
          rw [him, Equiv.swap_apply_left]; simp
        · by_cases heqm1 : i.val = m + 1
          · have him1 : i = ⟨m + 1, by omega⟩ := Fin.ext heqm1
            rw [him1, Equiv.swap_apply_right]; simp
          · have hne1 : i ≠ ⟨m, by omega⟩ := fun e ↦ by
              have := congrArg Fin.val e; simp at this; omega
            have hne2 : i ≠ ⟨m + 1, by omega⟩ := fun e ↦ by
              have := congrArg Fin.val e; simp at this; omega
            rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
            simp [hlt, heqm, show ¬ i.val < m + 1 by omega, heqm1]
  have hN := hfold N le_rfl ψ x
  have hcast : (List.finRange N).foldl (fun T k ↦ T * siteSwapOp k.castSucc k.succ)
      (1 : Module.End ℂ (QubitSpace (N + 1))) =
      (List.finRange N).foldl (fun T (k : Fin N) ↦
        T * siteSwapOp ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩) 1 := rfl
  rw [hcast, hN, cycShiftRightOp_apply]
  refine congrArg ψ.ofLp (funext fun i ↦ ?_)
  split_ifs with hlt heq
  · have hi : ∃ k : Fin N, i = k.castSucc := ⟨⟨i.val, hlt⟩, Fin.ext rfl⟩
    obtain ⟨k, rfl⟩ := hi
    rw [cycSuccPerm_castSucc]; exact congrArg x (Fin.ext rfl)
  · have hi : i = Fin.last N := Fin.ext heq
    subst hi; rw [cycSuccPerm_last]
  · omega

end RCheckAndCyclicShift

section LocalIntertwiningAndSwap

private lemma laxPolyMatrix_entry_eval {N : ℕ} (w u c : ℂ) (k : Fin N) (a b : Fin 2)
    (ψ : QubitSpace N) (x : Fin N → Bool) :
    (laxPolyMatrix w u c k a b ψ).ofLp x = match a, b with
      | 0, 0 => ((w - u) - if x k then 0 else c) * ψ.ofLp x
      | 0, 1 => if x k then (-c) * ψ.ofLp (bitFlip k x) else 0
      | 1, 0 => if x k then 0 else (-c) * ψ.ofLp (bitFlip k x)
      | 1, 1 => ((w - u) - if x k then c else 0) * ψ.ofLp x := by
  obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
  all_goals obtain rfl | rfl : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  · cases hx : x k <;> simp [laxPolyMatrix_apply_zero_zero, hx, sub_mul]
  · cases hx : x k <;> simp [laxPolyMatrix_apply_zero_one, hx]
  · cases hx : x k <;> simp [laxPolyMatrix_apply_one_zero, hx]
  · cases hx : x k <;> simp [laxPolyMatrix_apply_one_one, hx, sub_mul]

/-- Local polynomial lattice $R$-intertwining of two distinct-site Lax operators:
$\widetilde{\check{R}}_{jk}(w_1 - w_2, c) \widetilde{L}_j(w_1, u, c) \widetilde{L}_k(w_2, u, c) =
\widetilde{L}_j(w_2, u, c) \widetilde{L}_k(w_1, u, c)
\widetilde{\check{R}}_{jk}(w_1 - w_2, c)$. -/
theorem xxxRPolyCheck_lax_pair {N : ℕ} (w₁ w₂ u c : ℂ) {j k : Fin N} (hjk : j ≠ k)
    (a b : Fin 2) :
    xxxRPolyCheck (w₁ - w₂) c j k *
        (laxPolyMatrix w₁ u c j a 0 * laxPolyMatrix w₂ u c k 0 b +
         laxPolyMatrix w₁ u c j a 1 * laxPolyMatrix w₂ u c k 1 b) =
      (laxPolyMatrix w₂ u c j a 0 * laxPolyMatrix w₁ u c k 0 b +
       laxPolyMatrix w₂ u c j a 1 * laxPolyMatrix w₁ u c k 1 b) *
        xxxRPolyCheck (w₁ - w₂) c j k := by
  ext ψ x
  simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_eq_id, LinearMap.id_apply,
    xxxRPolyCheck_def, siteSwapOp_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, laxPolyMatrix_entry_eval]
  have h1 : ∀ y : Fin N → Bool, (bitFlip j y) k = y k := fun y ↦ bitFlip_ne y hjk.symm
  have h2 : ∀ y : Fin N → Bool, (bitFlip k y) j = y j := fun y ↦ bitFlip_ne y hjk
  have h5 : ∀ y : Fin N → Bool, bitFlip j (bitSwap j k y) = bitSwap j k (bitFlip k y) := by
    intro y; ext m; simp only [bitFlip_apply, bitSwap_apply, Function.update_apply]
    by_cases hmj : m = j
    · simp [hmj]
    · by_cases hmk : m = k
      · simp [hmk, hjk, hjk.symm]
      · simp [Equiv.swap_apply_of_ne_of_ne hmj hmk, hmj, hmk]
  have h6 : ∀ y : Fin N → Bool, bitFlip k (bitSwap j k y) = bitSwap j k (bitFlip j y) := by
    intro y; ext m; simp only [bitFlip_apply, bitSwap_apply, Function.update_apply]
    by_cases hmj : m = j
    · simp [hmj, hjk, hjk.symm]
    · by_cases hmk : m = k
      · simp [hmk]
      · simp [Equiv.swap_apply_of_ne_of_ne hmj hmk, hmj, hmk]
  have h7 : ∀ y : Fin N → Bool, bitFlip k (bitFlip j y) = bitFlip j (bitFlip k y) := by
    intro y; ext m; simp only [bitFlip_apply, Function.update_apply]
    by_cases hmj : m = j
    · simp [hmj, hjk]
    · by_cases hmk : m = k
      · simp [hmk, hjk.symm]
      · simp [hmj, hmk]
  have h8 : ∀ y : Fin N → Bool, y j ≠ y k →
      bitSwap j k (bitFlip j (bitFlip k y)) = y := by
    intro y hy; ext m; simp only [bitSwap_apply, bitFlip_apply, Function.update_apply]
    by_cases hmj : m = j
    · simp only [hmj, Equiv.swap_apply_left, hjk.symm, ↓reduceIte]
      cases hyj : y j <;> cases hyk : y k <;> simp_all
    · by_cases hmk : m = k
      · simp only [hmk, Equiv.swap_apply_right, ↓reduceIte]
        cases hyj : y j <;> cases hyk : y k <;> simp_all
      · simp [Equiv.swap_apply_of_ne_of_ne hmj hmk, hmj, hmk]
  have h9 : ∀ y : Fin N → Bool, y j = y k → bitSwap j k y = y := by
    intro y hy; ext m; simp only [bitSwap_apply, Equiv.swap_apply_def]
    split_ifs with hmj hmk
    · rw [hmj, hy]
    · rw [hmk, hy]
    · rfl
  have hs_fj : x j = x k → bitSwap j k (bitFlip j x) = bitFlip k x := fun h ↦ by
    rw [← h6, h9 x h]
  have hs_fk : x j = x k → bitSwap j k (bitFlip k x) = bitFlip j x := fun h ↦ by
    rw [← h5, h9 x h]
  fin_cases a <;> fin_cases b <;> cases hxj : x j <;> cases hxk : x k <;>
    simp [hxj, hxk, h1, h2, h5, h6, h7, h8, h9, hs_fj, hs_fk, bitFlip_same] <;> ring

/-- Normalized local lattice $R$-intertwining of adjacent Lax operators. -/
theorem xxxRCheck_lax_pair {N : ℕ} (w₁ w₂ u c : ℂ) {j k : Fin N} (hjk : j ≠ k) :
    (fun M : Matrix (Fin 2) (Fin 2) (Module.End ℂ (QubitSpace N)) ↦
      M.map (fun T ↦ xxxRCheck (w₁ - w₂) c j k * T))
        (laxMatrix w₁ u c j * laxMatrix w₂ u c k) =
      (fun M : Matrix (Fin 2) (Fin 2) (Module.End ℂ (QubitSpace N)) ↦
        M.map (fun T ↦ T * xxxRCheck (w₁ - w₂) c j k))
        (laxMatrix w₂ u c j * laxMatrix w₁ u c k) := by
  refine Matrix.ext fun a b ↦ ?_
  simp only [Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two, laxMatrix_apply,
    smul_mul_assoc, mul_smul_comm, ← smul_add, xxxRCheck_eq_smul_xxxRPolyCheck, smul_smul]
  rw [xxxRPolyCheck_lax_pair w₁ w₂ u c hjk a b]; ring_nf

private noncomputable def subMono {N : ℕ} (w : Fin N → ℂ) (u c : ℂ) (ks : List (Fin N)) :
    Matrix (Fin 2) (Fin 2) (Module.End ℂ (QubitSpace N)) :=
  ks.foldl (fun T k ↦ T * laxMatrix (w k) u c k) 1

private lemma subMono_nil {N : ℕ} (w : Fin N → ℂ) (u c : ℂ) : subMono w u c [] = 1 := rfl

private lemma subMono_cons {N : ℕ} (w : Fin N → ℂ) (u c : ℂ) (k : Fin N) (ks : List (Fin N)) :
    subMono w u c (k :: ks) = laxMatrix (w k) u c k * subMono w u c ks := by
  have hl : ∀ (l : List (Fin N)) (T : Matrix (Fin 2) (Fin 2) (Module.End ℂ (QubitSpace N))),
      l.foldl (fun A m ↦ A * laxMatrix (w m) u c m) T = T * subMono w u c l := by
    intro l; induction l with
    | nil => intro T; simp [subMono]
    | cons a l ih =>
      intro T; simp only [subMono, List.foldl_cons, one_mul] at ih ⊢
      rw [ih, ih (laxMatrix (w a) u c a), mul_assoc]
  simp only [subMono, List.foldl_cons, one_mul]; exact hl ks (laxMatrix (w k) u c k)

private lemma subMono_append {N : ℕ} (w : Fin N → ℂ) (u c : ℂ) (l₁ l₂ : List (Fin N)) :
    subMono w u c (l₁ ++ l₂) = subMono w u c l₁ * subMono w u c l₂ := by
  induction l₁ with
  | nil => simp [subMono_nil]
  | cons k l₁ ih => rw [List.cons_append, subMono_cons, subMono_cons, ih, mul_assoc]

private lemma subMono_finRange {N : ℕ} (w : Fin N → ℂ) (u c : ℂ) :
    subMono w u c (List.finRange N) = monodromyMatrix w u c := by
  rw [monodromyMatrix_def]; rfl

private lemma subMono_congr {N : ℕ} {w₁ w₂ : Fin N → ℂ} (u c : ℂ) (ks : List (Fin N))
    (hw : ∀ m ∈ ks, w₁ m = w₂ m) : subMono w₁ u c ks = subMono w₂ u c ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [subMono_cons, subMono_cons, hw k List.mem_cons_self,
      ih fun m hm ↦ hw m (List.mem_cons_of_mem k hm)]

private lemma comm_siteSwapOp_laxPolyMatrix {N : ℕ} (w u c : ℂ) {j k m : Fin N}
    (hmj : m ≠ j) (hmk : m ≠ k) (a b : Fin 2) :
    Commute (siteSwapOp j k) (laxPolyMatrix w u c m a b) := by
  rw [commute_iff_eq]; ext ψ x
  have hmx : x (Equiv.swap j k m) = x m := by
    simp [Equiv.swap_apply_of_ne_of_ne hmj hmk]
  have hfm : ∀ y : Fin N → Bool, bitFlip m (bitSwap j k y) = bitSwap j k (bitFlip m y) := by
    intro y; ext i; by_cases him : i = m
    · subst him; simp [bitFlip_apply, bitSwap_apply, Equiv.swap_apply_of_ne_of_ne hmj hmk]
    · by_cases hij : i = j
      · subst hij; simp [bitFlip_apply, bitSwap_apply, hmj.symm, hmk.symm]
      · by_cases hik : i = k
        · subst hik; simp [bitFlip_apply, bitSwap_apply, hmj.symm, hmk.symm]
        · simp [bitFlip_apply, bitSwap_apply, Equiv.swap_apply_of_ne_of_ne hij hik, him]
  simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, siteSwapOp_apply,
    laxPolyMatrix_entry_eval, bitSwap_apply, hmx, hfm]

private lemma comm_xxxRCheck_laxMatrix {N : ℕ} (u₁ c₁ w u c : ℂ) {j k m : Fin N}
    (hmj : m ≠ j) (hmk : m ≠ k) (a b : Fin 2) :
    Commute (xxxRCheck u₁ c₁ j k) (laxMatrix w u c m a b) := by
  rw [xxxRCheck_eq_smul_xxxRPolyCheck, xxxRPolyCheck_def, laxMatrix_apply]
  refine (((comm_siteSwapOp_laxPolyMatrix w u c hmj hmk a b).smul_left u₁).sub_left
    ((Commute.one_left _).smul_left c₁)).smul_left _ |>.smul_right _

private lemma comm_xxxRCheck_subMono {N : ℕ} (u₁ c₁ u c : ℂ) (w : Fin N → ℂ) {j k : Fin N}
    (ks : List (Fin N)) (hj : j ∉ ks) (hk : k ∉ ks) (a b : Fin 2) :
    Commute (xxxRCheck u₁ c₁ j k) (subMono w u c ks a b) := by
  induction ks generalizing a b with
  | nil =>
    simp only [subMono_nil, Matrix.one_apply]
    split_ifs <;> simp
  | cons m ks ih =>
    have hmj : m ≠ j := fun e ↦ hj (e ▸ List.mem_cons_self)
    have hmk : m ≠ k := fun e ↦ hk (e ▸ List.mem_cons_self)
    have hj' : j ∉ ks := fun h ↦ hj (List.mem_cons_of_mem m h)
    have hk' : k ∉ ks := fun h ↦ hk (List.mem_cons_of_mem m h)
    rw [subMono_cons, Matrix.mul_apply, Fin.sum_univ_two]
    exact ((comm_xxxRCheck_laxMatrix u₁ c₁ (w m) u c hmj hmk a 0).mul_right
      (ih hj' hk' 0 b)).add_right
      ((comm_xxxRCheck_laxMatrix u₁ c₁ (w m) u c hmj hmk a 1).mul_right (ih hj' hk' 1 b))

private lemma list_finRange_split_pair {N : ℕ} (j : Fin N) (hj : j.val + 1 < N) :
    List.finRange N = (List.finRange N).take j.val ++ [j, ⟨j.val + 1, hj⟩] ++
      (List.finRange N).drop (j.val + 2) := by
  have h1 : List.finRange N = (List.finRange N).take j.val ++ (List.finRange N).drop j.val :=
    (List.take_append_drop j.val (List.finRange N)).symm
  have h2 : (List.finRange N).drop j.val = j :: (List.finRange N).drop (j.val + 1) := by
    simpa [List.getElem_finRange] using
      List.drop_eq_getElem_cons (i := j.val) (l := List.finRange N) (by simp)
  have h3 : (List.finRange N).drop (j.val + 1) =
      ⟨j.val + 1, hj⟩ :: (List.finRange N).drop (j.val + 2) := by
    rw [List.drop_eq_getElem_cons (i := j.val + 1) (l := List.finRange N) (by simp [hj])]
    simp [List.getElem_finRange, add_assoc]
  conv_lhs => rw [h1, h2, h3]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

/-- Adjacent-site intertwining of the full monodromy matrix by `xxxRCheck`. -/
theorem xxxRCheck_mul_monodromyMatrix {N : ℕ} (w : Fin N → ℂ) (u c : ℂ) (j : Fin N)
    (hj : j.val + 1 < N) (a b : Fin 2) :
    let k : Fin N := ⟨j.val + 1, hj⟩
    xxxRCheck (w j - w k) c j k * monodromyMatrix w u c a b =
      monodromyMatrix (w ∘ Equiv.swap j k) u c a b * xxxRCheck (w j - w k) c j k := by
  intro k
  let l₁ := (List.finRange N).take j.val
  let l₂ := (List.finRange N).drop (j.val + 2)
  have hjk : j ≠ k := by intro e; have := congrArg Fin.val e; dsimp [k] at this; omega
  have hmem1 : ∀ m ∈ l₁, m ≠ j ∧ m ≠ k := fun m hm ↦ by
    have hlt : m.val < j.val := by
      have hi := (List.mem_iff_getElem.mp hm)
      obtain ⟨i, hi_len, rfl⟩ := hi
      simp only [l₁, List.length_take, List.length_finRange] at hi_len
      simp [l₁, List.getElem_take, List.getElem_finRange]; omega
    exact ⟨fun e ↦ by subst e; omega,
      fun e ↦ by have := congrArg Fin.val e; dsimp [k] at this; omega⟩
  have hmem2 : ∀ m ∈ l₂, m ≠ j ∧ m ≠ k := fun m hm ↦ by
    have hgt : j.val + 1 < m.val := by
      obtain ⟨i, hi_len, rfl⟩ := List.mem_iff_getElem.mp hm
      simp [l₂, List.getElem_drop, List.getElem_finRange]; omega
    exact ⟨fun e ↦ by subst e; omega,
      fun e ↦ by have := congrArg Fin.val e; dsimp [k] at this; omega⟩
  have hc1 : ∀ a' b', Commute (xxxRCheck (w j - w k) c j k) (subMono w u c l₁ a' b') :=
    comm_xxxRCheck_subMono _ _ _ _ _ _ (fun h ↦ (hmem1 j h).1 rfl) (fun h ↦ (hmem1 k h).2 rfl)
  have hc2 : ∀ a' b', Commute (xxxRCheck (w j - w k) c j k) (subMono w u c l₂ a' b') :=
    comm_xxxRCheck_subMono _ _ _ _ _ _ (fun h ↦ (hmem2 j h).1 rfl) (fun h ↦ (hmem2 k h).2 rfl)
  have hw1 : subMono (w ∘ Equiv.swap j k) u c l₁ = subMono w u c l₁ :=
    subMono_congr u c l₁ fun m hm ↦ by
      simp [Equiv.swap_apply_of_ne_of_ne (hmem1 m hm).1 (hmem1 m hm).2]
  have hw2 : subMono (w ∘ Equiv.swap j k) u c l₂ = subMono w u c l₂ :=
    subMono_congr u c l₂ fun m hm ↦ by
      simp [Equiv.swap_apply_of_ne_of_ne (hmem2 m hm).1 (hmem2 m hm).2]
  have hmid : ∀ a' b', xxxRCheck (w j - w k) c j k *
      ((laxMatrix (w j) u c j * laxMatrix (w k) u c k) a' b') =
      ((laxMatrix (w k) u c j * laxMatrix (w j) u c k) a' b') *
        xxxRCheck (w j - w k) c j k := fun a' b' ↦
    congrArg (fun M : Matrix (Fin 2) (Fin 2) (Module.End ℂ (QubitSpace N)) ↦ M a' b')
      (xxxRCheck_lax_pair (w j) (w k) u c hjk)
  have hs := list_finRange_split_pair j hj
  rw [← subMono_finRange, ← subMono_finRange, hs, subMono_append, subMono_append, subMono_append,
    subMono_append, subMono_cons, subMono_cons, subMono_nil, mul_one,
    subMono_cons, subMono_cons, subMono_nil, mul_one, hw1, hw2]
  have hswapL : w (Equiv.swap j k j) = w k := by simp
  have hswapR : w (Equiv.swap j k ⟨j.val + 1, hj⟩) = w j := by
    have hkeq : (⟨j.val + 1, hj⟩ : Fin N) = k := rfl
    rw [hkeq, Equiv.swap_apply_right]
  simp only [Function.comp_apply, hswapL, hswapR]
  have hmat : ∀ (A B C : Matrix (Fin 2) (Fin 2) (Module.End ℂ (QubitSpace N))),
      ((A * B) * C) a b = ∑ p : Fin 2, ∑ q : Fin 2, A a p * B p q * C q b := fun A B C ↦ by
    simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  rw [← mul_assoc (subMono w u c l₁) (laxMatrix (w j) u c j),
    ← mul_assoc (subMono w u c l₁) (laxMatrix (w k) u c j)]
  rw [mul_assoc (subMono w u c l₁) (laxMatrix (w j) u c j),
    mul_assoc (subMono w u c l₁) (laxMatrix (w k) u c j)]
  rw [hmat, hmat, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  calc xxxRCheck (w j - w k) c j k *
        (subMono w u c l₁ a p * (laxMatrix (w j) u c j * laxMatrix (w k) u c k) p q *
          subMono w u c l₂ q b)
      = (xxxRCheck (w j - w k) c j k * subMono w u c l₁ a p) *
          (laxMatrix (w j) u c j * laxMatrix (w k) u c k) p q * subMono w u c l₂ q b := by
        simp only [mul_assoc]
    _ = subMono w u c l₁ a p *
          (xxxRCheck (w j - w k) c j k * (laxMatrix (w j) u c j * laxMatrix (w k) u c k) p q) *
          subMono w u c l₂ q b := by rw [(hc1 a p).eq]; simp only [mul_assoc]
    _ = subMono w u c l₁ a p * (laxMatrix (w k) u c j * laxMatrix (w j) u c k) p q *
          (xxxRCheck (w j - w k) c j k * subMono w u c l₂ q b) := by
        rw [hmid p q]; simp only [mul_assoc]
    _ = subMono w u c l₁ a p * (laxMatrix (w k) u c j * laxMatrix (w j) u c k) p q *
          subMono w u c l₂ q b * xxxRCheck (w j - w k) c j k := by
        rw [(hc2 q b).eq]; simp only [mul_assoc]

/-- Adjacent-site intertwining of `abaB` by `xxxRCheck`. -/
theorem xxxRCheck_mul_abaB {N : ℕ} (w : Fin N → ℂ) (u c : ℂ) (j : Fin N) (hj : j.val + 1 < N) :
    let k : Fin N := ⟨j.val + 1, hj⟩
    xxxRCheck (w j - w k) c j k * abaB w u c =
      abaB (w ∘ Equiv.swap j k) u c * xxxRCheck (w j - w k) c j k := by
  intro k
  simp only [abaB_def]
  exact xxxRCheck_mul_monodromyMatrix w u c j hj 0 1

/-- Adjacent-site exchange of multi-magnon `abaBProd` vectors under `xxxRMatrix` (`w j - w k ≠ c`).
-/
theorem xxxRMatrix_abaBProd_swap {N M : ℕ} (w : Fin N → ℂ) (u : Fin M → ℂ) (c : ℂ)
    (j : Fin N) (hj : j.val + 1 < N) (hdiff : w j - w ⟨j.val + 1, hj⟩ ≠ c) :
    let k : Fin N := ⟨j.val + 1, hj⟩
    xxxRMatrix (w j - w k) c j k (abaBProd w u c refVacuum) =
      siteSwapOp j k (abaBProd (w ∘ Equiv.swap j k) u c refVacuum) := by
  intro k
  have hprod : ∀ l : List (Fin M),
      xxxRCheck (w j - w k) c j k * (l.foldl (fun T β ↦ T * abaB w (u β) c) 1) =
        (l.foldl (fun T β ↦ T * abaB (w ∘ Equiv.swap j k) (u β) c) 1) *
          xxxRCheck (w j - w k) c j k := fun l ↦ by
    induction l using List.reverseRecOn with
    | nil => simp
    | append_singleton l β ih =>
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [← mul_assoc, ih, mul_assoc, xxxRCheck_mul_abaB w (u β) c j hj, ← mul_assoc]
  have h1 := congrArg (fun T : Module.End ℂ (QubitSpace N) ↦ T refVacuum)
    (hprod (List.finRange M))
  rw [← abaBProd_def, ← abaBProd_def, Module.End.mul_eq_comp, LinearMap.comp_apply,
    Module.End.mul_eq_comp, LinearMap.comp_apply, xxxRCheck_refVacuum hdiff,
    xxxRCheck_apply] at h1
  have h2 := congrArg (siteSwapOp j k) h1
  rwa [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, siteSwapOp_mul_self,
    Module.End.one_eq_id, LinearMap.id_apply] at h2

end LocalIntertwiningAndSwap

section OffShellBetheSeriesAndSummability

/-- Babujian--Karowski scalar Gamma/qKZ kernel weight $\Phi(w; u, c)$ for off-shell rapidities
$u \colon \mathrm{Fin}\,M \to \mathbb{C}$. -/
noncomputable def offShellBetheScalar {N M : ℕ} (w : Fin N → ℂ) (u : Fin M → ℂ) (c : ℂ) : ℂ :=
  (∏ i : Fin N, ∏ β : Fin M, Complex.gammaShiftRatio (w i - u β) c) *
    (∏ i : Fin M, ∏ j ∈ Finset.Ioi i, Complex.qkzKernel (u i - u j) c)

lemma offShellBetheScalar_def {N M : ℕ} (w : Fin N → ℂ) (u : Fin M → ℂ) (c : ℂ) :
    offShellBetheScalar w u c =
      (∏ i : Fin N, ∏ β : Fin M, Complex.gammaShiftRatio (w i - u β) c) *
        (∏ i : Fin M, ∏ j ∈ Finset.Ioi i, Complex.qkzKernel (u i - u j) c) := by rfl

/-- Single $\mathbb{Z}^M$-lattice summand of the off-shell Bethe ansatz qKZ state at $u_\beta =
\tilde{u}_\beta - l_\beta$. -/
noncomputable def offShellBetheTerm {N M : ℕ} (w : Fin N → ℂ) (uTilde : Fin M → ℂ) (c : ℂ)
    (l : Fin M → ℤ) : QubitSpace N :=
  let u : Fin M → ℂ := fun β ↦ uTilde β - (l β : ℂ)
  offShellBetheScalar w u c • abaBProd w u c refVacuum

lemma offShellBetheTerm_def {N M : ℕ} (w : Fin N → ℂ) (uTilde : Fin M → ℂ) (c : ℂ)
    (l : Fin M → ℤ) :
    offShellBetheTerm w uTilde c l =
      offShellBetheScalar w (fun β ↦ uTilde β - (l β : ℂ)) c •
        abaBProd w (fun β ↦ uTilde β - (l β : ℂ)) c refVacuum := by rfl

/-- Off-shell Bethe ansatz (Jackson-type integral) vector $\Psi_{\mathrm{qKZ}}(w; \tilde{u}, c)
= \sum_{l \in \mathbb{Z}^M} \Phi(w; \tilde{u} - l, c)\, \mathcal{B}(w; \tilde{u} - l, c)
|\Omega\rangle$. -/
noncomputable def offShellBetheQKZ {N M : ℕ} (w : Fin N → ℂ) (uTilde : Fin M → ℂ) (c : ℂ) :
    QubitSpace N :=
  ∑' l : Fin M → ℤ, offShellBetheTerm w uTilde c l

lemma offShellBetheQKZ_def {N M : ℕ} (w : Fin N → ℂ) (uTilde : Fin M → ℂ) (c : ℂ) :
    offShellBetheQKZ w uTilde c = ∑' l : Fin M → ℤ, offShellBetheTerm w uTilde c l := by rfl

@[simp] theorem offShellBetheScalar_comp_perm {N M : ℕ} (w : Fin N → ℂ) (u : Fin M → ℂ)
    (c : ℂ) (σ : Equiv.Perm (Fin N)) :
    offShellBetheScalar (w ∘ σ) u c = offShellBetheScalar w u c := by
  simp only [offShellBetheScalar_def, Function.comp_apply]
  congr 1; exact Equiv.prod_comp σ fun i ↦ ∏ β : Fin M, Complex.gammaShiftRatio (w i - u β) c

private lemma exists_offShellBetheScalar_bound {N M : ℕ} (w : Fin N → ℂ) (uTilde : Fin M → ℂ)
    (c : ℂ) (hwu : ∀ (i : Fin N) (β : Fin M) (n : ℤ), w i - uTilde β + n ≠ 0)
    (hwuc : ∀ (i : Fin N) (β : Fin M) (n : ℤ), w i - uTilde β - c + n ≠ 0)
    (huuc1 : ∀ i j : Fin M, i < j → ∀ n : ℤ, uTilde i - uTilde j - c + n ≠ 0)
    (huuc2 : ∀ i j : Fin M, i < j → ∀ n : ℤ, uTilde i - uTilde j + c + 1 + n ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ l : Fin M → ℤ,
      ‖offShellBetheScalar w (fun β ↦ uTilde β - (l β : ℂ)) c‖ ≤
        C * (∏ β : Fin M, (1 + |(l β : ℝ)|) ^ ((N : ℝ) * c.re)) *
          (∏ i : Fin M, ∏ j ∈ Finset.Ioi i,
            (1 + |((l i - l j : ℤ) : ℝ)|) ^ (-2 * c.re)) := by
  choose Cg hCg_pos hCg_bd using fun i β ↦ Complex.norm_gammaShiftRatio_add_int_le
    (hwu i β) (hwuc i β)
  have hK_ex : ∀ i j : Fin M, i < j → ∃ D : ℝ, 0 < D ∧ ∀ n : ℤ,
      ‖Complex.qkzKernel (uTilde i - uTilde j + n) c‖ ≤
        D * (1 + |(n : ℝ)|) ^ (-2 * c.re) := fun i j hij ↦
    Complex.norm_qkzKernel_add_int_le (huuc1 i j hij) (huuc2 i j hij)
  let D : Fin M → Fin M → ℝ := fun i j ↦
    if h : i < j then (hK_ex i j h).choose else 1
  have hD_pos : ∀ i j, 0 < D i j := fun i j ↦ by
    dsimp [D]; split_ifs with h
    · exact (hK_ex i j h).choose_spec.1
    · exact one_pos
  have hD_bd : ∀ i j, i < j → ∀ n : ℤ,
      ‖Complex.qkzKernel (uTilde i - uTilde j + n) c‖ ≤
        D i j * (1 + |(n : ℝ)|) ^ (-2 * c.re) := fun i j hij n ↦ by
    have hD_eq : D i j = (hK_ex i j hij).choose := by simp [D, hij]
    rw [hD_eq]; exact (hK_ex i j hij).choose_spec.2 n
  let C : ℝ := (∏ i : Fin N, ∏ β : Fin M, Cg i β) * (∏ i : Fin M, ∏ j ∈ Finset.Ioi i, D i j)
  have hC : 0 < C := mul_pos (Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦ hCg_pos _ _)
    (Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦ hD_pos _ _)
  refine ⟨C, hC, fun l ↦ ?_⟩
  rw [offShellBetheScalar_def, norm_mul, norm_prod, norm_prod]
  simp_rw [norm_prod]
  have h1 : (∏ i : Fin N, ∏ β : Fin M,
      ‖Complex.gammaShiftRatio (w i - (uTilde β - (l β : ℂ))) c‖) ≤
      (∏ i : Fin N, ∏ β : Fin M, Cg i β) *
        (∏ β : Fin M, (1 + |(l β : ℝ)|) ^ ((N : ℝ) * c.re)) := by
    calc (∏ i : Fin N, ∏ β : Fin M,
          ‖Complex.gammaShiftRatio (w i - (uTilde β - (l β : ℂ))) c‖)
        ≤ ∏ i : Fin N, ∏ β : Fin M, Cg i β * (1 + |(l β : ℝ)|) ^ c.re := by
          gcongr with i _ β _
          rw [show w i - (uTilde β - (l β : ℂ)) = w i - uTilde β + (l β : ℤ) by ring]
          exact hCg_bd i β (l β)
      _ = ∏ i : Fin N, (∏ β : Fin M, Cg i β) *
            (∏ β : Fin M, (1 + |(l β : ℝ)|) ^ c.re) := by
          refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_mul_distrib
      _ = (∏ i : Fin N, ∏ β : Fin M, Cg i β) *
            (∏ i : Fin N, ∏ β : Fin M, (1 + |(l β : ℝ)|) ^ c.re) := Finset.prod_mul_distrib
      _ = _ := by
          congr 1; rw [Finset.prod_comm]
          refine Finset.prod_congr rfl fun β _ ↦ ?_
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm]
  have h2 : (∏ i : Fin M, ∏ j ∈ Finset.Ioi i,
      ‖Complex.qkzKernel ((uTilde i - (l i : ℂ)) - (uTilde j - (l j : ℂ))) c‖) ≤
      (∏ i : Fin M, ∏ j ∈ Finset.Ioi i, D i j) *
        (∏ i : Fin M, ∏ j ∈ Finset.Ioi i, (1 + |((l i - l j : ℤ) : ℝ)|) ^ (-2 * c.re)) := by
    calc (∏ i : Fin M, ∏ j ∈ Finset.Ioi i,
          ‖Complex.qkzKernel ((uTilde i - (l i : ℂ)) - (uTilde j - (l j : ℂ))) c‖)
        ≤ ∏ i : Fin M, ∏ j ∈ Finset.Ioi i, D i j * (1 + |((l j - l i : ℤ) : ℝ)|) ^ (-2 * c.re) := by
          gcongr with i _ j hj
          have hij : i < j := Finset.mem_Ioi.mp hj
          rw [show (uTilde i - (l i : ℂ)) - (uTilde j - (l j : ℂ)) =
            uTilde i - uTilde j + ((l j - l i : ℤ) : ℂ) by push_cast; ring]
          exact hD_bd i j hij (l j - l i)
      _ = (∏ i : Fin M, ∏ j ∈ Finset.Ioi i, D i j) *
            (∏ i : Fin M, ∏ j ∈ Finset.Ioi i,
              (1 + |((l i - l j : ℤ) : ℝ)|) ^ (-2 * c.re)) := by
          simp_rw [Finset.prod_mul_distrib]; congr 1
          refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
          rw [show ((l j - l i : ℤ) : ℝ) = -((l i - l j : ℤ) : ℝ) by push_cast; ring, abs_neg]
  have h3 := mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
    norm_nonneg _) (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
      (hCg_pos _ _).le) (Finset.prod_nonneg fun _ _ ↦ by positivity))
  calc _ ≤ ((∏ i, ∏ β, Cg i β) * ∏ β, (1 + |(l β : ℝ)|) ^ ((N : ℝ) * c.re)) *
          ((∏ i, ∏ j ∈ Finset.Ioi i, D i j) *
            ∏ i, ∏ j ∈ Finset.Ioi i, (1 + |((l i - l j : ℤ) : ℝ)|) ^ (-2 * c.re)) := h3
    _ = _ := by ring

private lemma norm_abaB_prod_list_apply_le {N M : ℕ} (Op : Fin M → ℤ → Module.End ℂ (QubitSpace N))
    (B : Fin M → ℝ) (hB0 : ∀ β, 0 ≤ B β)
    (hOp : ∀ β n, ‖LinearMap.toContinuousLinearMap (Op β n)‖ ≤ B β / (1 + |(n : ℝ)|))
    (ls : List (Fin M)) (hl : ls.Nodup) (l : Fin M → ℤ) (φ : QubitSpace N) :
    ‖(ls.foldl (fun T β ↦ T * Op β (l β)) 1) φ‖ ≤
      (∏ β ∈ ls.toFinset, B β / (1 + |(l β : ℝ)|)) * ‖φ‖ := by
  induction ls using List.reverseRecOn generalizing φ with
  | nil => simp
  | append_singleton ls β ih =>
    rw [List.nodup_append] at hl
    have hmem : β ∉ ls := fun h ↦ hl.2.2 β h β List.mem_cons_self rfl
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, Module.End.mul_eq_comp,
      LinearMap.comp_apply, List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
      insert_empty_eq, Finset.union_singleton, Finset.prod_insert (List.mem_toFinset.not.mpr hmem)]
    have h1 := (ih hl.1 (Op β (l β) φ)).trans (mul_le_mul_of_nonneg_left
      (by simpa [LinearMap.coe_toContinuousLinearMap'] using
        (LinearMap.toContinuousLinearMap (Op β (l β))).le_opNorm φ)
      (Finset.prod_nonneg fun γ _ ↦ div_nonneg (hB0 γ) (by positivity)))
    exact h1.trans (by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hOp β (l β))
        (Finset.prod_nonneg fun γ _ ↦
          div_nonneg (hB0 γ) (add_nonneg zero_le_one (abs_nonneg _))))

/-- **Lattice summability of the off-shell Bethe ansatz qKZ series**: for $\mathrm{Re}(c) < 0$,
$2(M - 1) < N$, and non-resonant $(w, \tilde{u}, c)$, `offShellBetheTerm w uTilde c` is
absolutely summable over $\mathbb{Z}^M$. -/
theorem offShellBetheTerm_summable {N M : ℕ} (w : Fin N → ℂ) (uTilde : Fin M → ℂ) (c : ℂ)
    (hc : c.re < 0) (hNM : 2 * (M - 1) < N)
    (hwu : ∀ (i : Fin N) (β : Fin M) (n : ℤ), w i - uTilde β + n ≠ 0)
    (hwuc : ∀ (i : Fin N) (β : Fin M) (n : ℤ), w i - uTilde β - c + n ≠ 0)
    (huuc1 : ∀ i j : Fin M, i < j → ∀ n : ℤ, uTilde i - uTilde j - c + n ≠ 0)
    (huuc2 : ∀ i j : Fin M, i < j → ∀ n : ℤ, uTilde i - uTilde j + c + 1 + n ≠ 0) :
    Summable (offShellBetheTerm w uTilde c) := by
  obtain ⟨Cs, hCs_pos, hCs_bd⟩ := exists_offShellBetheScalar_bound w uTilde c hwu hwuc huuc1 huuc2
  choose Bs hBs_pos hBs_bd using fun β : Fin M ↦
    exists_norm_abaB_le w c (uTilde β) fun i n ↦ by
      rw [show w i - (uTilde β - (n : ℂ)) - c = w i - uTilde β - c + (n : ℤ) by ring]
      exact hwuc i β n
  let C₀ : ℝ := Cs * (∏ β : Fin M, Bs β) * ‖(refVacuum : QubitSpace N)‖
  refine Complex.summable_qkzLattice_of_bound hc hNM C₀ _ fun l ↦ ?_
  rw [offShellBetheTerm_def, norm_smul]
  have hB : ‖abaBProd w (fun β ↦ uTilde β - (l β : ℂ)) c (refVacuum : QubitSpace N)‖ ≤
      ((∏ β : Fin M, Bs β) * ‖(refVacuum : QubitSpace N)‖) *
        ∏ β : Fin M, (1 + |(l β : ℝ)|) ^ (-1 : ℝ) := by
    have h0 := norm_abaB_prod_list_apply_le (fun β n ↦ abaB w (uTilde β - n) c) Bs
      (fun β ↦ (hBs_pos β).le) hBs_bd (List.finRange M) (List.nodup_finRange M) l refVacuum
    rw [List.toFinset_finRange, ← abaBProd_def] at h0
    refine h0.trans_eq ?_
    simp_rw [div_eq_mul_inv, Finset.prod_mul_distrib, Real.rpow_neg_one]
    ring
  have htot := mul_le_mul (hCs_bd l) hB (norm_nonneg _)
    (mul_nonneg (mul_nonneg hCs_pos.le (Finset.prod_nonneg fun _ _ ↦ by positivity))
      (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity))
  refine htot.trans_eq ?_
  have hmerge : (∏ β : Fin M, (1 + |(l β : ℝ)|) ^ ((N : ℝ) * c.re)) *
      (∏ β : Fin M, (1 + |(l β : ℝ)|) ^ (-1 : ℝ)) =
      ∏ β : Fin M, (1 + |(l β : ℝ)|) ^ (-1 + (N : ℝ) * c.re) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun β _ ↦ ?_
    rw [← Real.rpow_add (by positivity)]; ring_nf
  calc (Cs * (∏ β, (1 + |(l β : ℝ)|) ^ ((N : ℝ) * c.re)) *
          ∏ i, ∏ j ∈ Finset.Ioi i, (1 + |((l i - l j : ℤ) : ℝ)|) ^ (-2 * c.re)) *
        ((∏ β, Bs β) * ‖(refVacuum : QubitSpace N)‖ * ∏ β, (1 + |(l β : ℝ)|) ^ (-1 : ℝ))
      = C₀ * ((∏ β, (1 + |(l β : ℝ)|) ^ ((N : ℝ) * c.re)) *
          (∏ β, (1 + |(l β : ℝ)|) ^ (-1 : ℝ))) *
          ∏ i, ∏ j ∈ Finset.Ioi i, (1 + |((l i - l j : ℤ) : ℝ)|) ^ (-2 * c.re) := by
        dsimp [C₀]; ring
    _ = _ := by rw [hmerge]

/-- Adjacent-site exchange symmetry of `offShellBetheQKZ`:
$R_{j,j+1}(w_j - w_{j+1}, c)\, \Psi_{\mathrm{qKZ}}(w) =
P_{j,j+1}\, \Psi_{\mathrm{qKZ}}(w \circ \tau_{j,j+1})$. -/
theorem xxxRMatrix_mul_offShellBetheQKZ {N M : ℕ} (w : Fin N → ℂ) (uTilde : Fin M → ℂ) (c : ℂ)
    (j : Fin N) (hj : j.val + 1 < N) (hc : c.re < 0) (hNM : 2 * (M - 1) < N)
    (hdiff : w j - w ⟨j.val + 1, hj⟩ ≠ c)
    (hwu : ∀ (i : Fin N) (β : Fin M) (n : ℤ), w i - uTilde β + n ≠ 0)
    (hwuc : ∀ (i : Fin N) (β : Fin M) (n : ℤ), w i - uTilde β - c + n ≠ 0)
    (huuc1 : ∀ i j : Fin M, i < j → ∀ n : ℤ, uTilde i - uTilde j - c + n ≠ 0)
    (huuc2 : ∀ i j : Fin M, i < j → ∀ n : ℤ, uTilde i - uTilde j + c + 1 + n ≠ 0) :
    let k : Fin N := ⟨j.val + 1, hj⟩
    xxxRMatrix (w j - w k) c j k (offShellBetheQKZ w uTilde c) =
      siteSwapOp j k (offShellBetheQKZ (w ∘ Equiv.swap j k) uTilde c) := by
  intro k
  have hs1 : Summable (offShellBetheTerm w uTilde c) :=
    offShellBetheTerm_summable w uTilde c hc hNM hwu hwuc huuc1 huuc2
  have hs2 : Summable (offShellBetheTerm (w ∘ Equiv.swap j k) uTilde c) :=
    offShellBetheTerm_summable (w ∘ Equiv.swap j k) uTilde c hc hNM
      (fun i ↦ hwu (Equiv.swap j k i)) (fun i ↦ hwuc (Equiv.swap j k i)) huuc1 huuc2
  rw [offShellBetheQKZ_def, offShellBetheQKZ_def]
  change (LinearMap.toContinuousLinearMap (xxxRMatrix (w j - w k) c j k))
      (∑' l : Fin M → ℤ, offShellBetheTerm w uTilde c l) =
    (LinearMap.toContinuousLinearMap (siteSwapOp j k))
      (∑' l : Fin M → ℤ, offShellBetheTerm (w ∘ Equiv.swap j k) uTilde c l)
  rw [ContinuousLinearMap.map_tsum _ hs1, ContinuousLinearMap.map_tsum _ hs2]
  refine tsum_congr fun l ↦ ?_
  simp only [LinearMap.coe_toContinuousLinearMap', offShellBetheTerm_def, map_smul,
    offShellBetheScalar_comp_perm]
  congr 1; exact xxxRMatrix_abaBProd_swap w (fun β ↦ uTilde β - (l β : ℂ)) c j hj hdiff

end OffShellBetheSeriesAndSummability

end XXXSpinChain

end

