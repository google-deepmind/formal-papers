module

public import PaperLib.Dynamics.HyperbolicMarkovCoding.RuelleGibbs
public import Mathlib.Dynamics.BirkhoffSum.Basic

import PaperLib.Dynamics.HyperbolicMarkovCoding.RuelleOperator
import Mathlib.Analysis.Subadditive

/-!
# Maximal Ergodic Average and Calibrated Sub-Actions for One-Sided SFTs

Transfer-operator prefix calculus, Fekete convergence of topological pressure, maximal ergodic
averages, and the Mañé / Conze–Guivarc'h calibrated `ρ`-Hölder sub-action theorem for primitive
one-sided shifts of finite type (`Dynamics.OneSidedMarkovSpace T`).

## Main declarations
- Transfer-operator calculus & Fekete convergence: `Dynamics.IsOneSidedPrefix`,
  `Dynamics.oneSidedPrefixCons`, `Dynamics.abs_birkhoffSum_sub_le`,
  `Dynamics.sftTransferOp_iterate_nonneg`, `Dynamics.sftTransferOp_iterate_eq_sum_prefixes`,
  `Dynamics.exp_birkhoffSum_mul_le_sftTransferOp_iterate`,
  `Dynamics.sftTransferOp_iterate_one_le`, `Dynamics.bddAbove_sftTransferOp_iterate_one`,
  `Dynamics.sftPartitionSum_add_le_mul`, `Dynamics.tendsto_log_sftPartitionSum_div`,
  `Dynamics.sftTopologicalPressure_mono_of_abs_le`,
  `Dynamics.sftTopologicalPressure_add_const_of_abs_le`,
  `Dynamics.sftTopologicalPressure_add_coboundary`.
- Maximal ergodic average: `Dynamics.maxErgodicAverage`,
  `Dynamics.tendsto_sftTopologicalPressure_div_atTop`,
  `Dynamics.mul_maxErgodicAverage_le_sftTopologicalPressure`,
  `Dynamics.sftTopologicalPressure_le_mul_maxErgodicAverage_add_log_card`,
  `Dynamics.maxErgodicAverage_mono`, `Dynamics.maxErgodicAverage_add_const`,
  `Dynamics.maxErgodicAverage_add_coboundary`, `Dynamics.maxErgodicAverage_smul_of_nonneg`.
- Mañé / Conze–Guivarc'h calibrated sub-action:
  `Dynamics.calibratedPotential`, `Dynamics.exists_calibrated_subaction_of_isPrimitive`.

## References

* Liangang Ma, Mark Pollicott, *Rigidity of pressures of H\"older potentials and the fitting of
  analytic functions via them*, arXiv:2210.16794 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset Set Topology
open scoped Matrix

namespace Dynamics

section Helpers

private lemma sSup_const_mul {s : Set ℝ} (hne : s.Nonempty) (hbdd : BddAbove s) {c : ℝ}
    (hc : 0 ≤ c) : sSup ((c * ·) '' s) = c * sSup s := by
  refine le_antisymm (csSup_le (hne.image _) fun _ ⟨x, hx, hr⟩ ↦
    hr ▸ mul_le_mul_of_nonneg_left (le_csSup hbdd hx) hc) ?_
  rcases hc.eq_or_lt with rfl | hcpos
  · rw [zero_mul]
    exact le_csSup ⟨0, fun _ ⟨_, _, hr⟩ ↦ by simpa using hr.symm.le⟩
      ⟨hne.some, hne.some_mem, zero_mul _⟩
  · exact (le_div_iff₀' hcpos).mp (csSup_le hne fun x hx ↦ (le_div_iff₀' hcpos).mpr
      (le_csSup ⟨c * sSup s, fun _ ⟨y, hy, hr⟩ ↦
        hr ▸ mul_le_mul_of_nonneg_left (le_csSup hbdd hy) hc⟩ ⟨x, hx, rfl⟩))

private lemma sum_pow_sub_le_geom {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, ρ ^ (n - j) ≤ ρ / (1 - ρ) := by
  have hrew : ∑ j ∈ Finset.range n, ρ ^ (n - j) = ρ * ∑ k ∈ Finset.range n, ρ ^ k := by
    rw [Finset.mul_sum, show ∑ j ∈ Finset.range n, ρ ^ (n - j) =
        ∑ k ∈ Finset.range n, ρ ^ (k + 1) from Finset.sum_nbij' (fun j ↦ n - 1 - j)
      (fun k ↦ n - 1 - k)
      (fun j hj ↦ Finset.mem_range.mpr (by rw [Finset.mem_range] at hj; omega))
      (fun k hk ↦ Finset.mem_range.mpr (by rw [Finset.mem_range] at hk; omega))
      (fun j hj ↦ by rw [Finset.mem_range] at hj; omega)
      (fun k hk ↦ by rw [Finset.mem_range] at hk; omega)
      (fun j hj ↦ by rw [Finset.mem_range] at hj; congr 1; omega)]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']
  rw [hrew, geom_sum_eq hρ1.ne]
  have hle : (ρ ^ n - 1) / (ρ - 1) ≤ 1 / (1 - ρ) := by
    rw [show (ρ ^ n - 1) / (ρ - 1) = (1 - ρ ^ n) / (1 - ρ) by
      rw [← neg_div_neg_eq]; congr 1 <;> ring]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hρ0.le n]) (sub_pos.mpr hρ1).le
  exact (mul_le_mul_of_nonneg_left hle hρ0.le).trans_eq (by ring)

private lemma abs_smul_le {α : Type*} {f : α → ℝ} {M : ℝ} (hM : ∀ y, |f y| ≤ M) (c : ℝ) (y : α) :
    |(c • f) y| ≤ |c| * M := by
  simpa [abs_mul] using mul_le_mul_of_nonneg_left (hM y) (abs_nonneg c)

private lemma abs_smul_le_pos {α : Type*} {f : α → ℝ} {M : ℝ} (hM : ∀ y, |f y| ≤ M) {c : ℝ}
    (hc : 0 < c) (y : α) : |(c • f) y| ≤ c * M := by
  simpa [abs_of_pos hc] using abs_smul_le hM c y

end Helpers

/-! ### Prefixes, Birkhoff Sums, Transfer-Operator Bounds, and Fekete Convergence -/

section PrefixAndBirkhoff
variable {A : Type*}

/-- Admissibility of a finite prefix `w : Fin n → A` preceding `x : OneSidedMarkovSpace T`. -/
def IsOneSidedPrefix (T : A → A → Prop) (n : ℕ) (x : OneSidedMarkovSpace T) (w : Fin n → A) :
    Prop :=
  (∀ k : ℕ, (hk : k + 1 < n) → T (w ⟨k, by omega⟩) (w ⟨k + 1, hk⟩)) ∧
    ∀ hn : 0 < n, T (w ⟨n - 1, by omega⟩) (x.val 0)

lemma isOneSidedPrefix_def (T : A → A → Prop) (n : ℕ) (x : OneSidedMarkovSpace T)
    (w : Fin n → A) : IsOneSidedPrefix T n x w =
      ((∀ k : ℕ, (hk : k + 1 < n) → T (w ⟨k, by omega⟩) (w ⟨k + 1, hk⟩)) ∧
        ∀ hn : 0 < n, T (w ⟨n - 1, by omega⟩) (x.val 0)) := rfl

@[simp, grind =] lemma isOneSidedPrefix_iff {T : A → A → Prop} {n : ℕ}
    {x : OneSidedMarkovSpace T} {w : Fin n → A} : IsOneSidedPrefix T n x w ↔
      (∀ k : ℕ, (hk : k + 1 < n) → T (w ⟨k, by omega⟩) (w ⟨k + 1, hk⟩)) ∧
        ∀ hn : 0 < n, T (w ⟨n - 1, by omega⟩) (x.val 0) := Iff.rfl

/-- Prepend an admissible prefix `w : Fin n → A` onto `x : OneSidedMarkovSpace T`. -/
def oneSidedPrefixCons {T : A → A → Prop} {n : ℕ} (w : Fin n → A) (x : OneSidedMarkovSpace T)
    (hw : IsOneSidedPrefix T n x w) : OneSidedMarkovSpace T :=
  ⟨fun k ↦ if hk : k < n then w ⟨k, hk⟩ else x.val (k - n), fun k ↦ by
    by_cases h1 : k + 1 < n
    · simp only [show k < n by omega, h1, ↓reduceDIte]; exact hw.1 k h1
    · by_cases h0 : k < n
      · simp only [h0, h1, ↓reduceDIte, show k + 1 - n = 0 by omega]
        simpa only [Fin.ext_iff, show k = n - 1 by omega] using hw.2 (by omega)
      · simp only [h0, h1, ↓reduceDIte, show k + 1 - n = (k - n) + 1 by omega]; exact x.property _⟩

@[simp] lemma oneSidedPrefixCons_val_of_lt {T : A → A → Prop} {n : ℕ} (w : Fin n → A)
    (x : OneSidedMarkovSpace T) (hw : IsOneSidedPrefix T n x w) {k : ℕ} (hk : k < n) :
    (oneSidedPrefixCons w x hw).val k = w ⟨k, hk⟩ := dite_eq_left hk

@[simp] lemma oneSidedPrefixCons_val_of_ge {T : A → A → Prop} {n : ℕ} (w : Fin n → A)
    (x : OneSidedMarkovSpace T) (hw : IsOneSidedPrefix T n x w) {k : ℕ} (hk : n ≤ k) :
    (oneSidedPrefixCons w x hw).val k = x.val (k - n) := dite_eq_right (not_lt_of_ge hk)

@[simp] lemma oneSidedMarkovShift_iterate_oneSidedPrefixCons {T : A → A → Prop} {n : ℕ}
    (w : Fin n → A) (x : OneSidedMarkovSpace T) (hw : IsOneSidedPrefix T n x w) :
    (oneSidedMarkovShift T)^[n] (oneSidedPrefixCons w x hw) = x := by
  ext k; rw [oneSidedMarkovShift_iterate_val_apply,
    oneSidedPrefixCons_val_of_ge w x hw (Nat.le_add_left n k)]; simp

private lemma birkhoffSum_smul_apply {α : Type*} (f : α → α) (c : ℝ) (ψ : α → ℝ) (n : ℕ) (x : α) :
    birkhoffSum f (c • ψ) n x = c * birkhoffSum f ψ n x := by
  simp [birkhoffSum, Finset.mul_sum]

private lemma birkhoffSum_coboundary {α G : Type*} [AddCommGroup G] (f : α → α) (u : α → G)
    (n : ℕ) (x : α) : birkhoffSum f (fun y ↦ u y - u (f y)) n x = u x - u (f^[n] x) := by
  have h := birkhoffSum_apply_sub_birkhoffSum f u n x
  change birkhoffSum f (u - u ∘ f) n x = _
  rw [birkhoffSum_sub_apply, birkhoffSum_comp_apply, ← neg_sub (birkhoffSum f u n (f x)), h,
    neg_sub]

/-- Birkhoff-sum distortion bound for `OneSidedAgreesUpTo n x y`. -/
lemma abs_birkhoffSum_sub_le {T : A → A → Prop} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {ψ : OneSidedMarkovSpace T → ℝ} (hψ : IsOneSidedHolder ρ ψ) {n : ℕ}
    {x y : OneSidedMarkovSpace T} (hagree : OneSidedAgreesUpTo n x y) :
    |birkhoffSum (oneSidedMarkovShift T) ψ n x - birkhoffSum (oneSidedMarkovShift T) ψ n y| ≤
      oneSidedHolderSeminorm ρ ψ * (ρ / (1 - ρ)) := by
  rw [birkhoffSum, birkhoffSum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j hj ↦
    abs_sub_le_oneSidedHolderSeminorm_mul_pow (n := n - j) hψ fun k hk ↦ by
      simp only [oneSidedMarkovShift_iterate_val_apply]
      exact hagree (k + j) (by rw [Finset.mem_range] at hj; omega)).trans ?_)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_pow_sub_le_geom hρ0 hρ1 n)
    (oneSidedHolderSeminorm_nonneg hρ0 ψ)

end PrefixAndBirkhoff

section TransferCalculus
variable {ι : Type*} [Fintype ι]

/-- Nonnegativity of iterates of `Dynamics.sftTransferOp` on nonnegative observables. -/
lemma sftTransferOp_iterate_nonneg {T : ι → ι → Prop} {ψ φ : OneSidedMarkovSpace T → ℝ}
    (hφ : ∀ y, 0 ≤ φ y) (n : ℕ) (x : OneSidedMarkovSpace T) :
    0 ≤ (sftTransferOp T ψ)^[n] φ x := by
  induction n generalizing x with
  | zero => exact hφ x
  | succ k ih => rw [Function.iterate_succ_apply']; exact sftTransferOp_nonneg ih x

private lemma sftTransferOp_iterate_mono' {T : ι → ι → Prop}
    {ψ₁ ψ₂ φ₁ φ₂ : OneSidedMarkovSpace T → ℝ} (hψ : ∀ y, ψ₁ y ≤ ψ₂ y)
    (hφ : ∀ y, 0 ≤ φ₁ y ∧ φ₁ y ≤ φ₂ y) (n : ℕ) (x : OneSidedMarkovSpace T) :
    (sftTransferOp T ψ₁)^[n] φ₁ x ≤ (sftTransferOp T ψ₂)^[n] φ₂ x := by
  classical
  induction n generalizing x with
  | zero => exact (hφ x).2
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', sftTransferOp_def,
      sftTransferOp_def]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    split_ifs
    · exact mul_le_mul (Real.exp_le_exp.mpr (hψ _)) (ih _)
        (sftTransferOp_iterate_nonneg (fun y ↦ (hφ y).1) k _) (Real.exp_pos _).le
    · exact le_rfl

private lemma sftTransferOp_iterate_smul' (T : ι → ι → Prop) (ψ : OneSidedMarkovSpace T → ℝ)
    (c : ℝ) (φ : OneSidedMarkovSpace T → ℝ) (n : ℕ) (x : OneSidedMarkovSpace T) :
    (sftTransferOp T ψ)^[n] (c • φ) x = c * (sftTransferOp T ψ)^[n] φ x := by
  induction n generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      show (sftTransferOp T ψ)^[k] (c • φ) = c • (sftTransferOp T ψ)^[k] φ from funext ih,
      sftTransferOp_smul]

/-- Exact finite-prefix expansion of `(sftTransferOp T ψ)^[n] φ x`. -/
theorem sftTransferOp_iterate_eq_sum_prefixes (T : ι → ι → Prop)
    (ψ φ : OneSidedMarkovSpace T → ℝ) (n : ℕ) (x : OneSidedMarkovSpace T)
    [DecidablePred (IsOneSidedPrefix T n x)] :
    (sftTransferOp T ψ)^[n] φ x = ∑ w : Fin n → ι,
      if hw : IsOneSidedPrefix T n x w then
        Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ n (oneSidedPrefixCons w x hw)) *
          φ (oneSidedPrefixCons w x hw) else 0 := by
  classical
  have hmain : ∀ (m : ℕ) (y : OneSidedMarkovSpace T), (sftTransferOp T ψ)^[m] φ y =
      ∑ w : Fin m → ι, if hw : IsOneSidedPrefix T m y w then
        Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ m (oneSidedPrefixCons w y hw)) *
          φ (oneSidedPrefixCons w y hw) else 0 := by
    intro m; induction m with
    | zero =>
      intro x; simp only [Function.iterate_zero_apply]
      rw [Finset.sum_eq_single Fin.elim0 (fun w _ hw ↦ absurd (funext fun i ↦ i.elim0) hw)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      have hp : IsOneSidedPrefix T 0 x Fin.elim0 := ⟨fun _ hk ↦ by omega, fun h ↦ by omega⟩
      rw [dite_eq_left hp, birkhoffSum_zero_apply, Real.exp_zero, one_mul]
      exact congrArg φ (Subtype.ext (funext fun k ↦ by simp))
    | succ k ih =>
      intro x; rw [Function.iterate_succ_apply', sftTransferOp_def]
      let e : (Fin (k + 1) → ι) ≃ (ι × (Fin k → ι)) :=
        ⟨fun w ↦ (w (Fin.last k), Fin.init w), fun p ↦ Fin.snoc p.2 p.1, Fin.snoc_init_self,
          fun ⟨a, v⟩ ↦ Prod.ext (by simp [Fin.snoc]) (by ext i; simp [Fin.init, Fin.snoc])⟩
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases ha : T a (x.val 0)
      · rw [dite_eq_left ha, ih (oneSidedMarkovCons a x ha), Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        dsimp only [e, Equiv.coe_fn_symm_mk]
        have hiff : IsOneSidedPrefix T (k + 1) x (Fin.snoc v a) ↔
            IsOneSidedPrefix T k (oneSidedMarkovCons a x ha) v :=
          ⟨fun hw ↦ ⟨fun j hj ↦ by
                simpa [Fin.snoc, show j < k by omega, hj] using hw.1 j (by omega),
              fun _ ↦ by
                rw [oneSidedMarkovCons_val_zero]; convert hw.1 (k - 1) (by omega) using 1
                · simp [Fin.snoc, show k - 1 < k by omega]
                · simp [Fin.snoc, show k - 1 + 1 = k by omega]⟩,
            fun hv ↦ ⟨fun j hj ↦ by
              by_cases hjk : j + 1 < k
              · simpa [Fin.snoc, show j < k by omega, hjk] using hv.1 j hjk
              · have h2 := hv.2 (by omega); rw [oneSidedMarkovCons_val_zero] at h2
                simp only [Fin.snoc, show j < k by omega, hjk, ↓reduceDIte]
                convert h2 using 1
                · simp [Fin.castLT, show j = k - 1 by omega]
                · simp, fun _ ↦ by simpa [Fin.snoc] using ha⟩⟩
        by_cases hv : IsOneSidedPrefix T k (oneSidedMarkovCons a x ha) v
        · have hw : IsOneSidedPrefix T (k + 1) x (Fin.snoc v a) := hiff.mpr hv
          rw [dite_eq_left hv, dite_eq_left hw]
          have heq : oneSidedPrefixCons (Fin.snoc v a) x hw =
              oneSidedPrefixCons v (oneSidedMarkovCons a x ha) hv := by
            ext m; by_cases hm : m < k
            · rw [oneSidedPrefixCons_val_of_lt _ _ _ (by omega : m < k + 1),
                oneSidedPrefixCons_val_of_lt _ _ _ hm]; simp [Fin.snoc, hm]
            · by_cases hmk : m = k
              · rw [hmk, oneSidedPrefixCons_val_of_lt _ _ _ (Nat.lt_succ_self k),
                  oneSidedPrefixCons_val_of_ge _ _ _ le_rfl]; simp [Fin.snoc]
              · rw [oneSidedPrefixCons_val_of_ge _ _ _ (by omega : k + 1 ≤ m),
                  oneSidedPrefixCons_val_of_ge _ _ _ (by omega : k ≤ m),
                  show m - k = (m - (k + 1)) + 1 by omega, oneSidedMarkovCons_val_succ]
          rw [heq, birkhoffSum_succ_apply, Real.exp_add,
            oneSidedMarkovShift_iterate_oneSidedPrefixCons]; ring
        · rw [dite_eq_right hv, dite_eq_right (mt hiff.mp hv), mul_zero]
      · rw [dite_eq_right ha]
        exact (Finset.sum_eq_zero fun v _ ↦ dite_eq_right fun hw ↦ ha (by
          simpa [e, Fin.snoc] using hw.2 (Nat.succ_pos k))).symm
  refine (hmain n x).trans (Finset.sum_congr rfl fun w _ ↦ ?_)
  by_cases hw : IsOneSidedPrefix T n x w
  · rw [dite_eq_left hw, dite_eq_left hw]
  · rw [dite_eq_right hw, dite_eq_right hw]

/-- Every orbit gives a lower bound `exp(S_n ψ y) * φ y ≤ L_ψ^[n] φ (σ^[n] y)`. -/
theorem exp_birkhoffSum_mul_le_sftTransferOp_iterate {T : ι → ι → Prop}
    {ψ φ : OneSidedMarkovSpace T → ℝ} (hφ : ∀ z, 0 ≤ φ z) (n : ℕ) (y : OneSidedMarkovSpace T) :
    Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ n y) * φ y ≤
      (sftTransferOp T ψ)^[n] φ ((oneSidedMarkovShift T)^[n] y) := by
  classical
  rw [sftTransferOp_iterate_eq_sum_prefixes]
  let w : Fin n → ι := fun j ↦ y.val j.val
  have hw : IsOneSidedPrefix T n ((oneSidedMarkovShift T)^[n] y) w :=
    ⟨fun k _ ↦ y.property k, fun hn ↦ by
      simp only [w, oneSidedMarkovShift_iterate_val_apply, zero_add]
      simpa [show n - 1 + 1 = n by omega] using y.property (n - 1)⟩
  have hcons : oneSidedPrefixCons w ((oneSidedMarkovShift T)^[n] y) hw = y := by
    ext k; by_cases hk : k < n
    · simp [hk, w]
    · rw [oneSidedPrefixCons_val_of_ge _ _ _ (not_lt.mp hk), oneSidedMarkovShift_iterate_val_apply,
        Nat.sub_add_cancel (not_lt.mp hk)]
  have hs := Finset.single_le_sum (f := fun v : Fin n → ι ↦
    if hv : IsOneSidedPrefix T n ((oneSidedMarkovShift T)^[n] y) v then
      Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ n (oneSidedPrefixCons v _ hv)) *
        φ (oneSidedPrefixCons v _ hv) else 0)
    (fun v _ ↦ by
      split_ifs
      · exact mul_nonneg (Real.exp_pos _).le (hφ _)
      · exact le_rfl)
    (Finset.mem_univ w)
  rwa [dite_eq_left hw, hcons] at hs

lemma sftTransferOp_iterate_one_le {T : ι → ι → Prop} {ψ : OneSidedMarkovSpace T → ℝ} {M : ℝ}
    (hM : ∀ y, ψ y ≤ M) (n : ℕ) (x : OneSidedMarkovSpace T) :
    (sftTransferOp T ψ)^[n] (fun _ ↦ 1) x ≤ ((Fintype.card ι : ℝ) * Real.exp M) ^ n := by
  classical
  rw [sftTransferOp_iterate_eq_sum_prefixes]
  calc _ ≤ ∑ _w : Fin n → ι, Real.exp ((n : ℝ) * M) := Finset.sum_le_sum fun w _ ↦ by
        split_ifs with hw
        · rw [mul_one]; exact Real.exp_le_exp.mpr ((Finset.sum_le_sum fun _ _ ↦ hM _).trans_eq
            (by simp))
        · exact (Real.exp_pos _).le
    _ = ((Fintype.card ι : ℝ) * Real.exp M) ^ n := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_pow, Real.exp_natCast_mul, mul_pow]

/-- Uniform upper bound making the range of `(sftTransferOp T ψ)^[n] (fun _ ↦ 1)` bounded above. -/
lemma bddAbove_sftTransferOp_iterate_one {T : ι → ι → Prop}
    {ψ : OneSidedMarkovSpace T → ℝ} {M : ℝ} (hM : ∀ y, ψ y ≤ M) (n : ℕ) :
    BddAbove (Set.range fun x : OneSidedMarkovSpace T ↦ (sftTransferOp T ψ)^[n] (fun _ ↦ 1) x) :=
  ⟨_, by rintro _ ⟨x, rfl⟩; exact sftTransferOp_iterate_one_le hM n x⟩

lemma exp_mul_le_sftPartitionSum {T : ι → ι → Prop} [hne : Nonempty (OneSidedMarkovSpace T)]
    {ψ : OneSidedMarkovSpace T → ℝ} {M : ℝ} (hM : ∀ y, |ψ y| ≤ M) (n : ℕ) :
    Real.exp (-(n : ℝ) * M) ≤ sftPartitionSum T ψ n := by
  obtain ⟨y₀⟩ := hne
  have hS : -(n : ℝ) * M ≤ birkhoffSum (oneSidedMarkovShift T) ψ n y₀ :=
    (show -(n : ℝ) * M = ∑ _j ∈ Finset.range n, (-M) by simp).trans_le
      (Finset.sum_le_sum fun _ _ ↦ neg_le_of_abs_le (hM _))
  refine ((Real.exp_le_exp.mpr hS).trans_eq (mul_one _).symm).trans
    ((exp_birkhoffSum_mul_le_sftTransferOp_iterate (fun _ ↦ zero_le_one) n y₀).trans ?_)
  rw [sftPartitionSum_def]
  exact le_csSup (bddAbove_sftTransferOp_iterate_one (fun y ↦ (le_abs_self _).trans (hM y)) n)
    ⟨_, rfl⟩

lemma sftPartitionSum_pos {T : ι → ι → Prop} [Nonempty (OneSidedMarkovSpace T)]
    {ψ : OneSidedMarkovSpace T → ℝ} {M : ℝ} (hM : ∀ y, |ψ y| ≤ M) (n : ℕ) :
    0 < sftPartitionSum T ψ n := (Real.exp_pos _).trans_le (exp_mul_le_sftPartitionSum hM n)

lemma sftPartitionSum_le_pow {T : ι → ι → Prop} [Nonempty (OneSidedMarkovSpace T)]
    {ψ : OneSidedMarkovSpace T → ℝ} {M : ℝ} (hM : ∀ y, ψ y ≤ M) (n : ℕ) :
    sftPartitionSum T ψ n ≤ ((Fintype.card ι : ℝ) * Real.exp M) ^ n := by
  rw [sftPartitionSum_def]
  exact csSup_le (Set.range_nonempty _) fun _ ⟨x, hx⟩ ↦ hx ▸ sftTransferOp_iterate_one_le hM n x

/-- Submultiplicativity `Z_{m+n}(ψ) ≤ Z_m(ψ) * Z_n(ψ)` of `Dynamics.sftPartitionSum`. -/
theorem sftPartitionSum_add_le_mul {T : ι → ι → Prop} [hne : Nonempty (OneSidedMarkovSpace T)]
    {ψ : OneSidedMarkovSpace T → ℝ} {M : ℝ} (hM : ∀ y, ψ y ≤ M) (m n : ℕ) :
    sftPartitionSum T ψ (m + n) ≤ sftPartitionSum T ψ m * sftPartitionSum T ψ n := by
  have hZn (y) : (sftTransferOp T ψ)^[n] (fun _ ↦ 1) y ≤ sftPartitionSum T ψ n := by
    rw [sftPartitionSum_def]; exact le_csSup (bddAbove_sftTransferOp_iterate_one hM n) ⟨y, rfl⟩
  have hZn_nn : 0 ≤ sftPartitionSum T ψ n :=
    (sftTransferOp_iterate_nonneg (fun _ ↦ zero_le_one) n hne.some).trans (hZn hne.some)
  rw [sftPartitionSum_def]; refine csSup_le (Set.range_nonempty _) fun _ ⟨x, hx⟩ ↦ ?_
  rw [← hx]; dsimp only; rw [Function.iterate_add_apply]
  have h1 := sftTransferOp_iterate_mono' (ψ₁ := ψ) (ψ₂ := ψ) (φ₂ := sftPartitionSum T ψ n •
    fun _ ↦ 1) (fun _ ↦ le_rfl) (fun y ↦
      ⟨sftTransferOp_iterate_nonneg (fun _ ↦ zero_le_one) n y, by simpa using hZn y⟩) m x
  rw [sftTransferOp_iterate_smul'] at h1
  have h2 : (sftTransferOp T ψ)^[m] (fun _ ↦ 1) x ≤ sftPartitionSum T ψ m := by
    rw [sftPartitionSum_def]; exact le_csSup (bddAbove_sftTransferOp_iterate_one hM m) ⟨x, rfl⟩
  exact h1.trans ((mul_le_mul_of_nonneg_left h2 hZn_nn).trans_eq (mul_comm _ _))

/-- **Fekete convergence**: `(1 / n) * log (sftPartitionSum T ψ n) → sftTopologicalPressure T ψ`. -/
theorem tendsto_log_sftPartitionSum_div {T : ι → ι → Prop} [Nonempty (OneSidedMarkovSpace T)]
    {ψ : OneSidedMarkovSpace T → ℝ} {M : ℝ} (hM : ∀ y, |ψ y| ≤ M) :
    Tendsto (fun n : ℕ ↦ Real.log (sftPartitionSum T ψ n) / (n : ℝ))
      atTop (𝓝 (sftTopologicalPressure T ψ)) := by
  have hsub : Subadditive (fun n : ℕ ↦ Real.log (sftPartitionSum T ψ n)) := fun m n ↦ by
    rw [← Real.log_mul (sftPartitionSum_pos hM m).ne' (sftPartitionSum_pos hM n).ne']
    exact Real.log_le_log (sftPartitionSum_pos hM (m + n))
      (sftPartitionSum_add_le_mul (fun y ↦ (le_abs_self _).trans (hM y)) m n)
  have hbdd : BddBelow (Set.range fun n : ℕ ↦ Real.log (sftPartitionSum T ψ n) / (n : ℝ)) :=
    ⟨min 0 (-M), by
      rintro _ ⟨n, rfl⟩; rcases eq_or_ne n 0 with rfl | hn
      · simp
      · have hlog := Real.log_le_log (Real.exp_pos _) (exp_mul_le_sftPartitionSum hM n)
        rw [Real.log_exp] at hlog
        exact (min_le_right 0 (-M)).trans
          ((le_div_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).mpr (by linarith))⟩
  have ht := hsub.tendsto_lim hbdd; rwa [sftTopologicalPressure_eq_of_tendsto ht]

/-- Monotonicity of `Dynamics.sftTopologicalPressure` for bounded potentials. -/
theorem sftTopologicalPressure_mono_of_abs_le {T : ι → ι → Prop} [Nonempty (OneSidedMarkovSpace T)]
    {ψ₁ ψ₂ : OneSidedMarkovSpace T → ℝ} {M₁ M₂ : ℝ} (hM₁ : ∀ y, |ψ₁ y| ≤ M₁)
    (hM₂ : ∀ y, |ψ₂ y| ≤ M₂) (h : ∀ y, ψ₁ y ≤ ψ₂ y) :
    sftTopologicalPressure T ψ₁ ≤ sftTopologicalPressure T ψ₂ := by
  refine le_of_tendsto_of_tendsto (tendsto_log_sftPartitionSum_div hM₁)
    (tendsto_log_sftPartitionSum_div hM₂) (eventually_atTop.mpr ⟨1, fun n _ ↦
      div_le_div_of_nonneg_right (Real.log_le_log (sftPartitionSum_pos hM₁ n) ?_)
        (Nat.cast_nonneg n)⟩)
  rw [sftPartitionSum_def, sftPartitionSum_def]
  exact csSup_le (Set.range_nonempty _) fun _ ⟨x, hx⟩ ↦ hx ▸
    (sftTransferOp_iterate_mono' h (fun _ ↦ ⟨zero_le_one, le_rfl⟩) n x).trans
      (le_csSup (bddAbove_sftTransferOp_iterate_one (fun y ↦ (le_abs_self _).trans (hM₂ y)) n)
        ⟨x, rfl⟩)

private lemma sftTopologicalPressure_eq_add_of_birkhoff_approx {T : ι → ι → Prop}
    [Nonempty (OneSidedMarkovSpace T)] {ψ ψ' : OneSidedMarkovSpace T → ℝ} {M M' c D : ℝ}
    (hM : ∀ y, |ψ y| ≤ M) (hM' : ∀ y, |ψ' y| ≤ M')
    (hD : ∀ (n : ℕ) (y : OneSidedMarkovSpace T),
      |birkhoffSum (oneSidedMarkovShift T) ψ' n y -
        (birkhoffSum (oneSidedMarkovShift T) ψ n y + (n : ℝ) * c)| ≤ D) :
    sftTopologicalPressure T ψ' = sftTopologicalPressure T ψ + c := by
  classical
  have hZ (n : ℕ) :
      Real.exp ((n : ℝ) * c - D) * sftPartitionSum T ψ n ≤ sftPartitionSum T ψ' n ∧
      sftPartitionSum T ψ' n ≤ Real.exp ((n : ℝ) * c + D) * sftPartitionSum T ψ n := by
    have hpt (x) :
        Real.exp ((n : ℝ) * c - D) * (sftTransferOp T ψ)^[n] (fun _ ↦ 1) x ≤
          (sftTransferOp T ψ')^[n] (fun _ ↦ 1) x ∧
        (sftTransferOp T ψ')^[n] (fun _ ↦ 1) x ≤
          Real.exp ((n : ℝ) * c + D) * (sftTransferOp T ψ)^[n] (fun _ ↦ 1) x := by
      rw [sftTransferOp_iterate_eq_sum_prefixes, sftTransferOp_iterate_eq_sum_prefixes,
        Finset.mul_sum, Finset.mul_sum]
      constructor <;> refine Finset.sum_le_sum fun w _ ↦ ?_ <;> (split_ifs with hw; swap; simp)
      · rw [mul_one, mul_one, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hD n (oneSidedPrefixCons w x hw))).1])
      · rw [mul_one, mul_one, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hD n (oneSidedPrefixCons w x hw))).2])
    have hb := bddAbove_sftTransferOp_iterate_one (fun y ↦ (le_abs_self _).trans (hM y)) n
    have hb' := bddAbove_sftTransferOp_iterate_one (fun y ↦ (le_abs_self _).trans (hM' y)) n
    rw [sftPartitionSum_def, sftPartitionSum_def]
    exact ⟨by rw [← sSup_const_mul (Set.range_nonempty _) hb (Real.exp_pos _).le]
              exact csSup_le ((Set.range_nonempty _).image _) fun _ ⟨_, ⟨x, rfl⟩, hr⟩ ↦
                hr ▸ (hpt x).1.trans (le_csSup hb' ⟨x, rfl⟩),
      csSup_le (Set.range_nonempty _) fun _ ⟨x, hr⟩ ↦ hr ▸ (hpt x).2.trans
        (mul_le_mul_of_nonneg_left (le_csSup hb ⟨x, rfl⟩) (Real.exp_pos _).le)⟩
  have hlim (a : ℝ) : Tendsto
      (fun n : ℕ ↦ ((n : ℝ) * c + a + Real.log (sftPartitionSum T ψ n)) / (n : ℝ))
      atTop (𝓝 (sftTopologicalPressure T ψ + c)) := by
    have h0 : Tendsto (fun n : ℕ ↦ c + a / (n : ℝ) + Real.log (sftPartitionSum T ψ n) / (n : ℝ))
        atTop (𝓝 (sftTopologicalPressure T ψ + c)) := by
      simpa [add_zero, add_comm, add_left_comm] using
        ((tendsto_const_nhds (x := c).add (tendsto_const_nhds (x := a).div_atTop
          tendsto_natCast_atTop_atTop)).add (tendsto_log_sftPartitionSum_div hM))
    exact h0.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ by
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hn0]⟩)
  refine sftTopologicalPressure_eq_of_tendsto (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (hlim (-D)) (hlim D) (eventually_atTop.mpr ⟨1, fun n _ ↦ ?_⟩)
    (eventually_atTop.mpr ⟨1, fun n _ ↦ ?_⟩))
  · refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    have h := Real.log_le_log (mul_pos (Real.exp_pos _) (sftPartitionSum_pos hM n)) (hZ n).1
    rw [Real.log_mul (Real.exp_pos _).ne' (sftPartitionSum_pos hM n).ne', Real.log_exp] at h
    linarith
  · refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    have h := Real.log_le_log (sftPartitionSum_pos hM' n) (hZ n).2
    rw [Real.log_mul (Real.exp_pos _).ne' (sftPartitionSum_pos hM n).ne', Real.log_exp] at h
    linarith

/-- Constant-shift identity `P(ψ + c) = P(ψ) + c` for bounded `ψ`. -/
theorem sftTopologicalPressure_add_const_of_abs_le {T : ι → ι → Prop}
    [Nonempty (OneSidedMarkovSpace T)] {ψ : OneSidedMarkovSpace T → ℝ} {M : ℝ}
    (hM : ∀ y, |ψ y| ≤ M) (c : ℝ) :
    sftTopologicalPressure T (fun y ↦ ψ y + c) = sftTopologicalPressure T ψ + c :=
  sftTopologicalPressure_eq_add_of_birkhoff_approx hM
    (M' := M + |c|) (fun y ↦ (abs_add_le _ _).trans (add_le_add (hM y) le_rfl)) (D := 0)
    fun n y ↦ by simp [birkhoffSum, Finset.sum_add_distrib]

/-- Coboundary invariance `P(ψ + u - u ∘ σ) = P(ψ)` for any bounded `ψ` and bounded `u`. -/
theorem sftTopologicalPressure_add_coboundary {T : ι → ι → Prop}
    [Nonempty (OneSidedMarkovSpace T)] {ψ u : OneSidedMarkovSpace T → ℝ} {M B : ℝ}
    (hM : ∀ y, |ψ y| ≤ M) (hB : ∀ y, |u y| ≤ B) :
    sftTopologicalPressure T (fun y ↦ ψ y + u y - u (oneSidedMarkovShift T y)) =
      sftTopologicalPressure T ψ := by
  simpa using sftTopologicalPressure_eq_add_of_birkhoff_approx hM (c := 0) (D := 2 * B)
    (M' := M + 2 * B) (fun y ↦ by
      linarith [abs_sub (ψ y + u y) (u (oneSidedMarkovShift T y)),
        abs_add_le (ψ y) (u y), hM y, hB y, hB (oneSidedMarkovShift T y)])
    fun n y ↦ by
      have hSn : birkhoffSum (oneSidedMarkovShift T)
            (fun z ↦ ψ z + u z - u (oneSidedMarkovShift T z)) n y =
          birkhoffSum (oneSidedMarkovShift T) ψ n y +
            (u y - u ((oneSidedMarkovShift T)^[n] y)) := by
        rw [← birkhoffSum_coboundary (oneSidedMarkovShift T) u n y, birkhoffSum, birkhoffSum,
          birkhoffSum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hSn, mul_zero, add_zero, add_sub_cancel_left]
      exact (abs_sub _ _).trans (by linarith [hB y, hB ((oneSidedMarkovShift T)^[n] y)])

lemma sftTopologicalPressure_bounds {T : ι → ι → Prop} [hne : Nonempty (OneSidedMarkovSpace T)]
    {ψ : OneSidedMarkovSpace T → ℝ} {M : ℝ} (hM : ∀ y, |ψ y| ≤ M) :
    -M ≤ sftTopologicalPressure T ψ ∧
      sftTopologicalPressure T ψ ≤ M + Real.log (Fintype.card ι) := by
  have hcard : (0 : ℝ) < Fintype.card ι :=
    have : Nonempty ι := ⟨hne.some.val 0⟩; Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨ge_of_tendsto (tendsto_log_sftPartitionSum_div hM)
      (eventually_atTop.mpr ⟨1, fun n hn ↦ (le_div_iff₀ (Nat.cast_pos.mpr (by omega))).mpr (by
        have h := Real.log_le_log (Real.exp_pos _) (exp_mul_le_sftPartitionSum hM n)
        rw [Real.log_exp] at h; linarith)⟩),
    le_of_tendsto (tendsto_log_sftPartitionSum_div hM)
      (eventually_atTop.mpr ⟨1, fun n hn ↦ (div_le_iff₀ (Nat.cast_pos.mpr (by omega))).mpr (by
        have h := Real.log_le_log (sftPartitionSum_pos hM n)
          (sftPartitionSum_le_pow (fun y ↦ (le_abs_self _).trans (hM y)) n)
        rw [Real.log_pow, Real.log_mul hcard.ne' (Real.exp_pos M).ne', Real.log_exp] at h
        linarith)⟩)⟩

end TransferCalculus

/-! ### Maximal Ergodic Average `maxErgodicAverage` -/

section MaxErgodicAverage
variable {ι : Type*} [Fintype ι]

/-- Maximal ergodic average $\beta(\varphi) = \inf_{t > 0} P(t \varphi) / t$. -/
noncomputable def maxErgodicAverage (T : ι → ι → Prop) (φ : OneSidedMarkovSpace T → ℝ) : ℝ :=
  sInf ((fun t : ℝ ↦ sftTopologicalPressure T (t • φ) / t) '' Set.Ioi 0)

lemma maxErgodicAverage_def (T : ι → ι → Prop) (φ : OneSidedMarkovSpace T → ℝ) :
    maxErgodicAverage T φ =
      sInf ((fun t : ℝ ↦ sftTopologicalPressure T (t • φ) / t) '' Set.Ioi 0) := rfl

private lemma sftMaxBirkhoff_subadd_and_bounds {T : ι → ι → Prop}
    [hne : Nonempty (OneSidedMarkovSpace T)] {φ : OneSidedMarkovSpace T → ℝ} {M : ℝ}
    (hM : ∀ y, |φ y| ≤ M) :
    ∃ β : ℝ, ∀ t : ℝ, 0 < t →
      t * β ≤ sftTopologicalPressure T (t • φ) ∧
        sftTopologicalPressure T (t • φ) ≤ t * β + Real.log (Fintype.card ι) := by
  classical
  let u : ℕ → ℝ := fun n ↦
    sSup (Set.range fun y : OneSidedMarkovSpace T ↦ birkhoffSum (oneSidedMarkovShift T) φ n y)
  have hu_bdd (n : ℕ) :
      BddAbove (Set.range fun y ↦ birkhoffSum (oneSidedMarkovShift T) φ n y) := ⟨(n : ℝ) * M, by
    rintro _ ⟨y, rfl⟩; exact (Finset.sum_le_sum fun _ _ ↦ (le_abs_self _).trans (hM _)).trans_eq
      (by simp)⟩
  have hu_sub : Subadditive u := fun m n ↦ csSup_le (Set.range_nonempty _) fun _ ⟨y, hy⟩ ↦ by
    rw [← hy]; dsimp only; rw [birkhoffSum_add_right_apply]
    exact add_le_add (le_csSup (hu_bdd m) ⟨y, rfl⟩) (le_csSup (hu_bdd n) ⟨_, rfl⟩)
  have hu_bd : BddBelow (Set.range fun n : ℕ ↦ u n / (n : ℝ)) := ⟨min 0 (-M), by
    rintro _ ⟨n, rfl⟩; rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have h1 : -(n : ℝ) * M ≤ u n :=
        ((show -(n : ℝ) * M = ∑ _j ∈ Finset.range n, (-M) by simp).trans_le
          (Finset.sum_le_sum fun _ _ ↦ neg_le_of_abs_le (hM _))).trans
          (le_csSup (hu_bdd n) ⟨hne.some, rfl⟩)
      exact (min_le_right 0 (-M)).trans
        ((le_div_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).mpr (by linarith))⟩
  have hcard : (0 : ℝ) < Fintype.card ι :=
    have : Nonempty ι := ⟨hne.some.val 0⟩; Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨hu_sub.lim, fun t ht ↦ ?_⟩
  have hMt : ∀ y, |(t • φ) y| ≤ t * M := abs_smul_le_pos hM ht
  have hZ_lo (n : ℕ) : Real.exp (t * u n) ≤ sftPartitionSum T (t • φ) n := by
    have hsup : u n ≤ Real.log (sftPartitionSum T (t • φ) n) / t :=
      csSup_le (Set.range_nonempty _) fun _ ⟨y, hy⟩ ↦ hy ▸ (le_div_iff₀ ht).mpr (by
        rw [mul_comm]
        have h1 : Real.exp (t * birkhoffSum (oneSidedMarkovShift T) φ n y) ≤
            sftPartitionSum T (t • φ) n := by
          rw [← birkhoffSum_smul_apply, ← mul_one (Real.exp _)]
          exact (exp_birkhoffSum_mul_le_sftTransferOp_iterate (fun _ ↦ zero_le_one) n y).trans
            (by rw [sftPartitionSum_def]; exact le_csSup (bddAbove_sftTransferOp_iterate_one
              (fun z ↦ (le_abs_self _).trans (hMt z)) n) ⟨_, rfl⟩)
        have h2 := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2)
    rw [le_div_iff₀ ht, mul_comm] at hsup
    exact (Real.exp_le_exp.mpr hsup).trans_eq (Real.exp_log (sftPartitionSum_pos hMt n))
  have hZ_hi (n : ℕ) :
      sftPartitionSum T (t • φ) n ≤ (Fintype.card ι : ℝ) ^ n * Real.exp (t * u n) := by
      rw [sftPartitionSum_def]; refine csSup_le (Set.range_nonempty _) fun _ ⟨x, hx⟩ ↦ ?_
      rw [← hx]; dsimp only; rw [sftTransferOp_iterate_eq_sum_prefixes]
      refine (Finset.sum_le_sum fun w _ ↦ ?_).trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_pow])
      split_ifs with hw
      · rw [mul_one, birkhoffSum_smul_apply]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_csSup (hu_bdd n) ⟨_, rfl⟩) ht.le)
      · exact (Real.exp_pos _).le
  have hlim_u := hu_sub.tendsto_lim hu_bd
  refine ⟨le_of_tendsto_of_tendsto (hlim_u.const_mul t) (tendsto_log_sftPartitionSum_div hMt)
      (eventually_atTop.mpr ⟨1, fun n _ ↦ by
        dsimp only; rw [← mul_div_assoc]
        have hlog := Real.log_le_log (Real.exp_pos _) (hZ_lo n); rw [Real.log_exp] at hlog
        exact div_le_div_of_nonneg_right hlog (Nat.cast_nonneg n)⟩),
    le_of_tendsto_of_tendsto (tendsto_log_sftPartitionSum_div hMt)
      ((hlim_u.const_mul t).add_const (Real.log (Fintype.card ι)))
      (eventually_atTop.mpr ⟨1, fun n hn ↦ by
        dsimp only; have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have hlog := Real.log_le_log (sftPartitionSum_pos hMt n) (hZ_hi n)
        rw [Real.log_mul (pow_pos hcard n).ne' (Real.exp_pos _).ne', Real.log_pow,
          Real.log_exp] at hlog
        have hdiv := div_le_div_of_nonneg_right hlog hn0.le
        rw [add_div, mul_div_cancel_left₀ _ hn0.ne', mul_div_assoc] at hdiv; linarith⟩)⟩

/-- Uniform lower/upper bounds and zero-temperature convergence `P(t • φ) / t → β(φ)`. -/
theorem tendsto_sftTopologicalPressure_div_atTop {T : ι → ι → Prop}
    [Nonempty (OneSidedMarkovSpace T)] {φ : OneSidedMarkovSpace T → ℝ} {M : ℝ}
    (hM : ∀ y, |φ y| ≤ M) :
    Tendsto (fun t : ℝ ↦ sftTopologicalPressure T (t • φ) / t)
      atTop (𝓝 (maxErgodicAverage T φ)) := by
  obtain ⟨β, hβ⟩ := sftMaxBirkhoff_subadd_and_bounds hM
  have hsq : Tendsto (fun t : ℝ ↦ sftTopologicalPressure T (t • φ) / t) atTop (𝓝 β) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa [add_zero] using (tendsto_const_nhds (x := Real.log (Fintype.card ι)).div_atTop
        tendsto_id).const_add β)
      (eventually_atTop.mpr ⟨1, fun t ht ↦ (le_div_iff₀ (by linarith)).mpr
        (by linarith [(hβ t (by linarith)).1])⟩)
      (eventually_atTop.mpr ⟨1, fun t ht ↦ by
        have ht0 : 0 < t := by linarith
        rw [show β + Real.log (Fintype.card ι) / t = (t * β + Real.log (Fintype.card ι)) / t by
          field_simp [ht0.ne']]
        exact div_le_div_of_nonneg_right (hβ t ht0).2 ht0.le⟩)
  have hbdd : BddBelow ((fun t : ℝ ↦ sftTopologicalPressure T (t • φ) / t) '' Set.Ioi 0) :=
    ⟨β, fun _ ⟨t, ht, hr⟩ ↦ hr ▸ (le_div_iff₀ ht).mpr (by linarith [(hβ t ht).1])⟩
  have hβ_eq : maxErgodicAverage T φ = β := le_antisymm
    (ge_of_tendsto hsq (eventually_atTop.mpr ⟨1, fun t ht ↦
      csInf_le hbdd ⟨t, Set.mem_Ioi.mpr (by linarith), rfl⟩⟩))
    (le_csInf ⟨_, 1, zero_lt_one, rfl⟩ fun _ ⟨t, ht, hr⟩ ↦
      hr ▸ (le_div_iff₀ ht).mpr (by linarith [(hβ t ht).1]))
  rwa [hβ_eq]

/-- Uniform lower bound `t * β(φ) ≤ P(t • φ)` for all `t > 0`. -/
theorem mul_maxErgodicAverage_le_sftTopologicalPressure {T : ι → ι → Prop}
    [Nonempty (OneSidedMarkovSpace T)] {φ : OneSidedMarkovSpace T → ℝ} {M : ℝ}
    (hM : ∀ y, |φ y| ≤ M) {t : ℝ} (ht : 0 < t) :
    t * maxErgodicAverage T φ ≤ sftTopologicalPressure T (t • φ) := by
  obtain ⟨β, hβ⟩ := sftMaxBirkhoff_subadd_and_bounds hM
  have hbdd : BddBelow ((fun s : ℝ ↦ sftTopologicalPressure T (s • φ) / s) '' Set.Ioi 0) :=
    ⟨β, fun _ ⟨s, hs, hr⟩ ↦ hr ▸ (le_div_iff₀ hs).mpr (by linarith [(hβ s hs).1])⟩
  have h := (le_div_iff₀ ht).mp (csInf_le hbdd ⟨t, ht, rfl⟩)
  rw [maxErgodicAverage_def]; linarith

/-- Uniform upper bound `P(t • φ) ≤ t * β(φ) + log |ι|` for all `t > 0`. -/
theorem sftTopologicalPressure_le_mul_maxErgodicAverage_add_log_card {T : ι → ι → Prop}
    [Nonempty (OneSidedMarkovSpace T)] {φ : OneSidedMarkovSpace T → ℝ} {M : ℝ}
    (hM : ∀ y, |φ y| ≤ M) {t : ℝ} (ht : 0 < t) :
    sftTopologicalPressure T (t • φ) ≤
      t * maxErgodicAverage T φ + Real.log (Fintype.card ι) := by
  obtain ⟨β, hβ⟩ := sftMaxBirkhoff_subadd_and_bounds hM
  have hge : β ≤ maxErgodicAverage T φ := le_csInf ⟨_, 1, zero_lt_one, rfl⟩ fun _ ⟨s, hs, hr⟩ ↦
    hr ▸ (le_div_iff₀ hs).mpr (by linarith [(hβ s hs).1])
  linarith [(hβ t ht).2, mul_le_mul_of_nonneg_left hge ht.le]

theorem maxErgodicAverage_eq_of_tendsto {T : ι → ι → Prop} [Nonempty (OneSidedMarkovSpace T)]
    {φ : OneSidedMarkovSpace T → ℝ} {M L : ℝ} (hM : ∀ y, |φ y| ≤ M)
    (hL : Tendsto (fun t : ℝ ↦ sftTopologicalPressure T (t • φ) / t) atTop (𝓝 L)) :
    maxErgodicAverage T φ = L :=
  tendsto_nhds_unique (tendsto_sftTopologicalPressure_div_atTop hM) hL

theorem maxErgodicAverage_mono {T : ι → ι → Prop} [Nonempty (OneSidedMarkovSpace T)]
    {φ₁ φ₂ : OneSidedMarkovSpace T → ℝ} {M₁ M₂ : ℝ} (hM₁ : ∀ y, |φ₁ y| ≤ M₁)
    (hM₂ : ∀ y, |φ₂ y| ≤ M₂) (h : ∀ y, φ₁ y ≤ φ₂ y) :
    maxErgodicAverage T φ₁ ≤ maxErgodicAverage T φ₂ :=
  le_of_tendsto_of_tendsto (tendsto_sftTopologicalPressure_div_atTop hM₁)
    (tendsto_sftTopologicalPressure_div_atTop hM₂) (eventually_atTop.mpr ⟨1, fun t ht ↦
      div_le_div_of_nonneg_right (sftTopologicalPressure_mono_of_abs_le
        (abs_smul_le_pos hM₁ (by linarith)) (abs_smul_le_pos hM₂ (by linarith))
        fun y ↦ mul_le_mul_of_nonneg_left (h y) (by linarith)) (by linarith)⟩)

theorem maxErgodicAverage_add_const {T : ι → ι → Prop} [Nonempty (OneSidedMarkovSpace T)]
    {φ : OneSidedMarkovSpace T → ℝ} {M : ℝ} (hM : ∀ y, |φ y| ≤ M) (c : ℝ) :
    maxErgodicAverage T (fun y ↦ φ y + c) = maxErgodicAverage T φ + c :=
  maxErgodicAverage_eq_of_tendsto (M := M + |c|)
    (fun y ↦ (abs_add_le _ _).trans (add_le_add (hM y) le_rfl))
    (((tendsto_sftTopologicalPressure_div_atTop hM).add_const c).congr'
      (eventually_atTop.mpr ⟨1, fun t ht ↦ by
        have ht0 : 0 < t := by linarith
        dsimp only
        rw [show t • (fun y ↦ φ y + c) = fun y ↦ (t • φ) y + t * c by ext y; simp [mul_add],
          sftTopologicalPressure_add_const_of_abs_le (abs_smul_le_pos hM ht0) (t * c),
          add_div, mul_div_cancel_left₀ c ht0.ne']⟩))

@[simp] theorem maxErgodicAverage_zero (T : ι → ι → Prop) [Nonempty (OneSidedMarkovSpace T)] :
    maxErgodicAverage T (0 : OneSidedMarkovSpace T → ℝ) = 0 :=
  maxErgodicAverage_eq_of_tendsto (M := 0) (fun _ ↦ by simp) (by
    simpa [smul_zero] using (tendsto_const_nhds (x := sftTopologicalPressure T 0)).div_atTop
      tendsto_id)

@[simp] theorem maxErgodicAverage_const (T : ι → ι → Prop) [Nonempty (OneSidedMarkovSpace T)]
    (c : ℝ) : maxErgodicAverage T (fun _ ↦ c) = c := by
  simpa using maxErgodicAverage_add_const (T := T) (φ := 0) (M := 0) (fun _ ↦ by simp) c

theorem maxErgodicAverage_add_coboundary {T : ι → ι → Prop} [Nonempty (OneSidedMarkovSpace T)]
    {φ u : OneSidedMarkovSpace T → ℝ} {M B : ℝ} (hM : ∀ y, |φ y| ≤ M) (hB : ∀ y, |u y| ≤ B) :
    maxErgodicAverage T (fun y ↦ φ y + u y - u (oneSidedMarkovShift T y)) =
      maxErgodicAverage T φ :=
  maxErgodicAverage_eq_of_tendsto (M := M + 2 * B) (fun y ↦ by
    linarith [abs_sub (φ y + u y) (u (oneSidedMarkovShift T y)), abs_add_le (φ y) (u y),
      hM y, hB y, hB (oneSidedMarkovShift T y)])
    ((tendsto_sftTopologicalPressure_div_atTop hM).congr' (eventually_atTop.mpr ⟨1, fun t ht ↦ by
      have ht0 : 0 < t := by linarith
      dsimp only
      rw [show t • (fun y ↦ φ y + u y - u (oneSidedMarkovShift T y)) =
          fun y ↦ (t • φ) y + (t • u) y - (t • u) (oneSidedMarkovShift T y) by
            ext y; simp only [Pi.smul_apply, smul_eq_mul]; ring,
        sftTopologicalPressure_add_coboundary (abs_smul_le_pos hM ht0)
          (abs_smul_le_pos hB ht0)]⟩))

theorem maxErgodicAverage_smul_of_nonneg {T : ι → ι → Prop} [Nonempty (OneSidedMarkovSpace T)]
    {φ : OneSidedMarkovSpace T → ℝ} {M : ℝ} (hM : ∀ y, |φ y| ≤ M) {c : ℝ} (hc : 0 ≤ c) :
    maxErgodicAverage T (c • φ) = c * maxErgodicAverage T φ := by
  rcases hc.eq_or_lt with rfl | hcpos
  · simp
  · refine maxErgodicAverage_eq_of_tendsto (abs_smul_le_pos hM hcpos)
      ((((tendsto_sftTopologicalPressure_div_atTop hM).comp
        (tendsto_id.atTop_mul_const hcpos)).const_mul c).congr'
        (eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩))
    simp only [Function.comp_apply, id_eq, smul_smul]
    field_simp [hcpos.ne', (show (0 : ℝ) < t by linarith).ne']

end MaxErgodicAverage

/-! ### Mañé / Conze–Guivarc'h Calibrated `ρ`-Hölder Sub-Action -/

section CalibratedSubaction

/-- Casting a natural-number transition-matrix power to `ℝ` agrees with the real power. -/
lemma natCast_pow_transitionMatrix_eq {A : Type*} [Fintype A] [DecidableEq A]
    (T : A → A → Prop) (m : ℕ) (a b : A) :
    (Matrix.transitionMatrix ℝ T ^ m) a b = ((Matrix.transitionMatrix ℕ T ^ m) a b : ℝ) := by
  classical
  induction m generalizing a b with
  | zero => by_cases h : a = b <;> simp [h]
  | succ k ih =>
    simp only [pow_succ, Matrix.mul_apply, Nat.cast_sum, Nat.cast_mul]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [ih a c]; by_cases h : T c b <;> simp [Matrix.transitionMatrix_apply, h]

/-- A positive entry in `(Matrix.transitionMatrix ℝ T) ^ r` yields an admissible Markov word of
length `r + 1`. -/
lemma exists_isMarkovWord_of_pow_pos {A : Type*} [Fintype A] [DecidableEq A]
    {T : A → A → Prop} {r : ℕ} {a b : A} (hpos : 0 < (Matrix.transitionMatrix ℝ T ^ r) a b) :
    ∃ v : Fin (r + 1) → A, IsMarkovWord T v ∧ v 0 = a ∧ v (Fin.last r) = b := by
  classical
  rw [natCast_pow_transitionMatrix_eq, pow_transitionMatrix_nat_apply_eq_card] at hpos
  have hc := Nat.cast_pos.mp hpos; by_contra! hall
  have he : IsEmpty {v : Fin (r + 1) → A | IsMarkovWord T v ∧ v 0 = a ∧ v (Fin.last r) = b} :=
    ⟨fun ⟨v, hv⟩ ↦ hall v hv.1 hv.2.1 hv.2.2⟩
  rw [@Nat.card_of_isEmpty _ he] at hc; exact lt_irrefl 0 hc

/-- An admissible Markov word of length `r + 1` witnesses positivity of
`(Matrix.transitionMatrix ℝ T) ^ r`. -/
lemma pow_transitionMatrix_pos_of_isMarkovWord {A : Type*} [Fintype A] [DecidableEq A]
    {T : A → A → Prop} {r : ℕ} {a b : A} (v : Fin (r + 1) → A) (hv : IsMarkovWord T v)
    (hv0 : v 0 = a) (hvr : v (Fin.last r) = b) :
    0 < (Matrix.transitionMatrix ℝ T ^ r) a b := by
  classical
  rw [natCast_pow_transitionMatrix_eq, pow_transitionMatrix_nat_apply_eq_card]
  exact Nat.cast_pos.mpr (Nat.card_pos_iff.mpr ⟨⟨v, hv, hv0, hvr⟩, Set.toFinite _⟩)

/-- Distortion inequality for a positive Ruelle–Perron–Frobenius eigenfunction:
`h x ≤ exp (|ψ|_ρ * (ρ / (1 - ρ)) * ρ ^ n) * h y` whenever `x, y` agree on the first `n ≥ 1`
coordinates. -/
private lemma eigenfunc_ratio_le_exp {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [TopologicalSpace ι] {T : ι → ι → Prop} {ρ lam : ℝ} {ψ h : OneSidedMarkovSpace T → ℝ}
    {m ν : MeasureTheory.Measure (OneSidedMarkovSpace T)}
    {νHat : MeasureTheory.Measure (TwoSidedMarkovSpace T)}
    (hRG : IsRuelleGibbsEquilibrium T ρ ψ lam h m ν νHat) :
    ∀ {n : ℕ}, 1 ≤ n → ∀ x y : OneSidedMarkovSpace T, OneSidedAgreesUpTo n x y →
      h x ≤ Real.exp (oneSidedHolderSeminorm ρ ψ * (ρ / (1 - ρ)) * ρ ^ n) * h y := by
  classical
  have hρ0 := hRG.rho_pos; have hρ1 := hRG.rho_lt_one; have hψ := hRG.isOneSidedHolder_potential
  let C := oneSidedHolderSeminorm ρ ψ; let A := C * (ρ / (1 - ρ))
  have hA_eq : (C + A) * ρ = A := by
    dsimp [A]; field_simp [(sub_pos.mpr hρ1).ne']; ring
  have hA_nn : 0 ≤ A :=
    mul_nonneg (oneSidedHolderSeminorm_nonneg hρ0 ψ) (div_nonneg hρ0.le (sub_pos.mpr hρ1).le)
  have hiter (k : ℕ) : ∀ {n : ℕ}, 1 ≤ n → ∀ x y : OneSidedMarkovSpace T,
      OneSidedAgreesUpTo n x y →
      (sftTransferOp T ψ)^[k] (fun _ ↦ 1) x ≤
        Real.exp (A * ρ ^ n) * (sftTransferOp T ψ)^[k] (fun _ ↦ 1) y := by
    induction k with
    | zero =>
      intro n _ _ _ _; simp only [Function.iterate_zero_apply, mul_one]
      exact Real.one_le_exp (mul_nonneg hA_nn (pow_nonneg hρ0.le n))
    | succ k ih =>
      intro n hn x y hxy
      rw [Function.iterate_succ_apply', sftTransferOp_def, sftTransferOp_def, Finset.mul_sum]
      have hx0 : x.val 0 = y.val 0 := hxy 0 (by omega)
      refine Finset.sum_le_sum fun a _ ↦ ?_
      by_cases ha : T a (x.val 0)
      · have hay : T a (y.val 0) := hx0 ▸ ha
        rw [dite_eq_left ha, dite_eq_left hay]
        have hagr : OneSidedAgreesUpTo (n + 1) (oneSidedMarkovCons a x ha)
            (oneSidedMarkovCons a y hay) := fun j hj ↦ by
          cases j with | zero => rfl | succ r => exact hxy r (by omega)
        have he : Real.exp (ψ (oneSidedMarkovCons a x ha)) ≤
            Real.exp (C * ρ ^ (n + 1)) * Real.exp (ψ (oneSidedMarkovCons a y hay)) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by
            linarith [(le_abs_self _).trans (abs_sub_le_oneSidedHolderSeminorm_mul_pow hψ hagr)])
        have hmul := mul_le_mul he (ih (Nat.succ_pos n) _ _ hagr)
          (sftTransferOp_iterate_nonneg (fun _ ↦ zero_le_one) k _) (by positivity)
        have hpow : Real.exp (C * ρ ^ (n + 1)) * Real.exp (A * ρ ^ (n + 1)) =
            Real.exp (A * ρ ^ n) := by
          rw [← Real.exp_add, ← add_mul, pow_succ', ← mul_assoc, hA_eq]
        linarith [show (Real.exp (C * ρ ^ (n + 1)) * Real.exp (ψ (oneSidedMarkovCons a y hay))) *
            (Real.exp (A * ρ ^ (n + 1)) *
              (sftTransferOp T ψ)^[k] (fun _ ↦ 1) (oneSidedMarkovCons a y hay)) =
            Real.exp (A * ρ ^ n) * (Real.exp (ψ (oneSidedMarkovCons a y hay)) *
              (sftTransferOp T ψ)^[k] (fun _ ↦ 1) (oneSidedMarkovCons a y hay)) by
          rw [← hpow]; ring]
      · rw [dite_eq_right ha, dite_eq_right (fun hy ↦ ha (hx0.symm ▸ hy)), mul_zero]
  have := hRG.isProbabilityMeasure_m
  obtain ⟨K, _, θ, ⟨hθ0, hθ1⟩, hgap⟩ := hRG.spectral_gap
  have htend (z : OneSidedMarkovSpace T) :
      Tendsto (fun k : ℕ ↦ lam⁻¹ ^ k * (sftTransferOp T ψ)^[k] (fun _ ↦ 1) z) atTop (𝓝 (h z)) := by
    let oneF : OneSidedMarkovSpace T → ℝ := fun _ ↦ 1
    let err (k : ℕ) (w : OneSidedMarkovSpace T) :=
      lam⁻¹ ^ k * (sftTransferOp T ψ)^[k] oneF w - h w
    have h1 : Tendsto (fun k : ℕ ↦ K * θ ^ k * oneSidedHolderNorm ρ oneF) atTop (𝓝 0) := by
      simpa [mul_zero] using (tendsto_const_nhds (x := K).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0.le hθ1)).mul_const _
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) h1)
    rw [Real.norm_eq_abs]
    have hg := hgap oneF (isOneSidedHolder_const hρ0 1) k
    have hint : (∫ _ : OneSidedMarkovSpace T, (1 : ℝ) ∂m) = 1 := by simp
    simp only [oneF, hint, one_mul] at hg
    have hlam_nn : 0 ≤ lam⁻¹ ^ k := pow_nonneg (inv_pos.mpr hRG.eigval_pos).le k
    have hbdd : BddAbove (Set.range fun w ↦ |err k w|) :=
      ⟨oneSidedSupNorm h + lam⁻¹ ^ k * ((Fintype.card ι : ℝ) * Real.exp (oneSidedSupNorm ψ)) ^ k,
        fun _ ⟨w, hr⟩ ↦ hr ▸ (abs_sub _ _).trans (by
          have hL := sftTransferOp_iterate_one_le (T := T) (ψ := ψ) (M := oneSidedSupNorm ψ)
            (fun y ↦ (le_abs_self _).trans (abs_apply_le_oneSidedSupNorm hψ y)) k w
          have hnn := sftTransferOp_iterate_nonneg (T := T) (ψ := ψ) (fun _ ↦ zero_le_one) k w
          rw [abs_of_nonneg (mul_nonneg hlam_nn hnn)]
          linarith [mul_le_mul_of_nonneg_left hL hlam_nn,
            abs_apply_le_oneSidedSupNorm hRG.isOneSidedHolder_eigenfunc w])⟩
    exact (le_csSup hbdd ⟨z, rfl⟩).trans
      ((le_add_of_nonneg_right (oneSidedHolderSeminorm_nonneg hρ0 _)).trans hg)
  intro n hn x y hxy
  exact le_of_tendsto_of_tendsto (htend x) ((htend y).const_mul _)
    (Eventually.of_forall fun k ↦ by
      have hlam_nn : 0 ≤ lam⁻¹ ^ k := pow_nonneg (inv_pos.mpr hRG.eigval_pos).le k
      linarith [mul_le_mul_of_nonneg_left (hiter k hn x y hxy) hlam_nn,
        show lam⁻¹ ^ k * (Real.exp (A * ρ ^ n) * (sftTransferOp T ψ)^[k] (fun _ ↦ 1) y) =
          Real.exp (A * ρ ^ n) * (lam⁻¹ ^ k * (sftTransferOp T ψ)^[k] (fun _ ↦ 1) y) by ring])

/-- Calibrated potential $\tilde{\varphi}(x) = \varphi(x) + u(x) - u(\sigma x) - \beta$. -/
def calibratedPotential {A : Type*} (T : A → A → Prop) (φ u : OneSidedMarkovSpace T → ℝ)
    (β : ℝ) (x : OneSidedMarkovSpace T) : ℝ :=
  φ x + u x - u (oneSidedMarkovShift T x) - β

lemma calibratedPotential_def {A : Type*} (T : A → A → Prop) (φ u : OneSidedMarkovSpace T → ℝ)
    (β : ℝ) (x : OneSidedMarkovSpace T) :
    calibratedPotential T φ u β x = φ x + u x - u (oneSidedMarkovShift T x) - β := rfl

@[simp, grind =] lemma calibratedPotential_apply {A : Type*} (T : A → A → Prop)
    (φ u : OneSidedMarkovSpace T → ℝ) (β : ℝ) (x : OneSidedMarkovSpace T) :
    calibratedPotential T φ u β x = φ x + u x - u (oneSidedMarkovShift T x) - β := rfl

/-- Shifting a $\rho$-Hölder function preserves `IsOneSidedHolder ρ`. -/
lemma isOneSidedHolder_comp_shift {A : Type*} {T : A → A → Prop} {ρ : ℝ} (hρ0 : 0 < ρ)
    {u : OneSidedMarkovSpace T → ℝ} (hu : IsOneSidedHolder ρ u) :
    IsOneSidedHolder ρ (fun x ↦ u (oneSidedMarkovShift T x)) := by
  have h1 : ∀ x, |u (oneSidedMarkovShift T x)| ≤ oneSidedSupNorm u :=
    fun x ↦ abs_apply_le_oneSidedSupNorm hu _
  let H := max (2 * oneSidedSupNorm u) (oneSidedHolderSeminorm ρ u / ρ)
  refine (isOneSidedHolder_of_bounds (H := H) hρ0 (oneSidedSupNorm_nonneg u)
    (le_trans (mul_nonneg zero_le_two (oneSidedSupNorm_nonneg u)) (le_max_left _ _)) h1
    fun n x y hxy ↦ ?_).1
  cases n with
  | zero =>
    rw [pow_zero, mul_one]
    exact (abs_sub _ _).trans (by
      linarith [h1 x, h1 y, le_max_left (2 * oneSidedSupNorm u) (oneSidedHolderSeminorm ρ u / ρ)])
  | succ m =>
    have hsh : OneSidedAgreesUpTo m (oneSidedMarkovShift T x) (oneSidedMarkovShift T y) :=
      fun k hk ↦ hxy (k + 1) (by omega)
    calc |u (oneSidedMarkovShift T x) - u (oneSidedMarkovShift T y)|
        ≤ oneSidedHolderSeminorm ρ u * ρ ^ m :=
          abs_sub_le_oneSidedHolderSeminorm_mul_pow hu hsh
      _ = (oneSidedHolderSeminorm ρ u / ρ) * ρ ^ (m + 1) := by
          rw [pow_succ]; field_simp [hρ0.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hρ0.le _)

lemma isOneSidedHolder_calibratedPotential {A : Type*} {T : A → A → Prop} {ρ : ℝ}
    {φ u : OneSidedMarkovSpace T → ℝ} (hφ : IsOneSidedHolder ρ φ) (hu : IsOneSidedHolder ρ u)
    (β : ℝ) : IsOneSidedHolder ρ (calibratedPotential T φ u β) := by
  have hrew : calibratedPotential T φ u β =
      (φ + u) - (fun x ↦ u (oneSidedMarkovShift T x)) - (fun _ ↦ β) := by ext x; simp
  rw [hrew]
  exact ((hφ.add hu).sub (isOneSidedHolder_comp_shift hu.1 hu)).sub (isOneSidedHolder_const hφ.1 β)

/-- Pressure identity `P(t • φ̃) = P(t • φ) - t * β` for any `t : ℝ`. -/
theorem sftTopologicalPressure_smul_calibratedPotential {ι : Type*} [Fintype ι]
    {T : ι → ι → Prop} [Nonempty (OneSidedMarkovSpace T)] {φ u : OneSidedMarkovSpace T → ℝ}
    {M B : ℝ} (hM : ∀ y, |φ y| ≤ M) (hB : ∀ y, |u y| ≤ B) (β t : ℝ) :
    sftTopologicalPressure T (t • calibratedPotential T φ u β) =
      sftTopologicalPressure T (t • φ) - t * β := by
  have heq : t • calibratedPotential T φ u β =
      fun y ↦ ((t • φ) y + (t • u) y - (t • u) (oneSidedMarkovShift T y)) + (-(t * β)) := by
    ext y; simp only [Pi.smul_apply, smul_eq_mul, calibratedPotential_def]; ring
  rw [heq]
  have hMt : ∀ y, |(t • φ) y| ≤ |t| * M := fun y ↦ by
    simpa [abs_mul] using mul_le_mul_of_nonneg_left (hM y) (abs_nonneg t)
  have hBt : ∀ y, |(t • u) y| ≤ |t| * B := fun y ↦ by
    simpa [abs_mul] using mul_le_mul_of_nonneg_left (hB y) (abs_nonneg t)
  rw [sftTopologicalPressure_add_const_of_abs_le (M := |t| * M + 2 * (|t| * B)) (fun y ↦ by
    linarith [abs_sub ((t • φ) y + (t • u) y) ((t • u) (oneSidedMarkovShift T y)),
      abs_add_le ((t • φ) y) ((t • u) y), hMt y, hBt y, hBt (oneSidedMarkovShift T y)]),
    sftTopologicalPressure_add_coboundary hMt hBt, ← sub_eq_add_neg]

/-- Uniform `ρ`-Hölder distortion bound for rescaled log-eigenfunctions `(1/t) log (h x / h x₀)`. -/
private lemma logEigenfunc_holder_dist {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [TopologicalSpace ι] {T : ι → ι → Prop} {ρ t lam : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (ht : 0 < t) {φ h : OneSidedMarkovSpace T → ℝ} (hφ : IsOneSidedHolder ρ φ)
    {m ν : MeasureTheory.Measure (OneSidedMarkovSpace T)}
    {νHat : MeasureTheory.Measure (TwoSidedMarkovSpace T)}
    (hrg : IsRuelleGibbsEquilibrium T ρ (t • φ) lam h m ν νHat) (x₀ : OneSidedMarkovSpace T)
    {n : ℕ} (hn : 1 ≤ n) {x y : OneSidedMarkovSpace T} (hxy : OneSidedAgreesUpTo n x y) :
    |(1 / t) * Real.log (h x / h x₀) - (1 / t) * Real.log (h y / h x₀)| ≤
      oneSidedHolderSeminorm ρ φ * (ρ / (1 - ρ)) * ρ ^ n := by
  let Aφ := oneSidedHolderSeminorm ρ φ * (ρ / (1 - ρ))
  have hu_mul (z : OneSidedMarkovSpace T) :
      t * ((1 / t) * Real.log (h z / h x₀)) = Real.log (h z) - Real.log (h x₀) := by
    rw [← mul_assoc, mul_one_div_cancel ht.ne', one_mul,
      Real.log_div (hrg.eigenfunc_pos z).ne' (hrg.eigenfunc_pos x₀).ne']
  have hsemi : oneSidedHolderSeminorm ρ (t • φ) ≤ t * oneSidedHolderSeminorm ρ φ := by
    rw [oneSidedHolderSeminorm_def]
    refine Real.sSup_le ?_ (mul_nonneg ht.le (oneSidedHolderSeminorm_nonneg hρ0 φ))
    rintro _ ⟨j, rfl⟩; rw [div_le_iff₀ (pow_pos hρ0 j)]
    refine Real.sSup_le ?_ (mul_nonneg (mul_nonneg ht.le
      (oneSidedHolderSeminorm_nonneg hρ0 φ)) (pow_nonneg hρ0.le j))
    rintro _ ⟨a, b, hab, rfl⟩
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_of_pos ht]
    exact (mul_le_mul_of_nonneg_left (abs_sub_le_oneSidedHolderSeminorm_mul_pow hφ hab)
      ht.le).trans_eq (by ring)
  have hstep (p q : OneSidedMarkovSpace T) (hpq : OneSidedAgreesUpTo n p q) :
      (1 / t) * Real.log (h p / h x₀) - (1 / t) * Real.log (h q / h x₀) ≤ Aφ * ρ ^ n := by
    have hlog := Real.log_le_log (hrg.eigenfunc_pos p) (eigenfunc_ratio_le_exp hrg hn p q hpq)
    rw [Real.log_mul (Real.exp_pos _).ne' (hrg.eigenfunc_pos q).ne', Real.log_exp] at hlog
    have hle : oneSidedHolderSeminorm ρ (t • φ) * (ρ / (1 - ρ)) * ρ ^ n ≤ t * (Aφ * ρ ^ n) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsemi
        (div_nonneg hρ0.le (sub_pos.mpr hρ1).le)) (pow_nonneg hρ0.le n)).trans_eq
        (by dsimp [Aφ]; ring)
    exact le_of_mul_le_mul_left (by rw [mul_sub, hu_mul, hu_mul]; linarith) ht
  exact abs_le.mpr ⟨by linarith [hstep y x (fun j hj ↦ (hxy j hj).symm)], hstep x y hxy⟩

/-- Finite-temperature Bellman upper/lower step bounds for `(1/t) log (h x / h x₀)`. -/
private lemma logEigenfunc_step_bounds {ι : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace ι]
    [TopologicalSpace ι] {T : ι → ι → Prop} {ρ t lam : ℝ} (ht : 0 < t)
    {φ h : OneSidedMarkovSpace T → ℝ} {m ν : MeasureTheory.Measure (OneSidedMarkovSpace T)}
    {νHat : MeasureTheory.Measure (TwoSidedMarkovSpace T)}
    (hrg : IsRuelleGibbsEquilibrium T ρ (t • φ) lam h m ν νHat) (x₀ x : OneSidedMarkovSpace T) :
    let u : OneSidedMarkovSpace T → ℝ := fun z ↦ (1 / t) * Real.log (h z / h x₀)
    (∀ (a : ι) (ha : T a (x.val 0)),
      φ (oneSidedMarkovCons a x ha) + u (oneSidedMarkovCons a x ha) ≤ Real.log lam / t + u x) ∧
    (∃ (a : ι) (ha : T a (x.val 0)),
      Real.log lam / t + u x - Real.log (Fintype.card ι) / t ≤
        φ (oneSidedMarkovCons a x ha) + u (oneSidedMarkovCons a x ha)) := by
  classical
  intro u
  have hu_mul (z : OneSidedMarkovSpace T) : t * u z = Real.log (h z) - Real.log (h x₀) := by
    dsimp [u]; rw [← mul_assoc, mul_one_div_cancel ht.ne', one_mul,
      Real.log_div (hrg.eigenfunc_pos z).ne' (hrg.eigenfunc_pos x₀).ne']
  have heig := hrg.sftTransferOp_eigenfunc x; rw [sftTransferOp_def] at heig
  refine ⟨fun a ha ↦ ?_, ?_⟩
  · have hterm : Real.exp ((t • φ) (oneSidedMarkovCons a x ha)) * h (oneSidedMarkovCons a x ha) ≤
        lam * h x := by
      rw [← heig]
      have hs := Finset.single_le_sum (f := fun b : ι ↦ if hb : T b (x.val 0) then
        Real.exp ((t • φ) (oneSidedMarkovCons b x hb)) * h (oneSidedMarkovCons b x hb) else 0)
        (fun b _ ↦ by
          split_ifs
          · exact mul_nonneg (Real.exp_pos _).le (hrg.eigenfunc_pos _).le
          · exact le_rfl) (Finset.mem_univ a)
      rwa [dite_eq_left ha] at hs
    have hlog := Real.log_le_log (mul_pos (Real.exp_pos _) (hrg.eigenfunc_pos _)) hterm
    rw [Real.log_mul (Real.exp_pos _).ne' (hrg.eigenfunc_pos _).ne', Real.log_exp,
      Real.log_mul hrg.eigval_pos.ne' (hrg.eigenfunc_pos x).ne'] at hlog
    exact le_of_mul_le_mul_left (by
      rw [mul_add, mul_add, mul_div_cancel₀ _ ht.ne', hu_mul, hu_mul]
      simp only [Pi.smul_apply, smul_eq_mul] at hlog; linarith) ht
  · let cardR : ℝ := Fintype.card ι
    have hcard_pos : 0 < cardR := Nat.cast_pos.mpr Fintype.card_pos
    have hsum_pos : 0 < lam * h x := mul_pos hrg.eigval_pos (hrg.eigenfunc_pos x)
    let term (b : ι) : ℝ := if hb : T b (x.val 0) then
      Real.exp ((t • φ) (oneSidedMarkovCons b x hb)) * h (oneSidedMarkovCons b x hb) else 0
    have hex_b : ∃ a ∈ Finset.univ, lam * h x / cardR ≤ term a := by
      by_contra! hall
      have hlt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty hall
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_div_cancel₀ _ hcard_pos.ne'] at hlt
      exact lt_irrefl _ (heig.symm ▸ hlt)
    obtain ⟨a, _, ha_ge⟩ := hex_b
    have hTa : T a (x.val 0) := by
      by_contra hna; rw [show term a = 0 from dite_eq_right hna] at ha_ge
      linarith [div_pos hsum_pos hcard_pos]
    refine ⟨a, hTa, ?_⟩
    rw [show term a = Real.exp ((t • φ) (oneSidedMarkovCons a x hTa)) *
        h (oneSidedMarkovCons a x hTa) from dite_eq_left hTa] at ha_ge
    have hlog := Real.log_le_log (div_pos hsum_pos hcard_pos) ha_ge
    rw [Real.log_div hsum_pos.ne' hcard_pos.ne',
      Real.log_mul hrg.eigval_pos.ne' (hrg.eigenfunc_pos x).ne',
      Real.log_mul (Real.exp_pos _).ne' (hrg.eigenfunc_pos _).ne', Real.log_exp] at hlog
    exact le_of_mul_le_mul_left (by
      rw [mul_sub, mul_add, mul_add, mul_div_cancel₀ _ ht.ne', mul_div_cancel₀ _ ht.ne',
        hu_mul, hu_mul]
      simp only [Pi.smul_apply, smul_eq_mul] at hlog; linarith) ht

/-- Uniform `L^∞` bound for `(1/t) log (h x / h x₀)` via primitivity mixing time `M₀`. -/
private lemma logEigenfunc_abs_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [MeasurableSpace ι] [TopologicalSpace ι] {T : ι → ι → Prop} [Nonempty (OneSidedMarkovSpace T)]
    {M₀ : ℕ} (hM₀_pos : 0 < M₀) (hpow_pos : ∀ a b : ι, 0 < (Matrix.transitionMatrix ℝ T ^ M₀) a b)
    {ρ t lam : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ht1 : 1 ≤ t) {φ h : OneSidedMarkovSpace T → ℝ}
    (hφ : IsOneSidedHolder ρ φ) {m ν : MeasureTheory.Measure (OneSidedMarkovSpace T)}
    {νHat : MeasureTheory.Measure (TwoSidedMarkovSpace T)}
    (hrg : IsRuelleGibbsEquilibrium T ρ (t • φ) lam h m ν νHat) (x₀ x : OneSidedMarkovSpace T) :
    |(1 / t) * Real.log (h x / h x₀)| ≤
      oneSidedHolderSeminorm ρ φ * (ρ / (1 - ρ)) * ρ +
        (M₀ : ℝ) * (2 * oneSidedSupNorm φ + Real.log (Fintype.card ι)) := by
  have ht : 0 < t := lt_of_lt_of_le one_pos ht1
  let u : OneSidedMarkovSpace T → ℝ := fun z ↦ (1 / t) * Real.log (h z / h x₀)
  let Mφ := oneSidedSupNorm φ
  let Aφ := oneSidedHolderSeminorm ρ φ * (ρ / (1 - ρ))
  have hMφ : ∀ y, |φ y| ≤ Mφ := abs_apply_le_oneSidedSupNorm hφ
  have hcard_ge : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.mpr Fintype.card_pos
  have hosc (y z : OneSidedMarkovSpace T) :
      u y - u z ≤ Aφ * ρ + (M₀ : ℝ) * (2 * Mφ + Real.log (Fintype.card ι)) := by
    obtain ⟨v, hv_w, hv0, hvn⟩ := exists_isMarkovWord_of_pow_pos (hpow_pos (y.val 0) (z.val 0))
    have hw : IsOneSidedPrefix T M₀ z (fun j ↦ v j.castSucc) :=
      ⟨fun j hj ↦ hv_w ⟨j, by omega⟩, fun _ ↦ by
        have := hv_w ⟨M₀ - 1, by omega⟩
        have hl : (⟨M₀ - 1, by omega⟩ : Fin M₀).succ = Fin.last M₀ := by ext; simp; omega
        rwa [hl, hvn] at this⟩
    let p := oneSidedPrefixCons (fun j ↦ v j.castSucc) z hw
    have h1 : u y - u p ≤ Aφ * ρ := by
      dsimp only [u, Aφ]
      simpa only [pow_one] using (le_abs_self _).trans
        (logEigenfunc_holder_dist hρ0 hρ1 ht hφ hrg x₀ le_rfl (x := y) (y := p) fun j hj ↦ by
          obtain rfl : j = 0 := by omega
          rw [oneSidedPrefixCons_val_of_lt _ _ _ hM₀_pos]; exact hv0.symm)
    have htele : ∀ r : ℕ, birkhoffSum (oneSidedMarkovShift T) φ r p + u p ≤
        (r : ℝ) * (Real.log lam / t) + u ((oneSidedMarkovShift T)^[r] p) := by
      intro r; induction r with
      | zero => simp
      | succ r ih =>
        rw [birkhoffSum_succ_apply, Nat.cast_succ, add_mul, one_mul,
          Function.iterate_succ_apply' (oneSidedMarkovShift T) r p]
        have hq := (logEigenfunc_step_bounds ht hrg x₀
          (oneSidedMarkovShift T ((oneSidedMarkovShift T)^[r] p))).1
          (((oneSidedMarkovShift T)^[r] p).val 0) (((oneSidedMarkovShift T)^[r] p).property 0)
        rw [oneSidedMarkovCons_oneSidedMarkovShift] at hq; linarith
    have hstep_sum := htele M₀
    rw [oneSidedMarkovShift_iterate_oneSidedPrefixCons] at hstep_sum
    have hS_lo : -(M₀ : ℝ) * Mφ ≤ birkhoffSum (oneSidedMarkovShift T) φ M₀ p :=
      (show -(M₀ : ℝ) * Mφ = ∑ _j ∈ Finset.range M₀, (-Mφ) by simp).trans_le
        (Finset.sum_le_sum fun _ _ ↦ neg_le_of_abs_le (hMφ _))
    have hlam_hi : Real.log lam / t ≤ Mφ + Real.log (Fintype.card ι) := by
      rw [← hrg.sftTopologicalPressure_eq_log_eigval]
      have hhi := (sftTopologicalPressure_bounds (ψ := t • φ) (M := t * Mφ)
        (abs_smul_le_pos hMφ ht)).2
      have hdiv := div_le_div_of_nonneg_right hhi ht.le
      rw [add_div, mul_div_cancel_left₀ _ ht.ne'] at hdiv
      linarith [div_le_self (Real.log_nonneg hcard_ge) ht1]
    have hM0_nn : (0 : ℝ) ≤ M₀ := Nat.cast_nonneg M₀
    nlinarith [mul_le_mul_of_nonneg_left hlam_hi hM0_nn]
  have hux₀ : u x₀ = 0 := by simp [u, div_self (hrg.eigenfunc_pos x₀).ne']
  exact abs_le.mpr ⟨by linarith [hosc x₀ x], by linarith [hosc x x₀]⟩

/-- Arzelà–Ascoli subsequence extraction for uniformly bounded, equicontinuous `ρ`-Hölder
functions on `OneSidedMarkovSpace T`. -/
private lemma exists_holder_subseq_limit {ι : Type*} [Finite ι] {T : ι → ι → Prop}
    (x₀ : OneSidedMarkovSpace T) {ρ A B : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hB_nn : 0 ≤ B)
    (uSeq : ℕ → OneSidedMarkovSpace T → ℝ) (hu_bdd : ∀ k x, |uSeq k x| ≤ B)
    (hu_dist : ∀ k {n : ℕ}, 1 ≤ n → ∀ {x y : OneSidedMarkovSpace T},
      OneSidedAgreesUpTo n x y → |uSeq k x - uSeq k y| ≤ A * ρ ^ n) :
    ∃ (u : OneSidedMarkovSpace T → ℝ) (sub : ℕ → ℕ), StrictMono sub ∧
      IsOneSidedHolder ρ u ∧ ∀ x, Tendsto (fun m ↦ uSeq (sub m) x) atTop (𝓝 (u x)) := by
  classical
  let D := Σ N : ℕ, Fin N → ι
  let q : D → OneSidedMarkovSpace T := fun d ↦
    if hd : (oneSidedCylinder T d.2).Nonempty then hd.some else x₀
  obtain ⟨v, _, sub, hsub_mono, hv_tend⟩ := isCompact_univ.tendsto_subseq
    (x := fun (k : ℕ) (d : D) ↦ (⟨uSeq k (q d), abs_le.mp (hu_bdd k (q d))⟩ : Set.Icc (-B) B))
    (fun _ ↦ Set.mem_univ _)
  have hq_tend (d : D) : Tendsto (fun m ↦ uSeq (sub m) (q d)) atTop (𝓝 (v d).val) :=
    continuous_subtypeVal.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp hv_tend) d)
  have hcauchy (x : OneSidedMarkovSpace T) : CauchySeq (fun m ↦ uSeq (sub m) x) := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    have hpow0 : Tendsto (fun N : ℕ ↦ A * ρ ^ N) atTop (𝓝 0) := by
      simpa [mul_zero] using
        tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
      (hpow0.eventually (gt_mem_nhds (by linarith : 0 < ε / 3)))
    let N := max N₀ 1; have hN1 : 1 ≤ N := le_max_right _ _
    have hNε : A * ρ ^ N < ε / 3 := hN₀ N (le_max_left _ _)
    let d : D := ⟨N, fun j : Fin N ↦ x.val j.val⟩
    have hagr : OneSidedAgreesUpTo N x (q d) := fun j hj ↦ by
      have hd : (oneSidedCylinder T d.2).Nonempty := ⟨x, fun _ ↦ rfl⟩
      have hm : q d ∈ oneSidedCylinder T d.2 := by
        dsimp [q]; rw [dite_eq_left hd]; exact hd.some_mem
      exact (hm ⟨j, hj⟩).symm
    obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp (hq_tend d).cauchySeq (ε / 3) (by linarith)
    refine ⟨K, fun m hm n hn ↦ ?_⟩; rw [Real.dist_eq]
    have h3 : |uSeq (sub m) (q d) - uSeq (sub n) (q d)| < ε / 3 := by
      simpa [Real.dist_eq] using hK m hm n hn
    have h1 := hu_dist (sub m) hN1 hagr; have h2 := hu_dist (sub n) hN1 hagr
    calc |uSeq (sub m) x - uSeq (sub n) x|
        ≤ |uSeq (sub m) x - uSeq (sub m) (q d)| + |uSeq (sub m) (q d) - uSeq (sub n) (q d)| +
            |uSeq (sub n) (q d) - uSeq (sub n) x| := by
          linarith [abs_sub_le (uSeq (sub m) x) (uSeq (sub m) (q d)) (uSeq (sub n) x),
            abs_sub_le (uSeq (sub m) (q d)) (uSeq (sub n) (q d)) (uSeq (sub n) x)]
      _ < ε := by rw [abs_sub_comm (uSeq (sub n) (q d))]; linarith
  let u : OneSidedMarkovSpace T → ℝ := fun x ↦ (cauchySeq_tendsto_of_complete (hcauchy x)).choose
  have hu_tend (x) : Tendsto (fun m ↦ uSeq (sub m) x) atTop (𝓝 (u x)) :=
    (cauchySeq_tendsto_of_complete (hcauchy x)).choose_spec
  have hu_abs (x) : |u x| ≤ B :=
    le_of_tendsto (hu_tend x).abs (Eventually.of_forall fun m ↦ hu_bdd (sub m) x)
  have hu_hol : IsOneSidedHolder ρ u := by
    refine (isOneSidedHolder_of_bounds (H := max (2 * B) A) hρ0 hB_nn
      (le_trans (mul_nonneg zero_le_two hB_nn) (le_max_left _ _)) hu_abs fun n x y hxy ↦ ?_).1
    cases n with
    | zero =>
      rw [pow_zero, mul_one]
      exact (abs_sub _ _).trans (by linarith [hu_abs x, hu_abs y, le_max_left (2 * B) A])
    | succ m =>
      exact (le_of_tendsto ((hu_tend x).sub (hu_tend y)).abs
        (Eventually.of_forall fun k ↦ hu_dist (sub k) (Nat.succ_pos m) hxy)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hρ0.le _))
  exact ⟨u, sub, hsub_mono, hu_hol, hu_tend⟩

/-- **Mañé / Conze–Guivarc'h Calibrated Sub-Action Theorem** (under standard Lean axioms): for a
primitive SFT `T`
and a one-sided $\rho$-Hölder potential `φ` (`0 < ρ < 1`), there exists a $\rho$-Hölder sub-action
`u` satisfying the calibrated equation
`max_{a : T a (x_0)} (φ(a · x) + u(a · x)) = β(φ) + u(x)` everywhere. -/
theorem exists_calibrated_subaction_of_isPrimitive {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {φ : OneSidedMarkovSpace T → ℝ}
    (hφ : IsOneSidedHolder ρ φ) :
    ∃ u : OneSidedMarkovSpace T → ℝ, IsOneSidedHolder ρ u ∧
      ∀ x : OneSidedMarkovSpace T,
        (∀ (a : ι) (h : T a (x.val 0)),
          φ (oneSidedMarkovCons a x h) + u (oneSidedMarkovCons a x h) ≤
            maxErgodicAverage T φ + u x) ∧
        (∃ (a : ι) (h : T a (x.val 0)),
          φ (oneSidedMarkovCons a x h) + u (oneSidedMarkovCons a x h) =
            maxErgodicAverage T φ + u x) := by
  classical
  let _ : TopologicalSpace ι := ⊥; have : DiscreteTopology ι := ⟨rfl⟩
  let _ : MeasurableSpace ι := ⊤; have : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  have : Nonempty (OneSidedMarkovSpace T) := nonempty_oneSidedMarkovSpace_of_isPrimitive hprim
  obtain ⟨x₀⟩ := ‹Nonempty (OneSidedMarkovSpace T)›
  let β := maxErgodicAverage T φ; let Mφ := oneSidedSupNorm φ
  have hMφ : ∀ y, |φ y| ≤ Mφ := abs_apply_le_oneSidedSupNorm hφ
  have hMφ_nn : 0 ≤ Mφ := oneSidedSupNorm_nonneg φ
  let Aφ := oneSidedHolderSeminorm ρ φ * (ρ / (1 - ρ))
  have hAφ_nn : 0 ≤ Aφ :=
    mul_nonneg (oneSidedHolderSeminorm_nonneg hρ0 φ) (div_nonneg hρ0.le (sub_pos.mpr hρ1).le)
  obtain ⟨M₀, hM₀_pos, hpow_pos⟩ := hprim.exists_pos_pow
  let cardR : ℝ := Fintype.card ι
  have hcard_ge : (1 : ℝ) ≤ cardR := Nat.one_le_cast.mpr Fintype.card_pos
  let tSeq : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  have ht_pos (k : ℕ) : 0 < tSeq k := by dsimp [tSeq]; positivity
  have ht_ge1 (k : ℕ) : 1 ≤ tSeq k := by dsimp [tSeq]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hRPF (k : ℕ) := ruelle_perronFrobenius_gibbs_of_isPrimitive hprim hρ0 hρ1 (hφ.smul (tSeq k))
  let lamSeq (k : ℕ) : ℝ := (hRPF k).choose
  let hSeq (k : ℕ) : OneSidedMarkovSpace T → ℝ := (hRPF k).choose_spec.choose
  have hRG (k : ℕ) : ∃ m ν νHat,
      IsRuelleGibbsEquilibrium T ρ (tSeq k • φ) (lamSeq k) (hSeq k) m ν νHat :=
    (hRPF k).choose_spec.choose_spec
  let uSeq (k : ℕ) (x : OneSidedMarkovSpace T) : ℝ :=
    (1 / tSeq k) * Real.log (hSeq k x / hSeq k x₀)
  let B : ℝ := Aφ * ρ + (M₀ : ℝ) * (2 * Mφ + Real.log cardR)
  have hB_nn : 0 ≤ B := by have := Real.log_nonneg hcard_ge; positivity
  have hu_dist (k : ℕ) {n : ℕ} (hn : 1 ≤ n) {x y : OneSidedMarkovSpace T}
      (hxy : OneSidedAgreesUpTo n x y) : |uSeq k x - uSeq k y| ≤ Aφ * ρ ^ n := by
    obtain ⟨_, _, _, hrg⟩ := hRG k
    exact logEigenfunc_holder_dist hρ0 hρ1 (ht_pos k) hφ hrg x₀ hn hxy
  have hfin_eq (k : ℕ) (x : OneSidedMarkovSpace T) :
      (∀ (a : ι) (h : T a (x.val 0)),
        φ (oneSidedMarkovCons a x h) + uSeq k (oneSidedMarkovCons a x h) ≤
          Real.log (lamSeq k) / tSeq k + uSeq k x) ∧
      (∃ (a : ι) (h : T a (x.val 0)),
        Real.log (lamSeq k) / tSeq k + uSeq k x - Real.log cardR / tSeq k ≤
          φ (oneSidedMarkovCons a x h) + uSeq k (oneSidedMarkovCons a x h)) := by
    obtain ⟨_, _, _, hrg⟩ := hRG k
    exact logEigenfunc_step_bounds (ht_pos k) hrg x₀ x
  have hu_bdd (k : ℕ) (x : OneSidedMarkovSpace T) : |uSeq k x| ≤ B := by
    obtain ⟨_, _, _, hrg⟩ := hRG k
    exact logEigenfunc_abs_le hM₀_pos hpow_pos hρ0 hρ1 (ht_ge1 k) hφ hrg x₀ x
  have hlam_eq (k : ℕ) : Real.log (lamSeq k) = sftTopologicalPressure T (tSeq k • φ) := by
    obtain ⟨_, _, _, hrg⟩ := hRG k; exact hrg.sftTopologicalPressure_eq_log_eigval.symm
  obtain ⟨u, sub, hsub_mono, hu_hol, hu_tend⟩ :=
    exists_holder_subseq_limit x₀ hρ0 hρ1 hB_nn uSeq hu_bdd hu_dist
  have ht_atTop : Tendsto (fun m : ℕ ↦ tSeq (sub m)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hsub_mono.tendsto_atTop).atTop_add tendsto_const_nhds
  have hlam_tend : Tendsto (fun m ↦ Real.log (lamSeq (sub m)) / tSeq (sub m)) atTop (𝓝 β) := by
    simp_rw [hlam_eq]; exact (tendsto_sftTopologicalPressure_div_atTop hMφ).comp ht_atTop
  refine ⟨u, hu_hol, fun x ↦ ⟨fun a h ↦ le_of_tendsto_of_tendsto
    (tendsto_const_nhds.add (hu_tend (oneSidedMarkovCons a x h))) (hlam_tend.add (hu_tend x))
    (Eventually.of_forall fun m ↦ (hfin_eq (sub m) x).1 a h), ?_⟩⟩
  let pick (m : ℕ) : ι := ((hfin_eq (sub m) x).2).choose
  obtain ⟨a, ha_inf⟩ := Finite.exists_infinite_fiber pick
  have hinf : (pick ⁻¹' {a}).Infinite := Set.infinite_coe_iff.mp ha_inf
  have hfreq : ∃ᶠ m in atTop, pick m = a := Filter.frequently_atTop.mpr fun N ↦ by
    obtain ⟨m, hm, hgt⟩ := (hinf.sdiff (Set.finite_lt_nat N)).nonempty
    exact ⟨m, Nat.le_of_not_lt hgt, hm⟩
  have hTa : T a (x.val 0) := by
    obtain ⟨m, rfl⟩ := hinf.nonempty; exact ((hfin_eq (sub m) x).2).choose_spec.choose
  refine ⟨a, hTa, le_antisymm (le_of_tendsto_of_tendsto
    (tendsto_const_nhds.add (hu_tend (oneSidedMarkovCons a x hTa))) (hlam_tend.add (hu_tend x))
    (Eventually.of_forall fun m ↦ (hfin_eq (sub m) x).1 a hTa)) ?_⟩
  by_contra! hlt
  let δ := ((β + u x) - (φ (oneSidedMarkovCons a x hTa) + u (oneSidedMarkovCons a x hTa))) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hL : Tendsto (fun m ↦ Real.log (lamSeq (sub m)) / tSeq (sub m) + uSeq (sub m) x -
      Real.log cardR / tSeq (sub m)) atTop (𝓝 (β + u x)) := by
    simpa [sub_zero] using (hlam_tend.add (hu_tend x)).sub (tendsto_const_nhds.div_atTop ht_atTop)
  have hR := tendsto_const_nhds (x := φ (oneSidedMarkovCons a x hTa)).add
    (hu_tend (oneSidedMarkovCons a x hTa))
  have hev := (hL.eventually (lt_mem_nhds (by linarith : β + u x - δ < β + u x))).and
    (hR.eventually (gt_mem_nhds (by linarith : φ (oneSidedMarkovCons a x hTa) +
      u (oneSidedMarkovCons a x hTa) < φ (oneSidedMarkovCons a x hTa) +
        u (oneSidedMarkovCons a x hTa) + δ)))
  obtain ⟨m, hm_eq, hmL, hmR⟩ := (hfreq.and_eventually hev).exists
  have hbd := ((hfin_eq (sub m) x).2).choose_spec.choose_spec
  have hcons : oneSidedMarkovCons ((hfin_eq (sub m) x).2).choose x
      ((hfin_eq (sub m) x).2).choose_spec.choose = oneSidedMarkovCons a x hTa := by
    ext k; cases k with | zero => exact hm_eq | succ r => rfl
  rw [hcons] at hbd; dsimp [δ] at hmL hmR; linarith

end CalibratedSubaction

end Dynamics
