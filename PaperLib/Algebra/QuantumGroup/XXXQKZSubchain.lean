module

public import PaperLib.Algebra.QuantumGroup.XXXQKZ

import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Data.Finset.NoncommProd

/-!
# Rational XXX Subchain Monodromy, Tail-Initial Magnon Splits, and Spin Weights

Subchain monodromy and algebraic Bethe ansatz identities for the rational isotropic
$\mathfrak{sl}_2$ (XXX) spin chain on `QuantumInformation.QubitSpace N`, isolating the algebraic
building blocks for the Babujian--Karowski off-shell Bethe qKZ cyclic shift relation, total-$S^z$
weight, and transfer-matrix factorizations:

1. **Subchain monodromy matrices and RTT/ABA algebra**: `subMono`, distinct-site commutation
   (`subMono_comm_laxMatrix`, `subMono_comm_subMono`), subchain RTT relation, commutation of
   off-shell creation operators (`subB_comm_of_ne`), and multi-magnon products `subBProd` and
   `abaBSetProd`.
2. **Head/tail splitting of multi-magnon Bethe states**: `abaBSetProd_eq_tail` and
   `abaBSetProd_eq_init`, separating site $0$ (respectively site $N$) from the remaining length-$N$
   subchain, together with cyclic left-shift intertwining (`cycShiftLeftOp_subBProd_tail`) and the
   $S^z$ commutation identities (`totalSpinZ_mul_subMono`, `totalSpinZ_mul_abaB`,
   `totalSpinZ_abaBProd`).
3. **Projector reduction and norm bounds**: `spinProjUpOp_abaB_of_spinProjUpOp`,
   `spinProjUpOp_subBProd_tail`, and `norm_subBProd_tail_refVacuum_le`, bounding tail-subchain
   Bethe states directly by `abaB` operator norms.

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
open scoped BigOperators

section SubchainMonodromy

/-- Ordered Lax-matrix product over an arbitrary site list `ks : List (Fin N)`. -/
noncomputable def subMono {N : ℕ} (w : Fin N → ℂ) (u c : ℂ) (ks : List (Fin N)) :
    Matrix (Fin 2) (Fin 2) (Module.End ℂ (QubitSpace N)) :=
  ks.foldl (fun T k ↦ T * laxMatrix (w k) u c k) 1

lemma subMono_def {N : ℕ} (w : Fin N → ℂ) (u c : ℂ) (ks : List (Fin N)) :
    subMono w u c ks = ks.foldl (fun T k ↦ T * laxMatrix (w k) u c k) 1 := by rfl

@[simp] lemma subMono_nil {N : ℕ} (w : Fin N → ℂ) (u c : ℂ) : subMono w u c [] = 1 := by
  rw [subMono_def, List.foldl_nil]

lemma subMono_snoc {N : ℕ} (w : Fin N → ℂ) (u c : ℂ) (ks : List (Fin N)) (k : Fin N) :
    subMono w u c (ks ++ [k]) = subMono w u c ks * laxMatrix (w k) u c k := by
  simp [subMono]

lemma subMono_cons {N : ℕ} (w : Fin N → ℂ) (u c : ℂ) (k : Fin N) (ks : List (Fin N)) :
    subMono w u c (k :: ks) = laxMatrix (w k) u c k * subMono w u c ks := by
  have hl : ∀ (l : List (Fin N)) (T : Matrix (Fin 2) (Fin 2) (Module.End ℂ (QubitSpace N))),
      l.foldl (fun A m ↦ A * laxMatrix (w m) u c m) T = T * subMono w u c l := by
    intro l; induction l with
    | nil => intro T; simp [subMono]
    | cons a l ih =>
      intro T; simp only [subMono, List.foldl_cons, one_mul] at ih ⊢
      rw [ih, ih (laxMatrix (w a) u c a), mul_assoc]
  simp only [subMono, List.foldl_cons, one_mul]; exact hl ks (laxMatrix (w k) u c k)

lemma subMono_append {N : ℕ} (w : Fin N → ℂ) (u c : ℂ) (l₁ l₂ : List (Fin N)) :
    subMono w u c (l₁ ++ l₂) = subMono w u c l₁ * subMono w u c l₂ := by
  induction l₁ with
  | nil => simp [subMono_nil]
  | cons k l₁ ih => rw [List.cons_append, subMono_cons, subMono_cons, ih, mul_assoc]

/-- The subchain monodromy over `List.finRange N` is `monodromyMatrix`. -/
theorem subMono_finRange {N : ℕ} (w : Fin N → ℂ) (u c : ℂ) :
    subMono w u c (List.finRange N) = monodromyMatrix w u c := by
  rw [subMono_def, monodromyMatrix_def]

/-- Matrix entries of `subMono` commute with `laxMatrix` entries at any site `k ∉ ks`. -/
theorem subMono_comm_laxMatrix {N : ℕ} (w : Fin N → ℂ) (u v c : ℂ) (ks : List (Fin N))
    {k : Fin N} (hk : k ∉ ks) (a₁ b₁ a₂ b₂ : Fin 2) :
    Commute (subMono w u c ks a₁ b₁) (laxMatrix (w k) v c k a₂ b₂) := by
  induction ks using List.reverseRecOn generalizing a₁ b₁ with
  | nil => simp only [subMono_nil, Matrix.one_apply]; split_ifs <;> simp
  | append_singleton ks j ih =>
    have hjk : j ≠ k := fun h ↦ hk (h ▸ List.mem_append_right ks List.mem_cons_self)
    rw [subMono_snoc, Matrix.mul_apply, Fin.sum_univ_two]
    exact ((ih (fun h ↦ hk (List.mem_append_left [j] h)) a₁ 0).mul_left
      (laxMatrix_entry_comm_of_ne (w j) (w k) u v c c hjk 0 b₁ a₂ b₂)).add_left
      ((ih (fun h ↦ hk (List.mem_append_left [j] h)) a₁ 1).mul_left
        (laxMatrix_entry_comm_of_ne (w j) (w k) u v c c hjk 1 b₁ a₂ b₂))

/-- Matrix entries of `subMono` commute across disjoint site lists `l₁` and `l₂`. -/
theorem subMono_comm_subMono {N : ℕ} (w : Fin N → ℂ) (u v c : ℂ) (l₁ l₂ : List (Fin N))
    (hdisj : ∀ j ∈ l₁, ∀ k ∈ l₂, j ≠ k) (a₁ b₁ a₂ b₂ : Fin 2) :
    Commute (subMono w u c l₁ a₁ b₁) (subMono w v c l₂ a₂ b₂) := by
  induction l₂ using List.reverseRecOn generalizing a₂ b₂ with
  | nil => simp only [subMono_nil, Matrix.one_apply]; split_ifs <;> simp
  | append_singleton l₂ k ih =>
    have hk1 : k ∉ l₁ := fun h ↦ hdisj k h k (List.mem_append_right l₂ List.mem_cons_self) rfl
    have hdisj' : ∀ j ∈ l₁, ∀ m ∈ l₂, j ≠ m := fun j hj m hm ↦
      hdisj j hj m (List.mem_append_left [k] hm)
    rw [subMono_snoc, Matrix.mul_apply, Fin.sum_univ_two]
    exact ((ih hdisj' a₂ 0).mul_right (subMono_comm_laxMatrix w u v c l₁ hk1 a₁ b₁ 0 b₂)).add_right
      ((ih hdisj' a₂ 1).mul_right (subMono_comm_laxMatrix w u v c l₁ hk1 a₁ b₁ 1 b₂))

private lemma kronLeft_mul_kronRight_comm_end {N : ℕ}
    {A B : Matrix (Fin 2) (Fin 2) (Module.End ℂ (QubitSpace N))}
    (hcomm : ∀ a₁ b₁ a₂ b₂, Commute (A a₁ b₁) (B a₂ b₂)) :
    kronLeft A * kronRight B = kronRight B * kronLeft A := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, kronLeft_apply,
    kronRight_apply]
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [(hcomm _ _ _ _).eq]

private lemma rtt_subMono_poly {N : ℕ} (w : Fin N → ℂ) (u v c : ℂ) (ks : List (Fin N))
    (hnodup : ks.Nodup) :
    auxRPoly (v - u) c * (kronLeft (subMono w u c ks) * kronRight (subMono w v c ks)) =
      (kronRight (subMono w v c ks) * kronLeft (subMono w u c ks)) * auxRPoly (v - u) c := by
  induction ks using List.reverseRecOn with
  | nil => simp [subMono_nil, kronLeft_def, kronRight_def]
  | append_singleton ks k ih =>
    rw [List.nodup_append] at hnodup
    have hk : k ∉ ks := fun h ↦ hnodup.2.2 k h k List.mem_cons_self rfl
    have hc₁ := kronLeft_mul_kronRight_comm_end fun a₁ b₁ a₂ b₂ ↦
      (subMono_comm_laxMatrix w v u c ks hk a₂ b₂ a₁ b₁).symm
    have hc₂ := kronLeft_mul_kronRight_comm_end fun a₁ b₁ a₂ b₂ ↦
      subMono_comm_laxMatrix w u v c ks hk a₁ b₁ a₂ b₂
    have hrk : auxRPoly (v - u) c * (kronLeft (laxMatrix (w k) u c k) *
          kronRight (laxMatrix (w k) v c k)) =
        (kronRight (laxMatrix (w k) v c k) * kronLeft (laxMatrix (w k) u c k)) *
          auxRPoly (v - u) c := by
      simp only [laxMatrix_def, kronLeft_smul, kronRight_smul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul]; rw [rtt_lax_poly (w k) u v c k]; ring_nf
    simp only [subMono_snoc, kronLeft_mul, kronRight_mul]
    calc _ = (auxRPoly (v - u) c * (kronLeft (subMono w u c ks) *
            kronRight (subMono w v c ks))) *
          (kronLeft (laxMatrix (w k) u c k) * kronRight (laxMatrix (w k) v c k)) := by
          simp only [mul_assoc]; rw [← mul_assoc (kronLeft (laxMatrix (w k) u c k)), hc₁,
            mul_assoc, ← mul_assoc (kronLeft _)]
      _ = kronRight (subMono w v c ks) * (kronLeft (subMono w u c ks) *
            kronRight (laxMatrix (w k) v c k)) *
          kronLeft (laxMatrix (w k) u c k) * auxRPoly (v - u) c := by
          rw [ih hnodup.1]; simp only [mul_assoc]; rw [hrk]; simp only [mul_assoc]
      _ = _ := by rw [hc₂]; simp only [mul_assoc]

private lemma rtt_subMono_entry {N : ℕ} (w : Fin N → ℂ) (u v c : ℂ) (ks : List (Fin N))
    (hnodup : ks.Nodup) (a₁ a₂ b₁ b₂ : Fin 2) :
    (v - u) • (subMono w u c ks a₁ b₁ * subMono w v c ks a₂ b₂) -
      c • (subMono w u c ks a₂ b₁ * subMono w v c ks a₁ b₂) =
    (v - u) • (subMono w v c ks a₂ b₂ * subMono w u c ks a₁ b₁) -
      c • (subMono w v c ks a₂ b₁ * subMono w u c ks a₁ b₂) := by
  have h := congrArg (fun M ↦ M (a₁, a₂) (b₁, b₂)) (rtt_subMono_poly w u v c ks hnodup)
  have hL : ∀ (A B : Matrix (Fin 2) (Fin 2) (Module.End ℂ (QubitSpace N))) p₁ p₂ q₁ q₂,
      (kronLeft A * kronRight B) (p₁, p₂) (q₁, q₂) = A p₁ q₁ * B p₂ q₂ := by
    intro A B p₁ p₂ q₁ q₂
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, kronLeft_apply,
      kronRight_apply]
    fin_cases p₂ <;> fin_cases q₁ <;> simp
  have hR : ∀ (A B : Matrix (Fin 2) (Fin 2) (Module.End ℂ (QubitSpace N))) p₁ p₂ q₁ q₂,
      (kronRight B * kronLeft A) (p₁, p₂) (q₁, q₂) = B p₂ q₂ * A p₁ q₁ := by
    intro A B p₁ p₂ q₁ q₂
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, kronLeft_apply,
      kronRight_apply]
    fin_cases p₁ <;> fin_cases q₂ <;> simp
  have hML : ∀ (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (Module.End ℂ (QubitSpace N))),
      (auxRPoly (R := Module.End ℂ (QubitSpace N)) (v - u) c * M) (a₁, a₂) (b₁, b₂) =
        (v - u) • M (a₁, a₂) (b₁, b₂) - c • M (a₂, a₁) (b₁, b₂) := by
    intro M; rw [auxRPoly_def, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, auxSwap_apply]
    fin_cases a₁ <;> fin_cases a₂ <;> simp
  have hMR : ∀ (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) (Module.End ℂ (QubitSpace N))),
      (M * auxRPoly (R := Module.End ℂ (QubitSpace N)) (v - u) c) (a₁, a₂) (b₁, b₂) =
        (v - u) • M (a₁, a₂) (b₁, b₂) - c • M (a₁, a₂) (b₂, b₁) := by
    intro M; rw [auxRPoly_def, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, auxSwap_apply]
    fin_cases b₁ <;> fin_cases b₂ <;> simp
  rwa [hML, hMR, hL, hL, hR, hR] at h

/-- Subchain magnon creation operators commute whenever $v - u \neq c$. -/
theorem subB_comm_of_ne {N : ℕ} (w : Fin N → ℂ) {u v c : ℂ} (huc : v - u ≠ c)
    (ks : List (Fin N)) (hnodup : ks.Nodup) :
    Commute (subMono w u c ks 0 1) (subMono w v c ks 0 1) := by
  have h := rtt_subMono_entry w u v c ks hnodup 0 0 1 1
  have hsub : (v - u - c) • (subMono w u c ks 0 1 * subMono w v c ks 0 1 -
      subMono w v c ks 0 1 * subMono w u c ks 0 1) = 0 := by
    rw [smul_sub, sub_smul, sub_smul, sub_eq_zero]
    simpa [sub_smul] using h
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr huc))

private lemma smul_inv_solve_qkz {M : Type*} [AddCommGroup M] [Module ℂ M] {d a b : ℂ}
    (hd : d ≠ 0) {X Y Z : M} (h : d • X = a • Y + b • Z) :
    X = (a / d) • Y + (b / d) • Z := by
  simpa [smul_smul, inv_mul_cancel₀ hd, smul_add, div_eq_inv_mul] using congrArg (d⁻¹ • ·) h

private lemma subA_mul_subB {N : ℕ} (w : Fin N → ℂ) {u v : ℂ} (c : ℂ) (hvu : v - u ≠ 0)
    (ks : List (Fin N)) (hnodup : ks.Nodup) :
    subMono w u c ks 0 0 * subMono w v c ks 0 1 =
      ((v - u + c) / (v - u)) • (subMono w v c ks 0 1 * subMono w u c ks 0 0) -
        (c / (v - u)) • (subMono w u c ks 0 1 * subMono w v c ks 0 0) := by
  have h := rtt_subMono_entry w v u c ks hnodup 0 0 1 0
  rw [← sub_eq_zero] at h
  have hmul : (v - u) • (subMono w u c ks 0 0 * subMono w v c ks 0 1) =
      (v - u + c) • (subMono w v c ks 0 1 * subMono w u c ks 0 0) +
        (-c) • (subMono w u c ks 0 1 * subMono w v c ks 0 0) := by
    rw [add_smul, neg_smul, ← sub_eq_zero, ← h, show u - v = -(v - u) by ring]; module
  rw [smul_inv_solve_qkz hvu hmul, neg_div, neg_smul, ← sub_eq_add_neg]

private lemma subD_mul_subB {N : ℕ} (w : Fin N → ℂ) {u v : ℂ} (c : ℂ) (hvu : v - u ≠ 0)
    (ks : List (Fin N)) (hnodup : ks.Nodup) :
    subMono w u c ks 1 1 * subMono w v c ks 0 1 =
      ((v - u - c) / (v - u)) • (subMono w v c ks 0 1 * subMono w u c ks 1 1) +
        (c / (v - u)) • (subMono w u c ks 0 1 * subMono w v c ks 1 1) := by
  have h := rtt_subMono_entry w u v c ks hnodup 1 0 1 1
  rw [← sub_eq_zero] at h
  refine smul_inv_solve_qkz hvu ?_; rw [sub_smul (v - u) c, ← sub_eq_zero, ← h]; module

private lemma subMono_comm_of_comm_spinOps {N : ℕ} (w : Fin N → ℂ) (u c : ℂ) (ks : List (Fin N))
    (T : Module.End ℂ (QubitSpace N))
    (hT : ∀ j ∈ ks, Commute (spinProjUpOp j) T ∧ Commute (spinProjDownOp j) T ∧
      Commute (spinLoweringOp j) T ∧ Commute (spinRaisingOp j) T)
    (a b : Fin 2) : Commute (subMono w u c ks a b) T := by
  have hcomm_L : ∀ (j : Fin N),
      Commute (spinProjUpOp j) T → Commute (spinProjDownOp j) T →
      Commute (spinLoweringOp j) T → Commute (spinRaisingOp j) T →
      ∀ a' b', Commute (laxMatrix (w j) u c j a' b') T := by
    intro j h1 h2 h3 h4 a' b'
    rw [laxMatrix_apply]
    obtain rfl | rfl : a' = 0 ∨ a' = 1 := by fin_cases a' <;> simp
    all_goals obtain rfl | rfl : b' = 0 ∨ b' = 1 := by fin_cases b' <;> simp
    · rw [laxPolyMatrix_apply_zero_zero]
      exact (((Commute.one_left T).smul_left _).sub_left (h1.smul_left c)).smul_left _
    · rw [laxPolyMatrix_apply_zero_one]; exact (h3.smul_left (-c)).smul_left _
    · rw [laxPolyMatrix_apply_one_zero]; exact (h4.smul_left (-c)).smul_left _
    · rw [laxPolyMatrix_apply_one_one]
      exact (((Commute.one_left T).smul_left _).sub_left (h2.smul_left c)).smul_left _
  induction ks using List.reverseRecOn generalizing a b with
  | nil => simp only [subMono_nil, Matrix.one_apply]; split_ifs <;> simp
  | append_singleton ks j ih =>
    have hj := hT j (List.mem_append_right ks List.mem_cons_self)
    have hj' := hcomm_L j hj.1 hj.2.1 hj.2.2.1 hj.2.2.2
    have ih' := ih (fun m hm ↦ hT m (List.mem_append_left [j] hm))
    rw [subMono_snoc, Matrix.mul_apply, Fin.sum_univ_two]
    exact ((ih' a 0).mul_left (hj' 0 b)).add_left ((ih' a 1).mul_left (hj' 1 b))

private lemma subMono_comm_spinOps {N : ℕ} (w : Fin N → ℂ) (u c : ℂ) (ks : List (Fin N))
    {k : Fin N} (hk : k ∉ ks) (a b : Fin 2) :
    Commute (subMono w u c ks a b) (spinLoweringOp k) ∧
      Commute (subMono w u c ks a b) (spinRaisingOp k) ∧
      Commute (subMono w u c ks a b) (spinProjUpOp k) ∧
      Commute (subMono w u c ks a b) (spinProjDownOp k) := by
  refine ⟨subMono_comm_of_comm_spinOps w u c ks _ (fun j hj ↦ ?_) a b,
    subMono_comm_of_comm_spinOps w u c ks _ (fun j hj ↦ ?_) a b,
    subMono_comm_of_comm_spinOps w u c ks _ (fun j hj ↦ ?_) a b,
    subMono_comm_of_comm_spinOps w u c ks _ (fun j hj ↦ ?_) a b⟩
  all_goals have hjk : j ≠ k := fun h ↦ hk (h ▸ hj)
  · exact ⟨(spinLoweringOp_spinProjUpOp_comm_of_ne hjk.symm).symm,
      (spinLoweringOp_spinProjDownOp_comm_of_ne hjk.symm).symm,
      spinLoweringOp_comm_of_ne hjk,
      (spinLoweringOp_spinRaisingOp_comm_of_ne hjk.symm).symm⟩
  · exact ⟨(spinRaisingOp_spinProjUpOp_comm_of_ne hjk.symm).symm,
      (spinRaisingOp_spinProjDownOp_comm_of_ne hjk.symm).symm,
      spinLoweringOp_spinRaisingOp_comm_of_ne hjk,
      spinRaisingOp_comm_of_ne hjk⟩
  · exact ⟨spinProjUpOp_comm j k,
      (spinProjUpOp_spinProjDownOp_comm k j).symm,
      spinLoweringOp_spinProjUpOp_comm_of_ne hjk,
      spinRaisingOp_spinProjUpOp_comm_of_ne hjk⟩
  · exact ⟨spinProjUpOp_spinProjDownOp_comm j k,
      spinProjDownOp_comm j k,
      spinLoweringOp_spinProjDownOp_comm_of_ne hjk,
      spinRaisingOp_spinProjDownOp_comm_of_ne hjk⟩

private lemma subMono_vacuum {N : ℕ} (w : Fin N → ℂ) (u c : ℂ) (ks : List (Fin N))
    (hnodup : ks.Nodup) (hw : ∀ k ∈ ks, w k - u ≠ c) :
    subMono w u c ks 1 0 refVacuum = 0 ∧
      subMono w u c ks 0 0 refVacuum = refVacuum ∧
      subMono w u c ks 1 1 refVacuum =
        (∏ k ∈ ks.toFinset, (w k - u) / (w k - u - c)) • refVacuum := by
  induction ks using List.reverseRecOn with
  | nil => simp [subMono_nil]
  | append_singleton ks k ih =>
    rw [List.nodup_append] at hnodup
    have hk : k ∉ ks := fun h ↦ hnodup.2.2 k h k List.mem_cons_self rfl
    obtain ⟨ihC, ihA, ihD⟩ := ih hnodup.1 fun j hj ↦ hw j (List.mem_append_left [k] hj)
    have hwk : w k - u - c ≠ 0 :=
      sub_ne_zero.mpr (hw k (List.mem_append_right ks List.mem_cons_self))
    have h00 : laxMatrix (w k) u c k 0 0 refVacuum = refVacuum := by
      simp [laxMatrix_apply, refVacuum_def, ← sub_smul, smul_smul, inv_mul_cancel₀ hwk]
    have h10 : laxMatrix (w k) u c k 1 0 refVacuum = 0 := by simp [laxMatrix_apply, refVacuum_def]
    have h11 : laxMatrix (w k) u c k 1 1 refVacuum =
        ((w k - u) / (w k - u - c)) • refVacuum := by
      simp [laxMatrix_apply, refVacuum_def, smul_smul, div_eq_inv_mul]
    have h01 : laxMatrix (w k) u c k 0 1 refVacuum = ((-c) / (w k - u - c)) •
        spinLoweringOp k refVacuum := by
      simp [laxMatrix_apply, smul_smul, div_eq_inv_mul]
    have h10k : (subMono w u c ks 1 0) (spinLoweringOp k refVacuum) = 0 := by
      simpa [Module.End.mul_eq_comp, ihC] using congrArg
        (fun T : Module.End ℂ (QubitSpace N) ↦ T refVacuum)
        (subMono_comm_spinOps w u c ks hk 1 0).1
    rw [subMono_snoc]
    refine ⟨?_, ?_, ?_⟩
    · rw [Matrix.mul_apply, Fin.sum_univ_two, LinearMap.add_apply, Module.End.mul_eq_comp,
        LinearMap.comp_apply, Module.End.mul_eq_comp, LinearMap.comp_apply, h10, map_zero,
        add_zero, h00, ihC]
    · rw [Matrix.mul_apply, Fin.sum_univ_two, LinearMap.add_apply, Module.End.mul_eq_comp,
        LinearMap.comp_apply, Module.End.mul_eq_comp, LinearMap.comp_apply, h10, map_zero,
        add_zero, h00, ihA]
    · rw [Matrix.mul_apply, Fin.sum_univ_two, LinearMap.add_apply, Module.End.mul_eq_comp,
        LinearMap.comp_apply, Module.End.mul_eq_comp, LinearMap.comp_apply, h01, map_smul, h10k,
        smul_zero, zero_add, h11, map_smul, ihD, smul_smul, List.toFinset_append,
        List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.union_singleton,
        Finset.prod_insert (List.mem_toFinset.not.mpr hk)]

end SubchainMonodromy

section TailInitialSplitting

/-- Unordered commutative product of subchain magnon creation operators `subMono ... 0 1` over a
finite subset `s : Finset (Fin M)` under non-resonance `u γ - u β ≠ c`. -/
noncomputable def subBProd {N M : ℕ} (w : Fin N → ℂ) (u : Fin M → ℂ) (c : ℂ)
    (ks : List (Fin N)) (hnodup : ks.Nodup) (s : Finset (Fin M))
    (hcomm : ∀ β ∈ s, ∀ γ ∈ s, β ≠ γ → u γ - u β ≠ c) : Module.End ℂ (QubitSpace N) :=
  s.noncommProd (fun β ↦ subMono w (u β) c ks 0 1) fun β hβ γ hγ hne ↦
    subB_comm_of_ne w (hcomm β hβ γ hγ hne) ks hnodup

lemma subBProd_def {N M : ℕ} (w : Fin N → ℂ) (u : Fin M → ℂ) (c : ℂ)
    (ks : List (Fin N)) (hnodup : ks.Nodup) (s : Finset (Fin M))
    (hcomm : ∀ β ∈ s, ∀ γ ∈ s, β ≠ γ → u γ - u β ≠ c) :
    subBProd w u c ks hnodup s hcomm =
      s.noncommProd (fun β ↦ subMono w (u β) c ks 0 1) fun β hβ γ hγ hne ↦
        subB_comm_of_ne w (hcomm β hβ γ hγ hne) ks hnodup := by rfl

lemma subBProd_empty {N M : ℕ} (w : Fin N → ℂ) (u : Fin M → ℂ) (c : ℂ)
    (ks : List (Fin N)) (hnodup : ks.Nodup) :
    subBProd w u c ks hnodup ∅ (fun _ h ↦ False.elim (Finset.notMem_empty _ h)) = 1 :=
  Finset.noncommProd_empty _ _

lemma subBProd_insert {N M : ℕ} (w : Fin N → ℂ) (u : Fin M → ℂ) (c : ℂ)
    (ks : List (Fin N)) (hnodup : ks.Nodup) {α : Fin M} {s : Finset (Fin M)} (ha : α ∉ s)
    (h1 : ∀ β ∈ insert α s, ∀ γ ∈ insert α s, β ≠ γ → u γ - u β ≠ c)
    (h2 : ∀ β ∈ s, ∀ γ ∈ s, β ≠ γ → u γ - u β ≠ c) :
    subBProd w u c ks hnodup (insert α s) h1 =
      subMono w (u α) c ks 0 1 * subBProd w u c ks hnodup s h2 := by
  simpa [subBProd_def] using Finset.noncommProd_insert_of_notMem s α _ _ ha

/-- Congruence of `subBProd` under changes to rapidities `u` outside the subset `s`. -/
theorem subBProd_congr_u {N M : ℕ} (w : Fin N → ℂ) {u₁ u₂ : Fin M → ℂ} (c : ℂ)
    (ks : List (Fin N)) (hnodup : ks.Nodup) (s : Finset (Fin M)) (hu : ∀ β ∈ s, u₁ β = u₂ β)
    (h₁ : ∀ β ∈ s, ∀ γ ∈ s, β ≠ γ → u₁ γ - u₁ β ≠ c)
    (h₂ : ∀ β ∈ s, ∀ γ ∈ s, β ≠ γ → u₂ γ - u₂ β ≠ c) :
    subBProd w u₁ c ks hnodup s h₁ = subBProd w u₂ c ks hnodup s h₂ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [subBProd_empty]
  | insert α s ha ih =>
    have hs1 : ∀ β ∈ s, ∀ γ ∈ s, β ≠ γ → u₁ γ - u₁ β ≠ c := fun β hβ γ hγ ↦
      h₁ β (Finset.mem_insert_of_mem hβ) γ (Finset.mem_insert_of_mem hγ)
    have hs2 : ∀ β ∈ s, ∀ γ ∈ s, β ≠ γ → u₂ γ - u₂ β ≠ c := fun β hβ γ hγ ↦
      h₂ β (Finset.mem_insert_of_mem hβ) γ (Finset.mem_insert_of_mem hγ)
    rw [subBProd_insert w u₁ c ks hnodup ha h₁ hs1,
      subBProd_insert w u₂ c ks hnodup ha h₂ hs2,
      hu α (Finset.mem_insert_self α s),
      ih (fun β hβ ↦ hu β (Finset.mem_insert_of_mem hβ)) hs1 hs2]

private lemma subBProd_comm_spinOps {N M : ℕ} (w : Fin N → ℂ) (u : Fin M → ℂ) (c : ℂ)
    (ks : List (Fin N)) (hnodup : ks.Nodup) {k : Fin N} (hk : k ∉ ks) (s : Finset (Fin M))
    (hcomm : ∀ β ∈ s, ∀ γ ∈ s, β ≠ γ → u γ - u β ≠ c) :
    Commute (subBProd w u c ks hnodup s hcomm) (spinLoweringOp k) ∧
      Commute (subBProd w u c ks hnodup s hcomm) (spinProjUpOp k) ∧
      Commute (subBProd w u c ks hnodup s hcomm) (spinProjDownOp k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [subBProd_empty]
  | insert α s ha ih =>
    have hsub : ∀ β ∈ s, ∀ γ ∈ s, β ≠ γ → u γ - u β ≠ c := fun β hβ γ hγ ↦
      hcomm β (Finset.mem_insert_of_mem hβ) γ (Finset.mem_insert_of_mem hγ)
    rw [subBProd_insert w u c ks hnodup ha hcomm hsub]
    have hα := subMono_comm_spinOps w (u α) c ks hk 0 1
    have ih' := ih hsub
    exact ⟨hα.1.mul_left ih'.1, hα.2.2.1.mul_left ih'.2.1, hα.2.2.2.mul_left ih'.2.2⟩

private lemma sub_cancel_sgn (a b c' d sgn : ℂ) (hba : b - a ≠ 0) (hca : c' - a ≠ 0)
    (hcb : c' - b ≠ 0) : ((c' - a - sgn * d) / (c' - a)) * (sgn * d / (b - a)) +
      (sgn * d / (c' - a)) * (sgn * d / (b - c')) =
      (sgn * d / (b - a)) * ((c' - b - sgn * d) / (c' - b)) := by
  have hbc : b - c' ≠ 0 := fun h ↦ hcb (by linear_combination -h)
  field_simp [hba, hca, hcb, hbc]; ring

private lemma subAD_mul_subBProd_refVacuum {N M : ℕ} (w : Fin N → ℂ) (u : Fin M → ℂ) (c : ℂ)
    (ks : List (Fin N)) (hnodup : ks.Nodup) (hu_inj : Function.Injective u)
    (huc : ∀ β γ : Fin M, β ≠ γ → u γ - u β ≠ c)
    (Op : ℂ → Module.End ℂ (QubitSpace N)) (lam : ℂ → ℂ) (sgn : ℂ) (P : ℂ → Prop)
    (hvac : ∀ z, P z → Op z refVacuum = lam z • refVacuum)
    (hcomm : ∀ z v, v - z ≠ 0 → Op z * subMono w v c ks 0 1 =
      ((v - z - sgn * c) / (v - z)) • (subMono w v c ks 0 1 * Op z) +
        (sgn * c / (v - z)) • (subMono w z c ks 0 1 * Op v))
    (s : Finset (Fin M)) :
    ∀ z, P z → (∀ β ∈ s, u β ≠ z) → (∀ β ∈ s, z - u β ≠ c) → (∀ β ∈ s, P (u β)) →
      Op z (subBProd w u c ks hnodup s (fun β _ γ _ hne ↦ huc β γ hne) refVacuum) =
        (lam z * ∏ γ ∈ s, (u γ - z - sgn * c) / (u γ - z)) •
          subBProd w u c ks hnodup s (fun β _ γ _ hne ↦ huc β γ hne) refVacuum +
        ∑ β ∈ s, ((sgn * c / (u β - z)) * lam (u β) *
            ∏ γ ∈ s.erase β, (u γ - u β - sgn * c) / (u γ - u β)) •
          subMono w z c ks 0 1
            (subBProd w u c ks hnodup (s.erase β) (fun γ _ δ _ hne ↦ huc γ δ hne) refVacuum) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro z hPz _ _ _; simp [subBProd_empty, hvac z hPz]
  | insert α s ha ih =>
    intro z hPz hsz hzc hPs
    have haz : u α - z ≠ 0 := sub_ne_zero.mpr (hsz α (Finset.mem_insert_self α s))
    have hmul_comp : ∀ (A B : Module.End ℂ (QubitSpace N)) (ψ : QubitSpace N),
        (A * B) ψ = A (B ψ) := fun _ _ _ ↦ rfl
    rw [subBProd_insert w u c ks hnodup ha _ fun β _ γ _ hne ↦ huc β γ hne,
      hmul_comp, ← hmul_comp (Op z), hcomm z (u α) haz, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, hmul_comp, hmul_comp,
      ih z hPz (fun β hβ ↦ hsz β (Finset.mem_insert_of_mem hβ))
        (fun β hβ ↦ hzc β (Finset.mem_insert_of_mem hβ))
        (fun β hβ ↦ hPs β (Finset.mem_insert_of_mem hβ)),
      ih (u α) (hPs α (Finset.mem_insert_self α s)) (fun β hβ h ↦ ha (hu_inj h ▸ hβ))
        (fun β hβ ↦ huc β α fun h ↦ ha (h ▸ hβ))
        (fun β hβ ↦ hPs β (Finset.mem_insert_of_mem hβ)),
      map_add, map_smul, map_sum, map_add, map_smul, map_sum, smul_add, smul_add, smul_smul,
      smul_smul, Finset.smul_sum, Finset.smul_sum, Finset.prod_insert ha, Finset.sum_insert ha,
      Finset.erase_insert ha]
    simp only [map_smul, smul_smul]; rw [add_add_add_comm, ← Finset.sum_add_distrib, ← add_assoc]
    congr 1; · congr 1 <;> congr 1 <;> ring
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    have hne : α ≠ β := fun h ↦ ha (h ▸ hβ)
    have ha_er : α ∉ s.erase β := fun h ↦ ha (Finset.mem_of_mem_erase h)
    have hcomm_zα : subMono w (u α) c ks 0 1 * subMono w z c ks 0 1 =
        subMono w z c ks 0 1 * subMono w (u α) c ks 0 1 :=
      (subB_comm_of_ne w (hzc α (Finset.mem_insert_self α s)) ks hnodup).eq
    have hsame : subMono w z c ks 0 1 (subMono w (u α) c ks 0 1
          (subBProd w u c ks hnodup (s.erase β) (fun γ _ δ _ h ↦ huc γ δ h) refVacuum)) =
        subMono w z c ks 0 1
          (subBProd w u c ks hnodup ((insert α s).erase β)
            (fun γ _ δ _ h ↦ huc γ δ h) refVacuum) := by
      rw [Finset.erase_insert_of_ne hne,
        subBProd_insert w u c ks hnodup ha_er _ fun γ _ δ _ h ↦ huc γ δ h, hmul_comp]
    rw [← hmul_comp, hcomm_zα, hmul_comp, hsame, ← add_smul,
      Finset.erase_insert_of_ne hne, Finset.prod_insert ha_er]
    congr 1; have hid := sub_cancel_sgn z (u β) (u α) c sgn
      (sub_ne_zero.mpr (hsz β (Finset.mem_insert_of_mem hβ))) haz
      (sub_ne_zero.mpr fun h ↦ hne (hu_inj h))
    calc _ = (((u α - z - sgn * c) / (u α - z)) * (sgn * c / (u β - z)) +
            (sgn * c / (u α - z)) * (sgn * c / (u β - u α))) *
          (lam (u β) * ∏ γ ∈ s.erase β, (u γ - u β - sgn * c) / (u γ - u β)) := by ring
      _ = _ := by rw [hid]; ring

/-- Subset-indexed commutative product of full-chain ABA creation operators `abaB w (u β) c`. -/
noncomputable def abaBSetProd {N M : ℕ} (w : Fin N → ℂ) (u : Fin M → ℂ) (c : ℂ)
    (s : Finset (Fin M)) : Module.End ℂ (QubitSpace N) :=
  s.noncommProd (fun β ↦ abaB w (u β) c) fun _ _ _ _ _ ↦ abaB_comm w _ _ c

lemma abaBSetProd_def {N M : ℕ} (w : Fin N → ℂ) (u : Fin M → ℂ) (c : ℂ) (s : Finset (Fin M)) :
    abaBSetProd w u c s =
      s.noncommProd (fun β ↦ abaB w (u β) c) fun _ _ _ _ _ ↦ abaB_comm w _ _ c := by rfl

lemma abaBSetProd_empty {N M : ℕ} (w : Fin N → ℂ) (u : Fin M → ℂ) (c : ℂ) :
    abaBSetProd w u c ∅ = 1 := Finset.noncommProd_empty _ _

lemma abaBSetProd_insert {N M : ℕ} (w : Fin N → ℂ) (u : Fin M → ℂ) (c : ℂ)
    {α : Fin M} {s : Finset (Fin M)} (ha : α ∉ s) :
    abaBSetProd w u c (insert α s) = abaB w (u α) c * abaBSetProd w u c s :=
  Finset.noncommProd_insert_of_notMem s α _ _ ha

/-- Identification of `abaBProd w u c` with `abaBSetProd w u c Finset.univ`. -/
theorem abaBProd_eq_abaBSetProd_univ {N M : ℕ} (w : Fin N → ℂ) (u : Fin M → ℂ) (c : ℂ) :
    abaBProd w u c = abaBSetProd w u c Finset.univ := by
  have hl : ∀ (l : List (Fin M)) (T : Module.End ℂ (QubitSpace N)),
      l.foldl (fun A β ↦ A * abaB w (u β) c) T = T * l.foldl (fun A β ↦ A * abaB w (u β) c) 1 := by
    intro l; induction l with
    | nil => intro T; simp
    | cons a l ih =>
      intro T; simp only [List.foldl_cons, one_mul] at ih ⊢; rw [ih, ih (abaB w _ c), mul_assoc]
  have hgen : ∀ (l : List (Fin M)), l.Nodup →
      l.foldl (fun T β ↦ T * abaB w (u β) c) 1 = abaBSetProd w u c l.toFinset := fun l hnd ↦ by
    induction l with
    | nil => simp [abaBSetProd_empty]
    | cons β l ih =>
      rw [List.nodup_cons] at hnd
      rw [List.foldl_cons, one_mul, hl, ih hnd.2, List.toFinset_cons,
        abaBSetProd_insert w u c (List.mem_toFinset.not.mpr hnd.1)]
  simpa [abaBProd_def, List.toFinset_finRange] using hgen (List.finRange M) (List.nodup_finRange M)

private lemma zero_notMem_ksTail (N : ℕ) : (0 : Fin (N + 1)) ∉ (List.finRange N).map Fin.succ := by
  simp [Fin.succ_ne_zero]

private lemma last_notMem_ksInit (N : ℕ) :
    Fin.last N ∉ (List.finRange N).map Fin.castSucc := by
  simp only [List.mem_map, List.mem_finRange, true_and, not_exists]
  intro k hk; exact absurd (congrArg Fin.val hk) (by simp; omega)

private lemma subMono_ksTail_eq_tail {N : ℕ} (w : Fin (N + 1) → ℂ) (u c : ℂ) :
    subMono w u c ((List.finRange N).map Fin.succ) =
      (List.finRange N).foldl (fun T k ↦ T * laxMatrix (w k.succ) u c k.succ) 1 := by
  simp [subMono, List.foldl_map]

private lemma subMono_ksInit_eq_init {N : ℕ} (w : Fin (N + 1) → ℂ) (u c : ℂ) :
    subMono w u c ((List.finRange N).map Fin.castSucc) =
      (List.finRange N).foldl (fun T k ↦ T * laxMatrix (w k.castSucc) u c k.castSucc) 1 := by
  simp [subMono, List.foldl_map]

private lemma laxMatrix_zero_zero_on_up {N : ℕ} (w u c : ℂ) (k : Fin N) (hw : w - u ≠ c)
    {ψ : QubitSpace N} (hψ : spinProjUpOp k ψ = ψ) :
    laxMatrix w u c k 0 0 ψ = ψ := by
  have hwc : w - u - c ≠ 0 := sub_ne_zero.mpr hw
  rw [laxMatrix_apply, laxPolyMatrix_apply_zero_zero, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, Module.End.one_eq_id, LinearMap.id_apply, hψ,
    ← sub_smul, smul_smul, inv_mul_cancel₀ hwc, one_smul]

private lemma laxMatrix_one_one_on_up {N : ℕ} (w u c : ℂ) (k : Fin N)
    {ψ : QubitSpace N} (hψ : spinProjUpOp k ψ = ψ) :
    laxMatrix w u c k 1 1 ψ = ((w - u) / (w - u - c)) • ψ := by
  have hdn : spinProjDownOp k ψ = 0 := by
    rw [← hψ, ← LinearMap.comp_apply, ← Module.End.mul_eq_comp, spinProjDownOp_mul_spinProjUpOp,
      LinearMap.zero_apply]
  rw [laxMatrix_apply, laxPolyMatrix_apply_one_one, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, Module.End.one_eq_id, LinearMap.id_apply, hdn,
    smul_zero, sub_zero, smul_smul, div_eq_inv_mul]

private lemma laxMatrix_zero_one_on_up {N : ℕ} (w u c : ℂ) (k : Fin N) (ψ : QubitSpace N) :
    laxMatrix w u c k 0 1 ψ = ((-c) / (w - u - c)) • spinLoweringOp k ψ := by
  rw [laxMatrix_apply, laxPolyMatrix_apply_zero_one, LinearMap.smul_apply, LinearMap.smul_apply,
    smul_smul, div_eq_inv_mul]

private lemma laxMatrix_zero_zero_on_down {N : ℕ} (w u c : ℂ) (k : Fin N) {φ : QubitSpace N} :
    laxMatrix w u c k 0 0 (spinLoweringOp k φ) =
      ((w - u) / (w - u - c)) • spinLoweringOp k φ := by
  have hup : spinProjUpOp k (spinLoweringOp k φ) = 0 := by
    ext x; simp only [spinProjUpOp_apply, spinLoweringOp_apply]; cases x k <;> simp
  rw [laxMatrix_apply, laxPolyMatrix_apply_zero_zero, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, Module.End.one_eq_id, LinearMap.id_apply, hup,
    smul_zero, sub_zero, smul_smul, div_eq_inv_mul]

private lemma laxMatrix_one_one_on_down {N : ℕ} (w u c : ℂ) (k : Fin N) (hw : w - u ≠ c)
    {φ : QubitSpace N} :
    laxMatrix w u c k 1 1 (spinLoweringOp k φ) = spinLoweringOp k φ := by
  have hdn : spinProjDownOp k (spinLoweringOp k φ) = spinLoweringOp k φ := by
    ext x; simp only [spinProjDownOp_apply, spinLoweringOp_apply]; cases x k <;> simp
  have hwc : w - u - c ≠ 0 := sub_ne_zero.mpr hw
  rw [laxMatrix_apply, laxPolyMatrix_apply_one_one, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, Module.End.one_eq_id, LinearMap.id_apply, hdn,
    ← sub_smul, smul_smul, inv_mul_cancel₀ hwc, one_smul]

private lemma laxMatrix_zero_one_on_down {N : ℕ} (w u c : ℂ) (k : Fin N) (φ : QubitSpace N) :
    laxMatrix w u c k 0 1 (spinLoweringOp k φ) = 0 := by
  rw [laxMatrix_apply, laxPolyMatrix_apply_zero_one, LinearMap.smul_apply, LinearMap.smul_apply,
    ← LinearMap.comp_apply, ← Module.End.mul_eq_comp, spinLoweringOp_mul_self,
    LinearMap.zero_apply, smul_zero, smul_zero]

private lemma spinProjUpOp_refVacuum {N : ℕ} (k : Fin N) :
    spinProjUpOp k (refVacuum : QubitSpace N) = refVacuum := by
  rw [refVacuum_def, spinProjUpOp_ket]; simp

private lemma tail_combine_coeff (w₀ uα uβ c : ℂ) (hwα : w₀ - uα - c ≠ 0) (hwβ : w₀ - uβ - c ≠ 0)
    (hβα : uβ - uα ≠ 0) (hαβ : uα - uβ ≠ 0) :
    ((w₀ - uα) / (w₀ - uα - c)) * ((-c) / (w₀ - uβ - c)) +
      ((-c) / (w₀ - uα - c)) * (c / (uβ - uα)) =
      ((-c) / (w₀ - uβ - c)) * ((uα - uβ - c) / (uα - uβ)) := by
  field_simp [hwα, hwβ, hβα, hαβ]; ring

private lemma init_combine_coeff (wL uα uβ c : ℂ) (hwα : wL - uα - c ≠ 0) (hwβ : wL - uβ - c ≠ 0)
    (hβα : uβ - uα ≠ 0) (hαβ : uα - uβ ≠ 0) :
    ((-c) / (wL - uβ - c)) +
      ((-c) / (wL - uα - c)) * ((wL - uβ) / (wL - uβ - c)) * ((-c) / (uβ - uα)) =
      ((-c) / (wL - uβ - c)) * ((wL - uα) / (wL - uα - c)) * ((uα - uβ + c) / (uα - uβ)) := by
  field_simp [hwα, hwβ, hβα, hαβ]; ring

/-- Head-site (`site 0`) splitting of `abaBSetProd w u c s refVacuum` over the tail subchain
`[1, ..., N]`. -/
theorem abaBSetProd_eq_tail {N M : ℕ} (w : Fin (N + 1) → ℂ) (u : Fin M → ℂ) (c : ℂ)
    (hu_inj : Function.Injective u) (huc : ∀ β γ : Fin M, β ≠ γ → u γ - u β ≠ c)
    (hwu : ∀ (i : Fin (N + 1)) (β : Fin M), w i - u β ≠ c) (s : Finset (Fin M)) :
    abaBSetProd w u c s refVacuum =
      subBProd w u c ((List.finRange N).map Fin.succ)
          ((List.nodup_finRange N).map (Fin.succ_injective N)) s
          (fun β _ γ _ hne ↦ huc β γ hne) refVacuum +
        spinLoweringOp 0 (∑ β ∈ s, (((-c) / (w 0 - u β - c)) *
          (∏ k : Fin N, (w k.succ - u β) / (w k.succ - u β - c)) *
          ∏ γ ∈ s.erase β, (u γ - u β - c) / (u γ - u β)) •
            subBProd w u c ((List.finRange N).map Fin.succ)
              ((List.nodup_finRange N).map (Fin.succ_injective N)) (s.erase β)
              (fun γ _ δ _ hne ↦ huc γ δ hne) refVacuum) := by
  classical
  set ks := (List.finRange N).map Fin.succ
  have hnd : ks.Nodup := (List.nodup_finRange N).map (Fin.succ_injective N)
  have hk0 : (0 : Fin (N + 1)) ∉ ks := zero_notMem_ksTail N
  have hmul_comp : ∀ (A B : Module.End ℂ (QubitSpace (N + 1))) (ψ : QubitSpace (N + 1)),
      (A * B) ψ = A (B ψ) := fun _ _ _ ↦ rfl
  have habaB : ∀ z, abaB w z c = laxMatrix (w 0) z c 0 0 0 * subMono w z c ks 0 1 +
      laxMatrix (w 0) z c 0 0 1 * subMono w z c ks 1 1 := fun z ↦ by
    rw [abaB_def, monodromyMatrix_succ_zero, ← subMono_ksTail_eq_tail, Matrix.mul_apply,
      Fin.sum_univ_two]
  induction s using Finset.induction_on with
  | empty => simp [abaBSetProd_empty, subBProd_empty]
  | insert α s ha ih =>
    have hwα0 : w 0 - u α ≠ c := hwu 0 α
    have hwα0' : w 0 - u α - c ≠ 0 := sub_ne_zero.mpr hwα0
    have hD_act := subAD_mul_subBProd_refVacuum w u c ks hnd hu_inj huc
      (fun z ↦ subMono w z c ks 1 1)
      (fun z ↦ ∏ k : Fin N, (w k.succ - z) / (w k.succ - z - c)) 1
      (fun z ↦ ∀ k ∈ ks, w k - z ≠ c)
      (fun z hz ↦ by
        have hv := (subMono_vacuum w z c ks hnd hz).2.2
        have hto : ks.toFinset =
            (Finset.univ : Finset (Fin N)).map ⟨Fin.succ, Fin.succ_injective N⟩ := by
          ext i; simp [ks]
        rw [hv, hto, Finset.prod_map]; rfl)
      (fun z v hzv ↦ by simpa using subD_mul_subB w c hzv ks hnd)
      s (u α) (fun k hk ↦ by
        simp only [ks, List.mem_map, List.mem_finRange, true_and] at hk
        obtain ⟨j, rfl⟩ := hk; exact hwu j.succ α)
      (fun β hβ h ↦ ha (hu_inj h ▸ hβ))
      (fun β hβ ↦ huc β α fun h ↦ ha (h ▸ hβ))
      fun β _ k hk ↦ by
        simp only [ks, List.mem_map, List.mem_finRange, true_and] at hk
        obtain ⟨j, rfl⟩ := hk; exact hwu j.succ β
    simp only [one_mul] at hD_act
    have hup_ins : spinProjUpOp (0 : Fin (N + 1)) (subBProd w u c ks hnd (insert α s)
        (fun β _ γ _ hne ↦ huc β γ hne) refVacuum) =
        subBProd w u c ks hnd (insert α s) (fun β _ γ _ hne ↦ huc β γ hne) refVacuum := by
      have hc := (subBProd_comm_spinOps w u c ks hnd hk0 (insert α s)
        (fun β _ γ _ hne ↦ huc β γ hne)).2.1
      calc spinProjUpOp (0 : Fin (N + 1)) (subBProd w u c ks hnd (insert α s) _ refVacuum)
          = (spinProjUpOp (0 : Fin (N + 1)) * subBProd w u c ks hnd (insert α s) _) refVacuum :=
            rfl
        _ = (subBProd w u c ks hnd (insert α s) _ * spinProjUpOp (0 : Fin (N + 1))) refVacuum := by
            rw [hc.eq]
        _ = _ := by rw [hmul_comp, spinProjUpOp_refVacuum]
    have hL00_head : (laxMatrix (w 0) (u α) c (0 : Fin (N + 1)) 0 0 * subMono w (u α) c ks 0 1)
        (subBProd w u c ks hnd s (fun β _ γ _ hne ↦ huc β γ hne) refVacuum) =
        subBProd w u c ks hnd (insert α s) (fun β _ γ _ hne ↦ huc β γ hne) refVacuum := by
      rw [hmul_comp, ← hmul_comp (subMono w (u α) c ks 0 1),
        ← subBProd_insert w u c ks hnd ha (fun β _ γ _ hne ↦ huc β γ hne)
          fun β _ γ _ hne ↦ huc β γ hne]
      exact laxMatrix_zero_zero_on_up (w 0) (u α) c 0 hwα0 hup_ins
    have hL00_sum : (laxMatrix (w 0) (u α) c (0 : Fin (N + 1)) 0 0 * subMono w (u α) c ks 0 1)
        (spinLoweringOp 0 (∑ β ∈ s, (((-c) / (w 0 - u β - c)) *
          (∏ k : Fin N, (w k.succ - u β) / (w k.succ - u β - c)) *
          ∏ γ ∈ s.erase β, (u γ - u β - c) / (u γ - u β)) •
            subBProd w u c ks hnd (s.erase β) (fun γ _ δ _ hne ↦ huc γ δ hne) refVacuum)) =
        spinLoweringOp 0 (∑ β ∈ s, (((w 0 - u α) / (w 0 - u α - c)) *
          (((-c) / (w 0 - u β - c)) * (∏ k : Fin N, (w k.succ - u β) / (w k.succ - u β - c)) *
          ∏ γ ∈ s.erase β, (u γ - u β - c) / (u γ - u β))) •
            subBProd w u c ks hnd ((insert α s).erase β)
              (fun γ _ δ _ hne ↦ huc γ δ hne) refVacuum) := by
      have hcB := (subMono_comm_spinOps w (u α) c ks hk0 0 1).1
      rw [hmul_comp, ← hmul_comp (subMono w (u α) c ks 0 1), hcB.eq, hmul_comp,
        laxMatrix_zero_zero_on_down (w 0) (u α) c 0, ← map_smul, map_sum, Finset.smul_sum]
      congr 1; refine Finset.sum_congr rfl fun β hβ ↦ ?_
      have hne : α ≠ β := fun h ↦ ha (h ▸ hβ)
      have ha_er : α ∉ s.erase β := fun h ↦ ha (Finset.mem_of_mem_erase h)
      rw [map_smul, smul_smul, Finset.erase_insert_of_ne hne,
        subBProd_insert w u c ks hnd ha_er _ fun γ _ δ _ h ↦ huc γ δ h, hmul_comp]
    have hL01_sum : (laxMatrix (w 0) (u α) c (0 : Fin (N + 1)) 0 1 * subMono w (u α) c ks 1 1)
        (spinLoweringOp 0 (∑ β ∈ s, (((-c) / (w 0 - u β - c)) *
          (∏ k : Fin N, (w k.succ - u β) / (w k.succ - u β - c)) *
          ∏ γ ∈ s.erase β, (u γ - u β - c) / (u γ - u β)) •
            subBProd w u c ks hnd (s.erase β) (fun γ _ δ _ hne ↦ huc γ δ hne) refVacuum)) = 0 := by
      have hcD := (subMono_comm_spinOps w (u α) c ks hk0 1 1).1
      rw [hmul_comp, ← hmul_comp (subMono w (u α) c ks 1 1), hcD.eq, hmul_comp,
        laxMatrix_zero_one_on_down]
    have hL01_head : (laxMatrix (w 0) (u α) c (0 : Fin (N + 1)) 0 1 * subMono w (u α) c ks 1 1)
        (subBProd w u c ks hnd s (fun β _ γ _ hne ↦ huc β γ hne) refVacuum) =
        spinLoweringOp 0 ((((-c) / (w 0 - u α - c)) *
            (∏ k : Fin N, (w k.succ - u α) / (w k.succ - u α - c)) *
            ∏ γ ∈ s, (u γ - u α - c) / (u γ - u α)) •
              subBProd w u c ks hnd s (fun β _ γ _ hne ↦ huc β γ hne) refVacuum +
          ∑ β ∈ s, (((-c) / (w 0 - u α - c)) * ((c / (u β - u α)) *
            (∏ k : Fin N, (w k.succ - u β) / (w k.succ - u β - c)) *
            ∏ γ ∈ s.erase β, (u γ - u β - c) / (u γ - u β))) •
              subBProd w u c ks hnd ((insert α s).erase β)
                (fun γ _ δ _ hne ↦ huc γ δ hne) refVacuum) := by
      rw [hmul_comp, hD_act, laxMatrix_zero_one_on_up, map_add, map_smul, map_sum, ← map_smul,
        ← map_sum, ← map_add, ← map_smul]
      congr 1; rw [smul_add, smul_smul, Finset.smul_sum]; congr 1
      · congr 1; ring
      · refine Finset.sum_congr rfl fun β hβ ↦ ?_
        have hne : α ≠ β := fun h ↦ ha (h ▸ hβ)
        have ha_er : α ∉ s.erase β := fun h ↦ ha (Finset.mem_of_mem_erase h)
        rw [smul_smul, Finset.erase_insert_of_ne hne,
          subBProd_insert w u c ks hnd ha_er _ fun γ _ δ _ h ↦ huc γ δ h, hmul_comp]
    rw [abaBSetProd_insert w u c ha, hmul_comp, ih, habaB (u α), LinearMap.add_apply,
      map_add, map_add, hL00_head, hL00_sum, hL01_head, hL01_sum, add_zero, add_assoc]
    congr 1
    rw [← map_add, add_left_comm, ← Finset.sum_add_distrib, Finset.sum_insert ha,
      Finset.erase_insert ha]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    have hne : α ≠ β := fun h ↦ ha (h ▸ hβ)
    have ha_er : α ∉ s.erase β := fun h ↦ ha (Finset.mem_of_mem_erase h)
    have hcomb := tail_combine_coeff (w 0) (u α) (u β) c hwα0' (sub_ne_zero.mpr (hwu 0 β))
      (sub_ne_zero.mpr fun h ↦ hne.symm (hu_inj h)) (sub_ne_zero.mpr fun h ↦ hne (hu_inj h))
    rw [← add_smul, Finset.erase_insert_of_ne hne, Finset.prod_insert ha_er]
    congr 1
    calc _ = (((w 0 - u α) / (w 0 - u α - c)) * ((-c) / (w 0 - u β - c)) +
            ((-c) / (w 0 - u α - c)) * (c / (u β - u α))) *
          ((∏ k : Fin N, (w k.succ - u β) / (w k.succ - u β - c)) *
          ∏ γ ∈ s.erase β, (u γ - u β - c) / (u γ - u β)) := by ring
      _ = _ := by rw [hcomb]; ring

/-- Last-site (`Fin.last N`) splitting of `abaBSetProd w u c s refVacuum` over the initial
subchain `[0, ..., N - 1]`. -/
theorem abaBSetProd_eq_init {N M : ℕ} (w : Fin (N + 1) → ℂ) (u : Fin M → ℂ) (c : ℂ)
    (hu_inj : Function.Injective u) (huc : ∀ β γ : Fin M, β ≠ γ → u γ - u β ≠ c)
    (hwu : ∀ (i : Fin (N + 1)) (β : Fin M), w i - u β ≠ c) (s : Finset (Fin M)) :
    abaBSetProd w u c s refVacuum =
      (∏ γ ∈ s, (w (Fin.last N) - u γ) / (w (Fin.last N) - u γ - c)) •
          subBProd w u c ((List.finRange N).map Fin.castSucc)
            ((List.nodup_finRange N).map (Fin.castSucc_injective N)) s
            (fun β _ γ _ hne ↦ huc β γ hne) refVacuum +
        spinLoweringOp (Fin.last N) (∑ β ∈ s, (((-c) / (w (Fin.last N) - u β - c)) *
          ∏ γ ∈ s.erase β, ((w (Fin.last N) - u γ) / (w (Fin.last N) - u γ - c)) *
            ((u γ - u β + c) / (u γ - u β))) •
          subBProd w u c ((List.finRange N).map Fin.castSucc)
            ((List.nodup_finRange N).map (Fin.castSucc_injective N)) (s.erase β)
            (fun γ _ δ _ hne ↦ huc γ δ hne) refVacuum) := by
  classical
  set ks := (List.finRange N).map Fin.castSucc
  set last := Fin.last N
  have hnd : ks.Nodup := (List.nodup_finRange N).map (Fin.castSucc_injective N)
  have hklast : last ∉ ks := last_notMem_ksInit N
  have hmul_comp : ∀ (A B : Module.End ℂ (QubitSpace (N + 1))) (ψ : QubitSpace (N + 1)),
      (A * B) ψ = A (B ψ) := fun _ _ _ ↦ rfl
  have habaB : ∀ z, abaB w z c = laxMatrix (w last) z c last 1 1 * subMono w z c ks 0 1 +
      laxMatrix (w last) z c last 0 1 * subMono w z c ks 0 0 := fun z ↦ by
    rw [abaB_def, monodromyMatrix_succ_last, ← subMono_ksInit_eq_init, Matrix.mul_apply,
      Fin.sum_univ_two, (subMono_comm_laxMatrix w z z c ks hklast 0 0 0 1).eq,
      (subMono_comm_laxMatrix w z z c ks hklast 0 1 1 1).eq]
    exact add_comm _ _
  induction s using Finset.induction_on with
  | empty => simp [abaBSetProd_empty, subBProd_empty]
  | insert α s ha ih =>
    have hwαL : w last - u α ≠ c := hwu last α
    have hwαL' : w last - u α - c ≠ 0 := sub_ne_zero.mpr hwαL
    have hA_act := subAD_mul_subBProd_refVacuum w u c ks hnd hu_inj huc
      (fun z ↦ subMono w z c ks 0 0) (fun _ ↦ 1) (-1)
      (fun z ↦ ∀ k ∈ ks, w k - z ≠ c)
      (fun z hz ↦ by simp [(subMono_vacuum w z c ks hnd hz).2.1])
      (fun z v hzv ↦ by
        rw [subA_mul_subB w c hzv ks hnd, sub_eq_add_neg, ← neg_smul, ← neg_div]
        simp [sub_neg_eq_add])
      s (u α) (fun k hk ↦ by
        simp only [ks, List.mem_map, List.mem_finRange, true_and] at hk
        obtain ⟨j, rfl⟩ := hk; exact hwu j.castSucc α)
      (fun β hβ h ↦ ha (hu_inj h ▸ hβ))
      (fun β hβ ↦ huc β α fun h ↦ ha (h ▸ hβ))
      fun β _ k hk ↦ by
        simp only [ks, List.mem_map, List.mem_finRange, true_and] at hk
        obtain ⟨j, rfl⟩ := hk; exact hwu j.castSucc β
    simp only [one_mul, mul_one, neg_mul, sub_neg_eq_add] at hA_act
    have hup_ins : spinProjUpOp last (subBProd w u c ks hnd (insert α s)
        (fun β _ γ _ hne ↦ huc β γ hne) refVacuum) =
        subBProd w u c ks hnd (insert α s) (fun β _ γ _ hne ↦ huc β γ hne) refVacuum := by
      have hc := (subBProd_comm_spinOps w u c ks hnd hklast (insert α s)
        (fun β _ γ _ hne ↦ huc β γ hne)).2.1
      calc spinProjUpOp last (subBProd w u c ks hnd (insert α s) _ refVacuum)
          = (spinProjUpOp last * subBProd w u c ks hnd (insert α s) _) refVacuum := rfl
        _ = (subBProd w u c ks hnd (insert α s) _ * spinProjUpOp last) refVacuum := by rw [hc.eq]
        _ = _ := by rw [hmul_comp, spinProjUpOp_refVacuum]
    have hL11_head : (laxMatrix (w last) (u α) c last 1 1 * subMono w (u α) c ks 0 1)
        ((∏ γ ∈ s, (w last - u γ) / (w last - u γ - c)) •
          subBProd w u c ks hnd s (fun β _ γ _ hne ↦ huc β γ hne) refVacuum) =
        (∏ γ ∈ insert α s, (w last - u γ) / (w last - u γ - c)) •
          subBProd w u c ks hnd (insert α s) (fun β _ γ _ hne ↦ huc β γ hne) refVacuum := by
      rw [hmul_comp, map_smul, ← hmul_comp (subMono w (u α) c ks 0 1),
        ← subBProd_insert w u c ks hnd ha (fun β _ γ _ hne ↦ huc β γ hne)
          fun β _ γ _ hne ↦ huc β γ hne,
        map_smul, laxMatrix_one_one_on_up (w last) (u α) c last hup_ins, smul_smul,
        mul_comm, Finset.prod_insert ha]
    have hL11_sum : (laxMatrix (w last) (u α) c last 1 1 * subMono w (u α) c ks 0 1)
        (spinLoweringOp last (∑ β ∈ s, (((-c) / (w last - u β - c)) *
          ∏ γ ∈ s.erase β, ((w last - u γ) / (w last - u γ - c)) *
            ((u γ - u β + c) / (u γ - u β))) •
          subBProd w u c ks hnd (s.erase β) (fun γ _ δ _ hne ↦ huc γ δ hne) refVacuum)) =
        spinLoweringOp last (∑ β ∈ s, (((-c) / (w last - u β - c)) *
          ∏ γ ∈ s.erase β, ((w last - u γ) / (w last - u γ - c)) *
            ((u γ - u β + c) / (u γ - u β))) •
          subBProd w u c ks hnd ((insert α s).erase β)
            (fun γ _ δ _ hne ↦ huc γ δ hne) refVacuum) := by
      have hcB := (subMono_comm_spinOps w (u α) c ks hklast 0 1).1
      rw [hmul_comp, ← hmul_comp (subMono w (u α) c ks 0 1), hcB.eq, hmul_comp,
        laxMatrix_one_one_on_down (w last) (u α) c last hwαL, map_sum]
      congr 1; refine Finset.sum_congr rfl fun β hβ ↦ ?_
      have hne : α ≠ β := fun h ↦ ha (h ▸ hβ)
      have ha_er : α ∉ s.erase β := fun h ↦ ha (Finset.mem_of_mem_erase h)
      rw [map_smul, Finset.erase_insert_of_ne hne,
        subBProd_insert w u c ks hnd ha_er _ fun γ _ δ _ h ↦ huc γ δ h, hmul_comp]
    have hL01_sum : (laxMatrix (w last) (u α) c last 0 1 * subMono w (u α) c ks 0 0)
        (spinLoweringOp last (∑ β ∈ s, (((-c) / (w last - u β - c)) *
          ∏ γ ∈ s.erase β, ((w last - u γ) / (w last - u γ - c)) *
            ((u γ - u β + c) / (u γ - u β))) •
          subBProd w u c ks hnd (s.erase β) (fun γ _ δ _ hne ↦ huc γ δ hne) refVacuum)) = 0 := by
      have hcA := (subMono_comm_spinOps w (u α) c ks hklast 0 0).1
      rw [hmul_comp, ← hmul_comp (subMono w (u α) c ks 0 0), hcA.eq, hmul_comp,
        laxMatrix_zero_one_on_down]
    have hL01_head : (laxMatrix (w last) (u α) c last 0 1 * subMono w (u α) c ks 0 0)
        ((∏ γ ∈ s, (w last - u γ) / (w last - u γ - c)) •
          subBProd w u c ks hnd s (fun β _ γ _ hne ↦ huc β γ hne) refVacuum) =
        spinLoweringOp last ((((-c) / (w last - u α - c)) *
          ∏ γ ∈ s, ((w last - u γ) / (w last - u γ - c)) *
            ((u γ - u α + c) / (u γ - u α))) •
          subBProd w u c ks hnd s (fun β _ γ _ hne ↦ huc β γ hne) refVacuum +
          ∑ β ∈ s, (((-c) / (w last - u α - c)) *
            (∏ γ ∈ s, (w last - u γ) / (w last - u γ - c)) * ((-c) / (u β - u α)) *
            ∏ γ ∈ s.erase β, (u γ - u β + c) / (u γ - u β)) •
          subBProd w u c ks hnd ((insert α s).erase β)
            (fun γ _ δ _ hne ↦ huc γ δ hne) refVacuum) := by
      rw [hmul_comp, map_smul, hA_act, laxMatrix_zero_one_on_up, map_smul, smul_smul,
        ← LinearMap.map_smul (spinLoweringOp last)]
      congr 1; rw [smul_add, smul_smul, Finset.smul_sum]; congr 1
      · rw [Finset.prod_mul_distrib]; congr 1; ring
      · refine Finset.sum_congr rfl fun β hβ ↦ ?_
        have hne : α ≠ β := fun h ↦ ha (h ▸ hβ)
        have ha_er : α ∉ s.erase β := fun h ↦ ha (Finset.mem_of_mem_erase h)
        rw [smul_smul, Finset.erase_insert_of_ne hne,
          subBProd_insert w u c ks hnd ha_er _ fun γ _ δ _ h ↦ huc γ δ h, hmul_comp]
        congr 1; ring
    rw [abaBSetProd_insert w u c ha, hmul_comp, ih, habaB (u α), LinearMap.add_apply,
      map_add, map_add, hL11_head, hL11_sum, hL01_head, hL01_sum, add_zero, add_assoc]
    congr 1
    rw [← map_add, add_left_comm, ← Finset.sum_add_distrib, Finset.sum_insert ha,
      Finset.erase_insert ha]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    have hne : α ≠ β := fun h ↦ ha (h ▸ hβ)
    have ha_er : α ∉ s.erase β := fun h ↦ ha (Finset.mem_of_mem_erase h)
    have hcomb := init_combine_coeff (w last) (u α) (u β) c hwαL' (sub_ne_zero.mpr (hwu last β))
      (sub_ne_zero.mpr fun h ↦ hne.symm (hu_inj h)) (sub_ne_zero.mpr fun h ↦ hne (hu_inj h))
    rw [← add_smul, Finset.erase_insert_of_ne hne, Finset.prod_insert ha_er]
    congr 1
    have hsplit : (∏ γ ∈ s, (w last - u γ) / (w last - u γ - c)) =
        ((w last - u β) / (w last - u β - c)) *
          ∏ γ ∈ s.erase β, (w last - u γ) / (w last - u γ - c) :=
      (Finset.mul_prod_erase s (fun γ ↦ (w last - u γ) / (w last - u γ - c)) hβ).symm
    have hprod_mul : (∏ γ ∈ s.erase β, ((w last - u γ) / (w last - u γ - c)) *
          ((u γ - u β + c) / (u γ - u β))) =
        (∏ γ ∈ s.erase β, (w last - u γ) / (w last - u γ - c)) *
          (∏ γ ∈ s.erase β, (u γ - u β + c) / (u γ - u β)) := Finset.prod_mul_distrib
    rw [hsplit, hprod_mul]
    calc _ = (((-c) / (w last - u β - c)) + ((-c) / (w last - u α - c)) *
            ((w last - u β) / (w last - u β - c)) * ((-c) / (u β - u α))) *
          ((∏ γ ∈ s.erase β, (w last - u γ) / (w last - u γ - c)) *
            ∏ γ ∈ s.erase β, (u γ - u β + c) / (u γ - u β)) := by ring
      _ = _ := by rw [hcomb]; ring

private lemma cycShiftLeftOp_mul_subMono_tail {N : ℕ} (w wRot : Fin (N + 1) → ℂ) (u c : ℂ)
    (hw : ∀ k : Fin N, w k.succ = wRot k.castSucc) (l : List (Fin N)) (a b : Fin 2) :
    cycShiftLeftOp (N + 1) * subMono w u c (l.map Fin.succ) a b =
      subMono wRot u c (l.map Fin.castSucc) a b * cycShiftLeftOp (N + 1) := by
  induction l generalizing a b with
  | nil => simp only [List.map_nil, subMono_nil, Matrix.one_apply]; split_ifs <;> simp
  | cons k l ih =>
    simp only [List.map_cons, subMono_cons, Matrix.mul_apply, Fin.sum_univ_two, mul_add, add_mul]
    have hstep : ∀ p q : Fin 2, cycShiftLeftOp (N + 1) *
        (laxMatrix (w k.succ) u c k.succ a p * subMono w u c (l.map Fin.succ) p q) =
        (laxMatrix (wRot k.castSucc) u c k.castSucc a p *
          subMono wRot u c (l.map Fin.castSucc) p q) * cycShiftLeftOp (N + 1) := fun p q ↦ by
      rw [← mul_assoc, cycShiftLeftOp_mul_laxMatrix, cycSuccPerm_symm_succ, hw k,
        mul_assoc, ih p q, ← mul_assoc]
    rw [hstep 0 b, hstep 1 b]

/-- Cyclic left shift maps tail-subchain `subBProd` states on `w` to initial-subchain `subBProd`
states on `wRot` whenever `w k.succ = wRot k.castSucc`. -/
theorem cycShiftLeftOp_subBProd_tail {N M : ℕ} (w wRot : Fin (N + 1) → ℂ)
    (u : Fin M → ℂ) (c : ℂ) (hw : ∀ k : Fin N, w k.succ = wRot k.castSucc) (s : Finset (Fin M))
    (hcomm : ∀ β ∈ s, ∀ γ ∈ s, β ≠ γ → u γ - u β ≠ c) :
    cycShiftLeftOp (N + 1) (subBProd w u c ((List.finRange N).map Fin.succ)
        ((List.nodup_finRange N).map (Fin.succ_injective N)) s hcomm refVacuum) =
      subBProd wRot u c ((List.finRange N).map Fin.castSucc)
        ((List.nodup_finRange N).map (Fin.castSucc_injective N)) s hcomm refVacuum := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [subBProd_empty]
  | insert α s ha ih =>
    have hsub : ∀ β ∈ s, ∀ γ ∈ s, β ≠ γ → u γ - u β ≠ c := fun β hβ γ hγ ↦
      hcomm β (Finset.mem_insert_of_mem hβ) γ (Finset.mem_insert_of_mem hγ)
    rw [subBProd_insert w u c _ ((List.nodup_finRange N).map (Fin.succ_injective N)) ha hcomm hsub,
      subBProd_insert wRot u c _ ((List.nodup_finRange N).map (Fin.castSucc_injective N))
        ha hcomm hsub]
    have hm : cycShiftLeftOp (N + 1) * subMono w (u α) c ((List.finRange N).map Fin.succ) 0 1 =
        subMono wRot (u α) c ((List.finRange N).map Fin.castSucc) 0 1 *
          cycShiftLeftOp (N + 1) :=
      cycShiftLeftOp_mul_subMono_tail w wRot (u α) c hw (List.finRange N) 0 1
    calc cycShiftLeftOp (N + 1) ((subMono w (u α) c _ 0 1 *
            subBProd w u c _ ((List.nodup_finRange N).map (Fin.succ_injective N)) s hsub)
            refVacuum)
        = (cycShiftLeftOp (N + 1) * subMono w (u α) c _ 0 1)
            (subBProd w u c _ ((List.nodup_finRange N).map (Fin.succ_injective N)) s hsub
              refVacuum) := rfl
      _ = subMono wRot (u α) c _ 0 1 (cycShiftLeftOp (N + 1)
            (subBProd w u c _ ((List.nodup_finRange N).map (Fin.succ_injective N)) s hsub
              refVacuum)) := by
          rw [hm]; rfl
      _ = _ := by rw [ih hsub]; rfl

end TailInitialSplitting

section SpinWeightsAndNormBounds

private lemma spinProjUpOp_abaB_of_spinProjUpOp {N : ℕ} (w : Fin (N + 1) → ℂ) {z c : ℂ}
    (hz : w 0 - z ≠ c) {ψ : QubitSpace (N + 1)} (hψ : spinProjUpOp (0 : Fin (N + 1)) ψ = ψ) :
    spinProjUpOp (0 : Fin (N + 1)) (abaB w z c ψ) =
      subMono w z c ((List.finRange N).map Fin.succ) 0 1 ψ := by
  set ks := (List.finRange N).map Fin.succ
  have hk0 : (0 : Fin (N + 1)) ∉ ks := zero_notMem_ksTail N
  have habaB : abaB w z c = laxMatrix (w 0) z c 0 0 0 * subMono w z c ks 0 1 +
      laxMatrix (w 0) z c 0 0 1 * subMono w z c ks 1 1 := by
    rw [abaB_def, monodromyMatrix_succ_zero, ← subMono_ksTail_eq_tail, Matrix.mul_apply,
      Fin.sum_univ_two]
  have hupB : spinProjUpOp (0 : Fin (N + 1)) (subMono w z c ks 0 1 ψ) =
      subMono w z c ks 0 1 ψ := by
    have hc := (subMono_comm_spinOps w z c ks hk0 0 1).2.2.1
    calc spinProjUpOp (0 : Fin (N + 1)) (subMono w z c ks 0 1 ψ)
        = (spinProjUpOp (0 : Fin (N + 1)) * subMono w z c ks 0 1) ψ := rfl
      _ = (subMono w z c ks 0 1 * spinProjUpOp (0 : Fin (N + 1))) ψ := by rw [hc.eq]
      _ = subMono w z c ks 0 1 ψ := by
          change subMono w z c ks 0 1 (spinProjUpOp (0 : Fin (N + 1)) ψ) = _; rw [hψ]
  have hup_dn : ∀ φ : QubitSpace (N + 1),
      spinProjUpOp (0 : Fin (N + 1)) (spinLoweringOp 0 φ) = 0 := by
    intro φ; ext x; simp only [spinProjUpOp_apply, spinLoweringOp_apply]; cases x 0 <;> simp
  rw [habaB, LinearMap.add_apply, Module.End.mul_eq_comp, LinearMap.comp_apply,
    Module.End.mul_eq_comp, LinearMap.comp_apply, laxMatrix_zero_zero_on_up _ _ _ _ hz hupB,
    laxMatrix_zero_one_on_up, map_add, hupB, map_smul, hup_dn, smul_zero, add_zero]

/-- Tail-subchain `subBProd` Bethe vector norm bound via `abaB` operator norms. -/
theorem norm_subBProd_tail_refVacuum_le {N M : ℕ} (w : Fin (N + 1) → ℂ) (u : Fin M → ℂ) (c : ℂ)
    (B : Fin M → ℝ) (hB0 : ∀ β, 0 ≤ B β)
    (hB : ∀ β, ‖LinearMap.toContinuousLinearMap (abaB w (u β) c)‖ ≤ B β)
    (hw0 : ∀ β, w 0 - u β ≠ c) (huc : ∀ β γ : Fin M, β ≠ γ → u γ - u β ≠ c)
    (s : Finset (Fin M)) :
    ‖subBProd w u c ((List.finRange N).map Fin.succ)
        ((List.nodup_finRange N).map (Fin.succ_injective N)) s
        (fun β _ γ _ hne ↦ huc β γ hne) refVacuum‖ ≤
      (∏ β ∈ s, B β) * ‖(refVacuum : QubitSpace (N + 1))‖ := by
  classical
  set ks := (List.finRange N).map Fin.succ
  have hnd : ks.Nodup := (List.nodup_finRange N).map (Fin.succ_injective N)
  induction s using Finset.induction_on with
  | empty => simp [subBProd_empty]
  | insert α s ha ih =>
    have hsub : ∀ β ∈ s, ∀ γ ∈ s, β ≠ γ → u γ - u β ≠ c := fun β _ γ _ hne ↦ huc β γ hne
    let φ : QubitSpace (N + 1) := subBProd w u c ks hnd s hsub refVacuum
    have hup : spinProjUpOp (0 : Fin (N + 1)) φ = φ := by
      have hc := (subBProd_comm_spinOps w u c ks hnd (zero_notMem_ksTail N) s hsub).2.1
      calc spinProjUpOp (0 : Fin (N + 1)) φ
          = (spinProjUpOp (0 : Fin (N + 1)) * subBProd w u c ks hnd s hsub) refVacuum := rfl
        _ = (subBProd w u c ks hnd s hsub * spinProjUpOp (0 : Fin (N + 1))) refVacuum := by
            rw [hc.eq]
        _ = φ := by
          change subBProd w u c ks hnd s hsub (spinProjUpOp (0 : Fin (N + 1)) refVacuum) = φ
          rw [spinProjUpOp_refVacuum]
    rw [subBProd_insert w u c ks hnd ha _ hsub, Module.End.mul_eq_comp,
      LinearMap.comp_apply, ← spinProjUpOp_abaB_of_spinProjUpOp w (hw0 α) hup]
    have h1 := ((LinearMap.toContinuousLinearMap (spinProjUpOp (0 : Fin (N + 1)))).le_opNorm
      (abaB w (u α) c φ)).trans
      (mul_le_mul_of_nonneg_right (norm_spinProjUpOp_le_one (0 : Fin (N + 1))) (norm_nonneg _))
    rw [one_mul] at h1
    have h2 : ‖abaB w (u α) c φ‖ ≤ B α * ‖φ‖ :=
      ((LinearMap.toContinuousLinearMap (abaB w (u α) c)).le_opNorm φ).trans
        (mul_le_mul_of_nonneg_right (hB α) (norm_nonneg _))
    have h3 : B α * ‖φ‖ ≤ B α * ((∏ β ∈ s, B β) * ‖(refVacuum : QubitSpace (N + 1))‖) :=
      mul_le_mul_of_nonneg_left ih (hB0 α)
    simpa [LinearMap.coe_toContinuousLinearMap', Finset.prod_insert ha, mul_assoc] using
      h1.trans (h2.trans h3)

/-- Reference vacuum eigenvalue under `totalSpinZ N`: $S^z |\Omega\rangle = \frac{N}{2}
|\Omega\rangle$. -/
theorem totalSpinZ_refVacuum (N : ℕ) :
    totalSpinZ N refVacuum = ((N : ℂ) / 2) • refVacuum := by
  ext x; simp only [totalSpinZ_apply, PiLp.smul_apply, smul_eq_mul, refVacuum_apply]
  split_ifs with hx
  · subst hx
    have hz : ∀ i : Fin N, (pauliZOp i (refVacuum : QubitSpace N)).ofLp (fun _ ↦ false) = 1 :=
      fun i ↦ by simp [pauliZOp_apply]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, hz, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    ring
  · have hz : ∀ i : Fin N, (pauliZOp i (refVacuum : QubitSpace N)).ofLp x = 0 := fun i ↦ by
      simp [pauliZOp_apply, refVacuum_apply, hx]
    simp [hz]

private lemma totalSpinZ_mul_spinOps {N : ℕ} (k : Fin N) :
    totalSpinZ N * spinProjUpOp k = spinProjUpOp k * totalSpinZ N ∧
      totalSpinZ N * spinProjDownOp k = spinProjDownOp k * totalSpinZ N ∧
      totalSpinZ N * spinLoweringOp k = spinLoweringOp k * (totalSpinZ N - 1) ∧
      totalSpinZ N * spinRaisingOp k = spinRaisingOp k * (totalSpinZ N + 1) := by
  have hsum : ∀ x : Fin N → Bool, (∑ i : Fin N, (bitSpin (bitFlip k x i) : ℂ)) =
      (∑ i : Fin N, (bitSpin (x i) : ℂ)) + (if x k then 2 else -2) := fun x ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    have heq : ∑ i ∈ Finset.univ.erase k, (bitSpin (bitFlip k x i) : ℂ) =
        ∑ i ∈ Finset.univ.erase k, (bitSpin (x i) : ℂ) :=
      Finset.sum_congr rfl fun i hi ↦ by rw [bitFlip_ne x (Finset.ne_of_mem_erase hi)]
    rw [heq, bitFlip_same]; cases x k <;> simp <;> ring
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext ψ x <;>
    simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.add_apply, Module.End.one_eq_id, LinearMap.id_apply, totalSpinZ_apply,
      PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply,
      pauliZOp_apply, spinProjUpOp_apply, spinProjDownOp_apply, spinLoweringOp_apply,
      spinRaisingOp_apply, smul_eq_mul]
  · cases x k <;> simp
  · cases x k <;> simp
  · cases hxk : x k
    · simp
    · simp only [↓reduceIte]; rw [← Finset.sum_mul, ← Finset.sum_mul, hsum x, hxk]; simp; ring
  · cases hxk : x k
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← Finset.sum_mul, ← Finset.sum_mul, hsum x, hxk]; simp; ring
    · simp

/-- Weight commutation of `totalSpinZ N` with subchain monodromy entries `subMono w u c ks a b`.
-/
theorem totalSpinZ_mul_subMono {N : ℕ} (w : Fin N → ℂ) (u c : ℂ) (ks : List (Fin N))
    (a b : Fin 2) :
    totalSpinZ N * subMono w u c ks a b =
      subMono w u c ks a b * (totalSpinZ N + ((a.val : ℂ) - (b.val : ℂ)) • 1) := by
  have hlax : ∀ (k : Fin N) (a' b' : Fin 2),
      totalSpinZ N * laxMatrix (w k) u c k a' b' =
        laxMatrix (w k) u c k a' b' * (totalSpinZ N + ((a'.val : ℂ) - (b'.val : ℂ)) • 1) := by
    intro k a' b'
    have hsp := totalSpinZ_mul_spinOps k
    rw [laxMatrix_apply]
    obtain rfl | rfl : a' = 0 ∨ a' = 1 := by fin_cases a' <;> simp
    all_goals obtain rfl | rfl : b' = 0 ∨ b' = 1 := by fin_cases b' <;> simp
    · simp [laxPolyMatrix_apply_zero_zero, hsp.1, mul_sub, sub_mul]
    · simp only [laxPolyMatrix_apply_zero_one, neg_smul, mul_neg, neg_mul, mul_smul_comm,
        smul_mul_assoc, hsp.2.2.1, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
        zero_sub, one_smul, ← sub_eq_add_neg]
    · simp only [laxPolyMatrix_apply_one_zero, mul_smul_comm, smul_mul_assoc, hsp.2.2.2,
        Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, sub_zero, one_smul]
    · simp [laxPolyMatrix_apply_one_one, hsp.2.1, mul_sub, sub_mul]
  induction ks using List.reverseRecOn generalizing a b with
  | nil =>
    simp only [subMono_nil, Matrix.one_apply]
    split_ifs with h
    · subst h; simp
    · simp
  | append_singleton ks k ih =>
    rw [subMono_snoc, Matrix.mul_apply, Fin.sum_univ_two, mul_add, add_mul]
    have hstep : ∀ m : Fin 2,
        totalSpinZ N * (subMono w u c ks a m * laxMatrix (w k) u c k m b) =
          (subMono w u c ks a m * laxMatrix (w k) u c k m b) *
            (totalSpinZ N + ((a.val : ℂ) - (b.val : ℂ)) • 1) := fun m ↦ by
      rw [← mul_assoc, ih a m, mul_assoc, add_mul, smul_mul_assoc, one_mul, hlax k m b]
      simp only [mul_add, mul_smul_comm, mul_one, ← mul_assoc]
      module
    rw [hstep 0, hstep 1]

/-- Magnon creation operators lower total $S^z$ by $1$: $S^z B(u) = B(u)(S^z - I)$. -/
theorem totalSpinZ_mul_abaB {N : ℕ} (w : Fin N → ℂ) (u c : ℂ) :
    totalSpinZ N * abaB w u c = abaB w u c * (totalSpinZ N - 1) := by
  rw [abaB_def, ← subMono_finRange, totalSpinZ_mul_subMono w u c (List.finRange N) 0 1]
  simp [sub_eq_add_neg]

/-- Action of `totalSpinZ N` on any $M$-magnon Bethe vector `abaBProd w u c refVacuum`. -/
theorem totalSpinZ_abaBProd {N M : ℕ} (w : Fin N → ℂ) (u : Fin M → ℂ) (c : ℂ) :
    totalSpinZ N (abaBProd w u c refVacuum) =
      ((N : ℂ) / 2 - (M : ℂ)) • abaBProd w u c refVacuum := by
  have hprod : ∀ (l : List (Fin M)),
      totalSpinZ N * (l.foldl (fun T β ↦ T * abaB w (u β) c) 1) =
        (l.foldl (fun T β ↦ T * abaB w (u β) c) 1) * (totalSpinZ N - (l.length : ℂ) • 1) := by
    intro l; induction l using List.reverseRecOn with
    | nil => simp
    | append_singleton l β ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ← mul_assoc, ih, mul_assoc,
        sub_mul, smul_mul_assoc, one_mul, totalSpinZ_mul_abaB]
      simp only [mul_sub, mul_smul_comm, mul_one, ← mul_assoc, List.length_append,
        List.length_cons, List.length_nil, zero_add, Nat.cast_add, Nat.cast_one]
      module
  have hM := hprod (List.finRange M)
  rw [List.length_finRange, ← abaBProd_def] at hM
  have hact := congrArg (fun T : Module.End ℂ (QubitSpace N) ↦ T refVacuum) hM
  change totalSpinZ N (abaBProd w u c refVacuum) =
    abaBProd w u c (totalSpinZ N refVacuum - (M : ℂ) • refVacuum) at hact
  rw [hact, totalSpinZ_refVacuum, ← sub_smul, map_smul]

end SpinWeightsAndNormBounds

end XXXSpinChain

end
