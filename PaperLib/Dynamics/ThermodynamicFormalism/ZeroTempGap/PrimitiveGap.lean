module

public import PaperLib.Dynamics.ThermodynamicFormalism.ZeroTempGap.CalibratedSubaction

import PaperLib.Dynamics.HyperbolicMarkovCoding.RuelleOperator
import Mathlib.Analysis.Subadditive

/-!
# Ground-State Subshift, Entropy, and Exponential Pressure Gap (Primitive SFT)

Ground-state subshifts, ground-state topological entropy, zero-temperature pressure limits,
exponential pressure gaps, and the cohomology / pressure-gap dichotomy for primitive one-sided
shifts of finite type.

## Main declarations
- Ground-state subshift & entropy: `Dynamics.groundStateSet`, `Dynamics.IsGroundStateWord`,
  `Dynamics.groundStateWordCount`, `Dynamics.groundStateEntropy`,
  `Dynamics.groundStateEntropy_le_sftTopologicalPressure_smul`,
  `Dynamics.tendsto_sftTopologicalPressure_calibrated_atTop`.
- Exponential pressure gap & cohomology dichotomy (primitive SFT):
  `Dynamics.exists_exp_gap_calibrated_of_ne_univ`,
  `Dynamics.exists_exp_gap_sftTopologicalPressure_of_isPrimitive`,
  `Dynamics.groundStateSet_eq_univ_iff_cohomologous`,
  `Dynamics.sftTopologicalPressure_dichotomy_of_isPrimitive`.

## References

* Liangang Ma, Mark Pollicott, *Rigidity of pressures of H\"older potentials and the fitting of
  analytic functions via them*, arXiv:2210.16794 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset Set Topology
open scoped Matrix

namespace Dynamics

section Helpers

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

private lemma birkhoffSum_smul_apply {α : Type*} (f : α → α) (c : ℝ) (ψ : α → ℝ) (n : ℕ) (x : α) :
    birkhoffSum f (c • ψ) n x = c * birkhoffSum f ψ n x := by
  simp [birkhoffSum, Finset.mul_sum]

end Helpers

/-! ### Ground-State Subshift, Entropy, and Zero-Temperature Pressure Limit -/

section GroundStateSubshift

private def finBlockEquiv {A : Type*} (k m : ℕ) (hm : 0 < m) :
    (Fin k → Fin m → A) ≃ (Fin (k * m) → A) where
  toFun f i := f ⟨i.val / m, Nat.div_lt_of_lt_mul
      (by linarith [i.isLt])⟩ ⟨i.val % m, Nat.mod_lt _ hm⟩
  invFun w j r := w ⟨j.val * m + r.val, by have := j.isLt; have := r.isLt; nlinarith⟩
  left_inv f := by
    funext j r; dsimp; congr 1
    · exact Fin.ext (by dsimp; rw [mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt r.isLt, add_zero])
    · exact Fin.ext (by dsimp; rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt])
  right_inv w := funext fun i ↦ congrArg w (Fin.ext (Nat.div_add_mod' i.val m))

/-- Ground-state subshift $Z_0(\psi) = \{x \mid \forall k, \psi(\sigma^k x) = 0\}$. -/
def groundStateSet {A : Type*} (T : A → A → Prop) (ψ : OneSidedMarkovSpace T → ℝ) :
    Set (OneSidedMarkovSpace T) :=
  {x | ∀ k : ℕ, ψ ((oneSidedMarkovShift T)^[k] x) = 0}

lemma groundStateSet_def {A : Type*} (T : A → A → Prop) (ψ : OneSidedMarkovSpace T → ℝ) :
    groundStateSet T ψ = {x | ∀ k : ℕ, ψ ((oneSidedMarkovShift T)^[k] x) = 0} := rfl

@[simp, grind =] lemma mem_groundStateSet_iff {A : Type*} {T : A → A → Prop}
    {ψ : OneSidedMarkovSpace T → ℝ} {x : OneSidedMarkovSpace T} :
    x ∈ groundStateSet T ψ ↔ ∀ k : ℕ, ψ ((oneSidedMarkovShift T)^[k] x) = 0 := Iff.rfl

lemma groundStateSet_shift_invariant {A : Type*} {T : A → A → Prop}
    {ψ : OneSidedMarkovSpace T → ℝ} {x : OneSidedMarkovSpace T} (hx : x ∈ groundStateSet T ψ) :
    oneSidedMarkovShift T x ∈ groundStateSet T ψ := fun k ↦ by
  rw [← Function.iterate_succ_apply]; exact hx (k + 1)

lemma isClosed_groundStateSet {A : Type*} [TopologicalSpace A] {T : A → A → Prop}
    {ψ : OneSidedMarkovSpace T → ℝ} (hψ : Continuous ψ) : IsClosed (groundStateSet T ψ) := by
  rw [show groundStateSet T ψ = ⋂ k : ℕ, (fun x ↦ ψ ((oneSidedMarkovShift T)^[k] x)) ⁻¹' {0} by
    ext x; simp [groundStateSet_def]]
  exact isClosed_iInter fun k ↦
    isClosed_singleton.preimage (hψ.comp ((continuous_oneSidedMarkovShift T).iterate k))

/-- Any continuous calibrated potential has nonempty ground-state subshift. -/
theorem groundStateSet_nonempty_of_calibrated {ι : Type*} [Finite ι] {T : ι → ι → Prop}
    [hne : Nonempty (OneSidedMarkovSpace T)] {ρ : ℝ} (hρ1 : ρ < 1)
    {ψ : OneSidedMarkovSpace T → ℝ} (hψ : IsOneSidedHolder ρ ψ)
    (hcal : ∀ x : OneSidedMarkovSpace T,
      ∃ (a : ι) (h : T a (x.val 0)), ψ (oneSidedMarkovCons a x h) = 0) :
    (groundStateSet T ψ).Nonempty := by
  let _ : TopologicalSpace ι := ⊥; have : DiscreteTopology ι := ⟨rfl⟩
  let K : ℕ → Set (OneSidedMarkovSpace T) :=
    fun n ↦ {x | ∀ k < n, ψ ((oneSidedMarkovShift T)^[k] x) = 0}
  have hK_cl (n : ℕ) : IsClosed (K n) := by
    rw [show K n = ⋂ k ∈ Finset.range n, (fun x ↦ ψ ((oneSidedMarkovShift T)^[k] x)) ⁻¹' {0} by
      ext x; simp [K]]
    exact isClosed_biInter fun k _ ↦ isClosed_singleton.preimage
      ((hψ.continuous hρ1).comp ((continuous_oneSidedMarkovShift T).iterate k))
  have hK_ne (n : ℕ) : (K n).Nonempty := by
    induction n with
    | zero => exact ⟨hne.some, fun _ hk ↦ absurd hk (Nat.not_lt_zero _)⟩
    | succ m ih =>
      obtain ⟨x, hx⟩ := ih; obtain ⟨a, ha, h0⟩ := hcal x
      refine ⟨oneSidedMarkovCons a x ha, fun k hk ↦ ?_⟩
      cases k with
      | zero => exact h0
      | succ r => rw [Function.iterate_succ_apply, oneSidedMarkovShift_oneSidedMarkovCons]
                  exact hx r (by omega)
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
    (fun n x h k hk ↦ h k (Nat.lt_succ_of_lt hk)) hK_ne (hK_cl 0).isCompact hK_cl
  exact ⟨x, fun k ↦ mem_iInter.mp hx (k + 1) k (Nat.lt_succ_self k)⟩

/-- Admissible finite words of length `N` occurring in `groundStateSet T ψ`. -/
def IsGroundStateWord {A : Type*} (T : A → A → Prop) (ψ : OneSidedMarkovSpace T → ℝ) (N : ℕ)
    (w : Fin N → A) : Prop :=
  ∃ x ∈ groundStateSet T ψ, ∀ j : Fin N, x.val j.val = w j

lemma isGroundStateWord_def {A : Type*} (T : A → A → Prop) (ψ : OneSidedMarkovSpace T → ℝ) (N : ℕ)
    (w : Fin N → A) :
    IsGroundStateWord T ψ N w = (∃ x ∈ groundStateSet T ψ, ∀ j : Fin N, x.val j.val = w j) := rfl

@[simp, grind =] lemma isGroundStateWord_iff {A : Type*} {T : A → A → Prop}
    {ψ : OneSidedMarkovSpace T → ℝ} {N : ℕ} {w : Fin N → A} :
    IsGroundStateWord T ψ N w ↔ ∃ x ∈ groundStateSet T ψ, ∀ j : Fin N, x.val j.val = w j := Iff.rfl

/-- Cardinality `#L_N(Z_0)` of length-`N` ground-state words. -/
noncomputable def groundStateWordCount {ι : Type*} (T : ι → ι → Prop)
    (ψ : OneSidedMarkovSpace T → ℝ) (N : ℕ) : ℕ :=
  Nat.card {w : Fin N → ι // IsGroundStateWord T ψ N w}

lemma groundStateWordCount_def {ι : Type*} (T : ι → ι → Prop)
    (ψ : OneSidedMarkovSpace T → ℝ) (N : ℕ) :
    groundStateWordCount T ψ N = Nat.card {w : Fin N → ι // IsGroundStateWord T ψ N w} := rfl

lemma one_le_groundStateWordCount {ι : Type*} [Finite ι] {T : ι → ι → Prop}
    {ψ : OneSidedMarkovSpace T → ℝ} (hne : (groundStateSet T ψ).Nonempty) (N : ℕ) :
    1 ≤ groundStateWordCount T ψ N := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨x, hx⟩ := hne
  exact Nat.card_pos_iff.mpr ⟨⟨⟨fun j ↦ x.val j.val, x, hx, fun _ ↦ rfl⟩⟩, Finite.of_fintype _⟩

lemma groundStateWordCount_le_pow {ι : Type*} [Fintype ι] (T : ι → ι → Prop)
    (ψ : OneSidedMarkovSpace T → ℝ) (N : ℕ) :
    groundStateWordCount T ψ N ≤ (Fintype.card ι) ^ N := by
  classical
  rw [groundStateWordCount_def, Nat.card_eq_fintype_card]
  exact (Fintype.card_subtype_le _).trans_eq (by rw [Fintype.card_fun, Fintype.card_fin])

lemma groundStateWordCount_add_le {ι : Type*} [Finite ι] (T : ι → ι → Prop)
    (ψ : OneSidedMarkovSpace T → ℝ) (m n : ℕ) :
    groundStateWordCount T ψ (m + n) ≤
      groundStateWordCount T ψ m * groundStateWordCount T ψ n := by
  classical
  have := Fintype.ofFinite ι
  simp only [groundStateWordCount_def, Nat.card_eq_fintype_card, ← Fintype.card_prod]
  let f : {w : Fin (m + n) → ι // IsGroundStateWord T ψ (m + n) w} →
      {u : Fin m → ι // IsGroundStateWord T ψ m u} ×
        {v : Fin n → ι // IsGroundStateWord T ψ n v} := fun w ↦
    (⟨fun i ↦ w.val (Fin.castAdd n i), by
        obtain ⟨x, hx, hxw⟩ := w.property; exact ⟨x, hx, fun i ↦ hxw (Fin.castAdd n i)⟩⟩,
     ⟨fun j ↦ w.val (Fin.natAdd m j), by
        obtain ⟨x, hx, hxw⟩ := w.property
        refine ⟨(oneSidedMarkovShift T)^[m] x, fun k ↦ by
          rw [← Function.iterate_add_apply]; exact hx (k + m), fun j ↦ ?_⟩
        rw [oneSidedMarkovShift_iterate_val_apply, add_comm]; exact hxw (Fin.natAdd m j)⟩)
  refine Fintype.card_le_of_injective f fun a b hab ↦ Subtype.ext (funext fun k ↦ ?_)
  by_cases hk : k.val < m
  · simpa [f] using congrFun (congrArg (fun p ↦ p.1.val) hab) ⟨k.val, hk⟩
  · have hidx : Fin.natAdd m ⟨k.val - m, by omega⟩ = k := by ext; simp; omega
    simpa [f, hidx] using congrFun (congrArg (fun p ↦ p.2.val) hab) ⟨k.val - m, by omega⟩

/-- Topological entropy $h_{\mathrm{top}}(Z_0) = \inf_{N \ge 1} \frac{1}{N} \log \#L_N(Z_0)$. -/
noncomputable def groundStateEntropy {ι : Type*} (T : ι → ι → Prop)
    (ψ : OneSidedMarkovSpace T → ℝ) : ℝ :=
  sInf ((fun n : ℕ ↦ Real.log (groundStateWordCount T ψ n) / (n : ℝ)) '' Set.Ici 1)

lemma groundStateEntropy_def {ι : Type*} (T : ι → ι → Prop)
    (ψ : OneSidedMarkovSpace T → ℝ) :
    groundStateEntropy T ψ =
      sInf ((fun n : ℕ ↦ Real.log (groundStateWordCount T ψ n) / (n : ℝ)) '' Set.Ici 1) := rfl

/-- Fekete convergence `(1 / N) * log (groundStateWordCount T ψ N) → groundStateEntropy T ψ`. -/
theorem tendsto_log_groundStateWordCount_div {ι : Type*} [Finite ι] {T : ι → ι → Prop}
    {ψ : OneSidedMarkovSpace T → ℝ} (hne : (groundStateSet T ψ).Nonempty) :
    Tendsto (fun n : ℕ ↦ Real.log (groundStateWordCount T ψ n) / (n : ℝ))
      atTop (𝓝 (groundStateEntropy T ψ)) := by
  have hpos (n : ℕ) : (0 : ℝ) < groundStateWordCount T ψ n :=
    Nat.cast_pos.mpr (one_le_groundStateWordCount hne n)
  have hsub : Subadditive (fun n : ℕ ↦ Real.log (groundStateWordCount T ψ n)) := fun m n ↦ by
    rw [← Real.log_mul (hpos m).ne' (hpos n).ne', ← Nat.cast_mul]
    exact Real.log_le_log (hpos (m + n)) (Nat.cast_le.mpr (groundStateWordCount_add_le T ψ m n))
  have hbdd : BddBelow (Set.range fun n : ℕ ↦ Real.log (groundStateWordCount T ψ n) / (n : ℝ)) := by
    refine ⟨0, ?_⟩; rintro _ ⟨n, rfl⟩
    exact div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr (one_le_groundStateWordCount hne n)))
      (Nat.cast_nonneg n)
  simpa [groundStateEntropy_def, Subadditive.lim] using hsub.tendsto_lim hbdd

lemma groundStateEntropy_nonneg {ι : Type*} [Finite ι] {T : ι → ι → Prop}
    {ψ : OneSidedMarkovSpace T → ℝ} (hne : (groundStateSet T ψ).Nonempty) :
    0 ≤ groundStateEntropy T ψ :=
  ge_of_tendsto (tendsto_log_groundStateWordCount_div hne) (Eventually.of_forall fun n ↦
    div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr (one_le_groundStateWordCount hne n)))
      (Nat.cast_nonneg n))

lemma groundStateEntropy_le_log_card {ι : Type*} [Fintype ι] {T : ι → ι → Prop}
    {ψ : OneSidedMarkovSpace T → ℝ} (hne : (groundStateSet T ψ).Nonempty) :
    groundStateEntropy T ψ ≤ Real.log (Fintype.card ι) := by
  refine le_of_tendsto (tendsto_log_groundStateWordCount_div hne)
    (eventually_atTop.mpr ⟨1, fun n hn ↦ (div_le_iff₀ (Nat.cast_pos.mpr (by omega))).mpr ?_⟩)
  have hlog := Real.log_le_log (Nat.cast_pos.mpr (one_le_groundStateWordCount hne n))
    (Nat.cast_le.mpr (groundStateWordCount_le_pow T ψ n))
  rw [Nat.cast_pow, Real.log_pow] at hlog; linarith

/-- Pigeonhole slice `W_b ⊆ L_N(Z_0)` of ground-state words ending at a single symbol `b`. -/
private lemma exists_groundState_slice {ι : Type*} [Fintype ι] {T : ι → ι → Prop}
    {ψ : OneSidedMarkovSpace T → ℝ} (hne : (groundStateSet T ψ).Nonempty) (N : ℕ) :
    ∃ (b : ι) (z : OneSidedMarkovSpace T) (W : Finset (Fin N → ι)),
      z.val 0 = b ∧ (groundStateWordCount T ψ N : ℝ) ≤ (Fintype.card ι : ℝ) * (W.card : ℝ) ∧
      ∀ w ∈ W, ∃ x ∈ groundStateSet T ψ, (∀ j : Fin N, x.val j.val = w j) ∧ x.val N = b := by
  classical
  have : Nonempty ι := ⟨hne.some.val 0⟩
  let S : Finset (Fin N → ι) := Finset.univ.filter (IsGroundStateWord T ψ N)
  have hScard : S.card = groundStateWordCount T ψ N := by
    rw [groundStateWordCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hchoose : ∀ w ∈ S, ∃ x ∈ groundStateSet T ψ, ∀ j : Fin N, x.val j.val = w j :=
    fun w hw ↦ (Finset.mem_filter.mp hw).2
  let xof : (Fin N → ι) → OneSidedMarkovSpace T := fun w ↦
    if hw : w ∈ S then (hchoose w hw).choose else hne.some
  let Wb (b : ι) : Finset (Fin N → ι) := S.filter fun w ↦ (xof w).val N = b
  have hsum : ∑ b : ι, (Wb b).card = S.card := by
    rw [← Finset.card_biUnion (fun a _ b _ hab ↦ Finset.disjoint_filter.mpr fun _ _ ha hb ↦
      hab (ha.symm.trans hb))]
    congr 1; ext w; simp
  have hex : ∃ b : ι, S.card ≤ Fintype.card ι * (Wb b).card := by
    by_contra! hall
    have hlt := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := ι)) (fun b _ ↦ hall b)
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Finset.mul_sum, hsum] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨b, hb⟩ := hex
  have hWne : (Wb b).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty, mul_zero] at hb
    have := one_le_groundStateWordCount hne N; omega
  obtain ⟨w₀, hw₀⟩ := hWne
  refine ⟨b, (oneSidedMarkovShift T)^[N] (xof w₀), Wb b,
    by rw [oneSidedMarkovShift_iterate_val_apply, zero_add]; exact (Finset.mem_filter.mp hw₀).2,
    by rw [← hScard, ← Nat.cast_mul]; exact Nat.cast_le.mpr hb, fun w hw ↦ ?_⟩
  have hwS : w ∈ S := (Finset.mem_filter.mp hw).1
  refine ⟨xof w, ?_, ?_, (Finset.mem_filter.mp hw).2⟩
  · dsimp [xof]; rw [dite_eq_left hwS]; exact (hchoose w hwS).choose_spec.1
  · dsimp [xof]; rw [dite_eq_left hwS]; exact (hchoose w hwS).choose_spec.2

/-- Uniform lower bound `h_top(Z_0) ≤ P(t • ψ)` for all `t ≥ 0`. -/
theorem groundStateEntropy_le_sftTopologicalPressure_smul {ι : Type*} [Fintype ι]
    {T : ι → ι → Prop} [Nonempty (OneSidedMarkovSpace T)] {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {ψ : OneSidedMarkovSpace T → ℝ} (hψ : IsOneSidedHolder ρ ψ)
    (hne : (groundStateSet T ψ).Nonempty) {t : ℝ} (ht : 0 ≤ t) :
    groundStateEntropy T ψ ≤ sftTopologicalPressure T (t • ψ) := by
  classical
  have : Nonempty ι := ⟨hne.some.val 0⟩
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hM : ∀ y, |ψ y| ≤ oneSidedSupNorm ψ := abs_apply_le_oneSidedSupNorm hψ
  let D := oneSidedHolderSeminorm ρ ψ * (ρ / (1 - ρ))
  have hZ_lo (N : ℕ) : (groundStateWordCount T ψ N : ℝ) / (Fintype.card ι : ℝ) *
      Real.exp (-(t * D)) ≤ sftPartitionSum T (t • ψ) N := by
    obtain ⟨b, z, W, hzb, hWcard, hW⟩ := exists_groundState_slice hne N
    have hL : (W.card : ℝ) * Real.exp (-(t * D)) ≤
        (sftTransferOp T (t • ψ))^[N] (fun _ ↦ 1) z := by
      rw [sftTransferOp_iterate_eq_sum_prefixes]
      refine (show (W.card : ℝ) * Real.exp (-(t * D)) = ∑ _w ∈ W, Real.exp (-(t * D)) by
        simp).trans_le ((Finset.sum_le_sum fun w hw ↦ ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ W) fun _ _ _ ↦ by
            split_ifs
            · exact mul_nonneg (Real.exp_pos _).le zero_le_one
            · exact le_rfl))
      obtain ⟨x, hx0, hxw, hxN⟩ := hW w hw
      have hpre : IsOneSidedPrefix T N z w := ⟨fun k hk ↦ by
          rw [← hxw ⟨k, by omega⟩, ← hxw ⟨k + 1, hk⟩]; exact x.property k,
        fun hN ↦ by
          rw [hzb, ← hxw ⟨N - 1, by omega⟩, ← hxN]
          simpa [show N - 1 + 1 = N by omega] using x.property (N - 1)⟩
      rw [dite_eq_left hpre, mul_one, birkhoffSum_smul_apply]
      refine Real.exp_le_exp.mpr ?_
      have hdist := abs_birkhoffSum_sub_le hρ0 hρ1 hψ
        (fun j hj ↦ by rw [oneSidedPrefixCons_val_of_lt _ _ _ hj, hxw ⟨j, hj⟩] :
          OneSidedAgreesUpTo N (oneSidedPrefixCons w z hpre) x)
      rw [show birkhoffSum (oneSidedMarkovShift T) ψ N x = 0 from
          Finset.sum_eq_zero fun j _ ↦ hx0 j, sub_zero] at hdist
      have := mul_le_mul_of_nonneg_left (neg_le_of_abs_le hdist) ht; linarith
    refine (mul_le_mul_of_nonneg_right ((div_le_iff₀' hcard_pos).mpr hWcard)
      (Real.exp_pos _).le).trans (hL.trans ?_)
    rw [sftPartitionSum_def]
    exact le_csSup (bddAbove_sftTransferOp_iterate_one (fun y ↦
      (le_abs_self _).trans (abs_smul_le hM t y)) N) ⟨z, rfl⟩
  have hlim_lo : Tendsto (fun n : ℕ ↦ (Real.log (groundStateWordCount T ψ n) -
      Real.log (Fintype.card ι) - t * D) / (n : ℝ)) atTop (𝓝 (groundStateEntropy T ψ)) := by
    have hc : Tendsto (fun n : ℕ ↦ (-(Real.log (Fintype.card ι) + t * D)) / (n : ℝ))
        atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa [add_zero] using ((tendsto_log_groundStateWordCount_div hne).add hc).congr
      (fun n ↦ by ring)
  refine le_of_tendsto_of_tendsto hlim_lo (tendsto_log_sftPartitionSum_div (abs_smul_le hM t))
    (eventually_atTop.mpr ⟨1, fun n _ ↦ div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)⟩)
  have hc_pos : (0 : ℝ) < groundStateWordCount T ψ n :=
    Nat.cast_pos.mpr (one_le_groundStateWordCount hne n)
  have hlog := Real.log_le_log (mul_pos (div_pos hc_pos hcard_pos) (Real.exp_pos _)) (hZ_lo n)
  rw [Real.log_mul (div_pos hc_pos hcard_pos).ne' (Real.exp_pos _).ne',
    Real.log_div hc_pos.ne' hcard_pos.ne', Real.log_exp] at hlog
  linarith

/-- Compactness gap: for non-positive continuous `ψ` and block length `m ≥ 1`, there exist `p ≥ 1`
and `δ > 0` such that `birkhoffSum (oneSidedMarkovShift T) ψ (p * m) x ≤ -δ` whenever `x` starts
with a non-ground-state length-`m` word. -/
private lemma exists_nonGroundState_birkhoffSum_gap {ι : Type*} [Finite ι] {T : ι → ι → Prop}
    {ρ : ℝ} (hρ1 : ρ < 1) {ψ : OneSidedMarkovSpace T → ℝ} (hψ : IsOneSidedHolder ρ ψ)
    (hψ_le : ∀ x, ψ x ≤ 0) {m : ℕ} (hm1 : 1 ≤ m) :
    ∃ (p : ℕ) (δ : ℝ), 0 < p ∧ 0 < δ ∧
      ∀ x : OneSidedMarkovSpace T, ¬ IsGroundStateWord T ψ m (fun j : Fin m ↦ x.val j.val) →
        birkhoffSum (oneSidedMarkovShift T) ψ (p * m) x ≤ -δ := by
  classical
  let _ : TopologicalSpace ι := ⊥; have : DiscreteTopology ι := ⟨rfl⟩
  have hcont : Continuous ψ := hψ.continuous hρ1
  let K : Set (OneSidedMarkovSpace T) :=
    ⋃ w : {w : Fin m → ι // ¬ IsGroundStateWord T ψ m w}, oneSidedCylinder T w.val
  have hK_cpt : IsCompact K := (isClosed_iUnion_of_finite
    (s := fun w : {w : Fin m → ι // ¬ IsGroundStateWord T ψ m w} ↦ oneSidedCylinder T w.val)
    fun w ↦ (isClopen_oneSidedCylinder T w.val).isClosed).isCompact
  have hmemK (x : OneSidedMarkovSpace T) :
      x ∈ K ↔ ¬ IsGroundStateWord T ψ m (fun j : Fin m ↦ x.val j.val) := by
    simp only [K, Set.mem_iUnion, mem_oneSidedCylinder_iff]
    exact ⟨fun ⟨⟨w, hw⟩, hxw⟩ h ↦ hw (by convert h using 1; ext j; exact (hxw j).symm),
      fun h ↦ ⟨⟨fun j ↦ x.val j.val, h⟩, fun _ ↦ rfl⟩⟩
  have hcontS (L : ℕ) : Continuous (birkhoffSum (oneSidedMarkovShift T) ψ L) := by
    induction L with
    | zero =>
      rw [birkhoffSum_zero]; exact continuous_const
    | succ r ih =>
      rw [show birkhoffSum (oneSidedMarkovShift T) ψ (r + 1) =
          fun x ↦ birkhoffSum (oneSidedMarkovShift T) ψ r x +
            ψ ((oneSidedMarkovShift T)^[r] x) from
        funext fun x ↦ birkhoffSum_succ_apply _ ψ r x]
      exact ih.add (hcont.comp ((continuous_oneSidedMarkovShift T).iterate r))
  by_cases hKne : K.Nonempty
  · have hcov : K ⊆ ⋃ p : ℕ, {x | birkhoffSum (oneSidedMarkovShift T) ψ ((p + 1) * m) x < 0} :=
      fun x hx ↦ by
        have hnot : ¬ ∀ k : ℕ, ψ ((oneSidedMarkovShift T)^[k] x) = 0 :=
          fun hg ↦ (hmemK x).mp hx ⟨x, hg, fun _ ↦ rfl⟩
        push Not at hnot; obtain ⟨k, hk⟩ := hnot
        refine Set.mem_iUnion.mpr ⟨k, ?_⟩
        have hle : birkhoffSum (oneSidedMarkovShift T) ψ ((k + 1) * m) x ≤
            ψ ((oneSidedMarkovShift T)^[k] x) := by
          have hs := Finset.single_le_sum (f := fun j ↦ -ψ ((oneSidedMarkovShift T)^[j] x))
            (fun _ _ ↦ neg_nonneg.mpr (hψ_le _))
            (Finset.mem_range.mpr (by nlinarith : k < (k + 1) * m))
          rw [Finset.sum_neg_distrib] at hs; change -(birkhoffSum _ ψ _ x) ≥ _ at hs; linarith
        exact hle.trans_lt (lt_of_le_of_ne (hψ_le _) hk)
    obtain ⟨F, hFcov⟩ := hK_cpt.elim_finite_subcover _
      (fun p ↦ isOpen_Iio.preimage (hcontS ((p + 1) * m))) hcov
    let p := F.sup id + 1
    have hK_neg : ∀ x ∈ K, birkhoffSum (oneSidedMarkovShift T) ψ (p * m) x < 0 := fun x hx ↦ by
      obtain ⟨r, hrF, hxr⟩ := Set.mem_iUnion₂.mp (hFcov hx)
      have hrm : (r + 1) * m ≤ p * m :=
        Nat.mul_le_mul_right m (Nat.succ_le_succ (Finset.le_sup (f := id) hrF))
      rw [show p * m = (r + 1) * m + (p * m - (r + 1) * m) by omega, birkhoffSum_add_right_apply]
      exact (add_le_of_nonpos_right (Finset.sum_nonpos fun _ _ ↦ hψ_le _)).trans_lt hxr
    obtain ⟨xm, hxm, hmax⟩ := hK_cpt.exists_isMaxOn hKne (hcontS (p * m)).continuousOn
    exact ⟨p, -birkhoffSum (oneSidedMarkovShift T) ψ (p * m) xm, Nat.succ_pos _,
      neg_pos.mpr (hK_neg xm hxm), fun x hx ↦ by
        have : birkhoffSum (oneSidedMarkovShift T) ψ (p * m) x ≤
            birkhoffSum (oneSidedMarkovShift T) ψ (p * m) xm := hmax ((hmemK x).mpr hx)
        linarith⟩
  · exact ⟨1, 1, one_pos, one_pos, fun x hx ↦ absurd ⟨x, (hmemK x).mpr hx⟩ hKne⟩

/-- Residue-class Birkhoff-sum penalty for length-`m` blocks failing `IsGroundStateWord`. -/
private lemma birkhoffSum_le_of_nonGroundState_blocks {ι : Type*} {T : ι → ι → Prop}
    {ψ : OneSidedMarkovSpace T → ℝ} (hψ_le : ∀ x, ψ x ≤ 0) {m k p : ℕ} {δ : ℝ}
    (hm : 0 < m) (hp_pos : 0 < p) (hδ_pos : 0 < δ)
    (hK_le : ∀ x : OneSidedMarkovSpace T,
      ¬ IsGroundStateWord T ψ m (fun j : Fin m ↦ x.val j.val) →
        birkhoffSum (oneSidedMarkovShift T) ψ (p * m) x ≤ -δ)
    (x : OneSidedMarkovSpace T) (f : Fin k → Fin m → ι)
    (hw : IsOneSidedPrefix T (k * m) x (finBlockEquiv k m hm f)) (bad : Finset (Fin k))
    (hbad : ∀ j ∈ bad, ¬ IsGroundStateWord T ψ m (f j)) :
    birkhoffSum (oneSidedMarkovShift T) ψ (k * m)
        (oneSidedPrefixCons (finBlockEquiv k m hm f) x hw) ≤
      δ - (bad.card : ℝ) * (δ / (p : ℝ)) := by
  classical
  let y := oneSidedPrefixCons (finBlockEquiv k m hm f) x hw
  let bad0 := bad.filter fun j : Fin k ↦ j.val + p ≤ k
  have hbad_card : bad.card ≤ bad0.card + p := by
    have htail : (bad.filter fun j : Fin k ↦ ¬ (j.val + p ≤ k)).card ≤ p := by
      have hsub : (bad.filter fun j : Fin k ↦ ¬ (j.val + p ≤ k)).image
          (fun j ↦ k - 1 - j.val) ⊆ Finset.range p := fun s hs ↦ by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hs
        have := (Finset.mem_filter.mp hj).2; exact Finset.mem_range.mpr (by omega)
      have hinj : Set.InjOn (fun j : Fin k ↦ k - 1 - j.val)
          (bad.filter fun j : Fin k ↦ ¬ (j.val + p ≤ k)) := fun a _ b _ hab ↦ by
        dsimp only at hab; have := a.isLt; have := b.isLt; ext; omega
      exact (Finset.card_image_of_injOn hinj).symm.trans_le
        ((Finset.card_le_card hsub).trans (by simp))
    have hpart : bad0.card + (bad.filter fun j : Fin k ↦ ¬ (j.val + p ≤ k)).card = bad.card :=
      Finset.card_filter_add_card_filter_not (fun j : Fin k ↦ j.val + p ≤ k)
    omega
  have hres (r : Fin p) : birkhoffSum (oneSidedMarkovShift T) ψ (k * m) y ≤
      -((bad0.filter fun j : Fin k ↦ j.val % p = r.val).card : ℝ) * δ := by
    let Br := bad0.filter fun j : Fin k ↦ j.val % p = r.val
    let I (j : Fin k) : Finset ℕ := Finset.Ico (j.val * m) ((j.val + p) * m)
    have hdisj : Set.PairwiseDisjoint (Br : Set (Fin k)) I := fun a ha b hb hab ↦ by
      have ha' : a.val % p = r.val := (Finset.mem_filter.mp ha).2
      have hb' : b.val % p = r.val := (Finset.mem_filter.mp hb).2
      have hda := Nat.div_add_mod a.val p; have hdb := Nat.div_add_mod b.val p
      refine Finset.disjoint_left.mpr fun s hsa hsb ↦ ?_
      simp only [I, Finset.mem_Ico] at hsa hsb
      have hne : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
      rcases lt_or_gt_of_ne (show a.val / p ≠ b.val / p from fun h ↦
        hne (by rw [← hda, ← hdb, h, ha', hb'])) with h | h <;> nlinarith
    have hsub : Br.biUnion I ⊆ Finset.range (k * m) := fun s hs ↦ by
      obtain ⟨j, hj, hsj⟩ := Finset.mem_biUnion.mp hs
      have := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
      simp only [I, Finset.mem_Ico] at hsj; exact Finset.mem_range.mpr (by nlinarith)
    have hstep1 : birkhoffSum (oneSidedMarkovShift T) ψ (k * m) y ≤
        ∑ i ∈ Br.biUnion I, ψ ((oneSidedMarkovShift T)^[i] y) :=
      Finset.sum_le_sum_of_subset_of_nonpos hsub (fun _ _ _ ↦ hψ_le _)
    rw [Finset.sum_biUnion hdisj] at hstep1
    refine hstep1.trans
      ((Finset.sum_le_sum (g := fun _ ↦ -δ) fun j hj ↦ ?_).trans_eq (by simp [Br]))
    have hblk : ∑ i ∈ I j, ψ ((oneSidedMarkovShift T)^[i] y) =
        birkhoffSum (oneSidedMarkovShift T) ψ (p * m) ((oneSidedMarkovShift T)^[j.val * m] y) :=
      Finset.sum_bij (fun i _ ↦ i - j.val * m)
        (fun i hi ↦ Finset.mem_range.mpr (by
          simp only [I, Finset.mem_Ico] at hi; rw [add_mul] at hi; omega))
        (fun a ha b hb hab ↦ by simp only [I, Finset.mem_Ico] at ha hb; omega)
        (fun s hs ↦ ⟨j.val * m + s, Finset.mem_Ico.mpr
          ⟨by omega, by rw [Finset.mem_range] at hs; nlinarith⟩, by omega⟩)
        (fun i hi ↦ by
          simp only [I, Finset.mem_Ico] at hi
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel hi.1])
    rw [hblk]; refine hK_le _ fun hg ↦ ?_
    have hnb := hbad j (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1
    refine hnb (by
      convert hg using 1; ext s; rw [oneSidedMarkovShift_iterate_val_apply,
        oneSidedPrefixCons_val_of_lt _ _ _ (by have := j.isLt; have := s.isLt; nlinarith)]
      dsimp [finBlockEquiv]; congr 1
      · exact Fin.ext (by dsimp; rw [Nat.add_comm s.val (j.val * m), mul_comm j.val m,
          Nat.mul_add_div hm, Nat.div_eq_of_lt s.isLt, add_zero])
      · exact Fin.ext (by dsimp; rw [Nat.add_comm s.val (j.val * m), mul_comm j.val m,
          Nat.mul_add_mod, Nat.mod_eq_of_lt s.isLt]))
  have hsum_r := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) ↦ hres r
  have hcsum : ∑ r : Fin p, (bad0.filter fun j : Fin k ↦ j.val % p = r.val).card = bad0.card := by
    rw [← Finset.card_biUnion (fun a _ b _ hab ↦ Finset.disjoint_filter.mpr
      fun _ _ ha hb ↦ hab (Fin.ext (ha.symm.trans hb)))]
    congr 1; ext j; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
    exact ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ ⟨⟨j.val % p, Nat.mod_lt _ hp_pos⟩, h, rfl⟩⟩
  have hrhs_eq :
      (∑ r : Fin p, -((bad0.filter fun j : Fin k ↦ j.val % p = r.val).card : ℝ) * δ) =
      -(bad0.card : ℝ) * δ := by
    rw [← Finset.sum_mul, Finset.sum_neg_distrib, ← Nat.cast_sum, hcsum]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hrhs_eq] at hsum_r
  have hcast : (bad.card : ℝ) ≤ (bad0.card : ℝ) + (p : ℝ) := by exact_mod_cast hbad_card
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pos
  exact le_of_mul_le_mul_left (by field_simp [hp0.ne']; nlinarith) hp0

/-- Block-product partition-sum upper bound from a non-ground-state Birkhoff-sum gap. -/
private lemma sftPartitionSum_le_of_nonGroundState_gap {ι : Type*} [Fintype ι] {T : ι → ι → Prop}
    [Nonempty (OneSidedMarkovSpace T)] {ψ : OneSidedMarkovSpace T → ℝ} (hψ_le : ∀ x, ψ x ≤ 0)
    {m k p : ℕ} {δ t : ℝ} (hm : 0 < m) (hp_pos : 0 < p) (hδ_pos : 0 < δ) (ht : 0 ≤ t)
    (hK_le : ∀ x : OneSidedMarkovSpace T,
      ¬ IsGroundStateWord T ψ m (fun j : Fin m ↦ x.val j.val) →
        birkhoffSum (oneSidedMarkovShift T) ψ (p * m) x ≤ -δ) :
    sftPartitionSum T (t • ψ) (k * m) ≤ Real.exp (t * δ) *
      ((groundStateWordCount T ψ m : ℝ) +
        (Fintype.card ι : ℝ) ^ m * Real.exp (-(t * (δ / (p : ℝ))))) ^ k := by
  classical
  rw [sftPartitionSum_def]; refine csSup_le (Set.range_nonempty _) fun _ ⟨x, hx⟩ ↦ ?_
  rw [← hx]; dsimp only; rw [sftTransferOp_iterate_eq_sum_prefixes]
  let e := finBlockEquiv (A := ι) k m hm
  let g : (Fin m → ι) → ℝ := fun v ↦
    if IsGroundStateWord T ψ m v then 1 else Real.exp (-(t * (δ / (p : ℝ))))
  have hstep : (∑ w : Fin (k * m) → ι, if hw : IsOneSidedPrefix T (k * m) x w then
        Real.exp (birkhoffSum (oneSidedMarkovShift T) (t • ψ) (k * m)
          (oneSidedPrefixCons w x hw)) * 1 else 0) ≤
      Real.exp (t * δ) * ∑ f : Fin k → Fin m → ι, ∏ j : Fin k, g (f j) := by
    rw [← Equiv.sum_comp e, Finset.mul_sum]; refine Finset.sum_le_sum fun f _ ↦ ?_
    split_ifs with hw
    · rw [mul_one, birkhoffSum_smul_apply]
      let bad : Finset (Fin k) := Finset.univ.filter fun j ↦ ¬ IsGroundStateWord T ψ m (f j)
      have hprod : ∏ j : Fin k, g (f j) =
          Real.exp (-((bad.card : ℝ) * (t * (δ / (p : ℝ))))) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
          (fun j ↦ IsGroundStateWord T ψ m (f j)),
          Finset.prod_eq_one (fun j hj ↦ ite_eq_left (Finset.mem_filter.mp hj).2),
          one_mul, Finset.prod_congr rfl (fun j hj ↦ ite_eq_right (Finset.mem_filter.mp hj).2),
          Finset.prod_const, ← Real.exp_natCast_mul]
        congr 1; ring
      rw [hprod, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hS_div := birkhoffSum_le_of_nonGroundState_blocks hψ_le hm hp_pos hδ_pos hK_le x f hw
        bad fun j hj ↦ (Finset.mem_filter.mp hj).2
      have := mul_le_mul_of_nonneg_left hS_div ht; linarith
    · exact mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ ↦ by
        dsimp [g]; split_ifs <;> positivity)
  refine hstep.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  rw [← Fintype.prod_sum (fun (_ : Fin k) (v : Fin m → ι) ↦ g v), Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  refine pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by dsimp [g]; split_ifs <;> positivity)
    ?_ k
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (IsGroundStateWord T ψ m),
    Finset.sum_congr rfl (fun v hv ↦ ite_eq_left (Finset.mem_filter.mp hv).2),
    Finset.sum_congr rfl (fun v hv ↦ ite_eq_right (Finset.mem_filter.mp hv).2),
    Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_const, nsmul_eq_mul,
    show (Finset.univ.filter (IsGroundStateWord T ψ m)).card = groundStateWordCount T ψ m by
      rw [groundStateWordCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]]
  refine add_le_add_right (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) _
  exact_mod_cast ((Finset.card_filter_le _ _).trans_eq
    (by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]))

/-- **Zero-Temperature Pressure Limit**: for any non-positive $\rho$-Hölder potential `ψ` (`ψ ≤ 0`)
with nonempty ground-state subshift `Z_0`, `P(t • ψ) → h_top(Z_0)` as `t → ∞`. -/
theorem tendsto_sftTopologicalPressure_calibrated_atTop {ι : Type*} [Fintype ι]
    {T : ι → ι → Prop} [Nonempty (OneSidedMarkovSpace T)] {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) {ψ : OneSidedMarkovSpace T → ℝ} (hψ : IsOneSidedHolder ρ ψ)
    (hψ_le : ∀ x, ψ x ≤ 0) (hne : (groundStateSet T ψ).Nonempty) :
    Tendsto (fun t : ℝ ↦ sftTopologicalPressure T (t • ψ)) atTop
      (𝓝 (groundStateEntropy T ψ)) := by
  classical
  have hM : ∀ y, |ψ y| ≤ oneSidedSupNorm ψ := abs_apply_le_oneSidedSupNorm hψ
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((tendsto_log_groundStateWordCount_div hne).eventually
    (gt_mem_nhds (by linarith : groundStateEntropy T ψ < groundStateEntropy T ψ + ε / 2)))
  let m := max N₀ 1; have hm1 : 1 ≤ m := le_max_right _ _
  have hmε : Real.log (groundStateWordCount T ψ m) / (m : ℝ) < groundStateEntropy T ψ + ε / 2 :=
    hN₀ m (le_max_left _ _)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  obtain ⟨p, δ, hp_pos, hδ_pos, hK_le⟩ :=
    exists_nonGroundState_birkhoffSum_gap hρ1 hψ hψ_le hm1
  have hP_hi (t : ℝ) (ht : 0 ≤ t) : sftTopologicalPressure T (t • ψ) ≤
      Real.log ((groundStateWordCount T ψ m : ℝ) +
        (Fintype.card ι : ℝ) ^ m * Real.exp (-(t * (δ / (p : ℝ))))) / (m : ℝ) := by
    have hmul_top : Tendsto (fun k : ℕ ↦ k * m) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by nlinarith⟩
    let B : ℝ := (groundStateWordCount T ψ m : ℝ) +
      (Fintype.card ι : ℝ) ^ m * Real.exp (-(t * (δ / (p : ℝ))))
    have hB_pos : 0 < B := by
      have : (1 : ℝ) ≤ groundStateWordCount T ψ m :=
        Nat.one_le_cast.mpr (one_le_groundStateWordCount hne m)
      dsimp [B]; positivity
    refine le_of_tendsto_of_tendsto ((tendsto_log_sftPartitionSum_div (abs_smul_le hM t)).comp
      hmul_top) (by simpa [zero_add] using (tendsto_const_nhds (x := t * δ).div_atTop
        (tendsto_natCast_atTop_atTop.comp hmul_top)).add (tendsto_const_nhds (x := Real.log B / m)))
      (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
    have hZ_hi := sftPartitionSum_le_of_nonGroundState_gap hψ_le (by omega : 0 < m) hp_pos hδ_pos
      ht hK_le (k := k)
    have hlog := Real.log_le_log (sftPartitionSum_pos (abs_smul_le hM t) (k * m)) hZ_hi
    rw [Real.log_mul (Real.exp_pos _).ne' (pow_pos hB_pos k).ne',
      Real.log_exp, Real.log_pow] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog (Nat.cast_nonneg (k * m))
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_mul] at hdiv
    have hrew : (t * δ + (k : ℝ) * Real.log B) / ((k : ℝ) * (m : ℝ)) =
        t * δ / ((k : ℝ) * (m : ℝ)) + Real.log B / (m : ℝ) := by field_simp [hk0, hm_pos.ne']
    simp only [Function.comp_apply, Nat.cast_mul]; linarith
  have hrhs_tend : Tendsto (fun t : ℝ ↦ Real.log ((groundStateWordCount T ψ m : ℝ) +
      (Fintype.card ι : ℝ) ^ m * Real.exp (-(t * (δ / (p : ℝ))))) / (m : ℝ)) atTop
      (𝓝 (Real.log (groundStateWordCount T ψ m) / (m : ℝ))) := by
    have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-(t * (δ / (p : ℝ))))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_id.atTop_mul_const (div_pos hδ_pos (Nat.cast_pos.mpr hp_pos))))
    have harg : Tendsto (fun t : ℝ ↦ (groundStateWordCount T ψ m : ℝ) +
        (Fintype.card ι : ℝ) ^ m * Real.exp (-(t * (δ / (p : ℝ))))) atTop
        (𝓝 (groundStateWordCount T ψ m : ℝ)) := by
      simpa [mul_zero, add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.mul hexp0)
    exact ((Real.continuousAt_log (Nat.cast_pos.mpr
      (one_le_groundStateWordCount hne m)).ne').tendsto.comp harg).div_const _
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hrhs_tend.eventually (gt_mem_nhds
    (by linarith : Real.log (groundStateWordCount T ψ m) / (m : ℝ) < groundStateEntropy T ψ + ε)))
  refine ⟨max T₀ 0, fun t ht ↦ ?_⟩; rw [Real.dist_eq, abs_lt]
  have hlo := groundStateEntropy_le_sftTopologicalPressure_smul hρ0 hρ1 hψ hne
    ((le_max_right T₀ 0).trans ht)
  have hhi := (hP_hi t ((le_max_right T₀ 0).trans ht)).trans_lt
    (hT₀ t ((le_max_left T₀ 0).trans ht))
  exact ⟨by linarith, by linarith⟩

end GroundStateSubshift

/-! ### Exponential Pressure Gap and Cohomology Dichotomy (Primitive SFT) -/

section ExponentialGap

/-- Replacement block bridging `a → z₁[0..r] → b` in `m = M₀ + r + M₀` steps. -/
private def spliceBridgeBlock {ι : Type*} {T : ι → ι → Prop} {M₀ : ℕ} (r : ℕ)
    (walk : ι → ι → Fin (M₀ + 1) → ι) (z₁ : OneSidedMarkovSpace T) (a b : ι) (s : ℕ) : ι :=
  if h1 : s < M₀ then walk a (z₁.val 0) ⟨s, by omega⟩
  else if h2 : s < M₀ + r then z₁.val (s - M₀)
  else if h3 : s < M₀ + r + M₀ then walk (z₁.val r) b ⟨s - (M₀ + r), by omega⟩
  else b

private lemma spliceBridgeBlock_spec {ι : Type*} {T : ι → ι → Prop} {M₀ : ℕ} (r : ℕ)
    (hM₀_pos : 0 < M₀) (walk : ι → ι → Fin (M₀ + 1) → ι)
    (hwalk : ∀ a b, IsMarkovWord T (walk a b) ∧ walk a b 0 = a ∧ walk a b (Fin.last M₀) = b)
    (z₁ : OneSidedMarkovSpace T) :
    let blk := spliceBridgeBlock r walk z₁
    let m := M₀ + r + M₀
    (∀ a b, blk a b 0 = a) ∧ (∀ a b, blk a b m = b) ∧
    (∀ a b j, j ≤ r → blk a b (M₀ + j) = z₁.val j) ∧
    (∀ a b s, s < m → T (blk a b s) (blk a b (s + 1))) := by
  intro blk m
  have hzero (a b : ι) : blk a b 0 = a := by
    simp only [blk, spliceBridgeBlock, hM₀_pos, ↓reduceDIte]; exact (hwalk a (z₁.val 0)).2.1
  have hend (a b : ι) : blk a b m = b := by
    simp only [blk, spliceBridgeBlock, m, show ¬ (M₀ + r + M₀ < M₀) by omega,
      show ¬ (M₀ + r + M₀ < M₀ + r) by omega, lt_irrefl, ↓reduceDIte]
  have hmid (a b : ι) (j : ℕ) (hj : j ≤ r) : blk a b (M₀ + j) = z₁.val j := by
    by_cases hlt : j < r
    · simp only [blk, spliceBridgeBlock, show ¬ (M₀ + j < M₀) by omega,
        show M₀ + j < M₀ + r by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
    · have hjeq : j = r := by omega
      rw [hjeq]
      simp only [blk, spliceBridgeBlock, show ¬ (M₀ + r < M₀) by omega,
        show ¬ (M₀ + r < M₀ + r) by omega, show M₀ + r < M₀ + r + M₀ by omega, ↓reduceDIte,
        Nat.sub_self]
      exact (hwalk (z₁.val r) b).2.1
  refine ⟨hzero, hend, hmid, fun a b s hs ↦ ?_⟩
  by_cases h1 : s + 1 < M₀
  · simp only [blk, spliceBridgeBlock, show s < M₀ by omega, h1, ↓reduceDIte]
    exact (hwalk a (z₁.val 0)).1 ⟨s, by omega⟩
  · by_cases h1e : s + 1 = M₀
    · have h1s : s < M₀ := by omega
      have hstep := (hwalk a (z₁.val 0)).1 ⟨s, h1s⟩
      have hlast : (⟨s, h1s⟩ : Fin M₀).succ = Fin.last M₀ := Fin.ext (by simp; omega)
      rw [hlast, (hwalk a (z₁.val 0)).2.2] at hstep
      have hbl : blk a b s = walk a (z₁.val 0) ⟨s, by omega⟩ := by
        simp only [blk, spliceBridgeBlock, h1s, ↓reduceDIte]
      have hbr : blk a b (s + 1) = z₁.val 0 := by
        rw [h1e]; simpa using hmid a b 0 (Nat.zero_le r)
      rw [hbl, hbr]; exact hstep
    · by_cases h2 : s + 1 < M₀ + r
      · simp only [blk, spliceBridgeBlock, show ¬ (s < M₀) by omega, show s < M₀ + r by omega,
          show ¬ (s + 1 < M₀) by omega, h2, ↓reduceDIte]
        rw [show s + 1 - M₀ = s - M₀ + 1 by omega]; exact z₁.property (s - M₀)
      · by_cases h2e : s + 1 = M₀ + r
        · have hsm : s - M₀ = r - 1 := by omega
          have hbl : blk a b s = z₁.val (r - 1) := by
            simp only [blk, spliceBridgeBlock, show ¬ (s < M₀) by omega,
              show s < M₀ + r by omega, ↓reduceDIte, hsm]
          have hbr : blk a b (s + 1) = z₁.val r := by rw [h2e]; exact hmid a b r le_rfl
          rw [hbl, hbr, show r = r - 1 + 1 by omega]; exact z₁.property (r - 1)
        · by_cases h3 : s + 1 < m
          · simp only [blk, spliceBridgeBlock, show ¬ (s < M₀) by omega,
              show ¬ (s < M₀ + r) by omega, show s < M₀ + r + M₀ by omega,
              show ¬ (s + 1 < M₀) by omega, show ¬ (s + 1 < M₀ + r) by omega,
              show s + 1 < M₀ + r + M₀ by omega, ↓reduceDIte]
            have hst := (hwalk (z₁.val r) b).1 ⟨s - (M₀ + r), by omega⟩
            have harg : (⟨s - (M₀ + r), by omega⟩ : Fin M₀).succ =
                ⟨s + 1 - (M₀ + r), by omega⟩ := Fin.ext (by simp; omega)
            rw [harg] at hst; exact hst
          · have h3e : s + 1 = m := by omega
            have hbl : blk a b s = walk (z₁.val r) b ⟨M₀ - 1, by omega⟩ := by
              simp only [blk, spliceBridgeBlock, show ¬ (s < M₀) by omega,
                show ¬ (s < M₀ + r) by omega, show s < M₀ + r + M₀ by omega, ↓reduceDIte]
              congr 1; exact Fin.ext (by dsimp [m] at h3e; dsimp; omega)
            have hbr : blk a b (s + 1) = b := by rw [h3e]; exact hend a b
            rw [hbl, hbr]
            have hst := (hwalk (z₁.val r) b).1 ⟨M₀ - 1, by omega⟩
            have hlast : (⟨M₀ - 1, by omega⟩ : Fin M₀).succ = Fin.last M₀ :=
              Fin.ext (by simp; omega)
            rw [hlast, (hwalk (z₁.val r) b).2.2] at hst; exact hst

/-- Replacement block for index `q : Fin k` using endpoints from `u` and terminal symbol `b`. -/
private def spliceBlk {ι : Type*} {k m : ℕ} (hm : 0 < m) (blk : ι → ι → ℕ → ι) (b : ι)
    (u : Fin (k * m) → ι) (q : Fin k) (s : ℕ) : ι :=
  blk (u ⟨q.val * m, Nat.mul_lt_mul_of_pos_right q.isLt hm⟩)
    (if hq : q.val + 1 < k then u ⟨(q.val + 1) * m, Nat.mul_lt_mul_of_pos_right hq hm⟩ else b) s

/-- Splice replacement blocks `blk` into the length-`m` blocks indexed by `I ⊆ Fin k`. -/
private def spliceWord {ι : Type*} {k m : ℕ} (hm : 0 < m) (blk : ι → ι → ℕ → ι) (b : ι)
    (u : Fin (k * m) → ι) (I : Finset (Fin k)) (i : Fin (k * m)) : ι :=
  let q : Fin k := ⟨i.val / m, Nat.div_lt_of_lt_mul (mul_comm k m ▸ i.isLt)⟩
  if q ∈ I then spliceBlk hm blk b u q (i.val % m) else u i

private lemma spliceWord_eq_of_div {ι : Type*} {k m : ℕ} (hm : 0 < m) (blk : ι → ι → ℕ → ι) (b : ι)
    (u : Fin (k * m) →
        ι) (I : Finset (Fin k)) (i : Fin (k * m)) (q : Fin k) (hq : i.val / m = q.val) :
    spliceWord hm blk b u I i = if q ∈ I then spliceBlk hm blk b u q (i.val % m) else u i := by
  dsimp only [spliceWord]
  have hfin : (⟨i.val / m, Nat.div_lt_of_lt_mul (mul_comm k m ▸ i.isLt)⟩ : Fin k) = q := Fin.ext hq
  rw [hfin]

private lemma spliceWord_isOneSidedPrefix {ι : Type*} {T : ι → ι → Prop} {k m : ℕ} (hk : 1 ≤ k)
    (hm : 0 < m) {blk : ι → ι → ℕ → ι} (hblk0 : ∀ a c, blk a c 0 = a)
    (hblkm : ∀ a c, blk a c m = c) (hblks : ∀ a c s, s < m → T (blk a c s) (blk a c (s + 1)))
    {b : ι} {zb : OneSidedMarkovSpace T} (hzb : zb.val 0 = b) {u : Fin (k * m) → ι}
    {xu : OneSidedMarkovSpace T} (hxuw : ∀ j : Fin (k * m), xu.val j.val = u j)
    (hxub : xu.val (k * m) = b) (I : Finset (Fin k)) :
    IsOneSidedPrefix T (k * m) zb (spliceWord hm blk b u I) := by
  have hmul_lt (j : ℕ) (hj : j < k) : j * m < k * m := Nat.mul_lt_mul_of_pos_right hj hm
  have hstart (q : Fin k) :
      spliceWord hm blk b u I ⟨q.val * m, hmul_lt q.val q.isLt⟩ =
          u ⟨q.val * m, hmul_lt q.val q.isLt⟩ := by
    rw [spliceWord_eq_of_div hm blk b u I _ q (Nat.mul_div_cancel q.val hm)]
    split_ifs
    · simp only [spliceBlk, Nat.mul_mod_left, hblk0]
    · rfl
  rw [isOneSidedPrefix_iff]; refine ⟨fun t ht ↦ ?_, fun _ ↦ ?_⟩
  · let q : Fin k := ⟨t / m, Nat.div_lt_of_lt_mul (mul_comm k m ▸ (by omega : t < k * m))⟩
    let s := t % m
    have hts : t = q.val * m + s := (Nat.div_add_mod' t m).symm
    by_cases hs : s + 1 < m
    · have hd1 : (t + 1) / m = q.val := by
        rw [hts, add_assoc, mul_comm q.val m, Nat.mul_add_div hm, Nat.div_eq_of_lt hs, add_zero]
      have hm1 : (t + 1) % m = s + 1 := by
        rw [hts, add_assoc, mul_comm q.val m, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
      rw [spliceWord_eq_of_div hm blk b u I ⟨t, by omega⟩ q rfl,
        spliceWord_eq_of_div hm blk b u I ⟨t + 1, ht⟩ q hd1]
      by_cases hqI : q ∈ I
      · simp only [hqI, ↓reduceIte, spliceBlk, hm1]; exact hblks _ _ s (Nat.mod_lt t hm)
      · simp only [hqI, ↓reduceIte]; rw [← hxuw ⟨t, by omega⟩, ← hxuw ⟨t +
          1, ht⟩]; exact xu.property t
    · have hse : s + 1 = m := by have := Nat.mod_lt t hm; omega
      have ht1 : t + 1 = (q.val + 1) * m := by rw [add_mul, one_mul]; omega
      have hqlt : q.val + 1 < k := by
        by_contra hge
        have : k * m ≤ (q.val + 1) * m := Nat.mul_le_mul_right m (not_lt.mp hge); omega
      have hnxt : spliceWord hm blk b u I ⟨t + 1, ht⟩ = u ⟨(q.val + 1) * m, hmul_lt _ hqlt⟩ := by
        convert hstart ⟨q.val + 1, hqlt⟩ using 2; exact Fin.ext ht1
      rw [hnxt, spliceWord_eq_of_div hm blk b u I ⟨t, by omega⟩ q rfl]
      by_cases hqI : q ∈ I
      · simp only [hqI, ↓reduceIte, spliceBlk, hqlt, ↓reduceDIte]
        have hst := hblks (u ⟨q.val * m, hmul_lt q.val q.isLt⟩)
          (u ⟨(q.val + 1) * m, hmul_lt _ hqlt⟩) s (Nat.mod_lt t hm)
        have hbr : blk (u ⟨q.val * m, hmul_lt q.val q.isLt⟩)
            (u ⟨(q.val + 1) * m, hmul_lt _ hqlt⟩) (s + 1) =
            u ⟨(q.val + 1) * m, hmul_lt _ hqlt⟩ := by rw [hse]; exact hblkm _ _
        rwa [hbr] at hst
      · simp only [hqI, ↓reduceIte]
        rw [← hxuw ⟨t, by omega⟩, ← hxuw ⟨(q.val + 1) * m, hmul_lt _ hqlt⟩]
        simpa [ht1] using xu.property t
  · let q : Fin k := ⟨k - 1, by omega⟩
    have hk1 : k * m - 1 = (k - 1) * m + (m - 1) := by
      cases k with | zero => omega | succ k' => simp [Nat.succ_mul]; omega
    have hqe : (k * m - 1) / m = q.val := by
      dsimp [q]; rw [hk1, mul_comm (k - 1) m, Nat.mul_add_div hm,
        Nat.div_eq_of_lt (by omega : m - 1 < m), add_zero]
    have hme : (k * m - 1) % m = m - 1 := by
      rw [hk1, mul_comm (k - 1) m, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
    rw [hzb, spliceWord_eq_of_div hm blk b u I ⟨k * m - 1, by omega⟩ q hqe]
    by_cases hqI : q ∈ I
    · simp only [hqI, ↓reduceIte, spliceBlk, show ¬ (q.val + 1 < k) by dsimp [q]; omega,
        ↓reduceDIte, hme]
      have hst := hblks (u ⟨q.val * m, hmul_lt q.val q.isLt⟩) b (m - 1) (by omega)
      have hbr : blk (u ⟨q.val * m, hmul_lt q.val q.isLt⟩) b (m - 1 + 1) = b := by
        rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]; exact hblkm _ _
      rwa [hbr] at hst
    · simp only [hqI, ↓reduceIte]
      rw [← hxuw ⟨k * m - 1, by omega⟩, ← hxub]
      simpa [Nat.sub_add_cancel (Nat.mul_pos (by omega : 0 < k) hm)] using xu.property (k * m - 1)

/-- Unique recovery of the spliced block subset `I` from the spliced word `spliceWord`. -/
private lemma mem_iff_spliceWord_match {ι : Type*} {T : ι → ι → Prop} {ρ : ℝ}
    {ψ : OneSidedMarkovSpace T → ℝ} (hψ : IsOneSidedHolder ρ ψ) {z₁ : OneSidedMarkovSpace T}
    (hz₁ : ψ z₁ < 0) {M₀ r k : ℕ} (hM₀ : 0 < M₀) (hm : 0 < M₀ + r + M₀)
    (hCr : oneSidedHolderSeminorm ρ ψ * ρ ^ (r + 1) < -ψ z₁) {blk : ι → ι → ℕ → ι}
    (hblkm : ∀ a c j, j ≤ r → blk a c (M₀ + j) = z₁.val j) (b : ι) {u : Fin (k * (M₀ + r + M₀)) → ι}
    {xu : OneSidedMarkovSpace T} (hxu_gs : xu ∈ groundStateSet T ψ)
    (hxuw : ∀ j : Fin (k * (M₀ + r + M₀)), xu.val j.val = u j) (I : Finset (Fin k)) (q : Fin k) :
    q ∈ I ↔ ∀ j : ℕ, (hj : j ≤ r) →
      spliceWord hm blk b u I ⟨q.val * (M₀ + r + M₀) + M₀ + j, by
        have h1 : (q.val + 1) * (M₀ + r + M₀) ≤ k * (M₀ + r + M₀) := Nat.mul_le_mul_right _ q.isLt
        rw [add_mul, one_mul] at h1; omega⟩ = z₁.val j := by
  let m := M₀ + r + M₀
  have hlt (j : ℕ) (hj : j ≤ r) : q.val * m + M₀ + j < k * m := by
    have h1 : (q.val + 1) * m ≤ k * m := Nat.mul_le_mul_right m q.isLt
    rw [add_mul, one_mul] at h1; omega
  have hdiv (j : ℕ) (hj : j ≤ r) : (q.val * m + M₀ + j) / m = q.val := by
    rw [add_assoc, mul_comm q.val m, Nat.mul_add_div hm, Nat.div_eq_of_lt (by omega), add_zero]
  have hmod (j : ℕ) (hj : j ≤ r) : (q.val * m + M₀ + j) % m = M₀ + j := by
    rw [add_assoc, mul_comm q.val m, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  constructor
  · intro hqI j hj
    rw [spliceWord_eq_of_div hm blk b u I _ q (hdiv j hj)]
    simp only [hqI, ↓reduceIte, spliceBlk]
    rw [show (q.val * (M₀ + r + M₀) + M₀ + j) % (M₀ + r + M₀) = M₀ + j from hmod j hj]
    exact hblkm _ _ j hj
  · intro hmatch; by_contra hqI
    have hagree : OneSidedAgreesUpTo (r + 1)
        ((oneSidedMarkovShift T)^[q.val * m + M₀] xu) z₁ := fun j hj ↦ by
      have hj' : j ≤ r := by omega
      have hm' := hmatch j hj'
      rw [spliceWord_eq_of_div hm blk b u I _ q (hdiv j hj')] at hm'
      simp only [hqI, ↓reduceIte] at hm'
      rw [oneSidedMarkovShift_iterate_val_apply, add_comm j (q.val * m + M₀),
        hxuw ⟨q.val * m + M₀ + j, hlt j hj'⟩]; exact hm'
    have hdiff := abs_sub_le_oneSidedHolderSeminorm_mul_pow hψ hagree
    have h0 : ψ ((oneSidedMarkovShift T)^[q.val * m + M₀] xu) = 0 := hxu_gs (q.val * m + M₀)
    rw [h0, zero_sub, abs_neg, abs_of_neg hz₁] at hdiff; linarith

/-- Birkhoff-sum lower bound for a spliced prefix word with `I.card` replaced blocks. -/
private lemma spliceWord_birkhoffSum_ge {ι : Type*} {T : ι → ι → Prop} {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) {ψ : OneSidedMarkovSpace T → ℝ} (hψ : IsOneSidedHolder ρ ψ) {k m : ℕ}
    (hm : 0 < m) {blk : ι → ι → ℕ → ι} {b : ι} {zb : OneSidedMarkovSpace T}
    {u : Fin (k * m) → ι} {xu : OneSidedMarkovSpace T} (hxu_gs : xu ∈ groundStateSet T ψ)
    (hxuw : ∀ j : Fin (k * m), xu.val j.val = u j) (I : Finset (Fin k))
    (hpre : IsOneSidedPrefix T (k * m) zb (spliceWord hm blk b u I)) :
    let D := oneSidedHolderSeminorm ρ ψ * (ρ / (1 - ρ))
    let K := (m : ℝ) * oneSidedSupNorm ψ + D
    (-D) - (I.card : ℝ) * K ≤
      birkhoffSum (oneSidedMarkovShift T) ψ (k * m)
        (oneSidedPrefixCons (spliceWord hm blk b u I) zb hpre) := by
  classical
  intro D K
  let M := oneSidedSupNorm ψ; let C := oneSidedHolderSeminorm ρ ψ
  have hM : ∀ y, |ψ y| ≤ M := abs_apply_le_oneSidedSupNorm hψ
  have hM_nn : 0 ≤ M := oneSidedSupNorm_nonneg ψ
  have hC_nn : 0 ≤ C := oneSidedHolderSeminorm_nonneg hρ0 ψ
  have hD_nn : 0 ≤ D := mul_nonneg hC_nn (div_nonneg hρ0.le (sub_pos.mpr hρ1).le)
  let y := oneSidedPrefixCons (spliceWord hm blk b u I) zb hpre
  let badIdx : Finset ℕ := (Finset.range (k * m)).filter fun j ↦
    ∃ h : j / m < k, (⟨j / m, h⟩ : Fin k) ∈ I
  let goodIdx : Finset ℕ := (Finset.range (k * m)).filter fun j ↦
    ¬ (∃ h : j / m < k, (⟨j / m, h⟩ : Fin k) ∈ I)
  have hsplit : birkhoffSum (oneSidedMarkovShift T) ψ (k * m) y =
      (∑ j ∈ badIdx, ψ ((oneSidedMarkovShift T)^[j] y)) +
      (∑ j ∈ goodIdx, ψ ((oneSidedMarkovShift T)^[j] y)) := by
    rw [birkhoffSum, Finset.sum_filter_add_sum_filter_not]
  have hbad_card : badIdx.card ≤ I.card * m := by
    let f : Fin k × Fin m → ℕ := fun p ↦ p.1.val * m + p.2.val
    have hsub : badIdx ⊆ (I ×ˢ (Finset.univ : Finset (Fin m))).image f := fun j hj ↦ by
      rw [Finset.mem_filter, Finset.mem_range] at hj
      obtain ⟨hjm, hqI⟩ := hj.2
      exact Finset.mem_image.mpr ⟨(⟨j / m, hjm⟩, ⟨j % m, Nat.mod_lt j hm⟩),
        Finset.mem_product.mpr ⟨hqI, Finset.mem_univ _⟩, Nat.div_add_mod' j m⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  have hbad_sum : -((I.card : ℝ) * ((m : ℝ) * M)) ≤
      ∑ j ∈ badIdx, ψ ((oneSidedMarkovShift T)^[j] y) := by
    have h1 : ∑ j ∈ badIdx, (-M) ≤ ∑ j ∈ badIdx, ψ ((oneSidedMarkovShift T)^[j] y) :=
      Finset.sum_le_sum fun j _ ↦ by linarith [(abs_le.mp (hM ((oneSidedMarkovShift T)^[j] y))).1]
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : (badIdx.card : ℝ) ≤ (I.card : ℝ) * (m : ℝ) := by exact_mod_cast hbad_card
    nlinarith
  let stops : Finset ℕ := insert k (I.image Fin.val)
  have hstops_card : stops.card ≤ I.card + 1 :=
    (Finset.card_insert_le _ _).trans (by grw [Finset.card_image_le])
  have hnxt_mem (j : ℕ) (hj : j ∈ goodIdx) :
      let S := stops.filter fun p ↦ j < p * m
      ∃ (hS : S.Nonempty), S.min' hS ∈ stops ∧ j < S.min' hS * m ∧
        ∀ r' : ℕ, j ≤ r' → r' < S.min' hS * m → y.val r' = xu.val r' := by
    have hjlt : j < k * m := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    let S := stops.filter fun p ↦ j < p * m
    have hSne : S.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hjlt⟩⟩
    refine ⟨hSne, (Finset.mem_filter.mp (Finset.min'_mem S hSne)).1,
      (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2, fun r' hjr hr' ↦ ?_⟩
    have hple : S.min' hSne ≤ k := Finset.min'_le S k
      (Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hjlt⟩)
    have hrlt : r' < k * m := hr'.trans_le (Nat.mul_le_mul_right m hple)
    have hqlt : r' / m < k := Nat.div_lt_of_lt_mul (mul_comm k m ▸ hrlt)
    have hnqI : (⟨r' / m, hqlt⟩ : Fin k) ∉ I := by
      intro hqI
      have hmem : r' / m ∈ stops :=
        Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨r' / m, hqlt⟩, hqI, rfl⟩)
      have hle_j : r' / m * m ≤ j → False := fun hle ↦ by
        have hjq : j / m = r' / m := by
          have : j / m ≤ r' / m := Nat.div_le_div_right hjr
          have : r' / m ≤ j / m := (Nat.le_div_iff_mul_le hm).mpr hle; omega
        exact (Finset.mem_filter.mp hj).2 ⟨by omega, by convert hqI using 1; exact Fin.ext hjq⟩
      have hj_lt : j < (r' / m) * m := by by_contra h; exact hle_j (by omega)
      have hmin : S.min' hSne ≤ r' / m :=
        Finset.min'_le S (r' / m) (Finset.mem_filter.mpr ⟨hmem, hj_lt⟩)
      have hle1 : S.min' hSne * m ≤ (r' / m) * m := Nat.mul_le_mul_right m hmin
      have hle2 : (r' / m) * m ≤ r' := Nat.div_mul_le_self r' m
      exact absurd hr' (not_lt.mpr (hle1.trans hle2))
    dsimp only [y]; rw [oneSidedPrefixCons_val_of_lt _ _ _ hrlt]
    dsimp only [spliceWord]; simp only [hnqI, ↓reduceIte]; exact (hxuw ⟨r', hrlt⟩).symm
  let assign : ℕ → ℕ := fun j ↦
    if h : (stops.filter fun p ↦ j < p * m).Nonempty
    then (stops.filter fun p ↦ j < p * m).min' h else k
  have hass_mem : ∀ j ∈ goodIdx, assign j ∈ stops := fun j hj ↦ by
    obtain ⟨hS, hm', _, _⟩ := hnxt_mem j hj; simp only [assign, hS, ↓reduceDIte]; exact hm'
  have hpt : ∀ j ∈ goodIdx, -C * ρ ^ (assign j * m - j) ≤ ψ ((oneSidedMarkovShift T)^[j] y) :=
    fun j hj ↦ by
      obtain ⟨hS, _, _, hag⟩ := hnxt_mem j hj
      have ha_eq : assign j = (stops.filter fun p ↦ j < p * m).min' hS := by
        simp only [assign, hS, ↓reduceDIte]
      rw [ha_eq]
      have hagree : OneSidedAgreesUpTo ((stops.filter fun p ↦ j < p * m).min' hS * m - j)
          ((oneSidedMarkovShift T)^[j] y) ((oneSidedMarkovShift T)^[j] xu) := fun s hs ↦ by
        rw [oneSidedMarkovShift_iterate_val_apply, oneSidedMarkovShift_iterate_val_apply]
        exact hag (s + j) (by omega) (by omega)
      have hdiff := abs_sub_le_oneSidedHolderSeminorm_mul_pow hψ hagree
      rw [hxu_gs j, sub_zero] at hdiff; linarith [(abs_le.mp hdiff).1]
  have h1 := Finset.sum_le_sum hpt
  rw [← Finset.sum_fiberwise_of_maps_to hass_mem] at h1
  have hfib (p : ℕ) (_ : p ∈ stops) :
      -D ≤ ∑ j ∈ goodIdx.filter (fun j ↦ assign j = p), -C * ρ ^ (assign j * m - j) := by
    have hrew : ∑ j ∈ goodIdx.filter (fun j ↦ assign j = p), -C * ρ ^ (assign j * m - j) =
        -(C * ∑ j ∈ goodIdx.filter (fun j ↦ assign j = p), ρ ^ (p * m - j)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [(Finset.mem_filter.mp hj).2]; ring
    rw [hrew]
    have hsub : goodIdx.filter (fun j ↦ assign j = p) ⊆ Finset.range (p * m) := fun j hj ↦ by
      obtain ⟨hjg, hjp⟩ := Finset.mem_filter.mp hj
      obtain ⟨hS, _, hjlt, _⟩ := hnxt_mem j hjg
      have ha_eq : assign j = (stops.filter fun p ↦ j < p * m).min' hS := by
        simp only [assign, hS, ↓reduceDIte]
      rw [← hjp, ha_eq]; exact Finset.mem_range.mpr hjlt
    have hgeom : ∑ j ∈ goodIdx.filter (fun j ↦ assign j = p), ρ ^ (p * m - j) ≤ ρ / (1 - ρ) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ pow_nonneg hρ0.le _)).trans
        (sum_pow_sub_le_geom hρ0 hρ1 (p * m))
    have := mul_le_mul_of_nonneg_left hgeom hC_nn; linarith
  have h2 := (Finset.sum_le_sum hfib).trans h1
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  have hsc : (stops.card : ℝ) ≤ (I.card : ℝ) + 1 := by exact_mod_cast hstops_card
  rw [hsplit]; dsimp [K]; nlinarith

/-- Binomial fiberwise transfer-operator lower bound from splicing into a ground-state slice `W`. -/
private lemma spliceWord_transferOp_ge {ι : Type*} [Fintype ι] [Nonempty ι] {T : ι → ι → Prop}
    {ρ t : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (ht : 0 ≤ t) {ψ : OneSidedMarkovSpace T → ℝ}
    (hψ : IsOneSidedHolder ρ ψ) {z₁ : OneSidedMarkovSpace T} (hz₁ : ψ z₁ < 0) {M₀ r k : ℕ}
    (hM₀ : 0 < M₀) (hk : 1 ≤ k) (hCr : oneSidedHolderSeminorm ρ ψ * ρ ^ (r + 1) < -ψ z₁)
    {blk : ι → ι → ℕ → ι} (hblk0 : ∀ a c, blk a c 0 = a)
    (hblkm : ∀ a c, blk a c (M₀ + r + M₀) = c)
    (hblkmid : ∀ a c j, j ≤ r → blk a c (M₀ + j) = z₁.val j)
    (hblks : ∀ a c s, s < M₀ + r + M₀ → T (blk a c s) (blk a c (s + 1)))
    {b : ι} {zb : OneSidedMarkovSpace T} (hzb : zb.val 0 = b)
    (W : Finset (Fin (k * (M₀ + r + M₀)) → ι))
    (hW : ∀ w ∈ W, ∃ x ∈ groundStateSet T ψ,
      (∀ j : Fin (k * (M₀ + r + M₀)), x.val j.val = w j) ∧ x.val (k * (M₀ + r + M₀)) = b) :
    let m := M₀ + r + M₀
    let D := oneSidedHolderSeminorm ρ ψ * (ρ / (1 - ρ))
    let K := (m : ℝ) * oneSidedSupNorm ψ + D
    let q_wt := ((Fintype.card ι : ℝ)⁻¹) ^ m * Real.exp (-t * K)
    (W.card : ℝ) * Real.exp (-t * D) * (1 + q_wt) ^ k ≤
      (sftTransferOp T (t • ψ))^[k * m] (fun _ ↦ 1) zb := by
  classical
  intro m D K q_wt
  have hm : 0 < m := by omega
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hdiv_lt (i : Fin (k * m)) : i.val / m < k := Nat.div_lt_of_lt_mul (mul_comm k m ▸ i.isLt)
  have hsplice_pref (u : Fin (k * m) → ι) (hu : u ∈ W) (I : Finset (Fin k)) :
      IsOneSidedPrefix T (k * m) zb (spliceWord hm blk b u I) := by
    obtain ⟨xu, _, hxuw, hxub⟩ := hW u hu
    exact spliceWord_isOneSidedPrefix hk hm hblk0 hblkm hblks hzb hxuw hxub I
  let P : Finset ((Fin (k * m) → ι) × Finset (Fin k)) := W ×ˢ Finset.univ
  let Φ : (Fin (k * m) → ι) × Finset (Fin k) → (Fin (k * m) → ι) :=
    fun p ↦ spliceWord hm blk b p.1 p.2
  have hlhs : (W.card : ℝ) * Real.exp (-t * D) * (1 + q_wt) ^ k =
      ∑ p ∈ P, Real.exp (-t * D) * q_wt ^ p.2.card := by
    have hbinom : ∑ I : Finset (Fin k), q_wt ^ I.card = (1 + q_wt) ^ k := by
      have h := Finset.prod_one_add (s := (Finset.univ : Finset (Fin k))) (f := fun _ ↦ q_wt)
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
      rw [h]; exact Finset.sum_congr (by ext I; simp) (fun _ _ ↦ rfl)
    rw [Finset.sum_product]
    simp only [← Finset.mul_sum, hbinom, Finset.sum_const, nsmul_eq_mul]; ring
  rw [hlhs, ← Finset.sum_fiberwise_of_maps_to (fun p hp ↦ Finset.mem_image_of_mem Φ hp),
    sftTransferOp_iterate_eq_sum_prefixes]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (P.image Φ))
    fun w _ _ ↦ by split_ifs <;> positivity)
  refine Finset.sum_le_sum fun w hw ↦ ?_
  obtain ⟨⟨u₀, I₀⟩, h0P, h0w⟩ := Finset.mem_image.mp hw
  have hu₀ : u₀ ∈ W := (Finset.mem_product.mp h0P).1
  have hprefw : IsOneSidedPrefix T (k * m) zb w := h0w ▸ hsplice_pref u₀ hu₀ I₀
  simp only [hprefw, ↓reduceDIte, mul_one]
  have hfib_I : ∀ p ∈ P.filter (fun p ↦ Φ p = w), p.2 = I₀ := fun p hp ↦ by
    obtain ⟨hpP, hpw⟩ := Finset.mem_filter.mp hp
    obtain ⟨xp, hxp_gs, hxpw, _⟩ := hW p.1 (Finset.mem_product.mp hpP).1
    obtain ⟨x₀, hx₀_gs, hx₀w, _⟩ := hW u₀ hu₀
    have hsame : spliceWord hm blk b p.1 p.2 = spliceWord hm blk b u₀ I₀ := hpw.trans h0w.symm
    ext q
    rw [mem_iff_spliceWord_match hψ hz₁ hM₀ hm hCr hblkmid b hxp_gs hxpw p.2 q,
      mem_iff_spliceWord_match hψ hz₁ hM₀ hm hCr hblkmid b hx₀_gs hx₀w I₀ q, hsame]
  have hfib_card : (P.filter (fun p ↦ Φ p = w)).card ≤ (Fintype.card ι) ^ (m * I₀.card) := by
    let Bidx : Finset (Fin (k * m)) :=
      Finset.univ.filter fun i ↦ (⟨i.val / m, hdiv_lt i⟩ : Fin k) ∈ I₀
    have hBcard : Bidx.card ≤ m * I₀.card := by
      let f : Fin k × Fin m → Fin (k * m) := fun p ↦
        ⟨p.1.val * m + p.2.val, by have := p.1.isLt; have := p.2.isLt; nlinarith⟩
      have hsub : Bidx ⊆ (I₀ ×ˢ (Finset.univ : Finset (Fin m))).image f := fun i hi ↦ by
        exact Finset.mem_image.mpr ⟨(⟨i.val / m, hdiv_lt i⟩, ⟨i.val % m, Nat.mod_lt i.val hm⟩),
          Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hi).2, Finset.mem_univ _⟩,
          Fin.ext (Nat.div_add_mod' i.val m)⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp [mul_comm]))
    have hinj : Set.InjOn (fun p : (Fin (k * m) → ι) × Finset (Fin k) ↦ fun j : Bidx ↦ p.1 j.val)
        (P.filter (fun p ↦ Φ p = w)) := fun p₁ hp₁ p₂ hp₂ heq ↦ by
      have hI1 := hfib_I p₁ hp₁; have hI2 := hfib_I p₂ hp₂
      have hw1 := (Finset.mem_filter.mp hp₁).2; have hw2 := (Finset.mem_filter.mp hp₂).2
      refine Prod.ext (funext fun i ↦ ?_) (hI1.trans hI2.symm)
      by_cases hi : i ∈ Bidx
      · exact congrFun heq ⟨i, hi⟩
      · have hni : (⟨i.val / m, hdiv_lt i⟩ : Fin k) ∉ I₀ := by simpa [Bidx] using hi
        have h1 : Φ p₁ i = p₁.1 i := by dsimp [Φ, spliceWord]; rw [hI1]; simp [hni]
        have h2 : Φ p₂ i = p₂.1 i := by dsimp [Φ, spliceWord]; rw [hI2]; simp [hni]
        rw [← h1, ← h2, hw1, hw2]
    calc (P.filter (fun p ↦ Φ p = w)).card
        = ((P.filter (fun p ↦ Φ p = w)).image (fun p ↦ fun j : Bidx ↦ p.1 j.val)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ Fintype.card (Bidx → ι) := Finset.card_le_univ _
      _ = (Fintype.card ι) ^ Bidx.card := by simp
      _ ≤ (Fintype.card ι) ^ (m * I₀.card) := Nat.pow_le_pow_right Fintype.card_pos hBcard
  have hsum_eq : ∑ p ∈ P.filter (fun p ↦ Φ p = w), Real.exp (-t * D) * q_wt ^ p.2.card =
      ((P.filter (fun p ↦ Φ p = w)).card : ℝ) * (Real.exp (-t * D) * q_wt ^ I₀.card) := by
    rw [Finset.sum_congr rfl fun p hp ↦ by rw [hfib_I p hp], Finset.sum_const, nsmul_eq_mul]
  rw [hsum_eq]
  have hcard_r : ((P.filter (fun p ↦ Φ p = w)).card : ℝ) *
      ((Fintype.card ι : ℝ)⁻¹) ^ (m * I₀.card) ≤ 1 := by
    rw [inv_pow]
    have hc : ((P.filter (fun p ↦ Φ p = w)).card : ℝ) ≤ (Fintype.card ι : ℝ) ^ (m * I₀.card) := by
      exact_mod_cast hfib_card
    exact (mul_le_mul_of_nonneg_right hc (inv_nonneg.mpr (pow_nonneg hcard_pos.le _))).trans_eq
      (mul_inv_cancel₀ (pow_pos hcard_pos _).ne')
  obtain ⟨x₀, hx₀_gs, hx₀w, _⟩ := hW u₀ hu₀
  have hS0 := spliceWord_birkhoffSum_ge hρ0 hρ1 hψ hm hx₀_gs hx₀w I₀ (hsplice_pref u₀ hu₀ I₀)
  have hpref_eq : oneSidedPrefixCons w zb hprefw =
      oneSidedPrefixCons (spliceWord hm blk b u₀ I₀) zb (hsplice_pref u₀ hu₀ I₀) := by
    ext n; by_cases hn : n < k * m
    · rw [oneSidedPrefixCons_val_of_lt _ _ _ hn, oneSidedPrefixCons_val_of_lt _ _ _ hn, ← h0w]
    · rw [oneSidedPrefixCons_val_of_ge _ _ _ (not_lt.mp hn),
        oneSidedPrefixCons_val_of_ge _ _ _ (not_lt.mp hn)]
  rw [hpref_eq, birkhoffSum_smul_apply]
  calc ((P.filter (fun p ↦ Φ p = w)).card : ℝ) * (Real.exp (-t * D) * q_wt ^ I₀.card)
      = (((P.filter (fun p ↦ Φ p = w)).card : ℝ) * ((Fintype.card ι : ℝ)⁻¹) ^ (m * I₀.card)) *
          (Real.exp (-t * D) * Real.exp (-t * K) ^ I₀.card) := by
          dsimp [q_wt]; rw [mul_pow, ← pow_mul]; ring
    _ ≤ 1 * (Real.exp (-t * D) * Real.exp (-t * K) ^ I₀.card) :=
        mul_le_mul_of_nonneg_right hcard_r (by positivity)
    _ = Real.exp (t * (-D - (I₀.card : ℝ) * K)) := by
        rw [one_mul, ← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (t * birkhoffSum (oneSidedMarkovShift T) ψ (k * m)
          (oneSidedPrefixCons (spliceWord hm blk b u₀ I₀) zb (hsplice_pref u₀ hu₀ I₀))) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hS0 ht)

/-- Exponential lower bound on the zero-temperature pressure gap of a calibrated non-positive
`ρ`-Hölder potential `ψ` on a primitive SFT whenever `groundStateSet T ψ ≠ Set.univ`: splicing a
forbidden word into arbitrary subsets of length-`m` blocks yields a binomial lower bound. -/
theorem exists_exp_gap_calibrated_of_ne_univ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {ψ : OneSidedMarkovSpace T → ℝ}
    (hψ : IsOneSidedHolder ρ ψ) (hψ_le : ∀ x, ψ x ≤ 0)
    (hne : (groundStateSet T ψ).Nonempty) (hne_univ : groundStateSet T ψ ≠ Set.univ) :
    ∃ (m : ℕ) (K : ℝ), 0 < m ∧ 0 ≤ K ∧ ∀ t : ℝ, 0 ≤ t →
      groundStateEntropy T ψ +
        (1 / (m : ℝ)) * Real.log (1 + ((Fintype.card ι : ℝ)⁻¹) ^ m * Real.exp (-t * K)) ≤
      sftTopologicalPressure T (t • ψ) := by
  classical
  have : Nonempty (OneSidedMarkovSpace T) := ⟨hne.some⟩
  have : Nonempty ι := ⟨hne.some.val 0⟩
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hM : ∀ y, |ψ y| ≤ oneSidedSupNorm ψ := abs_apply_le_oneSidedSupNorm hψ
  let M := oneSidedSupNorm ψ; let C := oneSidedHolderSeminorm ρ ψ
  have hM_nn : 0 ≤ M := oneSidedSupNorm_nonneg ψ
  have hC_nn : 0 ≤ C := oneSidedHolderSeminorm_nonneg hρ0 ψ
  let D := C * (ρ / (1 - ρ))
  have hD_nn : 0 ≤ D := mul_nonneg hC_nn (div_nonneg hρ0.le (sub_pos.mpr hρ1).le)
  have hnz : ∃ z₁ : OneSidedMarkovSpace T, ψ z₁ < 0 := by
    obtain ⟨z, hz⟩ : ∃ z, z ∉ groundStateSet T ψ := by
      by_contra! hall; exact hne_univ (Set.eq_univ_of_forall hall)
    rw [mem_groundStateSet_iff] at hz; push Not at hz
    obtain ⟨k₀, hk₀⟩ := hz
    exact ⟨(oneSidedMarkovShift T)^[k₀] z, lt_of_le_of_ne (hψ_le _) hk₀⟩
  obtain ⟨z₁, hz₁⟩ := hnz
  have hpow0 : Tendsto (fun n : ℕ ↦ C * ρ ^ (n + 1)) atTop (𝓝 0) := by
    simpa [mul_zero] using tendsto_const_nhds.mul
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).comp (tendsto_add_atTop_nat 1))
  obtain ⟨r, hr⟩ := eventually_atTop.mp (hpow0.eventually (gt_mem_nhds (neg_pos.mpr hz₁)))
  have hCr : C * ρ ^ (r + 1) < -ψ z₁ := hr r le_rfl
  obtain ⟨M₀, hM₀_pos, hpow_pos⟩ := hprim.exists_pos_pow
  let walk (a b : ι) : Fin (M₀ + 1) → ι :=
    (exists_isMarkovWord_of_pow_pos (hpow_pos a b)).choose
  have hwalk (a b : ι) : IsMarkovWord T (walk a b) ∧ walk a b 0 = a ∧
      walk a b (Fin.last M₀) = b :=
    (exists_isMarkovWord_of_pow_pos (hpow_pos a b)).choose_spec
  let m : ℕ := M₀ + r + M₀
  have hm_pos : 0 < m := by omega
  let K : ℝ := (m : ℝ) * M + D
  have hK_nn : 0 ≤ K := by positivity
  obtain ⟨hblk0, hblkm, hblkmid, hblks⟩ := spliceBridgeBlock_spec r hM₀_pos walk hwalk z₁
  refine ⟨m, K, hm_pos, hK_nn, fun t ht ↦ ?_⟩
  let q_wt : ℝ := ((Fintype.card ι : ℝ)⁻¹) ^ m * Real.exp (-t * K)
  have hmul_top : Tendsto (fun k : ℕ ↦ k * m) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by nlinarith⟩
  have hlimL : Tendsto (fun k : ℕ ↦ Real.log (groundStateWordCount T ψ (k * m)) / (k * m : ℝ) +
      (-Real.log (Fintype.card ι) - t * D) / (k * m : ℝ) +
      (1 / (m : ℝ)) * Real.log (1 + q_wt)) atTop
      (𝓝 (groundStateEntropy T ψ + (1 / (m : ℝ)) * Real.log (1 + q_wt))) := by
    have h1 := (tendsto_log_groundStateWordCount_div hne).comp hmul_top
    have h2 : Tendsto (fun k : ℕ ↦ (-Real.log (Fintype.card ι) - t * D) / ((k * m : ℕ) : ℝ))
        atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hmul_top)
    simpa [Function.comp_apply, Nat.cast_mul, add_zero] using
      (h1.add h2).add (tendsto_const_nhds (x := (1 / (m : ℝ)) * Real.log (1 + q_wt)))
  refine le_of_tendsto_of_tendsto hlimL
    ((tendsto_log_sftPartitionSum_div (abs_smul_le hM t)).comp hmul_top)
    (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
  obtain ⟨b, zb, W, hzb, hWcard, hW⟩ := exists_groundState_slice hne (k * m)
  have hL_lo := spliceWord_transferOp_ge hρ0 hρ1 ht hψ hz₁ hM₀_pos hk hCr
    hblk0 hblkm hblkmid hblks hzb W hW
  have hZ_lo : (groundStateWordCount T ψ (k * m) : ℝ) / (Fintype.card ι : ℝ) *
      Real.exp (-t * D) * (1 + q_wt) ^ k ≤ sftPartitionSum T (t • ψ) (k * m) := by
    have hW_div : (groundStateWordCount T ψ (k * m) : ℝ) / (Fintype.card ι : ℝ) ≤ (W.card : ℝ) :=
      (div_le_iff₀' hcard_pos).mpr hWcard
    have hq_nn : 0 ≤ 1 + q_wt := by dsimp [q_wt]; positivity
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hW_div (Real.exp_pos (-t * D)).le) (pow_nonneg hq_nn k)
    refine (h1.trans hL_lo).trans ?_
    rw [sftPartitionSum_def]
    exact le_csSup (bddAbove_sftTransferOp_iterate_one
      (fun y ↦ (le_abs_self _).trans (abs_smul_le hM t y)) (k * m)) ⟨zb, rfl⟩
  have hqpos : 0 < 1 + q_wt := by dsimp [q_wt]; positivity
  have hgpos : 0 < (groundStateWordCount T ψ (k * m) : ℝ) :=
    Nat.cast_pos.mpr (one_le_groundStateWordCount hne (k * m))
  have hlog := Real.log_le_log (by positivity) hZ_lo
  rw [Real.log_mul (mul_pos (div_pos hgpos hcard_pos) (Real.exp_pos _)).ne' (pow_pos hqpos k).ne',
    Real.log_mul (div_pos hgpos hcard_pos).ne' (Real.exp_pos _).ne',
    Real.log_div hgpos.ne' hcard_pos.ne', Real.log_exp, Real.log_pow] at hlog
  have hdiv := div_le_div_of_nonneg_right hlog (Nat.cast_nonneg (k * m))
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  simp only [Function.comp_apply, Nat.cast_mul] at hdiv ⊢
  have hrew : (Real.log (groundStateWordCount T ψ (k * m)) - Real.log (Fintype.card ι) +
      (-t * D) + (k : ℝ) * Real.log (1 + q_wt)) / ((k : ℝ) * (m : ℝ)) =
      Real.log (groundStateWordCount T ψ (k * m)) / ((k : ℝ) * (m : ℝ)) +
        (-Real.log (Fintype.card ι) - t * D) / ((k : ℝ) * (m : ℝ)) +
        (1 / (m : ℝ)) * Real.log (1 + q_wt) := by field_simp [hk0, hm0]; ring
  linarith

/-- Concrete exponential lower bound `c * exp (-α * t) ≤ P(t • φ) - (t * β + h₀)` for all `t ≥ 0`
on a primitive SFT whenever the ground-state subshift of a calibrated potential is proper. -/
theorem exists_exp_gap_sftTopologicalPressure_of_isPrimitive {ι : Type*} [Fintype ι]
    [DecidableEq ι] {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {φ u : OneSidedMarkovSpace T → ℝ}
    (hφ : IsOneSidedHolder ρ φ) (hu : IsOneSidedHolder ρ u)
    (hcal_le : ∀ x, calibratedPotential T φ u (maxErgodicAverage T φ) x ≤ 0)
    (hne : (groundStateSet T (calibratedPotential T φ u (maxErgodicAverage T φ))).Nonempty)
    (hne_univ : groundStateSet T (calibratedPotential T φ u (maxErgodicAverage T φ)) ≠ Set.univ) :
    ∃ c > 0, ∃ α > 0, ∀ t : ℝ, 0 ≤ t →
      c * Real.exp (-α * t) ≤
        sftTopologicalPressure T (t • φ) -
          (t * maxErgodicAverage T φ +
            groundStateEntropy T (calibratedPotential T φ u (maxErgodicAverage T φ))) := by
  have : Nonempty (OneSidedMarkovSpace T) := ⟨hne.some⟩
  have : Nonempty ι := ⟨hne.some.val 0⟩
  let ψ := calibratedPotential T φ u (maxErgodicAverage T φ)
  have hψ : IsOneSidedHolder ρ ψ := isOneSidedHolder_calibratedPotential hφ hu _
  obtain ⟨m, K, hm_pos, hK_nn, hgap⟩ :=
    exists_exp_gap_calibrated_of_ne_univ hprim hρ0 hρ1 hψ hcal_le hne hne_univ
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hcard1 : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.mpr Fintype.card_pos
  let c : ℝ := ((Fintype.card ι : ℝ)⁻¹) ^ m / (2 * (m : ℝ))
  let α : ℝ := K + 1
  refine ⟨c, by positivity, α, by linarith, fun t ht ↦ ?_⟩
  have hP := sftTopologicalPressure_smul_calibratedPotential
    (abs_apply_le_oneSidedSupNorm hφ) (abs_apply_le_oneSidedSupNorm hu) (maxErgodicAverage T φ) t
  have h1 := hgap t ht; rw [hP] at h1
  let a : ℝ := ((Fintype.card ι : ℝ)⁻¹) ^ m * Real.exp (-t * K)
  have ha_pos : 0 < a := by positivity
  have ha_le1 : a ≤ 1 := by
    have hpow : ((Fintype.card ι : ℝ)⁻¹) ^ m ≤ 1 :=
      pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hcard1)
    have hexp : Real.exp (-t * K) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    exact (mul_le_mul_of_nonneg_left hexp (by positivity)).trans (by linarith)
  have hlog_lo : a / 2 ≤ Real.log (1 + a) := by
    have h := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 + a)
    have hfrac : a / 2 ≤ 1 - (1 + a)⁻¹ := by
      have : 1 - (1 + a)⁻¹ = a / (1 + a) := by field_simp [show (1 + a) ≠ 0 by linarith]; ring
      rw [this]; exact div_le_div_of_nonneg_left ha_pos.le (by linarith) (by linarith)
    exact hfrac.trans h
  have hexp_mon : Real.exp (-α * t) ≤ Real.exp (-t * K) :=
    Real.exp_le_exp.mpr (by dsimp [α]; nlinarith)
  have h2 : c * Real.exp (-α * t) ≤ (1 / (m : ℝ)) * Real.log (1 + a) := by
    calc c * Real.exp (-α * t)
        ≤ c * Real.exp (-t * K) := mul_le_mul_of_nonneg_left hexp_mon (by positivity)
      _ = (1 / (m : ℝ)) * (a / 2) := by dsimp [c, a]; ring
      _ ≤ (1 / (m : ℝ)) * Real.log (1 + a) := mul_le_mul_of_nonneg_left hlog_lo (by positivity)
  linarith

/-- Cohomologous-to-constant characterization: on a primitive SFT with a calibrated `ρ`-Hölder
sub-action `u`, the ground-state subshift equals `Set.univ` if and only if `φ` is cohomologous
to a constant via a bounded (equivalently `ρ`-Hölder) coboundary. -/
theorem groundStateSet_eq_univ_iff_cohomologous {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {φ u : OneSidedMarkovSpace T → ℝ}
    (hφ : IsOneSidedHolder ρ φ) (hu : IsOneSidedHolder ρ u)
    (hcal_le : ∀ x, calibratedPotential T φ u (maxErgodicAverage T φ) x ≤ 0) :
    groundStateSet T (calibratedPotential T φ u (maxErgodicAverage T φ)) = Set.univ ↔
      ∃ (c : ℝ) (v : OneSidedMarkovSpace T → ℝ),
        (∃ B : ℝ, ∀ x, |v x| ≤ B) ∧ ∀ x, φ x = c + v (oneSidedMarkovShift T x) - v x := by
  classical
  have : Nonempty (OneSidedMarkovSpace T) := nonempty_oneSidedMarkovSpace_of_isPrimitive hprim
  let β := maxErgodicAverage T φ
  let ψ := calibratedPotential T φ u β
  have hψ : IsOneSidedHolder ρ ψ := isOneSidedHolder_calibratedPotential hφ hu β
  constructor
  · intro huniv
    refine ⟨β, u, ⟨oneSidedSupNorm u, abs_apply_le_oneSidedSupNorm hu⟩, fun x ↦ ?_⟩
    have hx : x ∈ groundStateSet T ψ := huniv.symm ▸ Set.mem_univ x
    have h0 : ψ x = 0 := by simpa using hx 0
    dsimp [ψ] at h0; linarith
  · rintro ⟨c, v, ⟨B, hB⟩, hcoh⟩
    have hβc : β = c := by
      have hφeq : φ = fun x ↦ (fun _ ↦ c) x + (-v) x - (-v) (oneSidedMarkovShift T x) := by
        ext x; simp [hcoh x]; ring
      dsimp [β]; rw [hφeq, maxErgodicAverage_add_coboundary (fun _ ↦ le_refl |c|)
        (fun y ↦ by simpa using hB y), maxErgodicAverage_const]
    refine Set.eq_univ_of_forall fun x ↦ (mem_groundStateSet_iff).mpr fun k ↦ ?_
    by_contra hne0
    let z₁ := (oneSidedMarkovShift T)^[k] x
    have hz₁ : ψ z₁ < 0 := lt_of_le_of_ne (hcal_le z₁) hne0
    let C := oneSidedHolderSeminorm ρ ψ
    have hpow0 : Tendsto (fun n : ℕ ↦ C * ρ ^ (n + 1)) atTop (𝓝 0) := by
      simpa [mul_zero] using tendsto_const_nhds.mul
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).comp (tendsto_add_atTop_nat 1))
    obtain ⟨r, hr⟩ := eventually_atTop.mp (hpow0.eventually (gt_mem_nhds (neg_pos.mpr hz₁)))
    have hCr : C * ρ ^ (r + 1) < -ψ z₁ := hr r le_rfl
    obtain ⟨M₀, hM₀_pos, hpow_pos⟩ := hprim.exists_pos_pow
    obtain ⟨w, hw, hw0, hwl⟩ := exists_isMarkovWord_of_pow_pos (hpow_pos (z₁.val r) (z₁.val 0))
    let L := r + M₀
    have hL_pos : 0 < L := by omega
    let cyc : ℕ → ι := fun n ↦
      if h : n % L < r then z₁.val (n % L)
      else w ⟨n % L - r, by have := Nat.mod_lt n hL_pos; omega⟩
    have hcyc_step (n : ℕ) : T (cyc n) (cyc (n + 1)) := by
      let s := n % L
      have hsL : s < L := Nat.mod_lt n hL_pos
      by_cases hs1 : s + 1 < L
      · have hn1 : (n + 1) % L = s + 1 := by
          have : n + 1 = n / L * L + (s + 1) := by have := Nat.div_add_mod' n L; omega
          rw [this, mul_comm (n / L) L, Nat.mul_add_mod, Nat.mod_eq_of_lt hs1]
        by_cases hsr : s + 1 < r
        · simp only [cyc, show n % L < r by omega, hn1, hsr, ↓reduceDIte]; exact z₁.property s
        · by_cases hsre : s + 1 = r
          · simp only [cyc, show n % L < r by omega, hn1, hsre, lt_irrefl, ↓reduceDIte,
              Nat.sub_self]
            have h0 : w ⟨0, by omega⟩ = z₁.val r := hw0
            rw [h0, ← hsre]; exact z₁.property s
          · simp only [cyc, show ¬ (n % L < r) by omega, hn1, show ¬ (s + 1 < r) by omega,
              ↓reduceDIte]
            have hst := hw ⟨s - r, by omega⟩
            have harg : (⟨s - r, by omega⟩ : Fin M₀).succ = ⟨s + 1 - r, by omega⟩ :=
              Fin.ext (by simp; omega)
            rw [harg] at hst; exact hst
      · have hse : s + 1 = L := by omega
        have hn1 : (n + 1) % L = 0 := by
          have : n + 1 = (n / L + 1) * L := by
            have hd := Nat.div_add_mod' n L; rw [add_mul, one_mul]; omega
          rw [this, Nat.mul_mod_left]
        have hcyc0 : cyc (n + 1) = z₁.val 0 := by
          by_cases hr0 : 0 < r
          · simp only [cyc, hn1, hr0, ↓reduceDIte]
          · have hr' : r = 0 := by omega
            simp only [cyc, hn1, show ¬ (0 < r) by omega, ↓reduceDIte, Nat.zero_sub]
            exact hw0.trans (by rw [hr'])
        rw [hcyc0]
        simp only [cyc, show ¬ (n % L < r) by omega, ↓reduceDIte]
        have hst := hw ⟨M₀ - 1, by omega⟩
        have hlast : (⟨M₀ - 1, by omega⟩ : Fin M₀).succ = Fin.last M₀ := Fin.ext (by simp; omega)
        rw [hlast, hwl] at hst
        have harg : (⟨n % L - r, by have := Nat.mod_lt n hL_pos; omega⟩ : Fin (M₀ + 1)) =
            (⟨M₀ - 1, by omega⟩ : Fin M₀).castSucc := Fin.ext (by simp; omega)
        rwa [harg]
    let p : OneSidedMarkovSpace T := ⟨cyc, hcyc_step⟩
    have hper : (oneSidedMarkovShift T)^[L] p = p := by
      ext n; rw [oneSidedMarkovShift_iterate_val_apply]
      dsimp [p, cyc]; simp only [Nat.add_mod_right]
    have hagree : OneSidedAgreesUpTo (r + 1) p z₁ := fun j hj ↦ by
      have hjL : j < L := by omega
      have hjm : j % L = j := Nat.mod_eq_of_lt hjL
      by_cases hjr : j < r
      · simp only [p, cyc, hjm, hjr, ↓reduceDIte]
      · have hje : j = r := by omega
        rw [hje]; simp only [p, cyc, Nat.mod_eq_of_lt (by omega : r < L), lt_irrefl, ↓reduceDIte,
          Nat.sub_self]
        exact hw0
    have hp_neg : ψ p < 0 := by
      have hdiff := abs_sub_le_oneSidedHolderSeminorm_mul_pow hψ hagree
      linarith [(abs_le.mp hdiff).2]
    have hsum_neg : birkhoffSum (oneSidedMarkovShift T) ψ L p < 0 := by
      rw [birkhoffSum]
      have h0mem : 0 ∈ Finset.range L := Finset.mem_range.mpr hL_pos
      have hle : ∑ j ∈ Finset.range L, ψ ((oneSidedMarkovShift T)^[j] p) ≤ ψ p :=
        (Finset.sum_le_sum_of_subset_of_nonpos (Finset.singleton_subset_iff.mpr h0mem)
          (fun _ _ _ ↦ hcal_le _)).trans_eq
            (by rw [Finset.sum_singleton, Function.iterate_zero_apply])
      linarith
    have hsum_zero : birkhoffSum (oneSidedMarkovShift T) ψ L p = 0 := by
      have hψ_cob : ψ = (u - v) - (u - v) ∘ oneSidedMarkovShift T := funext fun y ↦ by
        simp only [ψ, calibratedPotential_apply, Pi.sub_apply, Function.comp_apply]
        rw [hβc, hcoh y]; ring
      rw [hψ_cob, birkhoffSum_sub_apply, birkhoffSum_comp_apply,
        ← neg_sub (birkhoffSum (oneSidedMarkovShift T) (u - v) L (oneSidedMarkovShift T p)),
        birkhoffSum_apply_sub_birkhoffSum, hper, sub_self, neg_zero]
    linarith

/-- Primitive zero-temperature dichotomy: for a primitive SFT and a `ρ`-Hölder potential `φ`,
either `t ↦ sftTopologicalPressure T (t • φ)` is globally affine `t * β + h₀`, or it exceeds
`t * β + h₀` by an exponential gap `≥ c * exp (-α * t)` for all `t ≥ 0`. -/
theorem sftTopologicalPressure_dichotomy_of_isPrimitive {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {T : ι → ι → Prop} (hprim : (Matrix.transitionMatrix ℝ T).IsPrimitive)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {φ : OneSidedMarkovSpace T → ℝ}
    (hφ : IsOneSidedHolder ρ φ) :
    ∃ h₀ : ℝ,
      (∀ t : ℝ, 0 ≤ t → t * maxErgodicAverage T φ + h₀ ≤ sftTopologicalPressure T (t • φ)) ∧
      Tendsto (fun t : ℝ ↦ sftTopologicalPressure T (t • φ) - t * maxErgodicAverage T φ)
        atTop (𝓝 h₀) ∧
      ((∀ t : ℝ, sftTopologicalPressure T (t • φ) = t * maxErgodicAverage T φ + h₀) ∨
        ∃ c > 0, ∃ α > 0, ∀ t : ℝ, 0 ≤ t →
          c * Real.exp (-α * t) ≤
            sftTopologicalPressure T (t • φ) - (t * maxErgodicAverage T φ + h₀)) := by
  have : Nonempty (OneSidedMarkovSpace T) := nonempty_oneSidedMarkovSpace_of_isPrimitive hprim
  obtain ⟨u, hu, hcal⟩ := exists_calibrated_subaction_of_isPrimitive hprim hρ0 hρ1 hφ
  let β := maxErgodicAverage T φ
  let ψ := calibratedPotential T φ u β
  have hψ : IsOneSidedHolder ρ ψ := isOneSidedHolder_calibratedPotential hφ hu β
  have hψ_le : ∀ x, ψ x ≤ 0 := fun x ↦ by
    have hstep := (hcal (oneSidedMarkovShift T x)).1 (x.val 0) (by simpa using x.property 0)
    rw [oneSidedMarkovCons_oneSidedMarkovShift x] at hstep
    dsimp [ψ]; linarith
  have hne : (groundStateSet T ψ).Nonempty :=
    groundStateSet_nonempty_of_calibrated hρ1 hψ fun x ↦ by
      obtain ⟨a, ha, heq⟩ := (hcal x).2
      exact ⟨a, ha, by dsimp [ψ]; rw [oneSidedMarkovShift_oneSidedMarkovCons]; linarith⟩
  have hPeq (t : ℝ) : sftTopologicalPressure T (t • ψ) =
      sftTopologicalPressure T (t • φ) - t * β :=
    sftTopologicalPressure_smul_calibratedPotential
      (abs_apply_le_oneSidedSupNorm hφ) (abs_apply_le_oneSidedSupNorm hu) β t
  refine ⟨groundStateEntropy T ψ, fun t ht ↦ ?_, ?_, ?_⟩
  · have := groundStateEntropy_le_sftTopologicalPressure_smul hρ0 hρ1 hψ hne ht
    rw [hPeq t] at this; linarith
  · have hlim := tendsto_sftTopologicalPressure_calibrated_atTop hρ0 hρ1 hψ hψ_le hne
    simpa [hPeq] using hlim
  · by_cases huniv : groundStateSet T ψ = Set.univ
    · left
      have hψ0 : ψ = 0 := funext fun x ↦ by
        have hx : x ∈ groundStateSet T ψ := huniv.symm ▸ Set.mem_univ x
        simpa using hx 0
      have hP0 : ∀ t : ℝ, sftTopologicalPressure T (t • φ) - t * β =
          sftTopologicalPressure T 0 := fun t ↦ by rw [← hPeq t, hψ0, smul_zero]
      have hh0 : groundStateEntropy T ψ = sftTopologicalPressure T 0 :=
        (by simpa [hPeq, hP0] using
          tendsto_sftTopologicalPressure_calibrated_atTop hρ0 hρ1 hψ hψ_le hne :
            sftTopologicalPressure T 0 = groundStateEntropy T ψ).symm
      intro t; linarith [hP0 t]
    · right
      exact exists_exp_gap_sftTopologicalPressure_of_isPrimitive hprim hρ0 hρ1 hφ hu hψ_le hne huniv

end ExponentialGap

end Dynamics
