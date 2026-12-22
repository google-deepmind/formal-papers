module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Topology.Compactness.Compact
import PaperLib.Analysis.Normed.KrivineTransfer

/-!
# Finite Block Nondistortability of `ℓ_∞`, `ℓ_1`, and `ℓ_p`

This module formalizes ordered finite block bases in normed spaces over `ℝ`, proves James's finite
block nondistortability theorems for `ℓ_∞` and `ℓ_1` together with a Euclidean two-block sharpness
obstruction, and proves Krivine's finite `ℓ_p` block nondistortability theorem for `1 ≤ p < ∞`.

## Main declarations

- `NormedSpace.IsOrderedBlockSupport`, `NormedSpace.isOrderedBlockSupport_iff`: ordered nonempty
  block supports `S_0 < S_1 < ⋯ < S_{m-1}` in `Fin n`.
- `NormedSpace.IsNormalizedBlockBasis`, `NormedSpace.isNormalizedBlockBasis_iff`: normalized block
  sequences `f : Fin m → E` with respect to `e : Fin n → E`.
- `NormedSpace.exists_ellInfty_blockBasis`: James's finite `ℓ_∞` block nondistortability theorem.
- `NormedSpace.exists_ellOne_blockBasis`: James's finite `ℓ_1` block nondistortability theorem.
- `NormedSpace.not_exists_ellOne_two_block_euclidean`: sharpness witness on
  `EuclideanSpace ℝ (Fin n)` (`2 ≤ n`).
- `NormedSpace.exists_lp_blockBasis`: Krivine's finite `ℓ_p` (`1 ≤ p < ∞`) block theorem.

## References

* Yoël Perreau, *On the embeddability of countably branching bundle graphs into dual spaces*,
  arXiv:2104.10494 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset

namespace NormedSpace

universe u

/-- Ordered nonempty block supports `S_0 < S_1 < ⋯ < S_{m-1}` in `Fin n`. -/
def IsOrderedBlockSupport {n m : ℕ} (S : Fin m → Finset (Fin n)) : Prop :=
  (∀ j, (S j).Nonempty) ∧
    ∀ ⦃j₁ j₂ : Fin m⦄, j₁ < j₂ → ∀ ⦃u : Fin n⦄, u ∈ S j₁ → ∀ ⦃v : Fin n⦄, v ∈ S j₂ → u < v

/-- Definitional characterization of `NormedSpace.IsOrderedBlockSupport`. -/
theorem isOrderedBlockSupport_iff {n m : ℕ} {S : Fin m → Finset (Fin n)} :
    IsOrderedBlockSupport S ↔
      (∀ j, (S j).Nonempty) ∧
        ∀ ⦃j₁ j₂ : Fin m⦄, j₁ < j₂ →
          ∀ ⦃u : Fin n⦄, u ∈ S j₁ → ∀ ⦃v : Fin n⦄, v ∈ S j₂ → u < v := by rfl

/-- A sequence `f : Fin m → E` is a normalized block basis of `e : Fin n → E` if each `f j` has
unit norm and is a linear combination of `e` supported on ordered nonempty blocks `S j`. -/
def IsNormalizedBlockBasis {n m : ℕ} {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (e : Fin n → E) (f : Fin m → E) : Prop :=
  (∀ j, ‖f j‖ = 1) ∧
    ∃ (S : Fin m → Finset (Fin n)) (c : Fin n → ℝ),
      IsOrderedBlockSupport S ∧ ∀ j : Fin m, f j = ∑ i ∈ S j, c i • e i

/-- Definitional characterization of `NormedSpace.IsNormalizedBlockBasis`. -/
theorem isNormalizedBlockBasis_iff {n m : ℕ} {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    {e : Fin n → E} {f : Fin m → E} :
    IsNormalizedBlockBasis e f ↔
      (∀ j, ‖f j‖ = 1) ∧
        ∃ (S : Fin m → Finset (Fin n)) (c : Fin n → ℝ),
          IsOrderedBlockSupport S ∧ ∀ j : Fin m, f j = ∑ i ∈ S j, c i • e i := by rfl

section PrivateHelpers

private theorem bernoulli_pow_ge {δ : ℝ} (hδ : 0 ≤ δ) (K : ℕ) :
    1 + (K : ℝ) * δ ≤ (1 + δ) ^ K := by
  induction K with
  | zero => simp
  | succ k ih =>
    push_cast
    have hmul : (1 + (k : ℝ) * δ) * (1 + δ) ≤ (1 + δ) ^ k * (1 + δ) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hexp : 1 + ((k : ℝ) + 1) * δ ≤ (1 + (k : ℝ) * δ) * (1 + δ) := by
      nlinarith [sq_nonneg δ]
    simpa [pow_succ] using hexp.trans hmul

private theorem exists_pow_gt_of_pos {δ : ℝ} (hδ : 0 < δ) {C : ℝ} (hC : 1 ≤ C) :
    ∃ K : ℕ, 1 ≤ K ∧ C < (1 + δ) ^ K := by
  obtain ⟨K, hK⟩ := exists_nat_gt (C / δ)
  have hC_lt : C < (K : ℝ) * δ := (div_lt_iff₀ hδ).mp hK
  have hpow : C < (1 + δ) ^ K := by linarith [bernoulli_pow_ge hδ.le K]
  have hK1 : 1 ≤ K := by
    by_contra h0
    have hK0 : K = 0 := by omega
    subst hK0; simp at hpow; linarith
  exact ⟨K, hK1, hpow⟩

private def blockFinset (m K k q : ℕ) : Finset (Fin (m ^ K)) :=
  Finset.univ.filter fun i : Fin (m ^ K) ↦ q * m ^ k ≤ i.val ∧ i.val < (q + 1) * m ^ k

private theorem mem_blockFinset_iff {m K k q : ℕ} {i : Fin (m ^ K)} :
    i ∈ blockFinset m K k q ↔ q * m ^ k ≤ i.val ∧ i.val < (q + 1) * m ^ k := by
  simp [blockFinset]

private theorem blockFinset_nonempty {m K k q : ℕ} (hm : 1 ≤ m)
    (hq : (q + 1) * m ^ k ≤ m ^ K) : (blockFinset m K k q).Nonempty := by
  have hlt : q * m ^ k < (q + 1) * m ^ k := by
    calc
      q * m ^ k < q * m ^ k + m ^ k := Nat.lt_add_of_pos_right (Nat.pow_pos (by omega))
      _ = (q + 1) * m ^ k := by ring
  exact ⟨⟨q * m ^ k, hlt.trans_le hq⟩, mem_blockFinset_iff.mpr ⟨le_rfl, hlt⟩⟩

private theorem subblock_bound {m K k q : ℕ} (hq : (q + 1) * m ^ (k + 1) ≤ m ^ K) (r : Fin m) :
    (q * m + r.val + 1) * m ^ k ≤ m ^ K := by
  have h1 : q * m + r.val + 1 ≤ (q + 1) * m := by have := r.isLt; linarith
  calc
    (q * m + r.val + 1) * m ^ k ≤ ((q + 1) * m) * m ^ k := Nat.mul_le_mul_right _ h1
    _ = (q + 1) * m ^ (k + 1) := by ring
    _ ≤ m ^ K := hq

private theorem subblock_subset {m K k q : ℕ} (r : Fin m) :
    blockFinset m K k (q * m + r.val) ⊆ blockFinset m K (k + 1) q := by
  intro i hi
  rw [mem_blockFinset_iff] at hi ⊢
  have h1 : q * m ^ (k + 1) ≤ (q * m + r.val) * m ^ k := by
    calc
      q * m ^ (k + 1) = (q * m) * m ^ k := by ring
      _ ≤ (q * m + r.val) * m ^ k := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have h2 : (q * m + r.val + 1) * m ^ k ≤ (q + 1) * m ^ (k + 1) := by
    have hr : q * m + r.val + 1 ≤ (q + 1) * m := by have := r.isLt; linarith
    calc
      (q * m + r.val + 1) * m ^ k ≤ ((q + 1) * m) * m ^ k := Nat.mul_le_mul_right _ hr
      _ = (q + 1) * m ^ (k + 1) := by ring
  exact ⟨h1.trans hi.1, hi.2.trans_le h2⟩

private theorem isOrderedBlockSupport_subblocks {m K k q : ℕ} (hm : 1 ≤ m)
    (hq : (q + 1) * m ^ (k + 1) ≤ m ^ K) :
    IsOrderedBlockSupport (fun r : Fin m ↦ blockFinset m K k (q * m + r.val)) := by
  refine ⟨fun r ↦ blockFinset_nonempty hm (subblock_bound hq r), fun r₁ r₂ hr u hu v hv ↦ ?_⟩
  rw [mem_blockFinset_iff] at hu hv
  have hle : (q * m + r₁.val + 1) * m ^ k ≤ (q * m + r₂.val) * m ^ k :=
    Nat.mul_le_mul_right _ (by omega)
  exact Fin.lt_def.mpr (hu.2.trans_le (hle.trans hv.1))

private theorem disjoint_of_isOrderedBlockSupport {n m : ℕ} {S : Fin m → Finset (Fin n)}
    (hS : IsOrderedBlockSupport S) {j₁ j₂ : Fin m} (hne : j₁ ≠ j₂) :
    Disjoint (S j₁) (S j₂) := by
  rw [Finset.disjoint_left]
  intro u hu₁ hu₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact lt_irrefl u (hS.2 hlt hu₁ hu₂)
  · exact lt_irrefl u (hS.2 hgt hu₂ hu₁)

private theorem norm_toLp_top_eq_sup' {k : ℕ} (hk : 1 ≤ k) (a : Fin k → ℝ) :
    ‖WithLp.toLp ⊤ a‖ = Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun i ↦ |a i|) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  rw [PiLp.norm_eq_ciSup]
  refine le_antisymm (ciSup_le fun i ↦ ?_) (Finset.sup'_le _ _ fun i _ ↦ ?_)
  · simpa [Real.norm_eq_abs] using Finset.le_sup' (f := fun j : Fin k ↦ |a j|) (Finset.mem_univ i)
  · simpa [Real.norm_eq_abs] using le_ciSup (Finite.bddAbove_range fun j : Fin k ↦ ‖a j‖) i

private theorem norm_toLp_top_le_of_bounds {k : ℕ} (hk : 1 ≤ k) {a : Fin k → ℝ} {M : ℝ}
    (ha : ∀ i, |a i| ≤ M) : ‖WithLp.toLp ⊤ a‖ ≤ M := by
  rw [norm_toLp_top_eq_sup' hk]; exact Finset.sup'_le _ _ fun i _ ↦ ha i

private theorem norm_toLp_top_apply_le {k : ℕ} (hk : 1 ≤ k) (a : Fin k → ℝ) (i : Fin k) :
    |a i| ≤ ‖WithLp.toLp ⊤ a‖ := by
  rw [norm_toLp_top_eq_sup' hk]
  exact Finset.le_sup' (f := fun j : Fin k ↦ |a j|) (Finset.mem_univ i)

private theorem exists_abs_eq_norm_toLp_top {k : ℕ} (hk : 1 ≤ k) (a : Fin k → ℝ) :
    ∃ i₀ : Fin k, |a i₀| = ‖WithLp.toLp ⊤ a‖ := by
  rw [norm_toLp_top_eq_sup' hk]
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_mem_eq_sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun i : Fin k ↦ |a i|)
  exact ⟨i₀, hi₀.symm⟩

private theorem norm_toLp_one_eq_sum {k : ℕ} (a : Fin k → ℝ) :
    ‖WithLp.toLp 1 a‖ = ∑ i : Fin k, |a i| := by
  rw [PiLp.norm_eq_sum (p := 1) (by simp)]; simp [Real.norm_eq_abs]

private theorem continuous_finset_sum_aux {α β M : Type*} [TopologicalSpace α] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset β) (f : β → α → M)
    (hf : ∀ b ∈ s, Continuous (f b)) : Continuous (fun a ↦ ∑ b ∈ s, f b a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert x t hx ih =>
    have hx_cont := hf x (Finset.mem_insert_self x t)
    have ht_cont := ih (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
    convert hx_cont.add ht_cont using 1
    ext a; exact Finset.sum_insert hx

private theorem norm_add_sum_le_of_signs {α E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : α → E) (s : Finset α) :
    ∀ (x₀ : E) {M : ℝ},
      (∀ σ : α → Bool, ‖x₀ + ∑ i ∈ s, (if σ i then (1 : ℝ) else -1) • g i‖ ≤ M) →
      ∀ d : α → ℝ, (∀ i ∈ s, |d i| ≤ 1) → ‖x₀ + ∑ i ∈ s, d i • g i‖ ≤ M := by
  classical
  refine Finset.induction_on s (fun x₀ M hσ _ _ ↦ by simpa using hσ (fun _ ↦ true)) ?_
  intro x t hx ih x₀ M hσ d hd
  have hdx : |d x| ≤ 1 := hd x (Finset.mem_insert_self x t)
  have hdt : ∀ i ∈ t, |d i| ≤ 1 := fun i hi ↦ hd i (Finset.mem_insert_of_mem hi)
  have hpos : ‖(x₀ + g x) + ∑ i ∈ t, d i • g i‖ ≤ M := by
    refine ih (x₀ + g x) (fun σ ↦ ?_) d hdt
    have h := hσ (Function.update σ x true)
    have hsum : ∑ i ∈ insert x t,
        (if Function.update σ x true i then (1 : ℝ) else -1) • g i =
        g x + ∑ i ∈ t, (if σ i then (1 : ℝ) else -1) • g i := by
      rw [Finset.sum_insert hx]
      simp only [Function.update_self, ↓reduceIte, one_smul, add_right_inj]
      exact Finset.sum_congr rfl fun i hi ↦ by
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hx)]
    rwa [hsum, ← add_assoc] at h
  have hneg : ‖(x₀ - g x) + ∑ i ∈ t, d i • g i‖ ≤ M := by
    refine ih (x₀ - g x) (fun σ ↦ ?_) d hdt
    have h := hσ (Function.update σ x false)
    have hsum : ∑ i ∈ insert x t,
        (if Function.update σ x false i then (1 : ℝ) else -1) • g i =
        (-1 : ℝ) • g x + ∑ i ∈ t, (if σ i then (1 : ℝ) else -1) • g i := by
      rw [Finset.sum_insert hx]
      simp only [Function.update_self, Bool.false_eq_true, ↓reduceIte, add_right_inj]
      exact Finset.sum_congr rfl fun i hi ↦ by
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hx)]
    rw [hsum, neg_one_smul, ← add_assoc, ← sub_eq_add_neg] at h
    exact h
  let tpos : ℝ := (1 + d x) / 2
  let tneg : ℝ := (1 - d x) / 2
  have htpos : 0 ≤ tpos := by dsimp [tpos]; linarith [abs_le.mp hdx]
  have htneg : 0 ≤ tneg := by dsimp [tneg]; linarith [abs_le.mp hdx]
  have hconv : x₀ + ∑ i ∈ insert x t, d i • g i =
      tpos • ((x₀ + g x) + ∑ i ∈ t, d i • g i) +
        tneg • ((x₀ - g x) + ∑ i ∈ t, d i • g i) := by
    rw [Finset.sum_insert hx]; dsimp [tpos, tneg]; module
  rw [hconv]
  calc
    ‖tpos • ((x₀ + g x) + ∑ i ∈ t, d i • g i) + tneg • ((x₀ - g x) + ∑ i ∈ t, d i • g i)‖
        ≤ tpos * ‖(x₀ + g x) + ∑ i ∈ t, d i • g i‖ +
            tneg * ‖(x₀ - g x) + ∑ i ∈ t, d i • g i‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg htpos, abs_of_nonneg htneg]
    _ ≤ tpos * M + tneg * M :=
      add_le_add (mul_le_mul_of_nonneg_left hpos htpos) (mul_le_mul_of_nonneg_left hneg htneg)
    _ = M := by dsimp [tpos, tneg]; ring

private def signSupNorm {n : ℕ} {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : Fin n → E) (I : Finset (Fin n)) : ℝ :=
  Finset.univ.sup' ⟨fun _ : Fin n ↦ true, Finset.mem_univ _⟩
    fun σ : Fin n → Bool ↦ ‖∑ i ∈ I, (if σ i then (1 : ℝ) else -1) • e i‖

private theorem exists_sign_eq_signSupNorm {n : ℕ} {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (e : Fin n → E) (I : Finset (Fin n)) :
    ∃ σ : Fin n → Bool, ‖∑ i ∈ I, (if σ i then (1 : ℝ) else -1) • e i‖ = signSupNorm e I := by
  obtain ⟨σ, _, hσ⟩ := Finset.exists_mem_eq_sup'
    ⟨fun _ : Fin n ↦ true, Finset.mem_univ _⟩
    (fun σ : Fin n → Bool ↦ ‖∑ i ∈ I, (if σ i then (1 : ℝ) else -1) • e i‖)
  exact ⟨σ, hσ.symm⟩

private theorem norm_sum_le_signSupNorm {n : ℕ} {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (e : Fin n → E) (I : Finset (Fin n)) {d : Fin n → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hd : ∀ i ∈ I, |d i| ≤ R) :
    ‖∑ i ∈ I, d i • e i‖ ≤ R * signSupNorm e I := by
  rcases eq_or_lt_of_le hR with rfl | hRpos
  · have hzero : ∑ i ∈ I, d i • e i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [abs_nonpos_iff.mp (hd i hi)]
    simp [hzero]
  · have hunit : ‖∑ i ∈ I, (R⁻¹ * d i) • e i‖ ≤ signSupNorm e I := by
      have h0 := norm_add_sum_le_of_signs e I 0 (M := signSupNorm e I)
        (fun σ ↦ by
          simpa [signSupNorm] using Finset.le_sup'
            (f := fun τ : Fin n → Bool ↦ ‖∑ i ∈ I, (if τ i then (1 : ℝ) else -1) • e i‖)
            (Finset.mem_univ σ))
        (fun i ↦ R⁻¹ * d i)
        (fun i hi ↦ by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hRpos)]
          exact (mul_le_mul_of_nonneg_left (hd i hi) (inv_nonneg.mpr hRpos.le)).trans_eq
            (inv_mul_cancel₀ hRpos.ne'))
      simpa using h0
    have hscale : ∑ i ∈ I, d i • e i = R • ∑ i ∈ I, (R⁻¹ * d i) • e i := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, mul_inv_cancel_left₀ hRpos.ne']
    rw [hscale, norm_smul, Real.norm_eq_abs, abs_of_pos hRpos]
    exact mul_le_mul_of_nonneg_left hunit hRpos.le

private theorem exists_ellOne_minimizer {n : ℕ} {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (e : Fin n → E) (I : Finset (Fin n)) (hI : I.Nonempty) :
    ∃ a : Fin n → ℝ, (∀ i ∉ I, a i = 0) ∧ (∑ i ∈ I, |a i| = 1) ∧
      ∀ d : Fin n → ℝ, (∀ i ∉ I, d i = 0) →
        ‖∑ i ∈ I, a i • e i‖ * (∑ i ∈ I, |d i|) ≤ ‖∑ i ∈ I, d i • e i‖ := by
  let S₁ : Set (Fin n → ℝ) := {a | ∀ i ∉ I, a i = 0} ∩ {a | ∑ i ∈ I, |a i| = 1}
  obtain ⟨i₀, hi₀⟩ := hI
  have hS₁_ne : S₁.Nonempty := by
    refine ⟨fun i ↦ if i = i₀ then 1 else 0, fun i hi ↦ ?_, ?_⟩
    · dsimp; split_ifs with h
      · exact absurd (h ▸ hi₀) hi
      · rfl
    · have hsum : ∑ i ∈ I, |if i = i₀ then (1 : ℝ) else 0| =
          ∑ i ∈ I, if i = i₀ then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
      change ∑ i ∈ I, |if i = i₀ then (1 : ℝ) else 0| = 1
      rw [hsum, Finset.sum_ite_eq' I i₀]; simp [hi₀]
  have hS₁_cl : IsClosed S₁ := by
    refine IsClosed.inter ?_ ?_
    · have : {a : Fin n → ℝ | ∀ i ∉ I, a i = 0} =
          ⋂ (i : Fin n) (_ : i ∉ I), {a : Fin n → ℝ | a i = 0} := by ext a; simp
      rw [this]
      exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
        isClosed_eq (continuous_apply i : Continuous fun a : Fin n → ℝ ↦ a i) continuous_const
    · exact isClosed_eq
        (continuous_finset_sum_aux I (fun (i : Fin n) (a : Fin n → ℝ) ↦ |a i|) fun i _ ↦
          (continuous_apply i : Continuous fun a : Fin n → ℝ ↦ a i).abs)
        continuous_const
  have hS₁_sub : S₁ ⊆ Metric.closedBall (0 : Fin n → ℝ) 1 := by
    intro a ⟨ha0, ha1⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro j; rw [Real.norm_eq_abs]
    by_cases hj : j ∈ I
    · rw [← ha1]; exact Finset.single_le_sum (fun i _ ↦ abs_nonneg (a i)) hj
    · simp [ha0 j hj]
  have hS₁_comp : IsCompact S₁ := (isCompact_closedBall 0 1).of_isClosed_subset hS₁_cl hS₁_sub
  have hcont : Continuous (fun a : Fin n → ℝ ↦ ‖∑ i ∈ I, a i • e i‖) :=
    (continuous_finset_sum_aux I (fun (i : Fin n) (a : Fin n → ℝ) ↦ a i • e i) fun i _ ↦
      (continuous_apply i : Continuous fun a : Fin n → ℝ ↦ a i).smul continuous_const).norm
  obtain ⟨a, ⟨ha0, ha1⟩, hmin⟩ := hS₁_comp.exists_isMinOn hS₁_ne hcont.continuousOn
  refine ⟨a, ha0, ha1, fun d hd0 ↦ ?_⟩
  let t : ℝ := ∑ i ∈ I, |d i|
  have ht_nn : 0 ≤ t := Finset.sum_nonneg fun i _ ↦ abs_nonneg (d i)
  rcases eq_or_lt_of_le ht_nn with htz | ht_pos
  · rw [show ∑ i ∈ I, |d i| = t from rfl, ← htz, mul_zero]; exact norm_nonneg _
  · have hd_mem : (t⁻¹ • d) ∈ S₁ := by
      refine ⟨fun i hi ↦ by simp [hd0 i hi], ?_⟩
      have hsum : ∑ i ∈ I, |t⁻¹ * d i| = t⁻¹ * t := by
        dsimp [t]; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, abs_of_pos (inv_pos.mpr ht_pos)]
      change ∑ i ∈ I, |t⁻¹ * d i| = 1
      rw [hsum]; exact inv_mul_cancel₀ ht_pos.ne'
    have hle : ‖∑ i ∈ I, a i • e i‖ ≤ ‖∑ i ∈ I, (t⁻¹ * d i) • e i‖ := hmin hd_mem
    have hscale : ∑ i ∈ I, (t⁻¹ * d i) • e i = t⁻¹ • ∑ i ∈ I, d i • e i := by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ mul_smul _ _ _
    rw [hscale, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos)] at hle
    calc
      ‖∑ i ∈ I, a i • e i‖ * t ≤ (t⁻¹ * ‖∑ i ∈ I, d i • e i‖) * t :=
        mul_le_mul_of_nonneg_right hle ht_pos.le
      _ = ‖∑ i ∈ I, d i • e i‖ * (t⁻¹ * t) := by ring
      _ = ‖∑ i ∈ I, d i • e i‖ := by rw [inv_mul_cancel₀ ht_pos.ne', mul_one]

end PrivateHelpers

/-- **James's Finite `ℓ_∞` Block Nondistortability Theorem**: for all `m ≥ 1`, `C ≥ 1`, and
`ε > 0`, there exists `n ≥ 1` such that every sequence `e : Fin n → E` in a real normed space `E`
that is `(A, B)`-equivalent to the `ℓ_∞^n` basis with `A * B ≤ C` admits a normalized block basis
`f : Fin m → E` that is `(1 + ε)`-equivalent to the `ℓ_∞^m` basis. -/
theorem exists_ellInfty_blockBasis (m : ℕ) (hm : 1 ≤ m) (C : ℝ) (hC : 1 ≤ C)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, 1 ≤ n ∧
      ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : Fin n → E) (A B : ℝ),
        0 < A → 0 < B → A * B ≤ C →
        (∀ a : Fin n → ℝ,
          A⁻¹ * ‖WithLp.toLp ⊤ a‖ ≤ ‖∑ i, a i • e i‖ ∧
            ‖∑ i, a i • e i‖ ≤ B * ‖WithLp.toLp ⊤ a‖) →
        ∃ f : Fin m → E, IsNormalizedBlockBasis e f ∧
          ∀ b : Fin m → ℝ,
            (1 + ε)⁻¹ * ‖WithLp.toLp ⊤ b‖ ≤ ‖∑ j, b j • f j‖ ∧
              ‖∑ j, b j • f j‖ ≤ (1 + ε) * ‖WithLp.toLp ⊤ b‖ := by
  let δ : ℝ := min (1 / 2) (ε / (1 + ε))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by linarith))
  have hδ_le_eps : 1 + δ ≤ 1 + ε := by
    have : δ ≤ ε / (1 + ε) := min_le_right _ _
    linarith [div_le_self hε.le (show (1 : ℝ) ≤ 1 + ε by linarith)]
  have hδ_lower : (1 + ε)⁻¹ ≤ 1 - δ := by
    have : δ ≤ ε / (1 + ε) := min_le_right _ _
    have : 1 - ε / (1 + ε) = (1 + ε)⁻¹ := by
      field_simp [show (1 + ε : ℝ) ≠ 0 by linarith]; ring
    linarith
  obtain ⟨K, hK1, hK⟩ := exists_pow_gt_of_pos hδ_pos hC
  have hn : 1 ≤ m ^ K := hm.trans (Nat.le_self_pow (by omega) m)
  refine ⟨m ^ K, hn, fun {E} _ _ e A B hA hB hAB he ↦ ?_⟩
  have hlow_block : ∀ I : Finset (Fin (m ^ K)), I.Nonempty → A⁻¹ ≤ signSupNorm e I := by
    intro I ⟨i₀, hi₀⟩
    let a : Fin (m ^ K) → ℝ := fun i ↦ if i ∈ I then 1 else 0
    have ha_norm : ‖WithLp.toLp ⊤ a‖ = 1 := by
      refine le_antisymm (norm_toLp_top_le_of_bounds hn fun i ↦ ?_) ?_
      · dsimp [a]; split_ifs <;> norm_num
      · simpa [a, hi₀] using norm_toLp_top_apply_le hn a i₀
    have hsum : ∑ i : Fin (m ^ K), a i • e i =
        ∑ i ∈ I, (if (fun _ : Fin (m ^ K) ↦ true) i then (1 : ℝ) else -1) • e i := by
      dsimp [a]; simp [ite_smul]
    have h1 := (he a).1
    rw [ha_norm, mul_one, hsum] at h1
    exact h1.trans (Finset.le_sup'
      (f := fun σ : Fin (m ^ K) → Bool ↦ ‖∑ i ∈ I, (if σ i then (1 : ℝ) else -1) • e i‖)
      (Finset.mem_univ (fun _ ↦ true)))
  have hupp_block : ∀ I : Finset (Fin (m ^ K)), signSupNorm e I ≤ B := by
    intro I
    refine Finset.sup'_le _ _ fun σ _ ↦ ?_
    let a : Fin (m ^ K) → ℝ := fun i ↦ if i ∈ I then (if σ i then 1 else -1) else 0
    have ha_le : ‖WithLp.toLp ⊤ a‖ ≤ 1 := by
      refine norm_toLp_top_le_of_bounds hn fun i ↦ ?_
      dsimp [a]; split_ifs <;> norm_num
    have hsum : ∑ i ∈ I, (if σ i then (1 : ℝ) else -1) • e i = ∑ i : Fin (m ^ K), a i • e i := by
      symm; dsimp [a]; simp [ite_smul, Finset.sum_ite]
    rw [hsum]
    exact (he a).2.trans (mul_le_of_le_one_right hB.le ha_le)
  have hrec : ∀ k q : ℕ, (q + 1) * m ^ k ≤ m ^ K →
      signSupNorm e (blockFinset m K k q) < (1 + δ) ^ k * A⁻¹ →
      ∃ f : Fin m → E, IsNormalizedBlockBasis e f ∧
        ∀ b : Fin m → ℝ,
          (1 + ε)⁻¹ * ‖WithLp.toLp ⊤ b‖ ≤ ‖∑ j, b j • f j‖ ∧
            ‖∑ j, b j • f j‖ ≤ (1 + ε) * ‖WithLp.toLp ⊤ b‖ := by
    intro k
    induction k with
    | zero =>
      intro q hq hlt
      simp only [pow_zero, one_mul] at hlt
      exact absurd (hlow_block _ (blockFinset_nonempty hm hq)) (not_le_of_gt hlt)
    | succ k ih =>
      intro q hq hlt
      let I := blockFinset m K (k + 1) q
      let S : Fin m → Finset (Fin (m ^ K)) := fun r ↦ blockFinset m K k (q * m + r.val)
      have hS_ord : IsOrderedBlockSupport S := isOrderedBlockSupport_subblocks hm hq
      let L : ℝ := signSupNorm e I
      by_cases hdrop : ∃ r : Fin m, signSupNorm e (S r) ≤ (1 + δ)⁻¹ * L
      · obtain ⟨r, hr⟩ := hdrop
        refine ih (q * m + r.val) (subblock_bound hq r) (hr.trans_lt ?_)
        have hpos : (0 : ℝ) < 1 + δ := by linarith
        calc
          (1 + δ)⁻¹ * L < (1 + δ)⁻¹ * ((1 + δ) ^ (k + 1) * A⁻¹) :=
            mul_lt_mul_of_pos_left hlt (inv_pos.mpr hpos)
          _ = (1 + δ) ^ k * A⁻¹ := by rw [pow_succ']; field_simp [hpos.ne']
      · push Not at hdrop
        choose σ hσ using fun r : Fin m ↦ exists_sign_eq_signSupNorm e (S r)
        let v : Fin m → E := fun r ↦ ∑ i ∈ S r, (if σ r i then (1 : ℝ) else -1) • e i
        have hv_pos : ∀ r : Fin m, 0 < ‖v r‖ := fun r ↦ by
          have hlow := hlow_block (S r) (hS_ord.1 r)
          rw [← hσ r] at hlow
          exact (inv_pos.mpr hA).trans_le hlow
        have hv_gt : ∀ r : Fin m, (1 + δ)⁻¹ * L < ‖v r‖ := fun r ↦ by
          dsimp [v]; rw [hσ r]; exact hdrop r
        have hL_pos : 0 < L := (inv_pos.mpr hA).trans_le (hlow_block I (blockFinset_nonempty hm hq))
        let f : Fin m → E := fun r ↦ ‖v r‖⁻¹ • v r
        have hf_norm : ∀ r : Fin m, ‖f r‖ = 1 := fun r ↦ by
          dsimp [f]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hv_pos r)),
            inv_mul_cancel₀ (hv_pos r).ne']
        let c : Fin (m ^ K) → ℝ := fun i ↦
          ∑ r : Fin m, if i ∈ S r then ‖v r‖⁻¹ * (if σ r i then 1 else -1) else 0
        have hc_on : ∀ (r : Fin m) {i : Fin (m ^ K)}, i ∈ S r →
            c i = ‖v r‖⁻¹ * (if σ r i then 1 else -1) := fun r i hi ↦ by
          dsimp [c]
          rw [Finset.sum_eq_single r]
          · simp [hi]
          · intro r' _ hr'
            simp [Finset.disjoint_left.mp (disjoint_of_isOrderedBlockSupport hS_ord hr'.symm) hi]
          · simp
        have hf_eq : ∀ r : Fin m, f r = ∑ i ∈ S r, c i • e i := fun r ↦ by
          dsimp [f, v]; rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun i hi ↦ by rw [hc_on r hi, mul_smul]
        have hcomb : ∀ y : Fin m → ℝ, ∀ M : ℝ, 0 ≤ M → (∀ r, |y r| ≤ M) →
            ‖∑ r : Fin m, y r • f r‖ ≤ (1 + δ) * M := by
          intro y M hM hy
          let d : Fin (m ^ K) → ℝ := fun i ↦ ∑ r : Fin m, if i ∈ S r then y r * c i else 0
          have hd_on : ∀ (r : Fin m) {i : Fin (m ^ K)}, i ∈ S r → d i = y r * c i :=
            fun r i hi ↦ by
              dsimp [d]; rw [Finset.sum_eq_single r]
              · simp [hi]
              · intro r' _ hr'
                simp [Finset.disjoint_left.mp
                  (disjoint_of_isOrderedBlockSupport hS_ord hr'.symm) hi]
              · simp
          have hsubI : Finset.univ.biUnion S ⊆ I :=
            Finset.biUnion_subset.mpr fun r _ ↦ subblock_subset r
          have hsum_eq : ∑ r : Fin m, y r • f r = ∑ i ∈ I, d i • e i := by
            have hbi : ∑ r : Fin m, y r • f r = ∑ i ∈ Finset.univ.biUnion S, d i • e i := by
              rw [Finset.sum_biUnion
                (fun _ _ _ _ hne ↦ disjoint_of_isOrderedBlockSupport hS_ord hne)]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [hf_eq r, Finset.smul_sum]
              exact Finset.sum_congr rfl fun i hi ↦ by rw [hd_on r hi, mul_smul]
            rw [hbi, ← Finset.sum_subset hsubI]
            intro i _ hi_not
            have hd0 : d i = 0 := Finset.sum_eq_zero fun r _ ↦ by
              have : i ∉ S r := fun h ↦ hi_not (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, h⟩)
              simp [this]
            simp [hd0]
          have hd_bound : ∀ i ∈ I, |d i| ≤ (1 + δ) * M * L⁻¹ := by
            intro i _
            by_cases hex : ∃ r : Fin m, i ∈ S r
            · obtain ⟨r, hiSr⟩ := hex
              rw [hd_on r hiSr, hc_on r hiSr, abs_mul, abs_mul,
                abs_of_pos (inv_pos.mpr (hv_pos r))]
              have hsign : |if σ r i then (1 : ℝ) else -1| = 1 := by split_ifs <;> norm_num
              rw [hsign, mul_one]
              have hpos1 : 0 < (1 + δ)⁻¹ * L := mul_pos (inv_pos.mpr (by linarith)) hL_pos
              have hvinv : ‖v r‖⁻¹ ≤ (1 + δ) * L⁻¹ := by
                simpa [mul_inv, mul_comm] using (inv_le_inv₀ (hv_pos r) hpos1).mpr (hv_gt r).le
              calc
                |y r| * ‖v r‖⁻¹ ≤ M * ((1 + δ) * L⁻¹) :=
                  mul_le_mul (hy r) hvinv (inv_nonneg.mpr (norm_nonneg _)) hM
                _ = (1 + δ) * M * L⁻¹ := by ring
            · push Not at hex
              have hd0 : d i = 0 := Finset.sum_eq_zero fun r _ ↦ by simp [hex r]
              rw [hd0, abs_zero]; positivity
          rw [hsum_eq]
          calc
            ‖∑ i ∈ I, d i • e i‖ ≤ ((1 + δ) * M * L⁻¹) * L :=
              norm_sum_le_signSupNorm e I (by positivity) hd_bound
            _ = (1 + δ) * M := by field_simp [hL_pos.ne']
        refine ⟨f, ⟨hf_norm, S, c, hS_ord, hf_eq⟩, fun b ↦ ?_⟩
        let N : ℝ := ‖WithLp.toLp ⊤ b‖
        have hN_nn : 0 ≤ N := norm_nonneg _
        have hupp : ‖∑ j, b j • f j‖ ≤ (1 + δ) * N :=
          hcomb b N hN_nn (norm_toLp_top_apply_le hm b)
        refine ⟨?_, hupp.trans (mul_le_mul_of_nonneg_right hδ_le_eps hN_nn)⟩
        obtain ⟨r₀, hr₀⟩ := exists_abs_eq_norm_toLp_top hm b
        let b' : Fin m → ℝ := fun r ↦ if r = r₀ then b r else -b r
        have hb'_le : ∀ r, |b' r| ≤ N := fun r ↦ by
          have hb : |b r| ≤ N := norm_toLp_top_apply_le hm b r
          dsimp [b']; split_ifs <;> simpa using hb
        have hupp' : ‖∑ j, b' j • f j‖ ≤ (1 + δ) * N := hcomb b' N hN_nn hb'_le
        have hadd : (∑ j, b j • f j) + (∑ j, b' j • f j) = (2 * b r₀) • f r₀ := by
          rw [← Finset.sum_add_distrib]
          have : ∀ j : Fin m, b j • f j + b' j • f j =
              if j = r₀ then (2 * b r₀) • f r₀ else 0 := fun j ↦ by
            dsimp [b']; split_ifs with hj
            · subst hj; rw [← add_smul]; ring_nf
            · rw [neg_smul, add_neg_cancel]
          simp [this]
        have h2N : 2 * N = ‖(2 * b r₀) • f r₀‖ := by
          rw [norm_smul, hf_norm r₀, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos, hr₀]
        have hnorm_sum : 2 * N ≤ ‖∑ j, b j • f j‖ + ‖∑ j, b' j • f j‖ := by
          rw [h2N, ← hadd]; exact norm_add_le _ _
        have h1mδ : (1 - δ) * N ≤ ‖∑ j, b j • f j‖ := by linarith
        exact (mul_le_mul_of_nonneg_right hδ_lower hN_nn).trans h1mδ
  refine hrec K 0 (by simp) ((hupp_block _).trans_lt ?_)
  have hAB_le : B ≤ C * A⁻¹ := (le_mul_inv_iff₀ hA).mpr (by linarith [mul_comm A B])
  exact hAB_le.trans_lt (mul_lt_mul_of_pos_right hK (inv_pos.mpr hA))

/-- **James's Finite `ℓ_1` Block Nondistortability Theorem**: for all `m ≥ 1`, `C ≥ 1`, and
`ε > 0`, there exists `n ≥ 1` such that every sequence `e : Fin n → E` in a real normed space `E`
that is `(A, B)`-equivalent to the `ℓ_1^n` basis with `A * B ≤ C` admits a normalized block basis
`f : Fin m → E` that is `(1 + ε)`-equivalent to the `ℓ_1^m` basis. -/
theorem exists_ellOne_blockBasis (m : ℕ) (hm : 1 ≤ m) (C : ℝ) (hC : 1 ≤ C)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, 1 ≤ n ∧
      ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : Fin n → E) (A B : ℝ),
        0 < A → 0 < B → A * B ≤ C →
        (∀ a : Fin n → ℝ,
          A⁻¹ * ‖WithLp.toLp 1 a‖ ≤ ‖∑ i, a i • e i‖ ∧
            ‖∑ i, a i • e i‖ ≤ B * ‖WithLp.toLp 1 a‖) →
        ∃ f : Fin m → E, IsNormalizedBlockBasis e f ∧
          ∀ b : Fin m → ℝ,
            (1 + ε)⁻¹ * ‖WithLp.toLp 1 b‖ ≤ ‖∑ j, b j • f j‖ ∧
              ‖∑ j, b j • f j‖ ≤ (1 + ε) * ‖WithLp.toLp 1 b‖ := by
  obtain ⟨K, hK1, hK⟩ := exists_pow_gt_of_pos hε hC
  have hn : 1 ≤ m ^ K := hm.trans (Nat.le_self_pow (by omega) m)
  refine ⟨m ^ K, hn, fun {E} _ _ e A B hA hB hAB he ↦ ?_⟩
  choose aMin haMin_zero haMin_sum haMin_min using
    fun (I : Finset (Fin (m ^ K))) (hI : I.Nonempty) ↦ exists_ellOne_minimizer e I hI
  let μ : ∀ I : Finset (Fin (m ^ K)), I.Nonempty → ℝ :=
    fun I hI ↦ ‖∑ i ∈ I, aMin I hI i • e i‖
  have hμ_low : ∀ I hI, A⁻¹ ≤ μ I hI := by
    intro I hI
    have hnorm1 : ‖WithLp.toLp 1 (aMin I hI)‖ = 1 := by
      rw [norm_toLp_one_eq_sum]
      have hsub : ∑ i : Fin (m ^ K), |aMin I hI i| = ∑ i ∈ I, |aMin I hI i| := by
        symm; exact Finset.sum_subset (Finset.subset_univ I) fun i _ hi ↦ by
          simp [haMin_zero I hI i hi]
      rw [hsub, haMin_sum I hI]
    have hsum : ∑ i : Fin (m ^ K), aMin I hI i • e i = ∑ i ∈ I, aMin I hI i • e i := by
      symm; exact Finset.sum_subset (Finset.subset_univ I) fun i _ hi ↦ by
        simp [haMin_zero I hI i hi]
    have h1 := (he (aMin I hI)).1
    rwa [hnorm1, mul_one, hsum] at h1
  have hμ_upp : ∀ I hI, μ I hI ≤ B := by
    intro I ⟨i₀, hi₀⟩
    let d : Fin (m ^ K) → ℝ := fun i ↦ if i = i₀ then 1 else 0
    have hd0 : ∀ i ∉ I, d i = 0 := fun i hi ↦ by
      dsimp [d]; split_ifs with h
      · exact absurd (h ▸ hi₀) hi
      · rfl
    have hd_sum : ∑ i ∈ I, |d i| = 1 := by
      have : ∑ i ∈ I, |d i| = ∑ i ∈ I, if i = i₀ then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun i _ ↦ by dsimp [d]; split_ifs <;> simp
      rw [this, Finset.sum_ite_eq' I i₀]; simp [hi₀]
    have hmin := haMin_min I ⟨i₀, hi₀⟩ d hd0
    rw [hd_sum, mul_one] at hmin
    have hd_lp : ‖WithLp.toLp 1 d‖ ≤ 1 := by
      rw [norm_toLp_one_eq_sum]
      have : ∑ i : Fin (m ^ K), |d i| = ∑ i ∈ I, |d i| := by
        symm; exact Finset.sum_subset (Finset.subset_univ I) fun i _ hi ↦ by simp [hd0 i hi]
      rw [this, hd_sum]
    have hd_vec : ∑ i ∈ I, d i • e i = ∑ i : Fin (m ^ K), d i • e i :=
      Finset.sum_subset (Finset.subset_univ I) fun i _ hi ↦ by simp [hd0 i hi]
    rw [hd_vec] at hmin
    exact hmin.trans ((he d).2.trans (mul_le_of_le_one_right hB.le hd_lp))
  have hrec : ∀ k q : ℕ, (hq : (q + 1) * m ^ k ≤ m ^ K) →
      B < (1 + ε) ^ k * μ (blockFinset m K k q) (blockFinset_nonempty hm hq) →
      ∃ f : Fin m → E, IsNormalizedBlockBasis e f ∧
        ∀ b : Fin m → ℝ,
          (1 + ε)⁻¹ * ‖WithLp.toLp 1 b‖ ≤ ‖∑ j, b j • f j‖ ∧
            ‖∑ j, b j • f j‖ ≤ (1 + ε) * ‖WithLp.toLp 1 b‖ := by
    intro k
    induction k with
    | zero =>
      intro q hq hgt
      simp only [pow_zero, one_mul] at hgt
      exact absurd (hμ_upp _ _) (not_le_of_gt hgt)
    | succ k ih =>
      intro q hq hgt
      let I := blockFinset m K (k + 1) q
      have hI_ne := blockFinset_nonempty hm hq
      let L : ℝ := μ I hI_ne
      let S : Fin m → Finset (Fin (m ^ K)) := fun r ↦ blockFinset m K k (q * m + r.val)
      have hS_ord : IsOrderedBlockSupport S := isOrderedBlockSupport_subblocks hm hq
      by_cases hjump : ∃ r : Fin m,
          (1 + ε) * L ≤ μ (S r) (blockFinset_nonempty hm (subblock_bound hq r))
      · obtain ⟨r, hr⟩ := hjump
        refine ih (q * m + r.val) (subblock_bound hq r) ?_
        calc
          B < (1 + ε) ^ (k + 1) * L := hgt
          _ = (1 + ε) ^ k * ((1 + ε) * L) := by rw [pow_succ]; ring
          _ ≤ (1 + ε) ^ k * μ (S r) _ :=
            mul_le_mul_of_nonneg_left hr (pow_nonneg (by linarith) k)
      · push Not at hjump
        let hSr_ne : ∀ r : Fin m, (S r).Nonempty :=
          fun r ↦ blockFinset_nonempty hm (subblock_bound hq r)
        let v : Fin m → E := fun r ↦ ∑ i ∈ S r, aMin (S r) (hSr_ne r) i • e i
        have hv_pos : ∀ r : Fin m, 0 < ‖v r‖ := fun r ↦
          (inv_pos.mpr hA).trans_le (hμ_low (S r) (hSr_ne r))
        have hv_lt : ∀ r : Fin m, ‖v r‖ < (1 + ε) * L := fun r ↦ hjump r
        have hL_pos : 0 < L := (inv_pos.mpr hA).trans_le (hμ_low I hI_ne)
        let f : Fin m → E := fun r ↦ ‖v r‖⁻¹ • v r
        have hf_norm : ∀ r : Fin m, ‖f r‖ = 1 := fun r ↦ by
          dsimp [f]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hv_pos r)),
            inv_mul_cancel₀ (hv_pos r).ne']
        let c : Fin (m ^ K) → ℝ := fun i ↦
          ∑ r : Fin m, if i ∈ S r then ‖v r‖⁻¹ * aMin (S r) (hSr_ne r) i else 0
        have hc_on : ∀ (r : Fin m) {i : Fin (m ^ K)}, i ∈ S r →
            c i = ‖v r‖⁻¹ * aMin (S r) (hSr_ne r) i := fun r i hi ↦ by
          dsimp [c]; rw [Finset.sum_eq_single r]
          · simp [hi]
          · intro r' _ hr'
            simp [Finset.disjoint_left.mp (disjoint_of_isOrderedBlockSupport hS_ord hr'.symm) hi]
          · simp
        have hf_eq : ∀ r : Fin m, f r = ∑ i ∈ S r, c i • e i := fun r ↦ by
          dsimp [f, v]; rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun i hi ↦ by rw [hc_on r hi, mul_smul]
        refine ⟨f, ⟨hf_norm, S, c, hS_ord, hf_eq⟩, fun b ↦ ⟨?_, ?_⟩⟩
        · let d : Fin (m ^ K) → ℝ := fun i ↦ ∑ r : Fin m, if i ∈ S r then b r * c i else 0
          have hd_on : ∀ (r : Fin m) {i : Fin (m ^ K)}, i ∈ S r → d i = b r * c i :=
            fun r i hi ↦ by
              dsimp [d]; rw [Finset.sum_eq_single r]
              · simp [hi]
              · intro r' _ hr'
                simp [Finset.disjoint_left.mp
                  (disjoint_of_isOrderedBlockSupport hS_ord hr'.symm) hi]
              · simp
          have hd_out_bi : ∀ i, i ∉ Finset.univ.biUnion S → d i = 0 := fun i hi ↦
            Finset.sum_eq_zero fun r _ ↦ by
              have : i ∉ S r := fun h ↦ hi (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, h⟩)
              simp [this]
          have hsubI : Finset.univ.biUnion S ⊆ I :=
            Finset.biUnion_subset.mpr fun r _ ↦ subblock_subset r
          have hd0 : ∀ i ∉ I, d i = 0 := fun i hi ↦ hd_out_bi i (fun hbi ↦ hi (hsubI hbi))
          have hvec_eq : ∑ j : Fin m, b j • f j = ∑ i ∈ I, d i • e i := by
            have hbi : ∑ j : Fin m, b j • f j = ∑ i ∈ Finset.univ.biUnion S, d i • e i := by
              rw [Finset.sum_biUnion
                (fun _ _ _ _ hne ↦ disjoint_of_isOrderedBlockSupport hS_ord hne)]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [hf_eq r, Finset.smul_sum]
              exact Finset.sum_congr rfl fun i hi ↦ by rw [hd_on r hi, mul_smul]
            rw [hbi, ← Finset.sum_subset hsubI]
            exact fun i _ hi_not ↦ by simp [hd_out_bi i hi_not]
          have hd_l1 : ∑ i ∈ I, |d i| = ∑ r : Fin m, |b r| * ‖v r‖⁻¹ := by
            rw [← Finset.sum_subset hsubI (fun i _ hi ↦ by simp [hd_out_bi i hi]),
              Finset.sum_biUnion (fun _ _ _ _ hne ↦ disjoint_of_isOrderedBlockSupport hS_ord hne)]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            have hblock_l1 : ∑ i ∈ S r, |d i| =
                |b r| * ‖v r‖⁻¹ * ∑ i ∈ S r, |aMin (S r) (hSr_ne r) i| := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              rw [hd_on r hi, hc_on r hi, abs_mul, abs_mul,
                abs_of_pos (inv_pos.mpr (hv_pos r)), mul_assoc]
            rw [hblock_l1, haMin_sum (S r) (hSr_ne r), mul_one]
          have hmin := haMin_min I hI_ne d hd0
          rw [← hvec_eq, hd_l1] at hmin
          have hvinv : ∀ r : Fin m, ((1 + ε) * L)⁻¹ ≤ ‖v r‖⁻¹ := fun r ↦
            (inv_le_inv₀ (mul_pos (by linarith) hL_pos) (hv_pos r)).mpr (hv_lt r).le
          have hsum_ge : (∑ r : Fin m, |b r| * ((1 + ε) * L)⁻¹) ≤
              ∑ r : Fin m, |b r| * ‖v r‖⁻¹ :=
            Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hvinv r) (abs_nonneg _)
          rw [norm_toLp_one_eq_sum]
          calc
            (1 + ε)⁻¹ * ∑ j : Fin m, |b j|
                = L * ∑ r : Fin m, |b r| * ((1 + ε) * L)⁻¹ := by
              rw [← Finset.sum_mul, mul_inv]
              field_simp [hL_pos.ne', show (1 + ε : ℝ) ≠ 0 by linarith]
            _ ≤ L * ∑ r : Fin m, |b r| * ‖v r‖⁻¹ :=
              mul_le_mul_of_nonneg_left hsum_ge hL_pos.le
            _ ≤ ‖∑ j : Fin m, b j • f j‖ := hmin
        · rw [norm_toLp_one_eq_sum]
          have htri : ‖∑ j : Fin m, b j • f j‖ ≤ ∑ j : Fin m, |b j| :=
            (norm_sum_le _ _).trans_eq <| Finset.sum_congr rfl fun j _ ↦ by
              rw [norm_smul, hf_norm j, mul_one, Real.norm_eq_abs]
          exact htri.trans
            (le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by linarith))
  refine hrec K 0 (by simp) ?_
  have hlow_top := hμ_low (blockFinset m K K 0) (blockFinset_nonempty hm (by simp))
  have hAB_le : B ≤ C * A⁻¹ := (le_mul_inv_iff₀ hA).mpr (by linarith [mul_comm A B])
  exact (hAB_le.trans_lt (mul_lt_mul_of_pos_right hK (inv_pos.mpr hA))).trans_le
    (mul_le_mul_of_nonneg_left hlow_top (pow_nonneg (by linarith) K))

/-- **Euclidean Two-Block Sharpness**: for every `n ≥ 2`, the canonical orthonormal basis of
`EuclideanSpace ℝ (Fin n)` admits normalized two-block sequences, yet admits no normalized
two-block sequence that is `(6 / 5)`-equivalent to `ℓ_1^2`. -/
theorem not_exists_ellOne_two_block_euclidean {n : ℕ} (hn : 2 ≤ n) :
    (∃ f : Fin 2 → EuclideanSpace ℝ (Fin n),
        IsNormalizedBlockBasis (EuclideanSpace.basisFun (Fin n) ℝ) f) ∧
      ¬ ∃ f : Fin 2 → EuclideanSpace ℝ (Fin n),
        IsNormalizedBlockBasis (EuclideanSpace.basisFun (Fin n) ℝ) f ∧
          ∀ b : Fin 2 → ℝ,
            (6 / 5 : ℝ)⁻¹ * ‖WithLp.toLp 1 b‖ ≤ ‖∑ j, b j • f j‖ ∧
              ‖∑ j, b j • f j‖ ≤ (6 / 5 : ℝ) * ‖WithLp.toLp 1 b‖ := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  have he_orth : Orthonormal ℝ e := e.orthonormal
  refine ⟨?_, ?_⟩
  · let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    let S : Fin 2 → Finset (Fin n) := fun j ↦ if j = 0 then {i₀} else {i₁}
    refine ⟨fun j ↦ if j = 0 then e i₀ else e i₁, fun j ↦ ?_, S, fun _ ↦ 1, ?_, fun j ↦ ?_⟩
    · by_cases hj : j = 0 <;> simp [hj, he_orth.1]
    · refine ⟨fun j ↦ by by_cases hj : j = 0 <;> simp [S, hj], fun j₁ j₂ hj u hu v hv ↦ ?_⟩
      have hj₁ : j₁ = 0 := Fin.ext (by omega)
      have hj₂ : j₂ ≠ 0 := by intro h; subst h; exact absurd hj (by omega)
      have hu0 : u = i₀ := by simpa [S, hj₁] using hu
      have hv1 : v = i₁ := by simpa [S, hj₂] using hv
      rw [hu0, hv1]; exact Fin.lt_def.mpr Nat.zero_lt_one
    · by_cases hj : j = 0 <;> simp [S, hj, e]
  · rintro ⟨f, ⟨hf_norm, S, c, hS_ord, hf_eq⟩, h_equiv⟩
    have horth : inner ℝ (f 0) (f 1) = 0 := by
      rw [hf_eq 0, hf_eq 1, sum_inner]
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      rw [inner_sum]
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have huv : u ≠ v := (hS_ord.2 (by decide : (0 : Fin 2) < 1) hu hv).ne
      rw [real_inner_smul_left, real_inner_smul_right, he_orth.2 huv, mul_zero, mul_zero]
    have hnorm_sq : ‖f 0 + f 1‖ ^ 2 = 2 := by
      rw [norm_add_sq_real, hf_norm 0, hf_norm 1, horth]; norm_num
    let b : Fin 2 → ℝ := fun _ ↦ 1
    have hb_norm : ‖WithLp.toLp 1 b‖ = 2 := by
      rw [norm_toLp_one_eq_sum]; simp [b]
    have hb_sum : ∑ j : Fin 2, b j • f j = f 0 + f 1 := by
      simp [b, Fin.sum_univ_two]
    have hlow := (h_equiv b).1
    rw [hb_norm, hb_sum] at hlow
    have h53 : (5 / 3 : ℝ) ≤ ‖f 0 + f 1‖ := by linarith
    have hsq : (5 / 3 : ℝ) ^ 2 ≤ ‖f 0 + f 1‖ ^ 2 := by nlinarith
    linarith [hnorm_sq, hsq]

private lemma norm_toLp_eq_sum_rpow {n : ℕ} {p : ℝ} (hp : 0 < p) (a : Fin n → ℝ) :
    ‖WithLp.toLp (ENNReal.ofReal p) a‖ = (∑ i : Fin n, |a i| ^ p) ^ (1 / p) := by
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  rw [PiLp.norm_eq_sum (by rw [htoReal]; exact hp)]
  simp [htoReal]

/-- Deduction of Krivine's finite `ℓ_p` (`1 < p < ∞`) block theorem for arbitrary normed spaces
from the coordinate-space theorem `PaperLib.exists_lp_finite_block_equiv`. -/
private theorem exists_lp_blockBasis_of_gt_one {p : ℝ} (hp : 1 < p)
    {m : ℕ} (hm : 1 ≤ m) {C : ℝ} (hC : 1 ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 1 ≤ n ∧
      ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : Fin n → E) (A B : ℝ),
        0 < A → 0 < B → A * B ≤ C →
        (∀ a : Fin n → ℝ,
          A⁻¹ * ‖WithLp.toLp (ENNReal.ofReal p) a‖ ≤ ‖∑ i, a i • e i‖ ∧
            ‖∑ i, a i • e i‖ ≤ B * ‖WithLp.toLp (ENNReal.ofReal p) a‖) →
        ∃ f : Fin m → E, IsNormalizedBlockBasis e f ∧
          ∀ b : Fin m → ℝ,
            (1 + ε)⁻¹ * ‖WithLp.toLp (ENNReal.ofReal p) b‖ ≤ ‖∑ j, b j • f j‖ ∧
              ‖∑ j, b j • f j‖ ≤ (1 + ε) * ‖WithLp.toLp (ENNReal.ofReal p) b‖ := by
  have hp_pos : 0 < p := by linarith
  have hC_pos : 0 < C := by linarith
  obtain ⟨n, hn, hcoord⟩ := PaperLib.exists_lp_finite_block_equiv hp hm hC hε
  refine ⟨n, hn, fun {E} _ _ e A B hA hB hAB heq ↦ ?_⟩
  let ν : (Fin n → ℝ) → ℝ := fun a ↦ B⁻¹ * ‖∑ i : Fin n, a i • e i‖
  have hν0 : ν 0 = 0 := by simp [ν]
  have hνsmul : ∀ (c : ℝ) (a : Fin n → ℝ), ν (c • a) = |c| * ν a := fun c a ↦ by
    dsimp [ν]
    have hsum : ∑ i : Fin n, (c * a i) • e i = c • ∑ i : Fin n, a i • e i := by
      simp only [mul_smul, Finset.smul_sum]
    rw [hsum, norm_smul, Real.norm_eq_abs]; ring
  have hνtri : ∀ a b : Fin n → ℝ, ν (a + b) ≤ ν a + ν b := fun a b ↦ by
    dsimp [ν]
    have hsum : ∑ i : Fin n, (a i + b i) • e i =
        (∑ i : Fin n, a i • e i) + ∑ i : Fin n, b i • e i := by
      simp only [add_smul, Finset.sum_add_distrib]
    rw [hsum, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (inv_nonneg.2 hB.le)
  have hνlo : ∀ a : Fin n → ℝ, C⁻¹ * (∑ i : Fin n, |a i| ^ p) ^ (1 / p) ≤ ν a := fun a ↦ by
    have ⟨hlo, _⟩ := heq a
    rw [norm_toLp_eq_sum_rpow hp_pos] at hlo
    have hCinv : C⁻¹ ≤ B⁻¹ * A⁻¹ := by
      rw [← mul_inv, mul_comm B A]
      exact (inv_le_inv₀ hC_pos (mul_pos hA hB)).2 hAB
    have hnn : 0 ≤ (∑ i : Fin n, |a i| ^ p) ^ (1 / p) :=
      Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p) _
    calc C⁻¹ * (∑ i : Fin n, |a i| ^ p) ^ (1 / p)
        ≤ (B⁻¹ * A⁻¹) * (∑ i : Fin n, |a i| ^ p) ^ (1 / p) :=
          mul_le_mul_of_nonneg_right hCinv hnn
      _ = B⁻¹ * (A⁻¹ * (∑ i : Fin n, |a i| ^ p) ^ (1 / p)) := by ring
      _ ≤ B⁻¹ * ‖∑ i : Fin n, a i • e i‖ := mul_le_mul_of_nonneg_left hlo (inv_nonneg.2 hB.le)
  have hνup : ∀ a : Fin n → ℝ, ν a ≤ (∑ i : Fin n, |a i| ^ p) ^ (1 / p) := fun a ↦ by
    have ⟨_, hhi⟩ := heq a
    rw [norm_toLp_eq_sum_rpow hp_pos] at hhi
    calc B⁻¹ * ‖∑ i : Fin n, a i • e i‖
        ≤ B⁻¹ * (B * (∑ i : Fin n, |a i| ^ p) ^ (1 / p)) :=
          mul_le_mul_of_nonneg_left hhi (inv_nonneg.2 hB.le)
      _ = (∑ i : Fin n, |a i| ^ p) ^ (1 / p) := by
          rw [← mul_assoc, inv_mul_cancel₀ hB.ne', one_mul]
  obtain ⟨S, c, hS_ne, hS_ord, hS_norm, hS_eq⟩ :=
    hcoord ν hν0 hνsmul hνtri (fun a ↦ ⟨hνlo a, hνup a⟩)
  let f : Fin m → E := fun j ↦ ∑ i ∈ S j, (B⁻¹ * c i) • e i
  have hf_norm : ∀ j : Fin m, ‖f j‖ = 1 := fun j ↦ by
    have hj := hS_norm j
    dsimp [ν] at hj
    have hsum : ∑ i : Fin n, (if i ∈ S j then c i else 0) • e i =
        ∑ i ∈ S j, c i • e i := by
      simp_rw [ite_smul, zero_smul]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext i; simp
    rw [hsum] at hj
    have hfj : f j = B⁻¹ • ∑ i ∈ S j, c i • e i := by
      dsimp [f]; rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by rw [mul_smul]
    rw [hfj, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hB)]
    exact hj
  have hf_block : IsNormalizedBlockBasis e f :=
    ⟨hf_norm, S, fun i ↦ B⁻¹ * c i, ⟨hS_ne, fun _ _ hj _ hu _ hv ↦ hS_ord hj _ hu _ hv⟩,
      fun _ ↦ rfl⟩
  refine ⟨f, hf_block, fun b ↦ ?_⟩
  have hcomb : ‖∑ j : Fin m, b j • f j‖ =
      ν (fun i ↦ ∑ j : Fin m, if i ∈ S j then b j * c i else 0) := by
    dsimp [ν, f]
    have hsum : ∑ j : Fin m, b j • ∑ i ∈ S j, (B⁻¹ * c i) • e i =
        B⁻¹ • ∑ i : Fin n, (∑ j : Fin m, if i ∈ S j then b j * c i else 0) • e i := by
      have h1 : ∀ j : Fin m, b j • ∑ i ∈ S j, (B⁻¹ * c i) • e i =
          ∑ i : Fin n, (if i ∈ S j then B⁻¹ * (b j * c i) else 0) • e i := fun j ↦ by
        simp_rw [ite_smul, zero_smul]
        rw [Finset.smul_sum, ← Finset.sum_filter]
        have hflt : Finset.univ.filter (fun i : Fin n ↦ i ∈ S j) = S j := by ext i; simp
        rw [hflt]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_smul]; congr 1; ring
      simp_rw [h1]
      rw [Finset.sum_comm, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_smul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hi : i ∈ S j <;> simp [hi, mul_smul]
    rw [hsum, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hB)]
  rw [hcomb, norm_toLp_eq_sum_rpow hp_pos]
  exact hS_eq b

/-- **Krivine's Finite `ℓ_p` Block Theorem** (J.-L. Krivine, *Ann. of Math.* (2) 104 (1976),
1–29, Theorem 0.2; H. P. Rosenthal, *J. Funct. Anal.* 28 (1978), 197–225, Theorem 1): for all
`p ≥ 1`, `m ≥ 1`, `C ≥ 1`, and `ε > 0`, there exists `n ≥ 1` such that every sequence
`e : Fin n → E` in a real normed space `E` that is `(A, B)`-equivalent to the `ℓ_p^n` basis with
`A * B ≤ C` admits a normalized block basis `f : Fin m → E` that is `(1 + ε)`-equivalent to the
`ℓ_p^m` basis. -/
theorem exists_lp_blockBasis (p : ℝ) (hp : 1 ≤ p) (m : ℕ) (hm : 1 ≤ m)
    (C : ℝ) (hC : 1 ≤ C) (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, 1 ≤ n ∧
      ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : Fin n → E) (A B : ℝ),
        0 < A → 0 < B → A * B ≤ C →
        (∀ a : Fin n → ℝ,
          A⁻¹ * ‖WithLp.toLp (ENNReal.ofReal p) a‖ ≤ ‖∑ i, a i • e i‖ ∧
            ‖∑ i, a i • e i‖ ≤ B * ‖WithLp.toLp (ENNReal.ofReal p) a‖) →
        ∃ f : Fin m → E, IsNormalizedBlockBasis e f ∧
          ∀ b : Fin m → ℝ,
            (1 + ε)⁻¹ * ‖WithLp.toLp (ENNReal.ofReal p) b‖ ≤ ‖∑ j, b j • f j‖ ∧
              ‖∑ j, b j • f j‖ ≤ (1 + ε) * ‖WithLp.toLp (ENNReal.ofReal p) b‖ := by
  rcases hp.eq_or_lt with rfl | hgt
  · have hq : ENNReal.ofReal 1 = 1 := ENNReal.ofReal_one
    generalize ENNReal.ofReal 1 = q at hq ⊢
    subst hq
    exact exists_ellOne_blockBasis m hm C hC ε hε
  · exact exists_lp_blockBasis_of_gt_one hgt hm hC hε

end NormedSpace

end
