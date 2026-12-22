module

public import PaperLib.Algebra.Vertex.GradingRestricted
public import PaperLib.Algebra.Vertex.Module.Submodule

import PaperLib.Algebra.Vertex.Borcherds.Basic
import PaperLib.Algebra.Vertex.Unitary.Heisenberg

/-!
# Li's $\Delta$-Operator and Shifted Vertex Algebra Modules

Over any characteristic-zero field $K$, constructs Li's exponential $\Delta$-operator coefficients
`liDeltaCoeff` and the shifted vertex algebra module `liShiftedModule` associated to a weight-$1$
Heisenberg vector $h \in V_{(1)}$ with $h_{(0)} = 0$, $h_{(1)} h = \lvert 0 \rangle$, and
$h_{(n)} h = 0$ ($n \ge 2$):

1. **$\Delta$-operator coefficients**: `liDeltaCoeff A h lam r` encodes the coefficient $d_r$ of
   $z^{-r}$ in $\Delta(\lambda h, z) = \exp\!\left(\sum_{k \ge 1} \frac{\lambda (-1)^{k+1}}{k}
   h_{(k)} z^{-k}\right)$, satisfying the exponential addition law `liDeltaCoeff_add`, the
   translation commutator `[d_r, T] = -(r - 1) d_{r - 1}`, and Li's conjugation formula
   `liDeltaCoeff_ncoeff_apply`.
2. **Shifted module `liShiftedModule`**: Equips $V$ with the module action
   $Y^\Delta(v, z) = Y(\Delta(\lambda h, z) v, z)$, proves $h_{(0)}^\Delta = \lambda\,\mathrm{id}$,
   grading-restricted weight compatibility, identical submodule lattices and irreducibility to
   `A.selfModule`, and non-isomorphism to `A.selfModule` for $\lambda \ne 0$ when `[Nontrivial V]`.

## Main declarations

- `TauCeti.FormalVertexAxioms.liDeltaCoeff`,
  `TauCeti.FormalVertexAxioms.liDeltaCoeff_zero`,
  `TauCeti.FormalVertexAxioms.liDeltaCoeff_succ`,
  `TauCeti.FormalVertexAxioms.liDeltaCoeff_zero_lam`,
  `TauCeti.FormalVertexAxioms.liDeltaCoeff_apply_vacuum`.
- `TauCeti.FormalVertexAxioms.liShiftedModule`,
  `TauCeti.FormalVertexAxioms.liShiftedModule_ncoeff_apply`,
  `TauCeti.FormalVertexAxioms.liShiftedModule_ncoeff_h_zero`,
  `TauCeti.FormalVertexAxioms.liShiftedModule_ncoeff_mem_weight`,
  `TauCeti.FormalVertexAxioms.liShiftedModule_isSubmodule_iff`,
  `TauCeti.FormalVertexAxioms.liShiftedModule_isIrreducible_iff`,
  `TauCeti.FormalVertexAxioms.not_nonempty_equiv_selfModule_liShiftedModule`.

## References

* Masahiko Miyamoto, *Rationality of holomorphic vertex operator algebras*, arXiv:2303.12268
  (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset PaperLib.Algebra.Vertex VertexOperator
open scoped VertexOperator

namespace TauCeti.FormalVertexAxioms

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Li's $\Delta$-operator shifted modules (`liShiftedModule`) -/

section LiDeltaOperator

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

/-- Coefficient `d_r` of `z^{-r}` in Li's operator
`Δ(h, z) = exp(∑_{k ≥ 1} (lam * (-1)^(k+1) / k) h_(k) z^{-k})`, defined recursively by
`d_0 = 1` and `(r + 1) d_{r+1} = ∑_{k=0}^r lam * (-1)^k • h_(k+1) ∘ d_{r - k}`. -/
def liDeltaCoeff (A : FormalVertexAxioms K V) (h : V) (lam : K) : ℕ → Module.End K V
  | 0 => 1
  | r + 1 => ((r + 1 : ℕ) : K)⁻¹ • ∑ k ∈ range (r + 1),
      (lam * (-1 : K) ^ k) • ((A.field h)[[(k + 1 : ℕ)]] * liDeltaCoeff A h lam (r - k))

omit [CharZero K] in
@[simp, grind =] theorem liDeltaCoeff_zero (A : FormalVertexAxioms K V) (h : V) (lam : K) :
    A.liDeltaCoeff h lam 0 = 1 := by rw [liDeltaCoeff]

omit [CharZero K] in
/-- Recursive step for `A.liDeltaCoeff h lam (r + 1)`. -/
theorem liDeltaCoeff_succ (A : FormalVertexAxioms K V) (h : V) (lam : K) (r : ℕ) :
    A.liDeltaCoeff h lam (r + 1) = ((r + 1 : ℕ) : K)⁻¹ • ∑ k ∈ range (r + 1),
      (lam * (-1 : K) ^ k) • ((A.field h)[[(k + 1 : ℕ)]] * A.liDeltaCoeff h lam (r - k)) := by
  rw [liDeltaCoeff]

omit [CharZero K] in
@[simp] theorem liDeltaCoeff_zero_lam (A : FormalVertexAxioms K V) (h : V) (r : ℕ) :
    A.liDeltaCoeff h 0 r = if r = 0 then 1 else 0 := by
  cases r with
  | zero => simp
  | succ r => simp [liDeltaCoeff_succ]

omit [CharZero K] in
@[simp] theorem liDeltaCoeff_apply_vacuum (A : FormalVertexAxioms K V) (h : V) (lam : K) (r : ℕ) :
    A.liDeltaCoeff h lam r A.vacuum = if r = 0 then A.vacuum else 0 := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    cases r with
    | zero => simp
    | succ r =>
      rw [liDeltaCoeff_succ, LinearMap.smul_apply, LinearMap.sum_apply,
        ite_eq_right_iff.mpr fun hc ↦ absurd hc (Nat.succ_ne_zero r)]
      suffices h0 : ∑ k ∈ range (r + 1),
          ((lam * (-1 : K) ^ k) • ((A.field h)[[(k + 1 : ℕ)]] * A.liDeltaCoeff h lam (r - k)))
            A.vacuum = 0 by rw [h0, smul_zero]
      refine sum_eq_zero fun k hk ↦ ?_
      rw [LinearMap.smul_apply, mul_apply_eq_comp, ih (r - k) (by rw [mem_range] at hk; omega)]
      split_ifs
      · rw [A.ncoeff_field_apply_vacuum_of_nonneg h (k + 1 : ℕ) (Nat.cast_nonneg _), smul_zero]
      · simp

omit [CharZero K] in
private lemma liDeltaCoeff_mem_weight (A : FormalVertexAxioms K V) {ω h : V}
    {weight : ℤ → Submodule K V} (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
    (hh_wt : h ∈ weight 1) (lam : K) :
    ∀ (r : ℕ) {n : ℤ} {v : V}, v ∈ weight n → A.liDeltaCoeff h lam r v ∈ weight (n - r) := by
  intro r; induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro n v hv; cases r with
    | zero => simpa using hv
    | succ r =>
      rw [liDeltaCoeff_succ, LinearMap.smul_apply, LinearMap.sum_apply]
      refine (weight _).smul_mem _ (Submodule.sum_mem _ fun k hk ↦ ?_)
      rw [LinearMap.smul_apply, mul_apply_eq_comp]
      refine (weight _).smul_mem _ ?_
      have h2 := hgr.ncoeff_mem (k + 1 : ℕ) hh_wt (ih (r - k) (by rw [mem_range] at hk; omega) hv)
      rwa [show (1 : ℤ) + (n - ↑(r - k)) - ↑(k + 1) - 1 = n - ↑(r + 1) by
        rw [mem_range] at hk; omega] at h2

omit [CharZero K] in
private lemma exists_liDeltaCoeff_eq_zero (A : FormalVertexAxioms K V) {ω h : V}
    {weight : ℤ → Submodule K V} (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
    (hh_wt : h ∈ weight 1) (lam : K) (v : V) :
    ∃ N : ℕ, ∀ r : ℕ, N ≤ r → A.liDeltaCoeff h lam r v = 0 := by
  let S : Submodule K V :=
    { carrier := { x : V | ∃ N : ℕ, ∀ r : ℕ, N ≤ r → A.liDeltaCoeff h lam r x = 0 }
      zero_mem' := ⟨0, fun _ _ ↦ map_zero _⟩
      add_mem' := fun ⟨N₁, hN₁⟩ ⟨N₂, hN₂⟩ ↦ ⟨max N₁ N₂, fun r hr ↦ by
        rw [map_add, hN₁ r (le_trans (le_max_left _ _) hr),
          hN₂ r (le_trans (le_max_right _ _) hr), add_zero]⟩
      smul_mem' := fun c _ ⟨N, hN⟩ ↦ ⟨N, fun r hr ↦ by rw [map_smul, hN r hr, smul_zero]⟩ }
  suffices htop : (⊤ : Submodule K V) ≤ S from htop Submodule.mem_top
  rw [← hgr.isInternal.submodule_iSup_eq_top]; obtain ⟨M, hM⟩ := hgr.lowerTrunc
  refine iSup_le fun n x hx ↦ ⟨(n - M + 1).toNat, fun r hr ↦ ?_⟩
  have hmem := A.liDeltaCoeff_mem_weight hgr hh_wt lam r hx
  rw [hM (n - r) (by omega), Submodule.mem_bot] at hmem; exact hmem

private lemma liDeltaCoeff_commute_ncoeff_pos (A : FormalVertexAxioms K V) {h : V}
    (hh0 : ((A.field h)[[0]]) h = 0) (hh1 : ((A.field h)[[1]]) h = A.vacuum)
    (hh2 : ∀ n : ℤ, 2 ≤ n → ((A.field h)[[n]]) h = 0) (lam : K) (k r : ℕ) :
    Commute ((A.field h)[[(k + 1 : ℕ)]]) (A.liDeltaCoeff h lam r) := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    cases r with
    | zero => simp
    | succ r =>
      rw [liDeltaCoeff_succ]
      refine (Commute.sum_right _ _ _ fun j hj ↦ ?_).smul_right _
      refine (Commute.mul_right ?_ (ih (r - j) (by rw [mem_range] at hj; omega))).smul_right _
      rw [commute_iff_eq, ← sub_eq_zero, ← Ring.lie_def, A.lie_ncoeff_heisenberg hh0 hh1 hh2,
        ite_eq_right_iff.mpr fun h ↦ by omega, zero_smul]

private lemma liDeltaCoeff_add (A : FormalVertexAxioms K V) {h : V}
    (hh0 : ((A.field h)[[0]]) h = 0) (hh1 : ((A.field h)[[1]]) h = A.vacuum)
    (hh2 : ∀ n : ℤ, 2 ≤ n → ((A.field h)[[n]]) h = 0) (lam μ : K) (r : ℕ) :
    A.liDeltaCoeff h (lam + μ) r =
      ∑ ij ∈ HasAntidiagonal.antidiagonal r,
        A.liDeltaCoeff h lam ij.1 * A.liDeltaCoeff h μ ij.2 := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    cases r with
    | zero => simp [HasAntidiagonal.antidiagonal_zero]
    | succ r =>
      have hr0 : ((r + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
      apply smul_right_injective (Module.End K V) hr0; dsimp only
      rw [liDeltaCoeff_succ, smul_inv_smul₀ hr0]
      have hmul : ((r + 1 : ℕ) : K) • ∑ ij ∈ HasAntidiagonal.antidiagonal (r + 1),
            A.liDeltaCoeff h lam ij.1 * A.liDeltaCoeff h μ ij.2 =
          (∑ ij ∈ HasAntidiagonal.antidiagonal (r + 1),
              (ij.1 : K) • (A.liDeltaCoeff h lam ij.1 * A.liDeltaCoeff h μ ij.2)) +
            ∑ ij ∈ HasAntidiagonal.antidiagonal (r + 1),
              (ij.2 : K) • (A.liDeltaCoeff h lam ij.1 * A.liDeltaCoeff h μ ij.2) := by
        rw [smul_sum, ← sum_add_distrib]; refine sum_congr rfl fun ij hij ↦ ?_
        rw [← add_smul, ← Nat.cast_add, HasAntidiagonal.mem_antidiagonal.mp hij]
      have h1 : ∑ ij ∈ HasAntidiagonal.antidiagonal (r + 1),
            (ij.1 : K) • (A.liDeltaCoeff h lam ij.1 * A.liDeltaCoeff h μ ij.2) =
          ∑ k ∈ range (r + 1), (lam * (-1 : K) ^ k) • ((A.field h)[[(k + 1 : ℕ)]] *
              ∑ pq ∈ HasAntidiagonal.antidiagonal (r - k),
                A.liDeltaCoeff h lam pq.1 * A.liDeltaCoeff h μ pq.2) := by
        rw [Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b ↦ (a : K) • (A.liDeltaCoeff h lam a * A.liDeltaCoeff h μ b)),
          sum_range_succ', Nat.cast_zero, zero_smul, add_zero]
        simp_rw [Nat.add_sub_add_right]
        have heq1 : ∑ a ∈ range (r + 1), ((a + 1 : ℕ) : K) •
              (A.liDeltaCoeff h lam (a + 1) * A.liDeltaCoeff h μ (r - a)) =
            ∑ a ∈ range (r + 1), ∑ k ∈ range (a + 1), (lam * (-1 : K) ^ k) •
              (((A.field h)[[(k + 1 : ℕ)]] * A.liDeltaCoeff h lam (a - k)) *
                A.liDeltaCoeff h μ (r - a)) := sum_congr rfl fun a _ ↦ by
          have ha0 : ((a + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero a)
          rw [liDeltaCoeff_succ, smul_mul_assoc, smul_inv_smul₀ ha0, sum_mul]
          exact sum_congr rfl fun _ _ ↦ smul_mul_assoc _ _ _
        rw [heq1, sum_sigma']
        have hswap : (∑ x ∈ (range (r + 1)).sigma (fun a ↦ range (a + 1)), (lam * (-1 : K) ^ x.2) •
              (((A.field h)[[(x.2 + 1 : ℕ)]] * A.liDeltaCoeff h lam (x.1 - x.2)) *
                A.liDeltaCoeff h μ (r - x.1))) =
            ∑ y ∈ (range (r + 1)).sigma (fun k ↦ range (r - k + 1)), (lam * (-1 : K) ^ y.1) •
              (((A.field h)[[(y.1 + 1 : ℕ)]] * A.liDeltaCoeff h lam y.2) *
                A.liDeltaCoeff h μ (r - y.1 - y.2)) :=
          sum_bij' (fun x _ ↦ ⟨x.2, x.1 - x.2⟩) (fun y _ ↦ ⟨y.1 + y.2, y.1⟩)
            (fun x hx ↦ by simp only [mem_sigma, mem_range] at hx ⊢; omega)
            (fun y hy ↦ by simp only [mem_sigma, mem_range] at hy ⊢; omega)
            (fun ⟨a, k⟩ hx ↦ by
              simp only [mem_sigma, mem_range] at hx
              exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl))
            (fun ⟨k, p⟩ hy ↦ by
              simp only [mem_sigma, mem_range] at hy
              exact Sigma.ext rfl (heq_of_eq (by dsimp; omega)))
            (fun x hx ↦ by
              simp only [mem_sigma, mem_range] at hx; dsimp only
              rw [show r - x.2 - (x.1 - x.2) = r - x.1 by omega])
        rw [hswap, sum_sigma]; refine sum_congr rfl fun k _ ↦ ?_
        rw [Nat.sum_antidiagonal_eq_sum_range_succ
          (fun p q ↦ A.liDeltaCoeff h lam p * A.liDeltaCoeff h μ q), mul_sum, smul_sum]
        exact sum_congr rfl fun _ _ ↦ by rw [mul_assoc]
      have h2 : ∑ ij ∈ HasAntidiagonal.antidiagonal (r + 1),
            (ij.2 : K) • (A.liDeltaCoeff h lam ij.1 * A.liDeltaCoeff h μ ij.2) =
          ∑ k ∈ range (r + 1), (μ * (-1 : K) ^ k) • ((A.field h)[[(k + 1 : ℕ)]] *
              ∑ pq ∈ HasAntidiagonal.antidiagonal (r - k),
                A.liDeltaCoeff h lam pq.1 * A.liDeltaCoeff h μ pq.2) := by
        rw [← Nat.sum_antidiagonal_swap]; simp only [Prod.fst_swap, Prod.snd_swap]
        rw [Nat.sum_antidiagonal_eq_sum_range_succ
          (fun b a ↦ (b : K) • (A.liDeltaCoeff h lam a * A.liDeltaCoeff h μ b)),
          sum_range_succ', Nat.cast_zero, zero_smul, add_zero]
        simp_rw [Nat.add_sub_add_right]
        have heq2 : ∑ b ∈ range (r + 1), ((b + 1 : ℕ) : K) •
              (A.liDeltaCoeff h lam (r - b) * A.liDeltaCoeff h μ (b + 1)) =
            ∑ b ∈ range (r + 1), ∑ k ∈ range (b + 1), (μ * (-1 : K) ^ k) •
              (((A.field h)[[(k + 1 : ℕ)]] * A.liDeltaCoeff h lam (r - b)) *
                A.liDeltaCoeff h μ (b - k)) := sum_congr rfl fun b _ ↦ by
          have hb0 : ((b + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero b)
          rw [liDeltaCoeff_succ, mul_smul_comm, smul_inv_smul₀ hb0, mul_sum]
          exact sum_congr rfl fun k _ ↦ by
            rw [mul_smul_comm, ← mul_assoc,
              (A.liDeltaCoeff_commute_ncoeff_pos hh0 hh1 hh2 lam k (r - b)).symm.eq]
        rw [heq2, sum_sigma']
        have hswap : (∑ x ∈ (range (r + 1)).sigma (fun b ↦ range (b + 1)), (μ * (-1 : K) ^ x.2) •
              (((A.field h)[[(x.2 + 1 : ℕ)]] * A.liDeltaCoeff h lam (r - x.1)) *
                A.liDeltaCoeff h μ (x.1 - x.2))) =
            ∑ y ∈ (range (r + 1)).sigma (fun k ↦ range (r - k + 1)), (μ * (-1 : K) ^ y.1) •
              (((A.field h)[[(y.1 + 1 : ℕ)]] * A.liDeltaCoeff h lam y.2) *
                A.liDeltaCoeff h μ (r - y.1 - y.2)) :=
          sum_bij' (fun x _ ↦ ⟨x.2, r - x.1⟩) (fun y _ ↦ ⟨r - y.2, y.1⟩)
            (fun x hx ↦ by simp only [mem_sigma, mem_range] at hx ⊢; omega)
            (fun y hy ↦ by simp only [mem_sigma, mem_range] at hy ⊢; omega)
            (fun ⟨b, k⟩ hx ↦ by
              simp only [mem_sigma, mem_range] at hx
              exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl))
            (fun ⟨k, p⟩ hy ↦ by
              simp only [mem_sigma, mem_range] at hy
              exact Sigma.ext rfl (heq_of_eq (by dsimp; omega)))
            (fun x hx ↦ by
              simp only [mem_sigma, mem_range] at hx; dsimp only
              rw [show r - x.2 - (r - x.1) = x.1 - x.2 by omega])
        rw [hswap, sum_sigma]; refine sum_congr rfl fun k _ ↦ ?_
        rw [Nat.sum_antidiagonal_eq_sum_range_succ
          (fun p q ↦ A.liDeltaCoeff h lam p * A.liDeltaCoeff h μ q), mul_sum, smul_sum]
        exact sum_congr rfl fun _ _ ↦ by rw [mul_assoc]
      rw [hmul, h1, h2, ← sum_add_distrib]
      refine sum_congr rfl fun k hk ↦ ?_
      rw [← ih (r - k) (by rw [mem_range] at hk; omega), ← add_smul, ← add_mul]

private lemma liDeltaCoeff_translation_comm (A : FormalVertexAxioms K V) {h : V}
    (hh0 : (A.field h)[[0]] = 0) (lam : K) (r : ℕ) :
    A.liDeltaCoeff h lam r * A.translation =
      A.translation * A.liDeltaCoeff h lam r +
        if r = 0 then 0 else -((r - 1 : ℕ) : K) • A.liDeltaCoeff h lam (r - 1) := by
  have hT_h (k : ℕ) : ((A.field h)[[(k + 1 : ℕ)]]) * A.translation =
      A.translation * ((A.field h)[[(k + 1 : ℕ)]]) +
        ((k + 1 : ℕ) : K) • ((A.field h)[[(k : ℕ)]]) := by
    have hneg := A.lie_translation_ncoeff h (k + 1 : ℕ)
    rw [Ring.lie_def, ncoeff_derivative, show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℕ) by omega,
      ← Int.cast_smul_eq_zsmul K, Int.cast_neg, Int.cast_natCast, neg_smul] at hneg
    exact eq_add_of_sub_eq' (by rw [← neg_sub, hneg, neg_neg])
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    cases r with
    | zero => simp
    | succ r =>
      have hr0 : ((r + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
      apply smul_right_injective (Module.End K V) hr0; dsimp only
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero r), Nat.add_sub_cancel,
        liDeltaCoeff_succ, smul_mul_assoc, smul_inv_smul₀ hr0, sum_mul]
      have hterm (k : ℕ) (hk : k ∈ range (r + 1)) :
          ((lam * (-1 : K) ^ k) • ((A.field h)[[(k + 1 : ℕ)]] * A.liDeltaCoeff h lam (r - k))) *
              A.translation =
            (lam * (-1 : K) ^ k) • (A.translation *
                ((A.field h)[[(k + 1 : ℕ)]] * A.liDeltaCoeff h lam (r - k))) +
              (lam * (-1 : K) ^ k * ((k + 1 : ℕ) : K)) •
                ((A.field h)[[(k : ℕ)]] * A.liDeltaCoeff h lam (r - k)) +
              (if r - k = 0 then 0 else
                (-(lam * (-1 : K) ^ k * ((r - k - 1 : ℕ) : K))) •
                  ((A.field h)[[(k + 1 : ℕ)]] * A.liDeltaCoeff h lam (r - k - 1))) := by
        rw [smul_mul_assoc, mul_assoc, ih (r - k) (by rw [mem_range] at hk; omega), mul_add,
          ← mul_assoc, hT_h k, add_mul, mul_assoc, smul_mul_assoc, smul_add, smul_add, smul_smul]
        congr 1; split_ifs with h0; · simp
        rw [mul_smul_comm, smul_smul]; congr 1; ring
      rw [sum_congr rfl hterm, sum_add_distrib, sum_add_distrib]
      have hA : ∑ k ∈ range (r + 1), (lam * (-1 : K) ^ k) •
            (A.translation * ((A.field h)[[(k + 1 : ℕ)]] * A.liDeltaCoeff h lam (r - k))) =
          ((r + 1 : ℕ) : K) • (A.translation * A.liDeltaCoeff h lam (r + 1)) := by
        rw [liDeltaCoeff_succ, mul_smul_comm, smul_inv_smul₀ hr0, mul_sum]
        exact sum_congr rfl fun _ _ ↦ (mul_smul_comm _ _ _).symm
      rw [hA, smul_add, add_assoc]
      congr 1
      · rw [liDeltaCoeff_succ]
      · have hB : ∑ k ∈ range (r + 1), (lam * (-1 : K) ^ k * ((k + 1 : ℕ) : K)) •
              ((A.field h)[[(k : ℕ)]] * A.liDeltaCoeff h lam (r - k)) =
            ∑ k ∈ range r, (-(lam * (-1 : K) ^ k * ((k + 2 : ℕ) : K))) •
              ((A.field h)[[(k + 1 : ℕ)]] * A.liDeltaCoeff h lam (r - 1 - k)) := by
          rw [sum_range_succ', Nat.cast_zero, hh0, zero_mul, smul_zero, add_zero]
          refine sum_congr rfl fun k _ ↦ ?_
          rw [show r - (k + 1) = r - 1 - k by omega, pow_succ]; congr 1; push_cast; ring
        have hC : ∑ k ∈ range (r + 1), (if r - k = 0 then 0 else
              (-(lam * (-1 : K) ^ k * ((r - k - 1 : ℕ) : K))) •
                ((A.field h)[[(k + 1 : ℕ)]] * A.liDeltaCoeff h lam (r - k - 1))) =
            ∑ k ∈ range r, (-(lam * (-1 : K) ^ k * ((r - 1 - k : ℕ) : K))) •
              ((A.field h)[[(k + 1 : ℕ)]] * A.liDeltaCoeff h lam (r - 1 - k)) := by
          rw [sum_range_succ, Nat.sub_self, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, add_zero]
          refine sum_congr rfl fun k hk ↦ ?_
          have hne : r - k ≠ 0 := by rw [mem_range] at hk; omega
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, show r - k - 1 = r - 1 - k by omega]
        rw [hB, hC, ← sum_add_distrib]
        cases r with
        | zero => simp
        | succ r' =>
          have hr'0 : ((r' + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r')
          rw [liDeltaCoeff_succ, smul_smul, smul_smul,
            show ((r' + 1 + 1 : ℕ) : K) * -((r' + 1 : ℕ) : K) * ((r' + 1 : ℕ) : K)⁻¹ =
              -((r' + 1 + 1 : ℕ) : K) by field_simp [hr'0], smul_sum]
          refine sum_congr rfl fun k hk ↦ ?_
          rw [← add_smul, smul_smul, show r' + 1 - 1 - k = r' - k by omega]
          congr 1; have hkr : k ≤ r' := Nat.lt_succ_iff.mp (mem_range.mp hk)
          have hcast : ((r' - k : ℕ) : K) + (k : K) = (r' : K) := by
            exact_mod_cast Nat.sub_add_cancel hkr
          push_cast; linear_combination -(lam * (-1 : K) ^ k) * hcast

private lemma liDeltaCoeff_ncoeff_apply (A : FormalVertexAxioms K V) {h : V}
    (hh0 : (A.field h)[[0]] = 0) (lam : K) (a b : V) (n : ℤ) (r : ℕ) :
    A.liDeltaCoeff h lam r (((A.field a)[[n]]) b) =
      ∑ s ∈ range (r + 1), ∑ t ∈ range (r - s + 1),
        ((Ring.choose (-(s : ℤ)) (r - s - t) : ℤ) : K) •
          ((A.field (A.liDeltaCoeff h lam s a))[[n + (r - s - t : ℕ)]])
            (A.liDeltaCoeff h lam t b) := by
  have hcomm_h (k : ℕ) (x y : V) (m : ℤ) :
      ((A.field h)[[(k + 1 : ℕ)]]) (((A.field x)[[m]]) y) =
        ((A.field x)[[m]]) (((A.field h)[[(k + 1 : ℕ)]]) y) +
        ∑ j ∈ range (k + 1), ((k + 1).choose (j + 1) : K) •
          ((A.field (((A.field h)[[(j + 1 : ℕ)]]) x))[[m + (k - j : ℕ)]]) y := by
    have hc := LinearMap.congr_fun (A.lie_ncoeff_natCast h x (k + 1) m) y
    rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      sub_eq_iff_eq_add, LinearMap.sum_apply, sum_range_succ', Nat.cast_zero, hh0,
      LinearMap.zero_apply, map_zero, map_zero, Pi.zero_apply, smul_zero, LinearMap.zero_apply,
      add_zero] at hc
    rw [hc, add_comm]; congr 1; refine sum_congr rfl fun j hj ↦ ?_
    rw [LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul K,
      show ((k + 1 : ℕ) : ℤ) + m - ((j + 1 : ℕ) : ℤ) = m + ((k - j : ℕ) : ℤ) by
        rw [mem_range] at hj; omega]
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    cases r with
    | zero => simp
    | succ r =>
      have hr0 : ((r + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
      apply smul_right_injective V hr0; dsimp only
      rw [liDeltaCoeff_succ, LinearMap.smul_apply, smul_inv_smul₀ hr0, LinearMap.sum_apply]
      have hterm (k : ℕ) (hk : k ∈ range (r + 1)) :
          (((lam * (-1 : K) ^ k) • ((A.field h)[[(k + 1 : ℕ)]] * A.liDeltaCoeff h lam (r - k)))
              (((A.field a)[[n]]) b)) =
            (∑ s ∈ range (r - k + 1), ∑ t ∈ range (r - k - s + 1),
              ((Ring.choose (-(s : ℤ)) (r - k - s - t) : ℤ) : K) •
                ((A.field (A.liDeltaCoeff h lam s a))[[n + (r - k - s - t : ℕ)]])
                  (((lam * (-1 : K) ^ k) • ((A.field h)[[(k + 1 : ℕ)]] *
                    A.liDeltaCoeff h lam t)) b)) +
            (∑ s ∈ range (r - k + 1), ∑ t ∈ range (r - k - s + 1), ∑ j ∈ range (k + 1),
              (lam * (-1 : K) ^ k * ((k + 1).choose (j + 1) : K) *
                ((Ring.choose (-(s : ℤ)) (r - k - s - t) : ℤ) : K)) •
                ((A.field (((A.field h)[[(j + 1 : ℕ)]]) (A.liDeltaCoeff h lam s a)))
                  [[n + (r - s - t - j : ℕ)]]) (A.liDeltaCoeff h lam t b)) := by
        rw [LinearMap.smul_apply, mul_apply_eq_comp,
          ih (r - k) (by rw [mem_range] at hk; omega), map_sum, smul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun s hs ↦ ?_
        rw [map_sum, smul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun t ht ↦ ?_
        rw [map_smul, hcomm_h k, smul_add, smul_add]
        congr 1
        · rw [smul_comm (lam * (-1 : K) ^ k), LinearMap.smul_apply, mul_apply_eq_comp, map_smul]
        · rw [smul_sum, smul_sum]; refine sum_congr rfl fun j hj ↦ ?_
          rw [smul_smul, smul_smul, show n + ((r - k - s - t : ℕ) : ℤ) + ((k - j : ℕ) : ℤ) =
            n + ((r - s - t - j : ℕ) : ℤ) by rw [mem_range] at hk hs ht hj; omega]
          congr 1; ring
      rw [sum_congr rfl hterm, sum_add_distrib]
      have hmul_rhs : ((r + 1 : ℕ) : K) • ∑ s ∈ range (r + 1 + 1), ∑ t ∈ range (r + 1 - s + 1),
            ((Ring.choose (-(s : ℤ)) (r + 1 - s - t) : ℤ) : K) •
              ((A.field (A.liDeltaCoeff h lam s a))[[n + (r + 1 - s - t : ℕ)]])
                (A.liDeltaCoeff h lam t b) =
          (∑ s ∈ range (r + 1 + 1), ∑ t ∈ range (r + 1 - s + 1),
            ((t : K) * ((Ring.choose (-(s : ℤ)) (r + 1 - s - t) : ℤ) : K)) •
              ((A.field (A.liDeltaCoeff h lam s a))[[n + (r + 1 - s - t : ℕ)]])
                (A.liDeltaCoeff h lam t b)) +
          (∑ s ∈ range (r + 1 + 1), ∑ t ∈ range (r + 1 - s + 1),
            (((r + 1 - t : ℕ) : K) * ((Ring.choose (-(s : ℤ)) (r + 1 - s - t) : ℤ) : K)) •
              ((A.field (A.liDeltaCoeff h lam s a))[[n + (r + 1 - s - t : ℕ)]])
                (A.liDeltaCoeff h lam t b)) := by
        rw [smul_sum, ← sum_add_distrib]; refine sum_congr rfl fun s hs ↦ ?_
        rw [smul_sum, ← sum_add_distrib]; refine sum_congr rfl fun t ht ↦ ?_
        rw [← add_smul, ← add_mul, ← Nat.cast_add,
          show t + (r + 1 - t) = r + 1 by rw [mem_range] at hs ht; omega, smul_smul]
      rw [hmul_rhs]; congr 1
      · have h1 : (∑ k ∈ range (r + 1), ∑ s ∈ range (r - k + 1), ∑ t ∈ range (r - k - s + 1),
              ((Ring.choose (-(s : ℤ)) (r - k - s - t) : ℤ) : K) •
                ((A.field (A.liDeltaCoeff h lam s a))[[n + (r - k - s - t : ℕ)]])
                  (((lam * (-1 : K) ^ k) • ((A.field h)[[(k + 1 : ℕ)]] *
                    A.liDeltaCoeff h lam t)) b)) =
            ∑ s ∈ range (r + 1), ∑ u ∈ range (r - s + 1),
              ((Ring.choose (-(s : ℤ)) (r - s - u) : ℤ) : K) •
                ((A.field (A.liDeltaCoeff h lam s a))[[n + (r - s - u : ℕ)]])
                  (∑ k ∈ range (u + 1), ((lam * (-1 : K) ^ k) •
                    ((A.field h)[[(k + 1 : ℕ)]] * A.liDeltaCoeff h lam (u - k))) b) := by
          simp_rw [map_sum, smul_sum, sum_sigma']
          refine sum_bij' (fun x _ ↦ ⟨x.2.1, ⟨x.1 + x.2.2, x.1⟩⟩)
            (fun y _ ↦ ⟨y.2.2, ⟨y.1, y.2.1 - y.2.2⟩⟩) ?_ ?_ ?_ ?_ ?_
          · intro x hx; simp only [mem_sigma, mem_range] at hx ⊢; omega
          · intro y hy; simp only [mem_sigma, mem_range] at hy ⊢; omega
          · intro ⟨k, ⟨s, t⟩⟩ hx; simp only [mem_sigma, mem_range] at hx
            exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (by dsimp; omega))))
          · intro ⟨s, ⟨u, k⟩⟩ hy; simp only [mem_sigma, mem_range] at hy
            exact Sigma.ext rfl (heq_of_eq (Sigma.ext (by dsimp; omega) (heq_of_eq rfl)))
          · intro ⟨k, ⟨s, t⟩⟩ hx; simp only [mem_sigma, mem_range] at hx; dsimp
            rw [show r - s - (k + t) = r - k - s - t by omega, show k + t - k = t by omega]
        rw [h1, sum_range_succ (fun s ↦ ∑ t ∈ range (r + 1 - s + 1),
          ((t : K) * ((Ring.choose (-(s : ℤ)) (r + 1 - s - t) : ℤ) : K)) •
            ((A.field (A.liDeltaCoeff h lam s a))[[n + (r + 1 - s - t : ℕ)]])
              (A.liDeltaCoeff h lam t b))]
        have hlast : ∑ t ∈ range (r + 1 - (r + 1) + 1),
            ((t : K) * ((Ring.choose (-((r + 1 : ℕ) : ℤ)) (r + 1 - (r + 1) - t) : ℤ) : K)) •
              ((A.field (A.liDeltaCoeff h lam (r + 1) a))[[n + (r + 1 - (r + 1) - t : ℕ)]])
                (A.liDeltaCoeff h lam t b) = 0 := by simp
        rw [hlast, add_zero]
        refine sum_congr rfl fun s hs ↦ ?_
        rw [show r + 1 - s = (r - s) + 1 by rw [mem_range] at hs; omega,
          sum_range_succ' (fun t ↦
            ((t : K) * ((Ring.choose (-(s : ℤ)) (r - s + 1 - t) : ℤ) : K)) •
              ((A.field (A.liDeltaCoeff h lam s a))[[n + (r - s + 1 - t : ℕ)]])
                (A.liDeltaCoeff h lam t b)),
          Nat.cast_zero, zero_mul, zero_smul, add_zero]
        refine sum_congr rfl fun u _ ↦ ?_
        have hu0 : ((u + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero u)
        have hmul_u : ((u + 1 : ℕ) : K) * ((Ring.choose (-(s : ℤ)) (r - s - u) : ℤ) : K) *
            ((u + 1 : ℕ) : K)⁻¹ = ((Ring.choose (-(s : ℤ)) (r - s - u) : ℤ) : K) := by
          field_simp [hu0]
        rw [liDeltaCoeff_succ, LinearMap.smul_apply, LinearMap.sum_apply, map_smul,
          show r - s + 1 - (u + 1) = r - s - u by omega, smul_smul, hmul_u]
      · have hvand (j s i : ℕ) :
            (∑ d ∈ range (i + 1), ((-1 : K) ^ (j + d) * ((j + d + 1).choose (j + 1) : K) *
                ((Ring.choose (-(s : ℤ)) (i - d) : ℤ) : K))) =
              (-1 : K) ^ j * ((Ring.choose (-((s + j + 2 : ℕ) : ℤ)) i : ℤ) : K) := by
          have hv := congrArg (Int.cast (R := K))
            (Ring.add_choose_eq i (Commute.all (-((j + 2 : ℕ) : ℤ)) (-(s : ℤ))))
          rw [show -((j + 2 : ℕ) : ℤ) + -(s : ℤ) = -((s + j + 2 : ℕ) : ℤ) by omega,
            Nat.sum_antidiagonal_eq_sum_range_succ
              (fun d q ↦ Ring.choose (-((j + 2 : ℕ) : ℤ)) d * Ring.choose (-(s : ℤ)) q),
            Int.cast_sum] at hv
          rw [hv, mul_sum]; refine sum_congr rfl fun d _ ↦ ?_
          have hch : ((-1 : K) ^ d * ((j + d + 1).choose (j + 1) : K)) =
              ((Ring.choose (-((j + 2 : ℕ) : ℤ)) d : ℤ) : K) := by
            have h1 : Ring.choose (-((j + 2 : ℕ) : ℤ)) d =
                (-1 : ℤ) ^ d * ((j + d + 1).choose (j + 1) : ℤ) := by
              rw [Ring.choose_neg, Units.smul_def, zsmul_eq_mul, Int.coe_negOnePow_natCast,
                show ((j + 2 : ℕ) : ℤ) + (d : ℤ) - 1 = ((j + d + 1 : ℕ) : ℤ) by omega,
                Ring.choose_natCast,
                Nat.choose_symm_of_eq_add (show j + d + 1 = d + (j + 1) by omega)]
              simp
            exact_mod_cast h1.symm
          rw [Int.cast_mul, pow_add, mul_assoc ((-1 : K) ^ j), hch]; ring
        have hbin (s' i : ℕ) :
            ((s' + 1 : ℕ) : K) * ((Ring.choose (-((s' + 2 : ℕ) : ℤ)) i : ℤ) : K) =
              ((s' + 1 + i : ℕ) : K) * ((Ring.choose (-((s' + 1 : ℕ) : ℤ)) i : ℤ) : K) := by
          have hz : ((s' + 1 : ℕ) : ℤ) * Ring.choose (-((s' + 2 : ℕ) : ℤ)) i =
              ((s' + 1 + i : ℕ) : ℤ) * Ring.choose (-((s' + 1 : ℕ) : ℤ)) i := by
            rw [Ring.choose_neg, Ring.choose_neg, Units.smul_def, Units.smul_def, zsmul_eq_mul,
              zsmul_eq_mul, show ((s' + 2 : ℕ) : ℤ) + i - 1 = ((s' + 1 + i : ℕ) : ℤ) by omega,
              show ((s' + 1 : ℕ) : ℤ) + i - 1 = ((s' + i : ℕ) : ℤ) by omega,
              Ring.choose_natCast, Ring.choose_natCast]
            have hnat : (s' + 1) * (s' + 1 + i).choose i = (s' + 1 + i) * (s' + i).choose i := by
              have h2 := Nat.add_one_mul_choose_eq (s' + i) s'
              rw [show s' + i + 1 = s' + 1 + i by omega,
                Nat.choose_symm_of_eq_add (show s' + 1 + i = s' + 1 + i from rfl),
                Nat.choose_symm_of_eq_add (show s' + i = s' + i from rfl)] at h2
              linarith
            have hnatZ : ((s' + 1 : ℕ) : ℤ) * ((s' + 1 + i).choose i : ℤ) =
                ((s' + 1 + i : ℕ) : ℤ) * ((s' + i).choose i : ℤ) := by exact_mod_cast hnat
            linear_combination (((i : ℤ).negOnePow : ℤ)) * hnatZ
          exact_mod_cast hz
        have hreindex : (∑ k ∈ range (r + 1), ∑ s ∈ range (r - k + 1), ∑ t ∈ range (r - k - s + 1),
              ∑ j ∈ range (k + 1), (lam * (-1 : K) ^ k * ((k + 1).choose (j + 1) : K) *
                ((Ring.choose (-(s : ℤ)) (r - k - s - t) : ℤ) : K)) •
                ((A.field (((A.field h)[[(j + 1 : ℕ)]]) (A.liDeltaCoeff h lam s a)))
                  [[n + (r - s - t - j : ℕ)]]) (A.liDeltaCoeff h lam t b)) =
            ∑ s' ∈ range (r + 1), ∑ t ∈ range (r - s' + 1), ∑ j ∈ range (s' + 1),
              ∑ d ∈ range (r - s' - t + 1),
                (lam * (-1 : K) ^ (j + d) * ((j + d + 1).choose (j + 1) : K) *
                  ((Ring.choose (-((s' - j : ℕ) : ℤ)) (r - s' - t - d) : ℤ) : K)) •
                  ((A.field (((A.field h)[[(j + 1 : ℕ)]]) (A.liDeltaCoeff h lam (s' - j) a)))
                    [[n + (r - s' - t : ℕ)]]) (A.liDeltaCoeff h lam t b) := by
          simp_rw [sum_sigma']
          refine sum_bij'
            (fun x _ ↦ ⟨x.2.1 + x.2.2.2, ⟨x.2.2.1, ⟨x.2.2.2, x.1 - x.2.2.2⟩⟩⟩)
            (fun y _ ↦ ⟨y.2.2.1 + y.2.2.2, ⟨y.1 - y.2.2.1, ⟨y.2.1, y.2.2.1⟩⟩⟩) ?_ ?_ ?_ ?_ ?_
          · intro x hx; simp only [mem_sigma, mem_range] at hx ⊢; omega
          · intro y hy; simp only [mem_sigma, mem_range] at hy ⊢; omega
          · intro ⟨k, ⟨s, ⟨t, j⟩⟩⟩ hx; simp only [mem_sigma, mem_range] at hx
            exact Sigma.ext (by dsimp; omega) (heq_of_eq (Sigma.ext (by dsimp; omega)
              (heq_of_eq (Sigma.ext rfl (heq_of_eq rfl)))))
          · intro ⟨s', ⟨t, ⟨j, d⟩⟩⟩ hy; simp only [mem_sigma, mem_range] at hy
            exact Sigma.ext (by dsimp; omega) (heq_of_eq (Sigma.ext rfl
              (heq_of_eq (Sigma.ext rfl (heq_of_eq (by dsimp; omega))))))
          · intro ⟨k, ⟨s, ⟨t, j⟩⟩⟩ hx; simp only [mem_sigma, mem_range] at hx; dsimp
            rw [show j + (k - j) = k by omega, show s + j - j = s by omega,
              show r - (s + j) - t - (k - j) = r - k - s - t by omega,
              show r - (s + j) - t = r - s - t - j by omega]
        rw [hreindex, sum_range_succ' (fun s ↦ ∑ t ∈ range (r + 1 - s + 1),
          (((r + 1 - t : ℕ) : K) * ((Ring.choose (-(s : ℤ)) (r + 1 - s - t) : ℤ) : K)) •
            ((A.field (A.liDeltaCoeff h lam s a))[[n + (r + 1 - s - t : ℕ)]])
              (A.liDeltaCoeff h lam t b))]
        have hs0_zero : ∑ t ∈ range (r + 1 - 0 + 1),
            (((r + 1 - t : ℕ) : K) * ((Ring.choose (-((0 : ℕ) : ℤ)) (r + 1 - 0 - t) : ℤ) : K)) •
              ((A.field (A.liDeltaCoeff h lam 0 a))[[n + (r + 1 - 0 - t : ℕ)]])
                (A.liDeltaCoeff h lam t b) = 0 := sum_eq_zero fun t ht ↦ by
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (mem_range.mp ht)) with rfl | hlt; · simp
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r + 1 - 0 - t ≠ 0)
          rw [Nat.cast_zero, neg_zero, hm, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,
            Ring.choose_natCast, Nat.choose_zero_succ, Nat.cast_zero, Int.cast_zero, mul_zero,
            zero_smul]
        rw [hs0_zero, add_zero]
        refine sum_congr rfl fun s' hs' ↦ ?_
        rw [show r + 1 - (s' + 1) = r - s' by omega]
        refine sum_congr rfl fun t ht ↦ ?_
        have hstep_d : ∑ j ∈ range (s' + 1), ∑ d ∈ range (r - s' - t + 1),
              (lam * (-1 : K) ^ (j + d) * ((j + d + 1).choose (j + 1) : K) *
                ((Ring.choose (-((s' - j : ℕ) : ℤ)) (r - s' - t - d) : ℤ) : K)) •
                ((A.field (((A.field h)[[(j + 1 : ℕ)]]) (A.liDeltaCoeff h lam (s' - j) a)))
                  [[n + (r - s' - t : ℕ)]]) (A.liDeltaCoeff h lam t b) =
            ((Ring.choose (-((s' + 2 : ℕ) : ℤ)) (r - s' - t) : ℤ) : K) •
              ((A.field (∑ j ∈ range (s' + 1), (lam * (-1 : K) ^ j) •
                  (((A.field h)[[(j + 1 : ℕ)]]) (A.liDeltaCoeff h lam (s' - j) a))))
                [[n + (r - s' - t : ℕ)]]) (A.liDeltaCoeff h lam t b) := by
          simp only [map_sum, map_smul, Finset.sum_apply, LinearMap.sum_apply,
            Pi.smul_apply, LinearMap.smul_apply, smul_sum]
          refine sum_congr rfl fun j hj ↦ ?_
          rw [← sum_smul]
          have hv := hvand j (s' - j) (r - s' - t)
          rw [show s' - j + j + 2 = s' + 2 by rw [mem_range] at hj; omega] at hv
          rw [show (∑ d ∈ range (r - s' - t + 1), lam * (-1 : K) ^ (j + d) *
                ((j + d + 1).choose (j + 1) : K) *
                ((Ring.choose (-((s' - j : ℕ) : ℤ)) (r - s' - t - d) : ℤ) : K)) =
              lam * ∑ d ∈ range (r - s' - t + 1), (-1 : K) ^ (j + d) *
                ((j + d + 1).choose (j + 1) : K) *
                ((Ring.choose (-((s' - j : ℕ) : ℤ)) (r - s' - t - d) : ℤ) : K) by
            rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring, hv, smul_smul]
          congr 1; ring
        rw [hstep_d]
        have hs'0 : ((s' + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero s')
        have hrec : ∑ j ∈ range (s' + 1), (lam * (-1 : K) ^ j) •
              (((A.field h)[[(j + 1 : ℕ)]]) (A.liDeltaCoeff h lam (s' - j) a)) =
            ((s' + 1 : ℕ) : K) • A.liDeltaCoeff h lam (s' + 1) a := by
          rw [liDeltaCoeff_succ, LinearMap.smul_apply, smul_inv_smul₀ hs'0, LinearMap.sum_apply]
          exact sum_congr rfl fun _ _ ↦ rfl
        rw [hrec, map_smul, map_smul, Pi.smul_apply, LinearMap.smul_apply, smul_smul,
          mul_comm ((Ring.choose (-((s' + 2 : ℕ) : ℤ)) (r - s' - t) : ℤ) : K), hbin s' (r - s' - t),
          show s' + 1 + (r - s' - t) = r + 1 - t by rw [mem_range] at hs' ht; omega]

omit [CharZero K] in
private def liShiftedFieldAux (A : FormalVertexAxioms K V) {ω h : V}
    {weight : ℤ → Submodule K V} (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
    (hh_wt : h ∈ weight 1) (lam : K) (v : V) : VertexOperator K V :=
  PaperLib.Algebra.Vertex.VertexOperator.ofNcoeff
    (fun m ↦
      { toFun := fun x ↦ ∑ᶠ r : ℕ, ((A.field (A.liDeltaCoeff h lam r v))[[m - r]]) x
        map_add' := fun x y ↦ by
          obtain ⟨N, hN⟩ := A.exists_liDeltaCoeff_eq_zero hgr hh_wt lam v
          have hcut (z : V) : (∑ᶠ r : ℕ, ((A.field (A.liDeltaCoeff h lam r v))[[m - r]]) z) =
              ∑ r ∈ range N, ((A.field (A.liDeltaCoeff h lam r v))[[m - r]]) z :=
            finsum_eq_sum_of_support_subset _ fun r hr ↦ by
              rw [mem_coe, mem_range]; by_contra! hge; exact hr (by dsimp; rw [hN r hge]; simp)
          rw [hcut (x + y), hcut x, hcut y, ← sum_add_distrib]
          exact sum_congr rfl fun _ _ ↦ map_add _ x y
        map_smul' := fun c x ↦ by
          obtain ⟨N, hN⟩ := A.exists_liDeltaCoeff_eq_zero hgr hh_wt lam v
          have hcut (z : V) : (∑ᶠ r : ℕ, ((A.field (A.liDeltaCoeff h lam r v))[[m - r]]) z) =
              ∑ r ∈ range N, ((A.field (A.liDeltaCoeff h lam r v))[[m - r]]) z :=
            finsum_eq_sum_of_support_subset _ fun r hr ↦ by
              rw [mem_coe, mem_range]; by_contra! hge; exact hr (by dsimp; rw [hN r hge]; simp)
          rw [hcut (c • x), hcut x, RingHom.id_apply, smul_sum]
          exact sum_congr rfl fun _ _ ↦ map_smul _ c x })
    fun x ↦ by
      obtain ⟨N, hN⟩ := A.exists_liDeltaCoeff_eq_zero hgr hh_wt lam v
      have hM : ∀ r ∈ range N, ∃ M : ℕ, ∀ n : ℤ, (M : ℤ) ≤ n →
          ((A.field (A.liDeltaCoeff h lam r v))[[n]]) x = 0 := fun r _ ↦
        (A.field (A.liDeltaCoeff h lam r v)).exists_forall_ncoeff_apply_eq_zero x
      choose M hM using hM
      refine ⟨N + (range N).sup (fun r ↦ if hr : r ∈ range N then M r hr else 0), fun n hn ↦ ?_⟩
      change ∑ᶠ r : ℕ, ((A.field (A.liDeltaCoeff h lam r v))[[n - r]]) x = 0
      refine finsum_eq_zero_of_forall_eq_zero fun r ↦ ?_
      by_cases hr : r < N
      · have hr' : r ∈ range N := mem_range.mpr hr
        have hle : M r hr' ≤ (range N).sup (fun r ↦ if hr : r ∈ range N then M r hr else 0) := by
          simpa [hr'] using Finset.le_sup (f := fun r ↦ if hr : r ∈ range N then M r hr else 0) hr'
        exact hM r hr' (n - r) (by omega)
      · rw [hN r (not_lt.mp hr)]; simp

omit [CharZero K] in
private lemma liShiftedFieldAux_ncoeff_apply (A : FormalVertexAxioms K V) {ω h : V}
    {weight : ℤ → Submodule K V} (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
    (hh_wt : h ∈ weight 1) (lam : K) (v : V) (m : ℤ) (x : V) :
    ((A.liShiftedFieldAux hgr hh_wt lam v)[[m]]) x =
      ∑ᶠ r : ℕ, ((A.field (A.liDeltaCoeff h lam r v))[[m - r]]) x := by
  simp [liShiftedFieldAux]

omit [CharZero K] in
private def liShiftedField (A : FormalVertexAxioms K V) {ω h : V} {weight : ℤ → Submodule K V}
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight) (hh_wt : h ∈ weight 1) (lam : K) :
    V →ₗ[K] VertexOperator K V where
  toFun := A.liShiftedFieldAux hgr hh_wt lam
  map_add' u v := VertexOperator.ext_ncoeff fun m ↦ LinearMap.ext fun x ↦ by
    obtain ⟨N₁, hN₁⟩ := A.exists_liDeltaCoeff_eq_zero hgr hh_wt lam u
    obtain ⟨N₂, hN₂⟩ := A.exists_liDeltaCoeff_eq_zero hgr hh_wt lam v
    let N := max N₁ N₂
    have hcut (z : V) (hNz : ∀ r, N ≤ r → A.liDeltaCoeff h lam r z = 0) :
        (∑ᶠ r : ℕ, ((A.field (A.liDeltaCoeff h lam r z))[[m - r]]) x) =
          ∑ r ∈ range N, ((A.field (A.liDeltaCoeff h lam r z))[[m - r]]) x :=
      finsum_eq_sum_of_support_subset _ fun r hr ↦ by
        rw [mem_coe, mem_range]; by_contra! hge; exact hr (by dsimp; rw [hNz r hge]; simp)
    rw [map_add, Pi.add_apply, LinearMap.add_apply, liShiftedFieldAux_ncoeff_apply,
      liShiftedFieldAux_ncoeff_apply, liShiftedFieldAux_ncoeff_apply,
      hcut (u + v) (fun r hr ↦ by
        rw [map_add, hN₁ r (le_trans (le_max_left _ _) hr),
          hN₂ r (le_trans (le_max_right _ _) hr), add_zero]),
      hcut u (fun r hr ↦ hN₁ r (le_trans (le_max_left _ _) hr)),
      hcut v (fun r hr ↦ hN₂ r (le_trans (le_max_right _ _) hr)), ← sum_add_distrib]
    exact sum_congr rfl fun _ _ ↦ by simp
  map_smul' c v := VertexOperator.ext_ncoeff fun m ↦ LinearMap.ext fun x ↦ by
    obtain ⟨N, hN⟩ := A.exists_liDeltaCoeff_eq_zero hgr hh_wt lam v
    have hcut (z : V) (hNz : ∀ r, N ≤ r → A.liDeltaCoeff h lam r z = 0) :
        (∑ᶠ r : ℕ, ((A.field (A.liDeltaCoeff h lam r z))[[m - r]]) x) =
          ∑ r ∈ range N, ((A.field (A.liDeltaCoeff h lam r z))[[m - r]]) x :=
      finsum_eq_sum_of_support_subset _ fun r hr ↦ by
        rw [mem_coe, mem_range]; by_contra! hge; exact hr (by dsimp; rw [hNz r hge]; simp)
    rw [RingHom.id_apply, map_smul, Pi.smul_apply, LinearMap.smul_apply,
      liShiftedFieldAux_ncoeff_apply, liShiftedFieldAux_ncoeff_apply,
      hcut (c • v) (fun r hr ↦ by rw [map_smul, hN r hr, smul_zero]), hcut v hN, smul_sum]
    exact sum_congr rfl fun _ _ ↦ by simp

omit [CharZero K] in
private lemma liShiftedField_ncoeff_apply (A : FormalVertexAxioms K V) {ω h : V}
    {weight : ℤ → Submodule K V} (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
    (hh_wt : h ∈ weight 1) (lam : K) (v : V) (m : ℤ) (x : V) :
    ((A.liShiftedField hgr hh_wt lam v)[[m]]) x =
      ∑ᶠ r : ℕ, ((A.field (A.liDeltaCoeff h lam r v))[[m - r]]) x :=
  A.liShiftedFieldAux_ncoeff_apply hgr hh_wt lam v m x

omit [CharZero K] in
private lemma liShiftedField_ncoeff_eq_sum (A : FormalVertexAxioms K V) {ω h : V}
    {weight : ℤ → Submodule K V} (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
    (hh_wt : h ∈ weight 1) (lam : K) (v : V) (m : ℤ) {N : ℕ}
    (hN : ∀ r : ℕ, N ≤ r → A.liDeltaCoeff h lam r v = 0) :
    (A.liShiftedField hgr hh_wt lam v)[[m]] =
      ∑ r ∈ range N, (A.field (A.liDeltaCoeff h lam r v))[[m - r]] := by
  ext x; rw [liShiftedField_ncoeff_apply, LinearMap.sum_apply]
  exact finsum_eq_sum_of_support_subset _ fun r hr ↦ by
    rw [mem_coe, mem_range]; by_contra! hge; exact hr (by dsimp; rw [hN r hge]; simp)

/-- **Li's $\Delta$-operator shifted module**: given a grading-restricted VOA `(A, ω, weight)` and
a weight-`1` state `h` with `h_(0) = 0`, equips `V` with the shifted `A`-module action
`Y^Δ(v, z) = Y(Δ(λ h, z) v, z)`. -/
def liShiftedModule (A : FormalVertexAxioms K V) {ω h : V} {weight : ℤ → Submodule K V}
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight) (hh_wt : h ∈ weight 1)
    (hh0 : (A.field h)[[0]] = 0) (lam : K) : FormalVertexModule A V where
  field := A.liShiftedField hgr hh_wt lam
  field_vacuum := VertexOperator.ext_ncoeff fun m ↦ LinearMap.ext fun x ↦ by
    rw [liShiftedField_ncoeff_apply, finsum_eq_single _ 0 (fun r hr ↦ by
      rw [liDeltaCoeff_apply_vacuum, ite_eq_right_iff.mpr fun h ↦ absurd h hr]; simp)]
    simp [A.ncoeff_field_vacuum, PaperLib.Algebra.Vertex.VertexOperator.ncoeff_scalarField]
  field_translation a := VertexOperator.ext_ncoeff fun m ↦ LinearMap.ext fun x ↦ by
    obtain ⟨N, hN⟩ := A.exists_liDeltaCoeff_eq_zero hgr hh_wt lam a
    have hNT : ∀ r, N + 1 ≤ r → A.liDeltaCoeff h lam r (A.translation a) = 0 := fun r hr ↦ by
      have hc := LinearMap.congr_fun (A.liDeltaCoeff_translation_comm hh0 lam r) a
      rw [LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp, hN r (by omega), map_zero,
        zero_add, ite_eq_right_iff.mpr fun h ↦ by omega, LinearMap.smul_apply,
        hN (r - 1) (by omega), smul_zero] at hc
      exact hc
    rw [liShiftedField_ncoeff_eq_sum A hgr hh_wt lam (A.translation a) m hNT, ncoeff_derivative,
      liShiftedField_ncoeff_eq_sum A hgr hh_wt lam a (m - 1) hN, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.sum_apply, smul_sum]
    have hsplit : ∑ r ∈ range (N + 1),
          ((A.field (A.liDeltaCoeff h lam r (A.translation a)))[[m - r]]) x =
        (∑ r ∈ range (N + 1), (-(m - (r : ℤ))) •
          ((A.field (A.liDeltaCoeff h lam r a))[[m - 1 - r]]) x) +
        (∑ r ∈ range N, (-(r : ℤ)) •
          ((A.field (A.liDeltaCoeff h lam r a))[[m - 1 - r]]) x) := by
      have hterm (r : ℕ) : ((A.field (A.liDeltaCoeff h lam r (A.translation a)))[[m - r]]) x =
          (-(m - (r : ℤ))) • ((A.field (A.liDeltaCoeff h lam r a))[[m - 1 - r]]) x +
          if r = 0 then 0 else
            (-((r - 1 : ℕ) : ℤ)) • ((A.field (A.liDeltaCoeff h lam (r - 1) a))[[m - r]]) x := by
        have hc := LinearMap.congr_fun (A.liDeltaCoeff_translation_comm hh0 lam r) a
        rw [LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp] at hc
        rw [hc, map_add, map_add, Pi.add_apply, LinearMap.add_apply, A.ncoeff_field_translation,
          LinearMap.smul_apply, show m - (r : ℤ) - 1 = m - 1 - r by omega]
        congr 1; split_ifs; · simp
        rw [LinearMap.smul_apply, map_smul, map_smul, Pi.smul_apply, LinearMap.smul_apply,
          ← Int.cast_smul_eq_zsmul K]; simp
      rw [sum_congr rfl (fun r _ ↦ hterm r), sum_add_distrib]
      congr 1
      rw [sum_range_succ', ite_eq_left_iff.mpr fun h ↦ absurd rfl h, add_zero]
      refine sum_congr rfl fun r _ ↦ by
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero r), Nat.add_sub_cancel,
          show m - ((r + 1 : ℕ) : ℤ) = m - 1 - r by omega]
    rw [hsplit, sum_range_succ, hN N le_rfl, map_zero, map_zero, Pi.zero_apply,
      LinearMap.zero_apply, smul_zero, add_zero, ← sum_add_distrib]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [← add_smul, show -(m - (r : ℤ)) + -(r : ℤ) = -m by omega]
  exists_isLocalOfOrder a b := by
    obtain ⟨Na, hNa⟩ := A.exists_liDeltaCoeff_eq_zero hgr hh_wt lam a
    obtain ⟨Nb, hNb⟩ := A.exists_liDeltaCoeff_eq_zero hgr hh_wt lam b
    have hloc : ∀ p ∈ range Na, ∀ q ∈ range Nb, ∃ M : ℕ,
        (A.field (A.liDeltaCoeff h lam p a)).IsLocalOfOrder
          (A.field (A.liDeltaCoeff h lam q b)) M := fun p _ q _ ↦ A.exists_isLocalOfOrder _ _
    choose M hM using hloc
    let Mmax : ℕ := (range Na).sup fun p ↦ (range Nb).sup fun q ↦
      if hp : p ∈ range Na then if hq : q ∈ range Nb then M p hp q hq else 0 else 0
    refine ⟨Mmax, isLocalOfOrder_iff.mpr fun m n ↦ ?_⟩
    have hexp (ij : ℕ × ℕ) : (A.liShiftedField hgr hh_wt lam a)[[m + ij.1]] *
          (A.liShiftedField hgr hh_wt lam b)[[n + ij.2]] -
        (A.liShiftedField hgr hh_wt lam b)[[n + ij.2]] *
          (A.liShiftedField hgr hh_wt lam a)[[m + ij.1]] =
        ∑ p ∈ range Na, ∑ q ∈ range Nb,
          ((A.field (A.liDeltaCoeff h lam p a))[[(m - p) + ij.1]] *
            (A.field (A.liDeltaCoeff h lam q b))[[(n - q) + ij.2]] -
          (A.field (A.liDeltaCoeff h lam q b))[[(n - q) + ij.2]] *
            (A.field (A.liDeltaCoeff h lam p a))[[(m - p) + ij.1]]) := by
      rw [liShiftedField_ncoeff_eq_sum A hgr hh_wt lam a (m + ij.1) hNa,
        liShiftedField_ncoeff_eq_sum A hgr hh_wt lam b (n + ij.2) hNb,
        sum_mul, mul_sum]
      conv_lhs => arg 1; arg 2; ext p; rw [mul_sum]
      conv_lhs => arg 2; arg 2; ext p; rw [sum_mul]
      rw [← sum_sub_distrib]; refine sum_congr rfl fun p _ ↦ ?_
      rw [← sum_sub_distrib]; refine sum_congr rfl fun q _ ↦ ?_
      rw [show m + (ij.1 : ℤ) - p = m - p + ij.1 by omega,
        show n + (ij.2 : ℤ) - q = n - q + ij.2 by omega]
    have hsum_eq : ∑ ij ∈ HasAntidiagonal.antidiagonal Mmax,
          Mmax.choose ij.1 • (-1 : ℤ) ^ ij.2 •
            ((A.liShiftedField hgr hh_wt lam a)[[m + ij.1]] *
              (A.liShiftedField hgr hh_wt lam b)[[n + ij.2]] -
            (A.liShiftedField hgr hh_wt lam b)[[n + ij.2]] *
              (A.liShiftedField hgr hh_wt lam a)[[m + ij.1]]) =
        ∑ p ∈ range Na, ∑ q ∈ range Nb, ∑ ij ∈ HasAntidiagonal.antidiagonal Mmax,
          Mmax.choose ij.1 • (-1 : ℤ) ^ ij.2 •
            ((A.field (A.liDeltaCoeff h lam p a))[[(m - p) + ij.1]] *
              (A.field (A.liDeltaCoeff h lam q b))[[(n - q) + ij.2]] -
            (A.field (A.liDeltaCoeff h lam q b))[[(n - q) + ij.2]] *
              (A.field (A.liDeltaCoeff h lam p a))[[(m - p) + ij.1]]) := by
      simp_rw [hexp, smul_sum]; rw [sum_comm]; refine sum_congr rfl fun _ _ ↦ sum_comm
    rw [hsum_eq]; refine sum_eq_zero fun p hp ↦ sum_eq_zero fun q hq ↦ ?_
    have hle : M p hp q hq ≤ Mmax := by
      have h1 : M p hp q hq ≤ (range Nb).sup fun q' ↦
          if hp' : p ∈ range Na then if hq' : q' ∈ range Nb then M p hp' q' hq' else 0 else 0 := by
        simpa [hp, hq] using Finset.le_sup (f := fun q' ↦
          if hp' : p ∈ range Na then if hq' : q' ∈ range Nb then M p hp' q' hq' else 0 else 0) hq
      exact le_trans h1 (Finset.le_sup (f := fun p' ↦ (range Nb).sup fun q' ↦
        if hp' : p' ∈ range Na then if hq' : q' ∈ range Nb then M p' hp' q' hq' else 0 else 0) hp)
    exact isLocalOfOrder_iff.mp ((hM p hp q hq).mono hle) (m - p) (n - q)
  field_ncoeff_apply a b q := VertexOperator.ext_ncoeff fun m ↦ LinearMap.ext fun x ↦ by
    obtain ⟨Na', hNa'⟩ := A.exists_liDeltaCoeff_eq_zero hgr hh_wt lam a
    obtain ⟨Nb', hNb'⟩ := A.exists_liDeltaCoeff_eq_zero hgr hh_wt lam b
    obtain ⟨Nab, hNab⟩ := A.exists_liDeltaCoeff_eq_zero hgr hh_wt lam (((A.field a)[[q]]) b)
    let Na := Na' + 1; let Nb := Nb' + 1
    have hNa : ∀ r, Na ≤ r → A.liDeltaCoeff h lam r a = 0 := fun r hr ↦ hNa' r (by omega)
    have hNb : ∀ r, Nb ≤ r → A.liDeltaCoeff h lam r b = 0 := fun r hr ↦ hNb' r (by omega)
    have hbound : ∀ p ∈ range Na, ∀ t ∈ range Nb, ∃ L : ℕ,
        ∀ i : ℕ, L ≤ i →
          ((A.field (A.liDeltaCoeff h lam p a))[[q + i]]) (A.liDeltaCoeff h lam t b) = 0 ∧
          ((A.field (A.liDeltaCoeff h lam t b))[[m - t + i]]) x = 0 ∧
          ((A.field (A.liDeltaCoeff h lam p a))[[(-(p : ℤ)) + i]]) x = 0 := fun p _ t _ ↦ by
      obtain ⟨L₁, hL₁⟩ := (A.field (A.liDeltaCoeff h lam p a)).exists_forall_ncoeff_apply_eq_zero
        (A.liDeltaCoeff h lam t b)
      obtain ⟨L₂, hL₂⟩ := (A.field (A.liDeltaCoeff h lam t b)).exists_forall_ncoeff_apply_eq_zero x
      obtain ⟨L₃, hL₃⟩ := (A.field (A.liDeltaCoeff h lam p a)).exists_forall_ncoeff_apply_eq_zero x
      exact ⟨max (L₁ + q.natAbs) (max (L₂ + (m - t).natAbs) (L₃ + p)),
        fun i hi ↦ ⟨hL₁ _ (by omega), hL₂ _ (by omega), hL₃ _ (by omega)⟩⟩
    choose L hL using hbound
    let Lmax : ℕ := max Nab ((range Na).sup fun p ↦ (range Nb).sup fun t ↦
      if hp : p ∈ range Na then if ht : t ∈ range Nb then L p hp t ht else 0 else 0) + Na + Nb
    have hLmax_le (p : ℕ) (hp : p ∈ range Na) (t : ℕ) (ht : t ∈ range Nb) :
        L p hp t ht + Na + Nb ≤ Lmax := by
      have h1 : L p hp t ht ≤ (range Nb).sup fun t' ↦
          if hp' : p ∈ range Na then if ht' : t' ∈ range Nb then L p hp' t' ht' else 0 else 0 := by
        simpa [hp, ht] using Finset.le_sup (f := fun t' ↦
          if hp' : p ∈ range Na then if ht' : t' ∈ range Nb then L p hp' t' ht' else 0 else 0) ht
      have h2 := le_trans h1 (Finset.le_sup (f := fun p' ↦ (range Nb).sup fun t' ↦
        if hp' : p' ∈ range Na then if ht' : t' ∈ range Nb then L p' hp' t' ht' else 0 else 0) hp)
      omega
    rw [PaperLib.Algebra.Vertex.VertexOperator.ncoeff_nthProduct_apply,
      liShiftedField_ncoeff_eq_sum A hgr hh_wt lam (((A.field a)[[q]]) b)
        m (N := Lmax) (fun r hr ↦ hNab r (by omega)), LinearMap.sum_apply]
    have hNa0 : 0 ∈ range Na := mem_range.mpr (Nat.succ_pos Na')
    have hNb0 : 0 ∈ range Nb := mem_range.mpr (Nat.succ_pos Nb')
    have hrhs1 : (∑ᶠ i : ℕ, (-1 : ℤ) ^ i • Ring.choose q i •
          ((A.liShiftedField hgr hh_wt lam a)[[q - i]])
            (((A.liShiftedField hgr hh_wt lam b)[[m + i]]) x)) =
        ∑ p ∈ range Na, ∑ t ∈ range Nb, ∑ i ∈ range Lmax, (-1 : ℤ) ^ i • Ring.choose q i •
          ((A.field (A.liDeltaCoeff h lam p a))[[(-(p : ℤ)) + q - i]])
            (((A.field (A.liDeltaCoeff h lam t b))[[(m - t) + i]]) x) := by
      rw [finsum_eq_sum_of_support_subset _ (s := range Lmax) (fun i hi ↦ by
        rw [mem_coe, mem_range]; by_contra! hge; apply hi; dsimp only
        rw [liShiftedField_ncoeff_eq_sum A hgr hh_wt lam b (m + i) hNb, LinearMap.sum_apply,
          sum_eq_zero fun t ht ↦ by
            rw [show m + (i : ℤ) - t = m - t + i by omega]
            exact (hL 0 hNa0 t ht i (by have := hLmax_le 0 hNa0 t ht; omega)).2.1,
          map_zero, smul_zero, smul_zero])]
      have hinner (i : ℕ) : (-1 : ℤ) ^ i • Ring.choose q i •
            ((A.liShiftedField hgr hh_wt lam a)[[q - i]])
              (((A.liShiftedField hgr hh_wt lam b)[[m + i]]) x) =
          ∑ p ∈ range Na, ∑ t ∈ range Nb, (-1 : ℤ) ^ i • Ring.choose q i •
            ((A.field (A.liDeltaCoeff h lam p a))[[(-(p : ℤ)) + q - i]])
              (((A.field (A.liDeltaCoeff h lam t b))[[(m - t) + i]]) x) := by
        rw [liShiftedField_ncoeff_eq_sum A hgr hh_wt lam a (q - i) hNa,
          liShiftedField_ncoeff_eq_sum A hgr hh_wt lam b (m + i) hNb,
          LinearMap.sum_apply, LinearMap.sum_apply, smul_sum, smul_sum]
        refine sum_congr rfl fun p _ ↦ ?_
        rw [map_sum, smul_sum, smul_sum]; refine sum_congr rfl fun t _ ↦ ?_
        rw [show q - (i : ℤ) - p = -(p : ℤ) + q - i by omega,
          show m + (i : ℤ) - t = m - t + i by omega]
      rw [sum_congr rfl (fun i _ ↦ hinner i), sum_comm]
      exact sum_congr rfl fun _ _ ↦ sum_comm
    have hrhs2 : (∑ᶠ i : ℕ, (-1 : ℤ) ^ i • Ring.choose q i • (q.negOnePow : ℤ) •
          ((A.liShiftedField hgr hh_wt lam b)[[m + q - i]])
            (((A.liShiftedField hgr hh_wt lam a)[[(i : ℤ)]]) x)) =
        ∑ p ∈ range Na, ∑ t ∈ range Nb, ∑ i ∈ range Lmax,
          (-1 : ℤ) ^ i • Ring.choose q i • (q.negOnePow : ℤ) •
            ((A.field (A.liDeltaCoeff h lam t b))[[(m - t) + q - i]])
              (((A.field (A.liDeltaCoeff h lam p a))[[(-(p : ℤ)) + i]]) x) := by
      rw [finsum_eq_sum_of_support_subset _ (s := range Lmax) (fun i hi ↦ by
        rw [mem_coe, mem_range]; by_contra! hge; apply hi; dsimp only
        rw [liShiftedField_ncoeff_eq_sum A hgr hh_wt lam a i hNa, LinearMap.sum_apply,
          sum_eq_zero fun p hp ↦ by
            rw [show (i : ℤ) - p = -(p : ℤ) + i by omega]
            exact (hL p hp 0 hNb0 i (by have := hLmax_le p hp 0 hNb0; omega)).2.2,
          map_zero, smul_zero, smul_zero, smul_zero])]
      have hinner (i : ℕ) : (-1 : ℤ) ^ i • Ring.choose q i • (q.negOnePow : ℤ) •
            ((A.liShiftedField hgr hh_wt lam b)[[m + q - i]])
              (((A.liShiftedField hgr hh_wt lam a)[[(i : ℤ)]]) x) =
          ∑ p ∈ range Na, ∑ t ∈ range Nb,
            (-1 : ℤ) ^ i • Ring.choose q i • (q.negOnePow : ℤ) •
              ((A.field (A.liDeltaCoeff h lam t b))[[(m - t) + q - i]])
                (((A.field (A.liDeltaCoeff h lam p a))[[(-(p : ℤ)) + i]]) x) := by
        rw [liShiftedField_ncoeff_eq_sum A hgr hh_wt lam b (m + q - i) hNb,
          liShiftedField_ncoeff_eq_sum A hgr hh_wt lam a i hNa,
          LinearMap.sum_apply, LinearMap.sum_apply, smul_sum, smul_sum, smul_sum]
        conv_lhs => arg 2; ext t; rw [map_sum, smul_sum, smul_sum, smul_sum]
        rw [sum_comm]; refine sum_congr rfl fun p _ ↦ sum_congr rfl fun t _ ↦ ?_
        rw [show m + q - (i : ℤ) - t = (m - t) + q - i by omega,
          show (i : ℤ) - p = -(p : ℤ) + i by omega]
      rw [sum_congr rfl (fun i _ ↦ hinner i), sum_comm]
      exact sum_congr rfl fun _ _ ↦ sum_comm
    rw [hrhs1, hrhs2, ← sum_sub_distrib]
    have hrhs_borch : ∑ p ∈ range Na,
          ((∑ t ∈ range Nb, ∑ i ∈ range Lmax, (-1 : ℤ) ^ i • Ring.choose q i •
              ((A.field (A.liDeltaCoeff h lam p a))[[(-(p : ℤ)) + q - i]])
                (((A.field (A.liDeltaCoeff h lam t b))[[(m - t) + i]]) x)) -
            ∑ t ∈ range Nb, ∑ i ∈ range Lmax,
              (-1 : ℤ) ^ i • Ring.choose q i • (q.negOnePow : ℤ) •
                ((A.field (A.liDeltaCoeff h lam t b))[[(m - t) + q - i]])
                  (((A.field (A.liDeltaCoeff h lam p a))[[(-(p : ℤ)) + i]]) x)) =
        ∑ p ∈ range Na, ∑ t ∈ range Nb, ∑ i ∈ range Lmax,
          ((Ring.choose (-(p : ℤ)) i : ℤ) : K) •
            ((A.field (((A.field (A.liDeltaCoeff h lam p a))[[q + i]])
                (A.liDeltaCoeff h lam t b)))[[m - p - t - i]]) x := by
      refine sum_congr rfl fun p hp ↦ ?_
      rw [← sum_sub_distrib]; refine sum_congr rfl fun t ht ↦ ?_
      rw [← sum_sub_distrib]
      have hbi := (A.borcherds_identity_eq_sum (A.liDeltaCoeff h lam p a) (A.liDeltaCoeff h lam t b)
        x (-(p : ℤ)) (m - t) q (L := Lmax) (M := Lmax)
        (fun i hi ↦ (hL p hp t ht i (by have := hLmax_le p hp t ht; omega)).1)
        (fun i hi ↦ (hL p hp t ht i (by have := hLmax_le p hp t ht; omega)).2.1)
        (fun i hi ↦ (hL p hp t ht i (by have := hLmax_le p hp t ht; omega)).2.2)).symm
      rw [show (∑ i ∈ range Lmax, ((-1 : ℤ) ^ i • Ring.choose q i •
            ((A.field (A.liDeltaCoeff h lam p a))[[(-(p : ℤ)) + q - i]])
              (((A.field (A.liDeltaCoeff h lam t b))[[(m - t) + i]]) x) -
          (-1 : ℤ) ^ i • Ring.choose q i • (q.negOnePow : ℤ) •
            ((A.field (A.liDeltaCoeff h lam t b))[[(m - t) + q - i]])
              (((A.field (A.liDeltaCoeff h lam p a))[[(-(p : ℤ)) + i]]) x))) =
        ∑ i ∈ range Lmax, (-1 : ℤ) ^ i • Ring.choose q i •
          (((A.field (A.liDeltaCoeff h lam p a))[[(-(p : ℤ)) + q - i]])
              (((A.field (A.liDeltaCoeff h lam t b))[[(m - t) + i]]) x) -
            (q.negOnePow : ℤ) • ((A.field (A.liDeltaCoeff h lam t b))[[(m - t) + q - i]])
              (((A.field (A.liDeltaCoeff h lam p a))[[(-(p : ℤ)) + i]]) x)) from
        sum_congr rfl fun _ _ ↦ by rw [smul_sub, smul_sub], hbi]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [show -(p : ℤ) + (m - t) - i = m - p - t - i by omega, ← Int.cast_smul_eq_zsmul K]
    rw [hrhs_borch]
    have hlhs_exp : ∑ r ∈ range Lmax,
          ((A.field (A.liDeltaCoeff h lam r (((A.field a)[[q]]) b)))[[m - r]]) x =
        ∑ r ∈ range Lmax, ∑ p ∈ range (r + 1), ∑ t ∈ range (r - p + 1),
          ((Ring.choose (-(p : ℤ)) (r - p - t) : ℤ) : K) •
            ((A.field (((A.field (A.liDeltaCoeff h lam p a))[[q + (r - p - t : ℕ)]])
                (A.liDeltaCoeff h lam t b)))[[m - r]]) x := by
      refine sum_congr rfl fun r _ ↦ ?_
      rw [A.liDeltaCoeff_ncoeff_apply hh0 lam a b q r, map_sum, map_sum, Finset.sum_apply,
        LinearMap.sum_apply]
      refine sum_congr rfl fun p _ ↦ ?_
      rw [map_sum, map_sum, Finset.sum_apply, LinearMap.sum_apply]
      refine sum_congr rfl fun t _ ↦ ?_
      rw [map_smul, map_smul, Pi.smul_apply, LinearMap.smul_apply]
    rw [hlhs_exp]
    let T : Finset ((ℕ × ℕ) × ℕ) :=
      ((range Na ×ˢ range Nb) ×ˢ range Lmax).filter (fun x ↦ x.1.1 + x.1.2 + x.2 < Lmax)
    have hL_eq : (∑ r ∈ range Lmax, ∑ p ∈ range (r + 1), ∑ t ∈ range (r - p + 1),
          ((Ring.choose (-(p : ℤ)) (r - p - t) : ℤ) : K) •
            ((A.field (((A.field (A.liDeltaCoeff h lam p a))[[q + (r - p - t : ℕ)]])
                (A.liDeltaCoeff h lam t b)))[[m - r]]) x) =
        ∑ y ∈ T, ((Ring.choose (-(y.1.1 : ℤ)) y.2 : ℤ) : K) •
          ((A.field (((A.field (A.liDeltaCoeff h lam y.1.1 a))[[q + y.2]])
              (A.liDeltaCoeff h lam y.1.2 b)))[[m - y.1.1 - y.1.2 - y.2]]) x := by
      simp_rw [sum_sigma']
      have hsub : ∑ z ∈ (((range Lmax).sigma fun r ↦ (range (r + 1)).sigma fun p ↦
              range (r - p + 1)).filter (fun z ↦ z.2.1 < Na ∧ z.2.2 < Nb)),
            ((Ring.choose (-(z.2.1 : ℤ)) (z.1 - z.2.1 - z.2.2) : ℤ) : K) •
              ((A.field (((A.field (A.liDeltaCoeff h lam z.2.1 a))
                  [[q + (z.1 - z.2.1 - z.2.2 : ℕ)]]) (A.liDeltaCoeff h lam z.2.2 b)))
                [[m - z.1]]) x =
          ∑ z ∈ ((range Lmax).sigma fun r ↦ (range (r + 1)).sigma fun p ↦ range (r - p + 1)),
            ((Ring.choose (-(z.2.1 : ℤ)) (z.1 - z.2.1 - z.2.2) : ℤ) : K) •
              ((A.field (((A.field (A.liDeltaCoeff h lam z.2.1 a))
                  [[q + (z.1 - z.2.1 - z.2.2 : ℕ)]]) (A.liDeltaCoeff h lam z.2.2 b)))
                [[m - z.1]]) x :=
        sum_subset (filter_subset _ _) fun z hz hnot ↦ by
          rw [mem_filter] at hnot
          have hfail : ¬ (z.2.1 < Na ∧ z.2.2 < Nb) := fun h ↦ hnot ⟨hz, h⟩
          rw [not_and_or, not_lt, not_lt] at hfail
          rcases hfail with hp | ht
          · rw [hNa z.2.1 hp]; simp
          · rw [hNb z.2.2 ht]; simp
      rw [← hsub]
      refine sum_bij' (fun z _ ↦ ((z.2.1, z.2.2), z.1 - z.2.1 - z.2.2))
        (fun y _ ↦ ⟨y.1.1 + y.1.2 + y.2, ⟨y.1.1, y.1.2⟩⟩) ?_ ?_ ?_ ?_ ?_
      · intro z hz; simp only [mem_filter, mem_sigma, mem_range, T, mem_product] at hz ⊢; omega
      · intro y hy; simp only [T, mem_filter, mem_product, mem_range, mem_sigma] at hy ⊢; omega
      · intro ⟨r, ⟨p, t⟩⟩ hz; simp only [mem_filter, mem_sigma, mem_range] at hz
        exact Sigma.ext (by dsimp; omega) (heq_of_eq (Sigma.ext rfl (heq_of_eq rfl)))
      · intro ⟨⟨p, t⟩, i⟩ hy; simp only [T, mem_filter, mem_product, mem_range] at hy
        exact Prod.ext rfl (by dsimp; omega)
      · intro ⟨r, ⟨p, t⟩⟩ hz; simp only [mem_filter, mem_sigma, mem_range] at hz; dsimp
        rw [show m - (p : ℤ) - t - ((r - p - t : ℕ) : ℤ) = m - r by omega]
    have hR_eq : (∑ p ∈ range Na, ∑ t ∈ range Nb, ∑ i ∈ range Lmax,
          ((Ring.choose (-(p : ℤ)) i : ℤ) : K) •
            ((A.field (((A.field (A.liDeltaCoeff h lam p a))[[q + i]])
                (A.liDeltaCoeff h lam t b)))[[m - p - t - i]]) x) =
        ∑ y ∈ T, ((Ring.choose (-(y.1.1 : ℤ)) y.2 : ℤ) : K) •
          ((A.field (((A.field (A.liDeltaCoeff h lam y.1.1 a))[[q + y.2]])
              (A.liDeltaCoeff h lam y.1.2 b)))[[m - y.1.1 - y.1.2 - y.2]]) x := by
      rw [← sum_product', ← sum_product']
      symm; refine sum_subset (filter_subset _ _) fun y hy hnot ↦ ?_
      rw [mem_filter] at hnot
      have hge : Lmax ≤ y.1.1 + y.1.2 + y.2 := not_lt.mp fun h ↦ hnot ⟨hy, h⟩
      simp only [mem_product, mem_range] at hy
      have hiL : L y.1.1 (mem_range.mpr hy.1.1) y.1.2 (mem_range.mpr hy.1.2) ≤ y.2 := by
        have := hLmax_le y.1.1 (mem_range.mpr hy.1.1) y.1.2 (mem_range.mpr hy.1.2); omega
      rw [(hL y.1.1 (mem_range.mpr hy.1.1) y.1.2 (mem_range.mpr hy.1.2) y.2 hiL).1]; simp
    rw [hL_eq, hR_eq]

@[simp, grind =] theorem liShiftedModule_ncoeff_apply (A : FormalVertexAxioms K V) {ω h : V}
    {weight : ℤ → Submodule K V} (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
    (hh_wt : h ∈ weight 1) (hh0 : (A.field h)[[0]] = 0) (lam : K) (v : V) (m : ℤ) (x : V) :
    (((A.liShiftedModule hgr hh_wt hh0 lam).field v)[[m]]) x =
      ∑ᶠ r : ℕ, ((A.field (A.liDeltaCoeff h lam r v))[[m - r]]) x :=
  A.liShiftedField_ncoeff_apply hgr hh_wt lam v m x

/-- On `liShiftedModule ... lam`, the `0`-mode of `h` acts as scalar multiplication by `lam`. -/
theorem liShiftedModule_ncoeff_h_zero (A : FormalVertexAxioms K V) {ω h : V}
    {weight : ℤ → Submodule K V} (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
    (hh_wt : h ∈ weight 1) (hh0 : (A.field h)[[0]] = 0) (hh1 : ((A.field h)[[1]]) h = A.vacuum)
    (hh2 : ∀ n : ℤ, 2 ≤ n → ((A.field h)[[n]]) h = 0) (lam : K) :
    ((A.liShiftedModule hgr hh_wt hh0 lam).field h)[[0]] = lam • (1 : Module.End K V) := by
  have hd1 : A.liDeltaCoeff h lam 1 h = lam • A.vacuum := by
    rw [liDeltaCoeff_succ]; simp [hh1]
  have hd_ge2 : ∀ r : ℕ, 2 ≤ r → A.liDeltaCoeff h lam r h = 0 := by
    intro r; induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro hr
      obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
      rw [liDeltaCoeff_succ, LinearMap.smul_apply, LinearMap.sum_apply]
      suffices h0 : ∑ k ∈ range (r' + 1),
          ((lam * (-1 : K) ^ k) • ((A.field h)[[(k + 1 : ℕ)]] * A.liDeltaCoeff h lam (r' - k))) h =
          0 by rw [h0, smul_zero]
      refine sum_eq_zero fun k hk ↦ ?_
      rw [LinearMap.smul_apply, mul_apply_eq_comp]
      rcases lt_or_ge (r' - k) 2 with hlt | hge
      · rcases eq_or_ne (r' - k) 0 with h0 | h1
        · rw [h0, liDeltaCoeff_zero, one_apply_eq_self,
            hh2 (k + 1 : ℕ) (by rw [mem_range] at hk; omega), smul_zero]
        · rw [show r' - k = 1 by omega, hd1, map_smul,
            A.ncoeff_field_apply_vacuum_of_nonneg h (k + 1 : ℕ) (Nat.cast_nonneg _), smul_zero,
            smul_zero]
      · rw [ih (r' - k) (by rw [mem_range] at hk; omega) hge, map_zero, smul_zero]
  ext x
  rw [liShiftedModule_ncoeff_apply, finsum_eq_sum_of_support_subset _ (s := range 2) (fun r hr ↦ by
    rw [mem_coe, mem_range]; by_contra! hge; exact hr (by dsimp; rw [hd_ge2 r hge]; simp)),
    sum_range_succ, sum_range_one]
  simp [hh0, hd1]

/-- Weight-grading compatibility of `liShiftedModule`: for `v ∈ weight k` and `x ∈ weight n`,
`(Y^Δ(v))_{(m)} x ∈ weight (k + n - m - 1)`. -/
theorem liShiftedModule_ncoeff_mem_weight (A : FormalVertexAxioms K V) {ω h : V}
    {weight : ℤ → Submodule K V} (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
    (hh_wt : h ∈ weight 1) (hh0 : (A.field h)[[0]] = 0) (lam : K)
    {k n : ℤ} (m : ℤ) {v x : V} (hv : v ∈ weight k) (hx : x ∈ weight n) :
    (((A.liShiftedModule hgr hh_wt hh0 lam).field v)[[m]]) x ∈ weight (k + n - m - 1) := by
  obtain ⟨N, hN⟩ := A.exists_liDeltaCoeff_eq_zero hgr hh_wt lam v
  rw [liShiftedModule_ncoeff_apply, finsum_eq_sum_of_support_subset _ (s := range N) fun r hr ↦ by
    rw [mem_coe, mem_range]; by_contra! hge; exact hr (by dsimp; rw [hN r hge]; simp)]
  refine Submodule.sum_mem _ fun r _ ↦ ?_
  have hm := hgr.ncoeff_mem (m - r) (A.liDeltaCoeff_mem_weight hgr hh_wt lam r hv) hx
  rwa [show k - (r : ℤ) + n - (m - r) - 1 = k + n - m - 1 by omega] at hm

/-- `U ≤ V` is a vertex submodule of `liShiftedModule ... lam` iff it is a vertex submodule of
`A.selfModule`. -/
theorem liShiftedModule_isSubmodule_iff (A : FormalVertexAxioms K V) {ω h : V}
    {weight : ℤ → Submodule K V} (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
    (hh_wt : h ∈ weight 1) (hh0 : (A.field h)[[0]] = 0) (hh1 : ((A.field h)[[1]]) h = A.vacuum)
    (hh2 : ∀ n : ℤ, 2 ≤ n → ((A.field h)[[n]]) h = 0) (lam : K) (U : Submodule K V) :
    (A.liShiftedModule hgr hh_wt hh0 lam).IsSubmodule U ↔
      (PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule A).IsSubmodule U := by
  have hh0h : ((A.field h)[[0]]) h = 0 := by rw [hh0]; rfl
  constructor
  · intro hU; rw [FormalVertexModule.isSubmodule_iff]; intro v x hx m
    rw [PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule_field]
    obtain ⟨N, hN⟩ := A.exists_liDeltaCoeff_eq_zero hgr hh_wt (-lam) v
    have hinv : ((A.field v)[[m]]) x = ∑ r ∈ range N,
        (((A.liShiftedModule hgr hh_wt hh0 lam).field
          (A.liDeltaCoeff h (-lam) r v))[[m - r]]) x := by
      have hcut : ∀ r ∈ range N, ∃ Nr : ℕ, ∀ s : ℕ, Nr ≤ s →
          A.liDeltaCoeff h lam s (A.liDeltaCoeff h (-lam) r v) = 0 := fun r _ ↦
        A.exists_liDeltaCoeff_eq_zero hgr hh_wt lam _
      choose Nr hNr using hcut
      let M := N + (range N).sup (fun r ↦ if hr : r ∈ range N then Nr r hr else 0) + 1
      have hstep (r : ℕ) (hr : r ∈ range N) :
          (((A.liShiftedModule hgr hh_wt hh0 lam).field
            (A.liDeltaCoeff h (-lam) r v))[[m - r]]) x =
          ∑ s ∈ range M, ((A.field (A.liDeltaCoeff h lam s
            (A.liDeltaCoeff h (-lam) r v)))[[m - r - s]]) x := by
        rw [liShiftedModule_ncoeff_apply]
        exact finsum_eq_sum_of_support_subset _ fun s hs ↦ by
          rw [mem_coe, mem_range]; by_contra! hge; apply hs; dsimp only
          have hle : Nr r hr ≤ (range N).sup (fun r ↦ if hr : r ∈ range N then Nr r hr else 0) := by
            simpa [hr] using Finset.le_sup (f := fun r ↦ if hr : r ∈ range N then Nr r hr else 0) hr
          rw [hNr r hr s (by omega)]; simp
      rw [sum_congr rfl hstep]
      have hcomb : ∑ r ∈ range N, ∑ s ∈ range M,
            ((A.field (A.liDeltaCoeff h lam s (A.liDeltaCoeff h (-lam) r v)))[[m - r - s]]) x =
          ∑ t ∈ range (N + M), ((A.field ((∑ ij ∈ HasAntidiagonal.antidiagonal t,
            A.liDeltaCoeff h lam ij.1 * A.liDeltaCoeff h (-lam) ij.2) v))[[m - t]]) x := by
        have hrhs_exp (t : ℕ) : ((A.field ((∑ ij ∈ HasAntidiagonal.antidiagonal t,
              A.liDeltaCoeff h lam ij.1 * A.liDeltaCoeff h (-lam) ij.2) v))[[m - t]]) x =
            ∑ ij ∈ HasAntidiagonal.antidiagonal t,
              ((A.field (A.liDeltaCoeff h lam ij.1 (A.liDeltaCoeff h (-lam) ij.2 v)))
                [[m - t]]) x := by
          rw [LinearMap.sum_apply, map_sum, map_sum, Finset.sum_apply, LinearMap.sum_apply]
          exact sum_congr rfl fun _ _ ↦ rfl
        rw [sum_congr rfl fun t _ ↦ hrhs_exp t, sum_sigma', sum_sigma']
        have hsub : ∑ y ∈ ((range (N + M)).sigma fun t ↦ HasAntidiagonal.antidiagonal t).filter
              (fun y ↦ y.2.2 < N ∧ y.2.1 < M),
              ((A.field (A.liDeltaCoeff h lam y.2.1 (A.liDeltaCoeff h (-lam) y.2.2 v)))
                [[m - y.1]]) x =
            ∑ y ∈ (range (N + M)).sigma fun t ↦ HasAntidiagonal.antidiagonal t,
              ((A.field (A.liDeltaCoeff h lam y.2.1 (A.liDeltaCoeff h (-lam) y.2.2 v)))
                [[m - y.1]]) x :=
          sum_subset (filter_subset _ _) fun y hy hnot ↦ by
            rw [mem_filter] at hnot
            have hfail : ¬ (y.2.2 < N ∧ y.2.1 < M) := fun h ↦ hnot ⟨hy, h⟩
            rw [not_and_or, not_lt, not_lt] at hfail
            rcases hfail with hr | hs
            · rw [hN y.2.2 hr]; simp
            · by_cases hr' : y.2.2 < N
              · have hle : Nr y.2.2 (mem_range.mpr hr') ≤
                    (range N).sup (fun r ↦ if hr : r ∈ range N then Nr r hr else 0) := by
                  simpa [mem_range.mpr hr'] using
                    Finset.le_sup (f := fun r ↦ if hr : r ∈ range N then Nr r hr else 0)
                      (mem_range.mpr hr')
                rw [hNr y.2.2 (mem_range.mpr hr') y.2.1 (by omega)]; simp
              · rw [hN y.2.2 (not_lt.mp hr')]; simp
        rw [← hsub]
        refine sum_bij' (fun z _ ↦ ⟨z.1 + z.2, (z.2, z.1)⟩) (fun y _ ↦ ⟨y.2.2, y.2.1⟩)
          ?_ ?_ ?_ ?_ ?_
        · intro z hz; simp only [mem_sigma, mem_range, mem_filter, HasAntidiagonal.mem_antidiagonal]
            at hz ⊢; omega
        · intro y hy; simp only [mem_filter, mem_sigma, mem_range] at hy ⊢; exact hy.2
        · intro z _; rfl
        · intro ⟨t, ⟨s, r⟩⟩ hy; simp only [mem_filter, mem_sigma, HasAntidiagonal.mem_antidiagonal]
            at hy
          exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
        · intro z _; dsimp
          rw [show m - (z.1 : ℤ) - (z.2 : ℤ) = m - ((z.1 : ℤ) + (z.2 : ℤ)) by omega]
      rw [hcomb]
      have h0 : ∀ t ∈ range (N + M),
          ((A.field ((∑ ij ∈ HasAntidiagonal.antidiagonal t,
            A.liDeltaCoeff h lam ij.1 * A.liDeltaCoeff h (-lam) ij.2) v))[[m - t]]) x =
          if t = 0 then ((A.field v)[[m]]) x else 0 := fun t _ ↦ by
        rw [← A.liDeltaCoeff_add hh0h hh1 hh2 lam (-lam) t, add_neg_cancel, liDeltaCoeff_zero_lam]
        split_ifs with ht
        · subst ht; simp
        · simp
      rw [sum_congr rfl h0, sum_ite_eq' (range (N + M)) 0]
      exact (ite_eq_left_iff.mpr fun h ↦ absurd (mem_range.mpr (by omega)) h).symm
    rw [hinv]; exact Submodule.sum_mem U fun r _ ↦ hU.ncoeff_mem _ hx _
  · intro hU; rw [FormalVertexModule.isSubmodule_iff]; intro v x hx m
    obtain ⟨N, hN⟩ := A.exists_liDeltaCoeff_eq_zero hgr hh_wt lam v
    rw [liShiftedModule_ncoeff_apply, finsum_eq_sum_of_support_subset _ (s := range N) fun r hr ↦ by
      rw [mem_coe, mem_range]; by_contra! hge; exact hr (by dsimp; rw [hN r hge]; simp)]
    exact Submodule.sum_mem U fun r _ ↦ by
      simpa [PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule_field] using
        hU.ncoeff_mem _ hx _

/-- `liShiftedModule ... lam` is irreducible iff `A.selfModule` is irreducible. -/
theorem liShiftedModule_isIrreducible_iff (A : FormalVertexAxioms K V) {ω h : V}
    {weight : ℤ → Submodule K V} (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight)
    (hh_wt : h ∈ weight 1) (hh0 : (A.field h)[[0]] = 0) (hh1 : ((A.field h)[[1]]) h = A.vacuum)
    (hh2 : ∀ n : ℤ, 2 ≤ n → ((A.field h)[[n]]) h = 0) (lam : K) :
    (A.liShiftedModule hgr hh_wt hh0 lam).IsIrreducible ↔
      (PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule A).IsIrreducible := by
  simp only [FormalVertexModule.isIrreducible_iff,
    A.liShiftedModule_isSubmodule_iff hgr hh_wt hh0 hh1 hh2 lam]

/-- For nontrivial `V` and `lam ≠ 0`, `liShiftedModule ... lam` is **not** isomorphic to
`A.selfModule`. -/
theorem not_nonempty_equiv_selfModule_liShiftedModule [Nontrivial V] (A : FormalVertexAxioms K V)
    {ω h : V} {weight : ℤ → Submodule K V}
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight) (hh_wt : h ∈ weight 1)
    (hh0 : (A.field h)[[0]] = 0) (hh1 : ((A.field h)[[1]]) h = A.vacuum)
    (hh2 : ∀ n : ℤ, 2 ≤ n → ((A.field h)[[n]]) h = 0) {lam : K} (hlam : lam ≠ 0) :
    IsEmpty (FormalVertexModuleEquiv (A.liShiftedModule hgr hh_wt hh0 lam)
      (PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule A)) := by
  refine ⟨fun e ↦ ?_⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have h1 := e.map_ncoeff h 0 v
  rw [A.liShiftedModule_ncoeff_h_zero hgr hh_wt hh0 hh1 hh2 lam, LinearMap.smul_apply,
    one_apply_eq_self, map_smul, PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule_field, hh0,
    LinearMap.zero_apply] at h1
  have hev : e v = 0 := (smul_eq_zero.mp h1).resolve_left hlam
  exact hv (e.injective (hev.trans (map_zero e).symm))

end LiDeltaOperator

end TauCeti.FormalVertexAxioms
