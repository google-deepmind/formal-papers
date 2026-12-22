module

public import PaperLib.Algebra.Vertex.FreeFermion.Currents
public import PaperLib.Algebra.Vertex.FreeFermion.ExpSeries

/-!
# Positive-Mode Bosonic Vertex Operators and Fermion Conjugation

Constructs the positive-mode bosonic Hamiltonians `FreeFermion.posHamiltonian` and invertible
bosonic vertex operators `FreeFermion.expPosEnd` / `FreeFermion.expPosUnit` on
`FreeFermion.FockSpace A` over a commutative `ℚ`-algebra `A`, establishes their exponential group
laws, shifted-vacuum invariance, and positive-mode shift-series conjugation laws (`exp(±H_+(x))`
acting on `ψ_m` and `ψ*_m`). All declarations are proved under standard Lean axioms.

## Main declarations

- `FreeFermion.singleVarCoupling`, `FreeFermion.powerSumCoupling`: coupling sequences
  `c^n / n` and `p_n(X) / n`.
- `FreeFermion.posHamiltonian`, `FreeFermion.posHamiltonian_comm`,
  `FreeFermion.posHamiltonian_shiftedVacuum`, `FreeFermion.posHamiltonian_comm_currentOp_neg`:
  positive-mode Hamiltonian `H_+(t) = ∑_{n ≥ 1} t_n a_n`, local nilpotency, and Heisenberg
  commutator with negative current modes.
- `FreeFermion.expPosEnd`, `FreeFermion.expPosUnit`, `FreeFermion.expPosEnd_add`,
  `FreeFermion.expPosEnd_shiftedVacuum`, `FreeFermion.expPosEnd_conj_currentOp_neg`:
  vertex operator `e^{H_+(t)}`, group law, vacuum invariance, and current conjugation.
- `FreeFermion.psiShiftSeriesOp`, `FreeFermion.psiStarShiftSeriesOp`,
  `FreeFermion.expPosEnd_singleVar_conj_psiEnd`, `FreeFermion.expPosEnd_neg_singleVar_conj_psiEnd`,
  `FreeFermion.expPosEnd_singleVar_conj_psiStarEnd`,
  `FreeFermion.expPosEnd_neg_singleVar_conj_psiStarEnd`,
  `FreeFermion.expPosEnd_powerSum_conj_psiEnd`, `FreeFermion.expPosEnd_neg_powerSum_conj_psiEnd`,
  `FreeFermion.expPosEnd_powerSum_conj_psiStarEnd`,
  `FreeFermion.expPosEnd_neg_powerSum_conj_psiStarEnd`: single- and multi-variable
  boson-fermion conjugation laws for `e^{±H_+(X)}`.

## References

* Shinsuke Iwao, *On flagged $K$-theoretic symmetric polynomials*, arXiv:2306.00304 (2023)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace FreeFermion

open PowerSeries

section PosVertexOperator

private theorem sum_support_smul_fockBasis {A : Type*} [Semiring A] (v : FockSpace A) :
    ∑ S ∈ v.support, v S • fockBasis S = v := by
  change (v.sum fun S c ↦ c • fockBasis S) = v
  simp only [fockBasis_def, Finsupp.smul_single, smul_eq_mul, mul_one]; exact Finsupp.sum_single v

private theorem mem_support_sum_exists {A ι : Type*} [Semiring A] {s : Finset ι}
    {f : ι → FockSpace A} {T : Finset ℤ} (hT : T ∈ (∑ i ∈ s, f i).support) :
    ∃ i ∈ s, T ∈ (f i).support := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hT
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at hT
    rcases Finset.mem_union.mp (Finsupp.support_add hT) with hTa | hTs
    · exact ⟨a, Finset.mem_insert_self a s, hTa⟩
    · rcases ih hTs with ⟨i, hi, hTi⟩; exact ⟨i, Finset.mem_insert_of_mem hi, hTi⟩

private theorem sup_fockWeight_fockBasis_le {A : Type*} [Semiring A] (S : Finset ℤ) :
    (fockBasis (R := A) S).support.sup fockWeight ≤ fockWeight S := by
  rw [fockBasis_def]; exact le_trans (Finset.sup_mono Finsupp.support_single_subset) (by simp)

private theorem fockEnd_sum_eq_of_vanish {A ι : Type*} [CommRing A]
    (L : Module.End A (FockSpace A)) (g : ι → Module.End A (FockSpace A))
    (s : Finset ℤ → Finset ι) (hL : ∀ S, L (fockBasis S) = ∑ i ∈ s S, g i (fockBasis S))
    (hs : ∀ S, ∀ i ∉ s S, g i (fockBasis S) = 0) (v : FockSpace A) (K : Finset ι)
    (hK : ∀ S ∈ v.support, ∀ i ∉ K, g i (fockBasis S) = 0) : L v = ∑ i ∈ K, g i v := by
  classical
  have hv := sum_support_smul_fockBasis v
  conv_lhs => rw [← hv, map_sum]
  conv_rhs => arg 2; ext i; rw [← hv, map_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun S hS ↦ ?_; rw [map_smul, hL S]
  rw [Finset.sum_subset Finset.subset_union_left fun i _ hi ↦ hs S i hi,
    ← Finset.sum_subset Finset.subset_union_right fun i _ hi ↦ hK S hS i hi, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (map_smul (g i) (v S) (fockBasis S)).symm

section Couplings
variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- Single-variable bosonic coupling sequence `n ↦ c^n / n` (`0` at `n = 0`). -/
def singleVarCoupling (c : A) (n : ℕ) : A :=
  if n = 0 then 0 else algebraMap ℚ A (1 / (n : ℚ)) * c ^ n

theorem singleVarCoupling_def (c : A) : singleVarCoupling c =
    fun n : ℕ ↦ if n = 0 then 0 else algebraMap ℚ A (1 / (n : ℚ)) * c ^ n := by rfl

theorem singleVarCoupling_apply (c : A) (n : ℕ) : singleVarCoupling c n =
    if n = 0 then 0 else algebraMap ℚ A (1 / (n : ℚ)) * c ^ n := by rfl

@[simp] theorem singleVarCoupling_zero (c : A) : singleVarCoupling c 0 = 0 := by
  simp [singleVarCoupling]

@[simp] theorem singleVarCoupling_succ (c : A) (n : ℕ) : singleVarCoupling c (n + 1) =
    algebraMap ℚ A (1 / ((n + 1 : ℕ) : ℚ)) * c ^ (n + 1) := by simp [singleVarCoupling]

/-- Evaluation of `singleVarCoupling c n` for nonzero `n`. -/
theorem singleVarCoupling_of_ne_zero (c : A) {n : ℕ} (hn : n ≠ 0) :
    singleVarCoupling c n = algebraMap ℚ A (1 / (n : ℚ)) * c ^ n := by simp [singleVarCoupling, hn]

/-- Power-sum bosonic coupling sequence `n ↦ p_n(X) / n = (1 / n) ∑_i X_i^n` (`0` at `n = 0`). -/
def powerSumCoupling {ι : Type*} [Fintype ι] (X : ι → A) : ℕ → A := ∑ i : ι, singleVarCoupling (X i)

theorem powerSumCoupling_def {ι : Type*} [Fintype ι] (X : ι → A) :
    powerSumCoupling X = ∑ i : ι, singleVarCoupling (X i) := by rfl

theorem powerSumCoupling_apply {ι : Type*} [Fintype ι] (X : ι → A) (n : ℕ) : powerSumCoupling X n =
    if n = 0 then 0 else algebraMap ℚ A (1 / (n : ℚ)) * ∑ i : ι, X i ^ n := by
  rw [powerSumCoupling, Finset.sum_apply]; cases n <;> simp [Finset.mul_sum]

@[simp] theorem powerSumCoupling_zero {ι : Type*} [Fintype ι] (X : ι → A) :
    powerSumCoupling X 0 = 0 := by rw [powerSumCoupling_apply]; simp

@[simp] theorem powerSumCoupling_succ {ι : Type*} [Fintype ι] (X : ι → A) (n : ℕ) :
    powerSumCoupling X (n + 1) =
      algebraMap ℚ A (1 / ((n + 1 : ℕ) : ℚ)) * ∑ i : ι, X i ^ (n + 1) := by
  rw [powerSumCoupling_apply]; simp
end Couplings

section PosHam
variable {A : Type*} [CommRing A]

private theorem currentOp_nat_fockBasis_eq_zero_of_weight_lt {n : ℕ} (hn : 1 ≤ n)
    {S : Finset ℤ} (hS : fockWeight S < 2 * n) : currentOp (R := A) (n : ℤ) (fockBasis S) = 0 := by
  have := sup_fockWeight_fockBasis_le (A := A) S
  simpa using currentOp_pow_eq_zero_of_weight_lt (R := A) (m := (n : ℤ)) (by omega) (k := 1)
    (v := fockBasis S) (by omega)

/-- Positive-mode bosonic Hamiltonian `H_+(t) = ∑_{n ≥ 1} t_n a_n` on `FockSpace A`. -/
def posHamiltonian (t : ℕ → A) : Module.End A (FockSpace A) :=
  Finsupp.linearCombination A fun S : Finset ℤ ↦
    ∑ n ∈ Finset.Icc 1 (fockWeight S), t n • currentOp (R := A) (n : ℤ) (fockBasis S)

theorem posHamiltonian_def (t : ℕ → A) : posHamiltonian t = Finsupp.linearCombination A
    fun S : Finset ℤ ↦ ∑ n ∈ Finset.Icc 1 (fockWeight S),
      t n • currentOp (R := A) (n : ℤ) (fockBasis S) := by rfl

@[simp] theorem posHamiltonian_fockBasis (t : ℕ → A) (S : Finset ℤ) :
    posHamiltonian t (fockBasis S) =
      ∑ n ∈ Finset.Icc 1 (fockWeight S), t n • currentOp (R := A) (n : ℤ) (fockBasis S) := by
  simp [posHamiltonian, fockBasis_def]

/-- Truncation of `posHamiltonian t v` to modes `1 ≤ n ≤ N` whenever `sup_S w(S) ≤ 2 * N`. -/
theorem posHamiltonian_apply_eq_sum (t : ℕ → A) (v : FockSpace A) {N : ℕ}
    (hN : v.support.sup fockWeight ≤ 2 * N) :
    posHamiltonian t v = ∑ n ∈ Finset.Icc 1 N, t n • currentOp (R := A) (n : ℤ) v := by
  refine (fockEnd_sum_eq_of_vanish (posHamiltonian t)
    (fun n ↦ if 1 ≤ n then t n • currentOp (R := A) (n : ℤ) else 0)
    (fun S ↦ Finset.Icc 1 (fockWeight S))
    (fun S ↦ (posHamiltonian_fockBasis t S).trans
      (Finset.sum_congr rfl fun n hn ↦ by simp [(Finset.mem_Icc.mp hn).1]))
    (fun S n hn ↦ by
      split_ifs with hn1
      · simp only [Finset.mem_Icc, hn1, true_and, not_le] at hn
        rw [LinearMap.smul_apply, currentOp_nat_fockBasis_eq_zero_of_weight_lt hn1 (by omega),
          smul_zero]
      · rfl) v (Finset.Icc 1 N)
    (fun S hS n hn ↦ by
      split_ifs with hn1
      · simp only [Finset.mem_Icc, hn1, true_and, not_le] at hn
        have := le_trans (Finset.le_sup hS) hN
        rw [LinearMap.smul_apply, currentOp_nat_fockBasis_eq_zero_of_weight_lt hn1 (by omega),
          smul_zero]
      · rfl)).trans (Finset.sum_congr rfl fun n hn ↦ by simp [(Finset.mem_Icc.mp hn).1])

/-- Truncation of `posHamiltonian t (fockBasis S)` to `1 ≤ n ≤ N` for `w(S) ≤ 2 * N`. -/
theorem posHamiltonian_fockBasis_eq_sum (t : ℕ → A) (S : Finset ℤ) {N : ℕ}
    (hN : fockWeight S ≤ 2 * N) : posHamiltonian t (fockBasis S) =
      ∑ n ∈ Finset.Icc 1 N, t n • currentOp (R := A) (n : ℤ) (fockBasis S) :=
  posHamiltonian_apply_eq_sum t _ (le_trans (sup_fockWeight_fockBasis_le S) hN)

/-- Unbounded finite-support expansion `posHamiltonian t v = ∑ᶠ n : ℕ+, t n • a_n v`. -/
theorem posHamiltonian_apply_eq_finsum (t : ℕ → A) (v : FockSpace A) :
    posHamiltonian t v = ∑ᶠ n : ℕ+, t (n : ℕ) • currentOp (R := A) (n : ℤ) v := by
  set N := v.support.sup fockWeight; rw [posHamiltonian_apply_eq_sum t v (N := N) (by omega)]
  let emb : ℕ ↪ ℕ+ := ⟨fun m ↦ ⟨m + 1, Nat.succ_pos m⟩, fun a b h ↦ by
    have := congr_arg PNat.val h; dsimp at this; omega⟩
  rw [finsum_eq_sum_of_support_subset (s := (Finset.range N).map emb) _ fun n hn ↦ by
    rw [Function.mem_support] at hn; rw [Finset.mem_coe, Finset.mem_map]
    refine ⟨(n : ℕ) - 1, Finset.mem_range.mpr ?_, PNat.eq (Nat.sub_add_cancel n.property)⟩
    by_contra hgt; have hn1 : 1 ≤ (n : ℕ) := n.property
    have hto : ((n : ℕ) : ℤ).toNat = (n : ℕ) := Int.toNat_natCast _
    have hz : currentOp (R := A) (n : ℤ) v = 0 := by
      simpa using currentOp_pow_eq_zero_of_weight_lt (R := A) (m := (n : ℤ))
        (by exact_mod_cast hn1) (k := 1) (v := v) (by omega)
    exact hn (by simp [hz]), Finset.sum_map]; symm
  exact Finset.sum_bij (fun m _ ↦ m + 1)
    (fun m hm ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hm; omega⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun b hb ↦ ⟨b - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hb; omega),
      Nat.sub_add_cancel (Finset.mem_Icc.mp hb).1⟩) (fun _ _ ↦ rfl)

@[simp] theorem posHamiltonian_zero : posHamiltonian (0 : ℕ → A) = 0 := by
  apply fockEnd_ext; intro S; simp

@[simp] theorem posHamiltonian_add (t₁ t₂ : ℕ → A) :
    posHamiltonian (t₁ + t₂) = posHamiltonian t₁ + posHamiltonian t₂ := by
  apply fockEnd_ext; intro S; simp [add_smul, Finset.sum_add_distrib]

@[simp] theorem posHamiltonian_neg (t : ℕ → A) : posHamiltonian (-t) = -posHamiltonian t := by
  apply fockEnd_ext; intro S; simp [neg_smul, Finset.sum_neg_distrib]

@[simp] theorem posHamiltonian_sub (t₁ t₂ : ℕ → A) :
    posHamiltonian (t₁ - t₂) = posHamiltonian t₁ - posHamiltonian t₂ := by
  rw [sub_eq_add_neg, posHamiltonian_add, posHamiltonian_neg, ← sub_eq_add_neg]

@[simp] theorem posHamiltonian_smul (c : A) (t : ℕ → A) :
    posHamiltonian (c • t) = c • posHamiltonian t := by
  apply fockEnd_ext; intro S; simp [mul_smul, Finset.smul_sum]

/-- Finite linearity of `posHamiltonian` over `Finset` sums of coupling sequences. -/
theorem posHamiltonian_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → A) :
    posHamiltonian (∑ i ∈ s, f i) = ∑ i ∈ s, posHamiltonian (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Every basis component in `posHamiltonian t (fockBasis S)` lowers conformal weight by at least
`2`. -/
theorem fockWeight_mem_support_posHamiltonian {t : ℕ → A} {S T : Finset ℤ}
    (hT : T ∈ (posHamiltonian t (fockBasis S)).support) : fockWeight T + 2 ≤ fockWeight S := by
  rw [posHamiltonian_fockBasis] at hT; rcases mem_support_sum_exists hT with ⟨n, hn, hTn⟩
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have := fockWeight_mem_support_currentOp (Finsupp.support_smul hTn); omega

/-- Every basis component in `(posHamiltonian t ^ k) v` lowers conformal weight by at least
`2 * k` relative to some `S ∈ v.support`. -/
theorem fockWeight_mem_support_posHamiltonian_pow {t : ℕ → A} :
    ∀ {k : ℕ} {v : FockSpace A} {T : Finset ℤ}, T ∈ ((posHamiltonian t ^ k) v).support →
      ∃ S ∈ v.support, fockWeight T + 2 * k ≤ fockWeight S
  | 0, _, T, hT => ⟨T, hT, by omega⟩
  | _ + 1, v, _, hT => by
      rw [pow_succ', mul_apply_eq_comp, ← sum_support_smul_fockBasis ((posHamiltonian t ^ _) v),
        map_sum] at hT
      rcases mem_support_sum_exists hT with ⟨U, hU, hTU⟩; rw [map_smul] at hTU
      have := fockWeight_mem_support_posHamiltonian (Finsupp.support_smul hTU)
      rcases fockWeight_mem_support_posHamiltonian_pow hU with ⟨S, hS, _⟩
      exact ⟨S, hS, by omega⟩

/-- Positive bosonic Hamiltonians `H_+(t₁)` and `H_+(t₂)` commute in `Module.End A (FockSpace A)`.
-/
theorem posHamiltonian_comm (t₁ t₂ : ℕ → A) :
    posHamiltonian t₁ * posHamiltonian t₂ = posHamiltonian t₂ * posHamiltonian t₁ := by
  apply fockEnd_ext; intro S; set N := fockWeight S
  have hsup : ∀ t : ℕ → A, (posHamiltonian t (fockBasis S)).support.sup fockWeight ≤ 2 * N :=
    fun _ ↦ Finset.sup_le fun _ hT ↦ by have := fockWeight_mem_support_posHamiltonian hT; omega
  simp only [mul_apply_eq_comp]
  rw [posHamiltonian_apply_eq_sum t₁ _ (hsup t₂), posHamiltonian_apply_eq_sum t₂ _ (hsup t₁),
    posHamiltonian_fockBasis_eq_sum t₂ S (N := N) (by omega),
    posHamiltonian_fockBasis_eq_sum t₁ S (N := N) (by omega)]
  simp_rw [map_sum, map_smul, Finset.smul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n hn ↦ Finset.sum_congr rfl fun m hm ↦ ?_
  have hn0 : (0 : ℤ) < n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
  have hm0 : (0 : ℤ) < m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
  have hc := congr_arg (fun f : Module.End A (FockSpace A) ↦ f (fockBasis S))
    (currentOp_comm_of_pos (R := A) hm0 hn0)
  simp only [mul_apply_eq_comp] at hc; rw [smul_comm, hc]

/-- Commutativity of `posHamiltonian t₁` and `posHamiltonian t₂`. -/
theorem commute_posHamiltonian (t₁ t₂ : ℕ → A) : Commute (posHamiltonian t₁) (posHamiltonian t₂) :=
  posHamiltonian_comm t₁ t₂

/-- Vanishing of `(posHamiltonian t ^ k) v` whenever `sup_S w(S) < 2 * k`. -/
theorem posHamiltonian_pow_eq_zero_of_weight_lt {t : ℕ → A} {k : ℕ} {v : FockSpace A}
    (hv : v.support.sup fockWeight < 2 * k) : (posHamiltonian t ^ k) v = 0 := by
  by_contra hne; rcases Finsupp.support_nonempty_iff.mpr hne with ⟨T, hT⟩
  rcases fockWeight_mem_support_posHamiltonian_pow hT with ⟨S, hS, _⟩
  have := Finset.le_sup (f := fockWeight) hS; omega

private theorem posHamiltonian_pow_mul_pow_eq_zero_of_weight_lt {t₁ t₂ : ℕ → A} {a b : ℕ}
    {v : FockSpace A} (hv : v.support.sup fockWeight < 2 * (a + b)) :
    (posHamiltonian t₁ ^ a * posHamiltonian t₂ ^ b) v = 0 := by
  by_contra hne; rcases Finsupp.support_nonempty_iff.mpr hne with ⟨T, hT⟩
  rw [mul_apply_eq_comp] at hT
  rcases fockWeight_mem_support_posHamiltonian_pow hT with ⟨U, hU, _⟩
  rcases fockWeight_mem_support_posHamiltonian_pow hU with ⟨S, hS, _⟩
  have := Finset.le_sup (f := fockWeight) hS; omega

/-- Local nilpotency of `posHamiltonian t` on every `v : FockSpace A`. -/
theorem exists_pow_posHamiltonian_eq_zero (t : ℕ → A) (v : FockSpace A) :
    ∃ k : ℕ, (posHamiltonian t ^ k) v = 0 :=
  ⟨v.support.sup fockWeight + 1, posHamiltonian_pow_eq_zero_of_weight_lt (by omega)⟩

/-- Every positive Hamiltonian annihilates every shifted vacuum `|r⟩`. -/
@[simp] theorem posHamiltonian_shiftedVacuum (t : ℕ → A) (r : ℤ) :
    posHamiltonian t (shiftedVacuum r) = 0 := by
  rw [posHamiltonian_apply_eq_sum t (shiftedVacuum r)
    (N := (shiftedVacuum (R := A) r).support.sup fockWeight) (by omega)]
  exact Finset.sum_eq_zero fun n hn ↦ by
    rw [currentOp_shiftedVacuum_of_pos (by exact_mod_cast (Finset.mem_Icc.mp hn).1), smul_zero]

@[simp] theorem posHamiltonian_vacuum (t : ℕ → A) : posHamiltonian t (vacuum A) = 0 := by
  rw [← shiftedVacuum_zero, posHamiltonian_shiftedVacuum]

/-- Heisenberg commutator `[H_+(t), a_{-n}] = n t_n • 1` for `n ≥ 1`. -/
theorem posHamiltonian_comm_currentOp_neg (t : ℕ → A) {n : ℕ} (hn : 1 ≤ n) :
    posHamiltonian t * currentOp (-(n : ℤ)) - currentOp (-(n : ℤ)) * posHamiltonian t =
      ((n : A) * t n) • 1 := by
  apply fockEnd_ext; intro S
  set N := max n (max (fockWeight S)
    ((currentOp (R := A) (-(n : ℤ)) (fockBasis S)).support.sup fockWeight))
  rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.smul_apply,
    one_apply_eq_self, posHamiltonian_apply_eq_sum t _ (N := N) (by omega),
    posHamiltonian_fockBasis_eq_sum t S (N := N) (by omega), map_sum]
  simp_rw [map_smul]; rw [← Finset.sum_sub_distrib, Finset.sum_eq_single n]
  · have hc := congr_arg (fun f : Module.End A (FockSpace A) ↦ f (fockBasis S))
      (currentOp_comm_currentOp (R := A) (n : ℤ) (-(n : ℤ)))
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, add_neg_cancel, ↓reduceIte,
      LinearMap.smul_apply, one_apply_eq_self, Int.cast_natCast] at hc
    rw [← smul_sub, hc, smul_smul, mul_comm]
  · intro m _ hne
    have hc := congr_arg (fun f : Module.End A (FockSpace A) ↦ f (fockBasis S))
      (currentOp_comm_of_add_ne_zero (R := A) (m := (m : ℤ)) (n := -(n : ℤ)) (by omega))
    simp only [mul_apply_eq_comp] at hc; rw [← smul_sub, hc, sub_self, smul_zero]
  · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨hn, le_max_left _ _⟩) hnot
end PosHam

section ExpPos
variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- Positive bosonic vertex operator `e^{H_+(t)} = ∑_{k ≥ 0} (1 / k!) H_+(t)^k` on `FockSpace A`. -/
def expPosEnd (t : ℕ → A) : Module.End A (FockSpace A) :=
  Finsupp.linearCombination A fun S : Finset ℤ ↦ ∑ k ∈ Finset.range (fockWeight S + 1),
    algebraMap ℚ A (1 / (k.factorial : ℚ)) • (posHamiltonian t ^ k) (fockBasis S)

theorem expPosEnd_def (t : ℕ → A) : expPosEnd t = Finsupp.linearCombination A
    fun S : Finset ℤ ↦ ∑ k ∈ Finset.range (fockWeight S + 1),
      algebraMap ℚ A (1 / (k.factorial : ℚ)) • (posHamiltonian t ^ k) (fockBasis S) := by rfl

@[simp] theorem expPosEnd_fockBasis (t : ℕ → A) (S : Finset ℤ) : expPosEnd t (fockBasis S) =
    ∑ k ∈ Finset.range (fockWeight S + 1),
      algebraMap ℚ A (1 / (k.factorial : ℚ)) • (posHamiltonian t ^ k) (fockBasis S) := by
  simp [expPosEnd, fockBasis_def]

/-- Truncation of `expPosEnd t v` to `k < K` whenever `sup_S w(S) < 2 * K`. -/
theorem expPosEnd_apply_eq_sum (t : ℕ → A) (v : FockSpace A) {K : ℕ}
    (hK : v.support.sup fockWeight < 2 * K) : expPosEnd t v = ∑ k ∈ Finset.range K,
      algebraMap ℚ A (1 / (k.factorial : ℚ)) • (posHamiltonian t ^ k) v :=
  fockEnd_sum_eq_of_vanish (expPosEnd t)
    (fun k ↦ algebraMap ℚ A (1 / (k.factorial : ℚ)) • (posHamiltonian t ^ k))
    (fun S ↦ Finset.range (fockWeight S + 1)) (expPosEnd_fockBasis t)
    (fun S k hk ↦ by
      rw [Finset.mem_range, not_lt] at hk; have := sup_fockWeight_fockBasis_le (A := A) S
      rw [LinearMap.smul_apply, posHamiltonian_pow_eq_zero_of_weight_lt (by omega), smul_zero])
    v (Finset.range K) (fun S hS k hk ↦ by
      rw [Finset.mem_range, not_lt] at hk
      have := lt_of_le_of_lt (Finset.le_sup hS) hK; have := sup_fockWeight_fockBasis_le (A := A) S
      rw [LinearMap.smul_apply, posHamiltonian_pow_eq_zero_of_weight_lt (by omega), smul_zero])

/-- Truncation of `expPosEnd t (fockBasis S)` to `k < K` for `w(S) < 2 * K`. -/
theorem expPosEnd_fockBasis_eq_sum (t : ℕ → A) (S : Finset ℤ) {K : ℕ} (hK : fockWeight S < 2 * K) :
    expPosEnd t (fockBasis S) = ∑ k ∈ Finset.range K,
      algebraMap ℚ A (1 / (k.factorial : ℚ)) • (posHamiltonian t ^ k) (fockBasis S) :=
  expPosEnd_apply_eq_sum t _ (lt_of_le_of_lt (sup_fockWeight_fockBasis_le S) hK)

/-- Finite-support sum expansion `expPosEnd t v = ∑ᶠ k, (1 / k!) • H_+(t)^k v`. -/
theorem expPosEnd_apply_eq_finsum (t : ℕ → A) (v : FockSpace A) : expPosEnd t v =
    ∑ᶠ k : ℕ, algebraMap ℚ A (1 / (k.factorial : ℚ)) • (posHamiltonian t ^ k) v := by
  set K := v.support.sup fockWeight + 1; have : 1 ≤ K := Nat.succ_le_succ (Nat.zero_le _)
  rw [expPosEnd_apply_eq_sum t v (K := K) (by omega)]
  exact (finsum_eq_sum_of_support_subset (s := Finset.range K) _ fun k hk ↦ by
    rw [Function.mem_support] at hk; rw [Finset.mem_coe, Finset.mem_range]; by_contra hge
    exact hk (by rw [posHamiltonian_pow_eq_zero_of_weight_lt (by omega), smul_zero])).symm

@[simp] theorem expPosEnd_zero : expPosEnd (0 : ℕ → A) = 1 := by
  apply fockEnd_ext; intro S
  rw [expPosEnd_fockBasis_eq_sum 0 S (K := fockWeight S + 1) (by omega), Finset.sum_range_succ']
  simp

/-- Exponential addition law `e^{H_+(t₁ + t₂)} = e^{H_+(t₁)} e^{H_+(t₂)}` on `FockSpace A`. -/
theorem expPosEnd_add (t₁ t₂ : ℕ → A) : expPosEnd (t₁ + t₂) = expPosEnd t₁ * expPosEnd t₂ := by
  apply fockEnd_ext; intro S; set K := fockWeight S + 1
  have hK1 : 1 ≤ K := Nat.succ_le_succ (Nat.zero_le _)
  have hsup1 := sup_fockWeight_fockBasis_le (A := A) S
  have hsup2 : (expPosEnd t₂ (fockBasis S)).support.sup fockWeight < 2 * K := by
    apply lt_of_le_of_lt (Finset.sup_le _) (show fockWeight S < 2 * K by omega)
    intro T hT; rw [expPosEnd_fockBasis] at hT; rcases mem_support_sum_exists hT with ⟨k, _, hTk⟩
    rcases fockWeight_mem_support_posHamiltonian_pow (Finsupp.support_smul hTk) with ⟨U, hU, _⟩
    have := le_trans (Finset.le_sup hU) hsup1; omega
  rw [mul_apply_eq_comp, expPosEnd_fockBasis_eq_sum (t₁ + t₂) S (K := K) (by omega),
    expPosEnd_apply_eq_sum t₁ _ hsup2, expPosEnd_fockBasis_eq_sum t₂ S (K := K) (by omega)]
  have hterm : ∀ k : ℕ,
      algebraMap ℚ A (1 / (k.factorial : ℚ)) • ((posHamiltonian (t₁ + t₂) ^ k) (fockBasis S)) =
        ∑ p ∈ Finset.antidiagonal k,
          (algebraMap ℚ A (1 / (p.1.factorial : ℚ)) * algebraMap ℚ A (1 / (p.2.factorial : ℚ))) •
            ((posHamiltonian t₁ ^ p.1 * posHamiltonian t₂ ^ p.2) (fockBasis S)) := fun k ↦ by
    rw [posHamiltonian_add, (commute_posHamiltonian t₁ t₂).add_pow', LinearMap.sum_apply,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_; rw [Finset.mem_antidiagonal] at hp
    rw [LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul ℚ,
      ← IsScalarTower.algebraMap_smul A (k.choose p.1 : ℚ),
      smul_smul, ← map_mul, ← hp, rat_choose_inv_fac, map_mul]
  simp_rw [hterm]; rw [sum_range_antidiag_eq K]
  · simp_rw [map_sum, map_smul, Finset.smul_sum, smul_smul, mul_apply_eq_comp]
  · intro p hp; rw [posHamiltonian_pow_mul_pow_eq_zero_of_weight_lt (by omega), smul_zero]

/-- Positive vertex operators `expPosEnd t₁` and `expPosEnd t₂` commute. -/
theorem expPosEnd_comm (t₁ t₂ : ℕ → A) :
    expPosEnd t₁ * expPosEnd t₂ = expPosEnd t₂ * expPosEnd t₁ := by
  rw [← expPosEnd_add, add_comm, expPosEnd_add]

/-- Right inverse law `expPosEnd t * expPosEnd (-t) = 1`. -/
theorem expPosEnd_mul_neg (t : ℕ → A) : expPosEnd t * expPosEnd (-t) = 1 := by
  rw [← expPosEnd_add, add_neg_cancel, expPosEnd_zero]

/-- Left inverse law `expPosEnd (-t) * expPosEnd t = 1`. -/
theorem expPosEnd_neg_mul (t : ℕ → A) : expPosEnd (-t) * expPosEnd t = 1 := by
  rw [← expPosEnd_add, neg_add_cancel, expPosEnd_zero]

/-- Invertible positive bosonic vertex operator `e^{H_+(t)}` in `(Module.End A (FockSpace A))ˣ`. -/
def expPosUnit (t : ℕ → A) : (Module.End A (FockSpace A))ˣ :=
  ⟨expPosEnd t, expPosEnd (-t), expPosEnd_mul_neg t, expPosEnd_neg_mul t⟩

theorem expPosUnit_def (t : ℕ → A) : expPosUnit t =
    ⟨expPosEnd t, expPosEnd (-t), expPosEnd_mul_neg t, expPosEnd_neg_mul t⟩ := by rfl

@[simp] theorem val_expPosUnit (t : ℕ → A) :
    ((expPosUnit t : (Module.End A (FockSpace A))ˣ) : Module.End A (FockSpace A)) =
      expPosEnd t := by rfl

/-- Underlying endomorphism of `(expPosUnit t)⁻¹`, namely `expPosEnd (-t)`. -/
theorem val_inv_expPosUnit (t : ℕ → A) :
    (((expPosUnit t)⁻¹ : (Module.End A (FockSpace A))ˣ) : Module.End A (FockSpace A)) =
      expPosEnd (-t) := by rfl

@[simp] theorem expPosUnit_inv (t : ℕ → A) : (expPosUnit t)⁻¹ = expPosUnit (-t) := Units.ext rfl

@[simp] theorem expPosUnit_zero : expPosUnit (0 : ℕ → A) = 1 := Units.ext expPosEnd_zero

/-- Multiplicative addition law `expPosUnit (t₁ + t₂) = expPosUnit t₁ * expPosUnit t₂`. -/
theorem expPosUnit_add (t₁ t₂ : ℕ → A) : expPosUnit (t₁ + t₂) = expPosUnit t₁ * expPosUnit t₂ :=
  Units.ext (expPosEnd_add t₁ t₂)

/-- Integer power law `(expPosUnit t) ^ k = expPosUnit (k • t)` for `k : ℤ`. -/
theorem expPosUnit_zpow (t : ℕ → A) (k : ℤ) : expPosUnit t ^ k = expPosUnit (k • t) := by
  induction k with
  | zero => apply Units.ext; simp
  | succ _ ih => rw [zpow_add_one, ih, ← expPosUnit_add, add_smul, one_smul]
  | pred _ ih => rw [sub_eq_add_neg, zpow_add, zpow_neg_one, ih, expPosUnit_inv, ← expPosUnit_add,
      add_smul, neg_one_smul]

/-- Every shifted vacuum `|r⟩` is fixed by `expPosEnd t`. -/
@[simp] theorem expPosEnd_shiftedVacuum (t : ℕ → A) (r : ℤ) :
    expPosEnd t (shiftedVacuum r) = shiftedVacuum r := by
  rw [expPosEnd_apply_eq_sum t (shiftedVacuum r)
    (K := (shiftedVacuum (R := A) r).support.sup fockWeight + 1) (by omega), Finset.sum_range_succ']
  simp only [Nat.factorial_zero, Nat.cast_one, div_one, map_one, pow_zero, one_apply_eq_self,
    one_smul]
  rw [Finset.sum_eq_zero fun _ _ ↦ by
    rw [pow_succ, mul_apply_eq_comp, posHamiltonian_shiftedVacuum, map_zero, smul_zero], zero_add]

@[simp] theorem expPosEnd_vacuum (t : ℕ → A) : expPosEnd t (vacuum A) = vacuum A := by
  rw [← shiftedVacuum_zero, expPosEnd_shiftedVacuum]

private theorem expPosEnd_conj_apply_eq_sum_adIter (t : ℕ → A)
    (Y : Module.End A (FockSpace A)) (v : FockSpace A) :
    ∃ K : ℕ, ∀ M ≥ K, (expPosEnd t * Y * expPosEnd (-t)) v = ∑ k ∈ Finset.range M,
      algebraMap ℚ A (1 / (k.factorial : ℚ)) • adIter (posHamiltonian t) Y k v := by
  let E := Module.End A (FockSpace A)
  have hsc : ∀ (q : ℚ) (f : E), (algebraMap ℚ E q * f) v = algebraMap ℚ A q • f v := fun q f ↦ by
    rw [← Algebra.smul_def, ← IsScalarTower.algebraMap_smul A q f, LinearMap.smul_apply]
  set Kv := v.support.sup fockWeight + 1; have hKv1 : 1 ≤ Kv := Nat.succ_le_succ (Nat.zero_le _)
  set Kw := (Finset.range Kv).sup (fun b ↦ (Y ((posHamiltonian (-t) ^ b) v)).support.sup fockWeight)
    + 1
  have hKw1 : 1 ≤ Kw := Nat.succ_le_succ (Nat.zero_le _)
  refine ⟨Kv + Kw, fun M hM ↦ ?_⟩
  have hsupu : ((Y (expPosEnd (-t) v)).support).sup fockWeight < 2 * M := by
    rw [expPosEnd_apply_eq_sum (-t) v (K := Kv) (by omega), map_sum]
    apply lt_of_le_of_lt (Finset.sup_le _) (show Kw - 1 < 2 * M by omega)
    intro T hT; rcases mem_support_sum_exists hT with ⟨b, hb, hTb⟩; rw [map_smul] at hTb
    exact le_trans (Finset.le_sup (Finsupp.support_smul hTb))
      (Finset.le_sup (f := fun b ↦ (Y ((posHamiltonian (-t) ^ b) v)).support.sup fockWeight) hb)
  simp only [mul_apply_eq_comp]
  rw [expPosEnd_apply_eq_sum t _ hsupu, expPosEnd_apply_eq_sum (-t) v (K := M) (by omega)]
  simp_rw [map_sum, map_smul, Finset.smul_sum, smul_smul]; symm
  trans ∑ k ∈ Finset.range M, ∑ p ∈ Finset.antidiagonal k,
      (algebraMap ℚ A (1 / (p.1.factorial : ℚ)) * algebraMap ℚ A (1 / (p.2.factorial : ℚ))) •
        (posHamiltonian t ^ p.1) (Y ((posHamiltonian (-t) ^ p.2) v))
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk := congr_arg (fun f : E ↦ f v) (inv_fac_adIter_eq_sum (posHamiltonian t) Y k)
    rw [hsc, LinearMap.sum_apply] at hk; rw [hk]
    exact Finset.sum_congr rfl fun p _ ↦ by
      rw [hsc, map_mul, ← posHamiltonian_neg]; simp only [mul_apply_eq_comp]
  · refine sum_range_antidiag_eq M _ fun p hp ↦ ?_
    by_cases hp2 : Kv ≤ p.2
    · rw [posHamiltonian_pow_eq_zero_of_weight_lt (t := -t) (k := p.2) (by omega),
        map_zero, map_zero, smul_zero]
    · have hp2' : p.2 ∈ Finset.range Kv := Finset.mem_range.mpr (by omega)
      have hw : (Y ((posHamiltonian (-t) ^ p.2) v)).support.sup fockWeight < 2 * p.1 := by
        have := Finset.le_sup
          (f := fun b ↦ (Y ((posHamiltonian (-t) ^ b) v)).support.sup fockWeight) hp2'; omega
      rw [posHamiltonian_pow_eq_zero_of_weight_lt hw, smul_zero]

/-- Conjugation of negative current mode `a_{-n}` (`n ≥ 1`) by `e^{H_+(t)}`:
`e^{H_+(t)} a_{-n} e^{-H_+(t)} = a_{-n} + n t_n • 1`. -/
theorem expPosEnd_conj_currentOp_neg (t : ℕ → A) {n : ℕ} (hn : 1 ≤ n) :
    expPosEnd t * currentOp (-(n : ℤ)) * expPosEnd (-t) =
      currentOp (-(n : ℤ)) + ((n : A) * t n) • 1 := by
  have had1 : adIter (posHamiltonian t) (currentOp (R := A) (-(n : ℤ))) 1 = ((n : A) * t n) • 1 :=
    by simpa [adIter_succ, adIter_zero] using posHamiltonian_comm_currentOp_neg t hn
  have had2 : ∀ k : ℕ, adIter (posHamiltonian t) (currentOp (R := A) (-(n : ℤ))) (k + 2) = 0 := by
    intro k; induction k with
    | zero => rw [adIter_succ, had1, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, sub_self]
    | succ _ ih => rw [adIter_succ, ih, mul_zero, zero_mul, sub_self]
  apply fockEnd_ext; intro S
  rcases expPosEnd_conj_apply_eq_sum_adIter t (currentOp (-(n : ℤ))) (fockBasis S) with ⟨K, hK⟩
  rw [hK (K + 2) (by omega), Finset.sum_range_succ', Finset.sum_range_succ',
    Finset.sum_eq_zero fun k _ ↦ by rw [had2 k, LinearMap.zero_apply, smul_zero], zero_add, had1]
  simp [adIter_zero, add_comm]
end ExpPos
end PosVertexOperator

section PosShiftConjugation
section ShiftDefs
variable {A : Type*} [CommRing A]

private def shiftSeriesOp (op : ℤ → Module.End A (FockSpace A)) (step : ℤ)
    (bound : ℤ → Finset ℤ → ℕ) (f : PowerSeries A) (m : ℤ) : Module.End A (FockSpace A) :=
  Finsupp.linearCombination A fun S : Finset ℤ ↦
    ∑ N ∈ Finset.range (bound m S + 1), coeff N f • op (m + step * N) (fockBasis S)

private theorem shiftSeriesOp_fockBasis (op : ℤ → Module.End A (FockSpace A)) (step : ℤ)
    (bound : ℤ → Finset ℤ → ℕ) (f : PowerSeries A) (m : ℤ) (S : Finset ℤ) :
    shiftSeriesOp op step bound f m (fockBasis S) = ∑ N ∈ Finset.range (bound m S + 1),
      coeff N f • op (m + step * N) (fockBasis S) := by simp [shiftSeriesOp, fockBasis_def]

private theorem shiftSeriesOp_apply_eq_sum (op : ℤ → Module.End A (FockSpace A)) (step : ℤ)
    (bound : ℤ → Finset ℤ → ℕ) (hvan : ∀ m S N, bound m S < N → op (m + step * N) (fockBasis S) = 0)
    (f : PowerSeries A) (m : ℤ) (v : FockSpace A) {K : ℕ} (hK : ∀ S ∈ v.support, bound m S < K) :
    shiftSeriesOp op step bound f m v = ∑ N ∈ Finset.range K, coeff N f • op (m + step * N) v :=
  fockEnd_sum_eq_of_vanish _ (fun N ↦ coeff N f • op (m + step * N))
    (fun S ↦ Finset.range (bound m S + 1)) (shiftSeriesOp_fockBasis op step bound f m)
    (fun S N hN ↦ by rw [Finset.mem_range, not_lt] at hN; rw [LinearMap.smul_apply,
      hvan m S N (by omega), smul_zero]) v (Finset.range K) (fun S hS N hN ↦ by
      rw [Finset.mem_range, not_lt] at hN; have := hK S hS
      rw [LinearMap.smul_apply, hvan m S N (by omega), smul_zero])

private theorem shiftSeriesOp_fockBasis_eq_sum (op : ℤ → Module.End A (FockSpace A)) (step : ℤ)
    (bound : ℤ → Finset ℤ → ℕ) (hvan : ∀ m S N, bound m S < N → op (m + step * N) (fockBasis S) = 0)
    (f : PowerSeries A) (m : ℤ) (S : Finset ℤ) {K : ℕ} (hK : bound m S < K) :
    shiftSeriesOp op step bound f m (fockBasis S) =
      ∑ N ∈ Finset.range K, coeff N f • op (m + step * N) (fockBasis S) := by
  apply shiftSeriesOp_apply_eq_sum op step bound hvan; intro T hT; rw [fockBasis_def] at hT
  rcases Finset.mem_singleton.mp (Finsupp.support_single_subset hT) with rfl; exact hK

private theorem shiftSeriesOp_apply_eq_finsum (op : ℤ → Module.End A (FockSpace A)) (step : ℤ)
    (bound : ℤ → Finset ℤ → ℕ) (hvan : ∀ m S N, bound m S < N → op (m + step * N) (fockBasis S) = 0)
    (f : PowerSeries A) (m : ℤ) (v : FockSpace A) :
    shiftSeriesOp op step bound f m v = ∑ᶠ N : ℕ, coeff N f • op (m + step * N) v := by
  set K := v.support.sup (bound m) + 1
  have hK : ∀ S ∈ v.support, bound m S < K := fun S hS ↦
    lt_of_le_of_lt (Finset.le_sup (f := bound m) hS) (Nat.lt_succ_self _)
  rw [shiftSeriesOp_apply_eq_sum op step bound hvan f m v hK]
  refine (finsum_eq_sum_of_support_subset _ fun N hN ↦ ?_).symm
  rw [Function.mem_support] at hN; rw [Finset.mem_coe, Finset.mem_range]; by_contra hge
  have hz : op (m + step * N) v = 0 := by
    rw [← sum_support_smul_fockBasis v, map_sum]; refine Finset.sum_eq_zero fun S hS ↦ ?_
    have := hK S hS; rw [map_smul, hvan m S N (by omega), smul_zero]
  exact hN (by rw [hz, smul_zero])

private theorem shiftSeriesOp_mul_X (op : ℤ → Module.End A (FockSpace A)) (step : ℤ)
    (bound : ℤ → Finset ℤ → ℕ) (hvan : ∀ m S N, bound m S < N → op (m + step * N) (fockBasis S) = 0)
    (f : PowerSeries A) (m : ℤ) :
    shiftSeriesOp op step bound (f * X) m = shiftSeriesOp op step bound f (m + step) :=
  fockEnd_ext fun S ↦ by
    set K := max (bound m S) (bound (m + step) S) + 1
    rw [shiftSeriesOp_fockBasis_eq_sum op step bound hvan _ m S (K := K + 1)
        (by have := le_max_left (bound m S) (bound (m + step) S); omega),
      shiftSeriesOp_fockBasis_eq_sum op step bound hvan _ (m + step) S (K := K)
        (by have := le_max_right (bound m S) (bound (m + step) S); omega), Finset.sum_range_succ']
    simp only [PowerSeries.coeff_zero_mul_X, zero_smul, add_zero, PowerSeries.coeff_succ_mul_X]
    exact Finset.sum_congr rfl fun N _ ↦ by
      rw [show m + step * ((N + 1 : ℕ) : ℤ) = m + step + step * (N : ℤ) by push_cast; ring]

private theorem psiEnd_sub_eq_zero_of_lt {m : ℤ} {S : Finset ℤ} {N : ℕ}
    (hN : m.toNat + S.sup (fun x ↦ (-x).toNat) < N) :
    psiEnd (R := A) (m - (N : ℤ)) (fockBasis S) = 0 := by
  have hnot : m - (N : ℤ) ∉ S := fun hmem ↦ by
    have := Finset.le_sup (f := fun x : ℤ ↦ (-x).toNat) hmem; omega
  rw [psiEnd_of_neg (by omega), annihilOp_fockBasis, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]

private theorem psiStarEnd_add_eq_zero_of_lt {m : ℤ} {S : Finset ℤ} {N : ℕ}
    (hN : (-m).toNat + S.sup Int.toNat < N) :
    psiStarEnd (R := A) (m + (N : ℤ)) (fockBasis S) = 0 := by
  have hnot : m + (N : ℤ) ∉ S := fun hmem ↦ by have := Finset.le_sup (f := Int.toNat) hmem; omega
  rw [psiStarEnd_of_nonneg (by omega), annihilOp_fockBasis,
    ite_eq_right_iff.mpr fun h ↦ absurd h hnot]

/-- Generating-series shift operator `[z^m] (f(z) ψ(z)) = ∑_{N ≥ 0} coeff_N(f) ψ_{m - N}` on
`FockSpace A`. -/
def psiShiftSeriesOp (f : PowerSeries A) (m : ℤ) : Module.End A (FockSpace A) :=
  Finsupp.linearCombination A fun S : Finset ℤ ↦
    ∑ N ∈ Finset.range (m.toNat + S.sup (fun x ↦ (-x).toNat) + 1),
      coeff N f • psiEnd (R := A) (m - (N : ℤ)) (fockBasis S)

theorem psiShiftSeriesOp_def (f : PowerSeries A) (m : ℤ) :
    psiShiftSeriesOp f m = Finsupp.linearCombination A fun S : Finset ℤ ↦
      ∑ N ∈ Finset.range (m.toNat + S.sup (fun x ↦ (-x).toNat) + 1),
        coeff N f • psiEnd (R := A) (m - (N : ℤ)) (fockBasis S) := by rfl

private theorem psiShiftSeriesOp_eq_shiftSeriesOp (f : PowerSeries A) (m : ℤ) :
    psiShiftSeriesOp f m = shiftSeriesOp psiEnd (-1)
      (fun m S ↦ m.toNat + S.sup (fun x ↦ (-x).toNat)) f m := by
  simp [psiShiftSeriesOp, shiftSeriesOp, sub_eq_add_neg]

@[simp] theorem psiShiftSeriesOp_fockBasis (f : PowerSeries A) (m : ℤ) (S : Finset ℤ) :
    psiShiftSeriesOp f m (fockBasis S) =
      ∑ N ∈ Finset.range (m.toNat + S.sup (fun x ↦ (-x).toNat) + 1),
        coeff N f • psiEnd (R := A) (m - (N : ℤ)) (fockBasis S) := by
  simp [psiShiftSeriesOp, fockBasis_def]

/-- Truncation of `psiShiftSeriesOp f m v` to `range K` when negative modes vanish beyond `K`. -/
theorem psiShiftSeriesOp_apply_eq_sum (f : PowerSeries A) (m : ℤ) (v : FockSpace A) {K : ℕ}
    (hK : ∀ S ∈ v.support, m.toNat + S.sup (fun x ↦ (-x).toNat) < K) : psiShiftSeriesOp f m v =
      ∑ N ∈ Finset.range K, coeff N f • psiEnd (R := A) (m - (N : ℤ)) v := by
  rw [psiShiftSeriesOp_eq_shiftSeriesOp]; simpa [sub_eq_add_neg] using
    shiftSeriesOp_apply_eq_sum psiEnd (-1) _
      (fun m S N hN ↦ by simpa [sub_eq_add_neg] using psiEnd_sub_eq_zero_of_lt (A := A) hN) f m v hK

/-- Truncation of `psiShiftSeriesOp f m (fockBasis S)` to `range K`. -/
theorem psiShiftSeriesOp_fockBasis_eq_sum (f : PowerSeries A) (m : ℤ) (S : Finset ℤ) {K : ℕ}
    (hK : m.toNat + S.sup (fun x ↦ (-x).toNat) < K) : psiShiftSeriesOp f m (fockBasis S) =
      ∑ N ∈ Finset.range K, coeff N f • psiEnd (R := A) (m - (N : ℤ)) (fockBasis S) := by
  rw [psiShiftSeriesOp_eq_shiftSeriesOp]; simpa [sub_eq_add_neg] using
    shiftSeriesOp_fockBasis_eq_sum psiEnd (-1) _
      (fun m S N hN ↦ by simpa [sub_eq_add_neg] using psiEnd_sub_eq_zero_of_lt (A := A) hN) f m S hK

/-- Unbounded finite-support expansion `psiShiftSeriesOp f m v = ∑ᶠ N, coeff N f • ψ_{m-N} v`. -/
theorem psiShiftSeriesOp_apply_eq_finsum (f : PowerSeries A) (m : ℤ) (v : FockSpace A) :
    psiShiftSeriesOp f m v = ∑ᶠ N : ℕ, coeff N f • psiEnd (R := A) (m - (N : ℤ)) v := by
  rw [psiShiftSeriesOp_eq_shiftSeriesOp]; simpa [sub_eq_add_neg] using
    shiftSeriesOp_apply_eq_finsum psiEnd (-1) _
      (fun m S N hN ↦ by simpa [sub_eq_add_neg] using psiEnd_sub_eq_zero_of_lt (A := A) hN) f m v

@[simp] theorem psiShiftSeriesOp_zero (m : ℤ) : psiShiftSeriesOp (0 : PowerSeries A) m = 0 := by
  apply fockEnd_ext; intro S; simp

@[simp] theorem psiShiftSeriesOp_one (m : ℤ) : psiShiftSeriesOp (1 : PowerSeries A) m = psiEnd m :=
  by apply fockEnd_ext; intro S; rw [psiShiftSeriesOp_fockBasis, Finset.sum_range_succ']
     simp [coeff_one]

@[simp] theorem psiShiftSeriesOp_C (a : A) (m : ℤ) : psiShiftSeriesOp (C a) m = a • psiEnd m := by
  apply fockEnd_ext; intro S; rw [psiShiftSeriesOp_fockBasis, Finset.sum_range_succ']
  simp [coeff_C]

/-- Additivity of `psiShiftSeriesOp` in the formal coefficient series `f`. -/
theorem psiShiftSeriesOp_add (f g : PowerSeries A) (m : ℤ) :
    psiShiftSeriesOp (f + g) m = psiShiftSeriesOp f m + psiShiftSeriesOp g m := by
  apply fockEnd_ext; intro S; simp [add_smul, Finset.sum_add_distrib]

/-- Negation linearity of `psiShiftSeriesOp` in `f`. -/
theorem psiShiftSeriesOp_neg (f : PowerSeries A) (m : ℤ) :
    psiShiftSeriesOp (-f) m = -psiShiftSeriesOp f m := by
  apply fockEnd_ext; intro S; simp [neg_smul, Finset.sum_neg_distrib]

/-- Subtraction linearity of `psiShiftSeriesOp` in `f`. -/
theorem psiShiftSeriesOp_sub (f g : PowerSeries A) (m : ℤ) :
    psiShiftSeriesOp (f - g) m = psiShiftSeriesOp f m - psiShiftSeriesOp g m := by
  rw [sub_eq_add_neg, psiShiftSeriesOp_add, psiShiftSeriesOp_neg,
    sub_eq_add_neg (psiShiftSeriesOp f m)]

/-- Multiplying `f` by `X` shifts the mode index in `psiShiftSeriesOp` by `-1`. -/
theorem psiShiftSeriesOp_mul_X (f : PowerSeries A) (m : ℤ) :
    psiShiftSeriesOp (f * X) m = psiShiftSeriesOp f (m - 1) := by
  rw [psiShiftSeriesOp_eq_shiftSeriesOp, psiShiftSeriesOp_eq_shiftSeriesOp, sub_eq_add_neg]
  exact shiftSeriesOp_mul_X psiEnd (-1) _
    (fun m S N hN ↦ by simpa [sub_eq_add_neg] using psiEnd_sub_eq_zero_of_lt (A := A) hN) f m

/-- Dual generating-series shift operator `[w^m] (f(w⁻¹) ψ*(w)) = ∑_{N ≥ 0} coeff_N(f) ψ*_{m + N}`
on `FockSpace A`. -/
def psiStarShiftSeriesOp (f : PowerSeries A) (m : ℤ) : Module.End A (FockSpace A) :=
  Finsupp.linearCombination A fun S : Finset ℤ ↦
    ∑ N ∈ Finset.range ((-m).toNat + S.sup Int.toNat + 1),
      coeff N f • psiStarEnd (R := A) (m + (N : ℤ)) (fockBasis S)

theorem psiStarShiftSeriesOp_def (f : PowerSeries A) (m : ℤ) :
    psiStarShiftSeriesOp f m = Finsupp.linearCombination A fun S : Finset ℤ ↦
      ∑ N ∈ Finset.range ((-m).toNat + S.sup Int.toNat + 1),
        coeff N f • psiStarEnd (R := A) (m + (N : ℤ)) (fockBasis S) := by rfl

private theorem psiStarShiftSeriesOp_eq_shiftSeriesOp (f : PowerSeries A) (m : ℤ) :
    psiStarShiftSeriesOp f m = shiftSeriesOp psiStarEnd 1
      (fun m S ↦ (-m).toNat + S.sup Int.toNat) f m := by simp [psiStarShiftSeriesOp, shiftSeriesOp]

@[simp] theorem psiStarShiftSeriesOp_fockBasis (f : PowerSeries A) (m : ℤ) (S : Finset ℤ) :
    psiStarShiftSeriesOp f m (fockBasis S) =
      ∑ N ∈ Finset.range ((-m).toNat + S.sup Int.toNat + 1),
        coeff N f • psiStarEnd (R := A) (m + (N : ℤ)) (fockBasis S) := by
  simp [psiStarShiftSeriesOp, fockBasis_def]

/-- Truncation of `psiStarShiftSeriesOp f m v` to `range K`. -/
theorem psiStarShiftSeriesOp_apply_eq_sum (f : PowerSeries A) (m : ℤ) (v : FockSpace A) {K : ℕ}
    (hK : ∀ S ∈ v.support, (-m).toNat + S.sup Int.toNat < K) : psiStarShiftSeriesOp f m v =
      ∑ N ∈ Finset.range K, coeff N f • psiStarEnd (R := A) (m + (N : ℤ)) v := by
  rw [psiStarShiftSeriesOp_eq_shiftSeriesOp]; simpa using shiftSeriesOp_apply_eq_sum psiStarEnd 1 _
    (fun m S N hN ↦ by simpa using psiStarEnd_add_eq_zero_of_lt (A := A) hN) f m v hK

/-- Truncation of `psiStarShiftSeriesOp f m (fockBasis S)` to `range K`. -/
theorem psiStarShiftSeriesOp_fockBasis_eq_sum (f : PowerSeries A) (m : ℤ) (S : Finset ℤ) {K : ℕ}
    (hK : (-m).toNat + S.sup Int.toNat < K) : psiStarShiftSeriesOp f m (fockBasis S) =
      ∑ N ∈ Finset.range K, coeff N f • psiStarEnd (R := A) (m + (N : ℤ)) (fockBasis S) := by
  rw [psiStarShiftSeriesOp_eq_shiftSeriesOp]; simpa using shiftSeriesOp_fockBasis_eq_sum psiStarEnd
    1 _ (fun m S N hN ↦ by simpa using psiStarEnd_add_eq_zero_of_lt (A := A) hN) f m S hK

/-- Unbounded finite-support expansion
`psiStarShiftSeriesOp f m v = ∑ᶠ N, coeff N f • ψ*_{m+N} v`. -/
theorem psiStarShiftSeriesOp_apply_eq_finsum (f : PowerSeries A) (m : ℤ) (v : FockSpace A) :
    psiStarShiftSeriesOp f m v = ∑ᶠ N : ℕ, coeff N f • psiStarEnd (R := A) (m + (N : ℤ)) v := by
  rw [psiStarShiftSeriesOp_eq_shiftSeriesOp]; simpa using shiftSeriesOp_apply_eq_finsum psiStarEnd 1
    _ (fun m S N hN ↦ by simpa using psiStarEnd_add_eq_zero_of_lt (A := A) hN) f m v

@[simp] theorem psiStarShiftSeriesOp_zero (m : ℤ) :
    psiStarShiftSeriesOp (0 : PowerSeries A) m = 0 := by apply fockEnd_ext; intro S; simp

@[simp] theorem psiStarShiftSeriesOp_one (m : ℤ) :
    psiStarShiftSeriesOp (1 : PowerSeries A) m = psiStarEnd m := by
  apply fockEnd_ext; intro S; rw [psiStarShiftSeriesOp_fockBasis, Finset.sum_range_succ']
  simp [coeff_one]

@[simp] theorem psiStarShiftSeriesOp_C (a : A) (m : ℤ) :
    psiStarShiftSeriesOp (C a) m = a • psiStarEnd m := by
  apply fockEnd_ext; intro S; rw [psiStarShiftSeriesOp_fockBasis, Finset.sum_range_succ']
  simp [coeff_C]

/-- Additivity of `psiStarShiftSeriesOp` in the formal coefficient series `f`. -/
theorem psiStarShiftSeriesOp_add (f g : PowerSeries A) (m : ℤ) :
    psiStarShiftSeriesOp (f + g) m = psiStarShiftSeriesOp f m + psiStarShiftSeriesOp g m := by
  apply fockEnd_ext; intro S; simp [add_smul, Finset.sum_add_distrib]

/-- Negation linearity of `psiStarShiftSeriesOp` in `f`. -/
theorem psiStarShiftSeriesOp_neg (f : PowerSeries A) (m : ℤ) :
    psiStarShiftSeriesOp (-f) m = -psiStarShiftSeriesOp f m := by
  apply fockEnd_ext; intro S; simp [neg_smul, Finset.sum_neg_distrib]

/-- Subtraction linearity of `psiStarShiftSeriesOp` in `f`. -/
theorem psiStarShiftSeriesOp_sub (f g : PowerSeries A) (m : ℤ) :
    psiStarShiftSeriesOp (f - g) m = psiStarShiftSeriesOp f m - psiStarShiftSeriesOp g m := by
  rw [sub_eq_add_neg, psiStarShiftSeriesOp_add, psiStarShiftSeriesOp_neg, sub_eq_add_neg]

/-- Multiplying `f` by `X` shifts the mode index in `psiStarShiftSeriesOp` by `+1`. -/
theorem psiStarShiftSeriesOp_mul_X (f : PowerSeries A) (m : ℤ) :
    psiStarShiftSeriesOp (f * X) m = psiStarShiftSeriesOp f (m + 1) := by
  rw [psiStarShiftSeriesOp_eq_shiftSeriesOp, psiStarShiftSeriesOp_eq_shiftSeriesOp]
  exact shiftSeriesOp_mul_X psiStarEnd 1 _
    (fun m S N hN ↦ by simpa using psiStarEnd_add_eq_zero_of_lt (A := A) hN) f m
end ShiftDefs

section ShiftConj
variable {A : Type*} [CommRing A] [Algebra ℚ A]

private def couplingSeries {B : Type*} [Zero B] (t : ℕ → B) : PowerSeries B :=
  mk fun n ↦ if n = 0 then 0 else t n

private theorem constantCoeff_couplingSeries {B : Type*} [Semiring B] (t : ℕ → B) :
    constantCoeff (couplingSeries t) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]; simp [couplingSeries]

private theorem couplingSeries_neg {B : Type*} [Ring B] (t : ℕ → B) :
    couplingSeries (-t) = -couplingSeries t := by ext n; cases n <;> simp [couplingSeries]

private theorem couplingSeries_sum {B ι : Type*} [CommRing B] (s : Finset ι) (f : ι → ℕ → B) :
    couplingSeries (∑ i ∈ s, f i) = ∑ i ∈ s, couplingSeries (f i) := by
  ext n; cases n <;> simp [couplingSeries, Finset.sum_apply]

private theorem couplingSeries_singleVar (c : A) :
    couplingSeries (singleVarCoupling c) = logSeries (C c * X) := by
  ext d; cases d with
  | zero => simp [couplingSeries]
  | succ d =>
    rw [couplingSeries, coeff_mk, coeff_logSeries, Finset.sum_eq_single (d + 1)]
    · rw [mul_pow, ← map_pow, coeff_C_mul_X_pow]; simp [singleVarCoupling]
    · intro n _ hne; rw [mul_pow, ← map_pow, coeff_C_mul_X_pow,
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne, mul_zero]
    · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) hnot

private theorem expSeries_couplingSeries_singleVar (c : A) :
    expSeries (couplingSeries (singleVarCoupling c)) = mk fun n ↦ c ^ n := by
  rw [couplingSeries_singleVar, expSeries_logSeries (by simp)]
  ext d; rw [coeff_mk, coeff_mk, Finset.sum_eq_single d]
  · rw [mul_pow, ← map_pow, coeff_C_mul_X_pow]; simp
  · intro N _ hne; rw [mul_pow, ← map_pow, coeff_C_mul_X_pow,
      ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hnot

private theorem expSeries_neg_couplingSeries_singleVar (c : A) :
    expSeries (-couplingSeries (singleVarCoupling c)) = 1 - C c * X := by
  rw [couplingSeries_singleVar, expSeries_neg_logSeries (by simp)]

private theorem expSeries_couplingSeries_powerSum {ι : Type*} [Fintype ι] (X : ι → A) :
    expSeries (couplingSeries (powerSumCoupling X)) = ∏ i : ι, mk fun n ↦ X i ^ n := by
  rw [powerSumCoupling_def, couplingSeries_sum,
    expSeries_sum _ _ fun i _ ↦ constantCoeff_couplingSeries _]
  exact Finset.prod_congr rfl fun i _ ↦ expSeries_couplingSeries_singleVar (X i)

private theorem expSeries_neg_couplingSeries_powerSum {ι : Type*} [Fintype ι] (X : ι → A) :
    expSeries (-couplingSeries (powerSumCoupling X)) = ∏ i : ι, (1 - C (X i) * PowerSeries.X) :=
  by rw [powerSumCoupling_def, couplingSeries_sum, ← Finset.sum_neg_distrib,
       expSeries_sum _ _ fun i _ ↦ by simp [constantCoeff_couplingSeries]]
     exact Finset.prod_congr rfl fun i _ ↦ expSeries_neg_couplingSeries_singleVar (X i)

omit [Algebra ℚ A] in
private theorem posHamiltonian_comm_shiftSeriesOp (op : ℤ → Module.End A (FockSpace A)) (step : ℤ)
    (sgn : A) (bound : ℤ → Finset ℤ → ℕ)
    (hvan : ∀ m S N, bound m S < N → op (m + step * N) (fockBasis S) = 0)
    (hcomm : ∀ (n : ℕ) (k : ℤ), 1 ≤ n →
      currentOp (R := A) (n : ℤ) * op k - op k * currentOp (n : ℤ) = sgn • op (k + step * n))
    (t : ℕ → A) (g : PowerSeries A) (m : ℤ) :
    posHamiltonian t * shiftSeriesOp op step bound g m -
        shiftSeriesOp op step bound g m * posHamiltonian t =
      shiftSeriesOp op step bound ((C sgn * couplingSeries t) * g) m := by
  apply fockEnd_ext; intro S; set K₀ := bound m S + 1
  set W₁ := (Finset.range K₀).sup fun a ↦ (op (m + step * a) (fockBasis S)).support.sup fockWeight
  set N := max (max (fockWeight S) W₁) K₀ + 1
  set curB : ℕ → ℕ := fun n ↦
    (currentOp (R := A) (n : ℤ) (fockBasis S)).support.sup fun T ↦ bound m T + 1
  set M := max (N + 1) ((Finset.Icc 1 N).sup curB)
  have hMS : bound m S < M := by
    have h1 := le_max_right (max (fockWeight S) W₁) K₀
    have h2 := le_max_left (N + 1) ((Finset.Icc 1 N).sup curB); omega
  have hwt : (shiftSeriesOp op step bound g m (fockBasis S)).support.sup fockWeight ≤ 2 * N := by
    rw [shiftSeriesOp_fockBasis_eq_sum op step bound hvan g m S (K := K₀) (Nat.lt_succ_self _)]
    refine Finset.sup_le fun T hT ↦ ?_; rcases mem_support_sum_exists hT with ⟨a, ha, hTa⟩
    have h1 := Finset.le_sup (f := fockWeight) (Finsupp.support_smul hTa)
    have h2 := Finset.le_sup
      (f := fun a : ℕ ↦ (op (m + step * a) (fockBasis S)).support.sup fockWeight) ha
    have h3 : W₁ ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (Nat.le_succ _))
    omega
  have hcut : ∀ n ∈ Finset.Icc 1 N, ∀ T ∈ (currentOp (R := A) (n : ℤ) (fockBasis S)).support,
      bound m T < M := fun n hn T hT ↦ by
    have h1 : bound m T + 1 ≤ curB n := Finset.le_sup (f := fun T : Finset ℤ ↦ bound m T + 1) hT
    have h2 : curB n ≤ (Finset.Icc 1 N).sup curB := Finset.le_sup (f := curB) hn
    have h3 : (Finset.Icc 1 N).sup curB ≤ M := le_max_right (N + 1) _
    omega
  have hFS : fockWeight S ≤ 2 * N := by
    have h1 : fockWeight S ≤ N := le_trans (le_max_left _ _)
      (le_trans (le_max_left _ _) (Nat.le_succ _)); omega
  rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    posHamiltonian_apply_eq_sum t _ hwt, posHamiltonian_fockBasis_eq_sum t S hFS,
    shiftSeriesOp_fockBasis_eq_sum op step bound hvan g m S hMS,
    shiftSeriesOp_fockBasis_eq_sum op step bound hvan _ m S hMS, map_sum]
  have h2 : ∑ n ∈ Finset.Icc 1 N,
        shiftSeriesOp op step bound g m (t n • currentOp (R := A) (n : ℤ) (fockBasis S)) =
      ∑ n ∈ Finset.Icc 1 N, ∑ a ∈ Finset.range M, (t n * coeff a g) •
        op (m + step * a) (currentOp (R := A) (n : ℤ) (fockBasis S)) :=
    Finset.sum_congr rfl fun n hn ↦ by
      rw [map_smul, shiftSeriesOp_apply_eq_sum op step bound hvan g m _ (hcut n hn),
        Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ smul_smul _ _ _
  rw [h2]; simp_rw [map_sum, map_smul, Finset.smul_sum, smul_smul, ← Finset.sum_sub_distrib]
  have hcomm1 : ∑ n ∈ Finset.Icc 1 N, ∑ a ∈ Finset.range M,
        ((t n * coeff a g) • currentOp (R := A) (n : ℤ) (op (m + step * a) (fockBasis S)) -
          (t n * coeff a g) • op (m + step * a) (currentOp (R := A) (n : ℤ) (fockBasis S))) =
      ∑ n ∈ Finset.range M, ∑ a ∈ Finset.range M,
        (coeff n (C sgn * couplingSeries t) * coeff a g) •
          op (m + step * ((n + a : ℕ) : ℤ)) (fockBasis S) := by
    have hstep : ∀ n ∈ Finset.Icc 1 N, ∀ a ∈ Finset.range M,
        (t n * coeff a g) • currentOp (R := A) (n : ℤ) (op (m + step * a) (fockBasis S)) -
          (t n * coeff a g) • op (m + step * a) (currentOp (R := A) (n : ℤ) (fockBasis S)) =
        (coeff n (C sgn * couplingSeries t) * coeff a g) •
          op (m + step * ((n + a : ℕ) : ℤ)) (fockBasis S) := fun n hn a _ ↦ by
      have hc := congr_arg (fun f : Module.End A (FockSpace A) ↦ f (fockBasis S))
        (hcomm n (m + step * a) (Finset.mem_Icc.mp hn).1)
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply] at hc
      have hn0 : n ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hn).1
      rw [← smul_sub, hc, show m + step * a + step * n = m + step * ((n + a : ℕ) : ℤ) by
        push_cast; ring, smul_smul, coeff_C_mul, couplingSeries, coeff_mk,
        ite_eq_right_iff.mpr fun h ↦ absurd h hn0]; ring_nf
    rw [Finset.sum_congr rfl fun n hn ↦ Finset.sum_congr rfl (hstep n hn)]
    refine Finset.sum_subset (fun n hn ↦ Finset.mem_range.mpr (lt_of_lt_of_le
      (Nat.lt_succ_of_le (Finset.mem_Icc.mp hn).2) (le_max_left _ _)))
      fun n _ hnot ↦ Finset.sum_eq_zero fun a _ ↦ ?_
    by_cases hn0 : n = 0
    · subst hn0; simp [coeff_C_mul, couplingSeries]
    · simp only [Finset.mem_Icc, Nat.one_le_iff_ne_zero.mpr hn0, true_and, not_le] at hnot
      have hKN : K₀ ≤ N := le_trans (le_max_right _ _) (Nat.le_succ _)
      rw [hvan m S (n + a) (by omega), smul_zero]
  have hanti := sum_range_antidiag_eq M
    (fun p ↦ (coeff p.1 (C sgn * couplingSeries t) * coeff p.2 g) •
      op (m + step * ((p.1 + p.2 : ℕ) : ℤ)) (fockBasis S))
    (fun p hp ↦ by
      change (coeff p.1 (C sgn * couplingSeries t) * coeff p.2 g) •
        op (m + step * ((p.1 + p.2 : ℕ) : ℤ)) (fockBasis S) = 0
      rw [hvan m S (p.1 + p.2) (by omega), smul_zero])
  rw [hcomm1, ← hanti]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [coeff_mul, Finset.sum_smul]
  exact Finset.sum_congr rfl fun p hp ↦ by rw [Finset.mem_antidiagonal.mp hp]

private theorem expPosEnd_conj_shiftSeriesOp (op : ℤ → Module.End A (FockSpace A)) (step : ℤ)
    (sgn : A) (bound : ℤ → Finset ℤ → ℕ)
    (hvan : ∀ m S N, bound m S < N → op (m + step * N) (fockBasis S) = 0)
    (hcomm : ∀ (n : ℕ) (k : ℤ), 1 ≤ n →
      currentOp (R := A) (n : ℤ) * op k - op k * currentOp (n : ℤ) = sgn • op (k + step * n))
    (t : ℕ → A) (g : PowerSeries A) (m : ℤ) :
    expPosEnd t * shiftSeriesOp op step bound g m * expPosEnd (-t) =
      shiftSeriesOp op step bound (expSeries (C sgn * couplingSeries t) * g) m := by
  have had : ∀ k : ℕ, adIter (posHamiltonian t) (shiftSeriesOp op step bound g m) k =
      shiftSeriesOp op step bound ((C sgn * couplingSeries t) ^ k * g) m := fun k ↦ by
    induction k with
    | zero => simp [adIter_zero]
    | succ _ ih =>
      rw [adIter_succ, ih, posHamiltonian_comm_shiftSeriesOp op step sgn bound hvan hcomm,
        pow_succ', ← mul_assoc]
  apply fockEnd_ext; intro S
  rcases expPosEnd_conj_apply_eq_sum_adIter t (shiftSeriesOp op step bound g m) (fockBasis S)
    with ⟨K₁, hK₁⟩
  set M := max K₁ (bound m S + 1)
  have hBM : bound m S < M := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  rw [hK₁ M (le_max_left _ _), shiftSeriesOp_fockBasis_eq_sum op step bound hvan _ m S hBM]
  simp_rw [had, shiftSeriesOp_fockBasis_eq_sum op step bound hvan _ m S hBM, Finset.smul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun N hN ↦ ?_
  simp_rw [smul_smul]; rw [← Finset.sum_smul]; congr 1
  rw [Finset.mem_range] at hN; rw [coeff_mul]
  have hc0 : constantCoeff (C sgn * couplingSeries t) = 0 := by simp [constantCoeff_couplingSeries]
  simp_rw [coeff_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun p hp ↦ ?_).symm; rw [Finset.mem_antidiagonal] at hp
  rw [coeff_expSeries_eq_sum hc0 p.1 (K := M) (by omega), Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _

/-- General positive bosonic conjugation of `psiShiftSeriesOp` for an arbitrary sequence `t`:
`e^{H_+(t)} psiShiftSeriesOp(g, m) e^{-H_+(t)} = psiShiftSeriesOp(expSeries(∑ t_n X^n) * g, m)`. -/
theorem expPosEnd_conj_psiShiftSeriesOp (t : ℕ → A) (g : PowerSeries A) (m : ℤ) :
    expPosEnd t * psiShiftSeriesOp g m * expPosEnd (-t) =
      psiShiftSeriesOp (expSeries (mk fun n ↦ if n = 0 then 0 else t n) * g) m := by
  rw [psiShiftSeriesOp_eq_shiftSeriesOp, psiShiftSeriesOp_eq_shiftSeriesOp]
  simpa [couplingSeries] using expPosEnd_conj_shiftSeriesOp psiEnd (-1) (1 : A)
    (fun m S ↦ m.toNat + S.sup (fun x ↦ (-x).toNat))
    (fun m S N hN ↦ by simpa [sub_eq_add_neg] using psiEnd_sub_eq_zero_of_lt (A := A) hN)
    (fun n k _ ↦ by simpa [sub_eq_add_neg] using currentOp_comm_psiEnd (R := A) (n : ℤ) k) t g m

/-- General positive bosonic conjugation of `psiStarShiftSeriesOp` for an arbitrary sequence `t`:
`e^{H_+(t)} psiStarShiftSeriesOp(g, m) e^{-H_+(t)} =
psiStarShiftSeriesOp(expSeries(-∑ t_n X^n) * g, m)`. -/
theorem expPosEnd_conj_psiStarShiftSeriesOp (t : ℕ → A) (g : PowerSeries A) (m : ℤ) :
    expPosEnd t * psiStarShiftSeriesOp g m * expPosEnd (-t) =
      psiStarShiftSeriesOp (expSeries (-(mk fun n ↦ if n = 0 then 0 else t n)) * g) m := by
  rw [psiStarShiftSeriesOp_eq_shiftSeriesOp, psiStarShiftSeriesOp_eq_shiftSeriesOp]
  simpa [neg_one_mul, couplingSeries] using expPosEnd_conj_shiftSeriesOp psiStarEnd 1 (-1 : A)
    (fun m S ↦ (-m).toNat + S.sup Int.toNat)
    (fun m S N hN ↦ by simpa using psiStarEnd_add_eq_zero_of_lt (A := A) hN)
    (fun n k _ ↦ by simpa using currentOp_comm_psiStarEnd (R := A) (n : ℤ) k) t g m

/-- Single-variable positive bosonic conjugation of `psiShiftSeriesOp g m`. -/
theorem expPosEnd_singleVar_conj_psiShiftSeriesOp (c : A) (g : PowerSeries A) (m : ℤ) :
    expPosEnd (singleVarCoupling c) * psiShiftSeriesOp g m * expPosEnd (-singleVarCoupling c) =
      psiShiftSeriesOp (g * mk fun n ↦ c ^ n) m := by
  have h := expPosEnd_conj_psiShiftSeriesOp (singleVarCoupling c) g m
  rw [show (mk fun n ↦ if n = 0 then 0 else singleVarCoupling c n) =
      couplingSeries (singleVarCoupling c) from rfl,
    expSeries_couplingSeries_singleVar, mul_comm _ g] at h
  exact h

/-- Inverse single-variable positive bosonic conjugation of `psiShiftSeriesOp g m`. -/
theorem expPosEnd_neg_singleVar_conj_psiShiftSeriesOp (c : A) (g : PowerSeries A) (m : ℤ) :
    expPosEnd (-singleVarCoupling c) * psiShiftSeriesOp g m * expPosEnd (singleVarCoupling c) =
      psiShiftSeriesOp (g * (1 - C c * X)) m := by
  have h := expPosEnd_conj_psiShiftSeriesOp (-singleVarCoupling c) g m
  rw [neg_neg, show (mk fun n ↦ if n = 0 then 0 else (-singleVarCoupling c) n) =
      couplingSeries (-singleVarCoupling c) from rfl,
    couplingSeries_neg, expSeries_neg_couplingSeries_singleVar, mul_comm _ g] at h
  exact h

/-- Inverse single-variable positive bosonic conjugation `e^{-H_+(c)} ψ_m e^{H_+(c)}`. -/
theorem expPosEnd_neg_singleVar_conj_psiEnd (c : A) (m : ℤ) :
    expPosEnd (-singleVarCoupling c) * psiEnd m * expPosEnd (singleVarCoupling c) =
      psiEnd m - c • psiEnd (m - 1) := by
  rw [← psiShiftSeriesOp_one m, expPosEnd_neg_singleVar_conj_psiShiftSeriesOp, one_mul,
    psiShiftSeriesOp_sub, psiShiftSeriesOp_one, psiShiftSeriesOp_mul_X, psiShiftSeriesOp_C]

/-- Single-variable positive bosonic conjugation `e^{H_+(c)} ψ_m e^{-H_+(c)}`. -/
theorem expPosEnd_singleVar_conj_psiEnd (c : A) (m : ℤ) :
    expPosEnd (singleVarCoupling c) * psiEnd m * expPosEnd (-singleVarCoupling c) =
      psiShiftSeriesOp (mk fun n ↦ c ^ n) m := by
  rw [← psiShiftSeriesOp_one m, expPosEnd_singleVar_conj_psiShiftSeriesOp, one_mul]

/-- Pointwise Fock-vector form of `expPosEnd_singleVar_conj_psiEnd`. -/
theorem expPosEnd_singleVar_conj_psiEnd_apply (c : A) (m : ℤ) (v : FockSpace A) :
    (expPosEnd (singleVarCoupling c) * psiEnd (R := A) m * expPosEnd (-singleVarCoupling c)) v =
      ∑ᶠ N : ℕ, c ^ N • psiEnd (R := A) (m - (N : ℤ)) v := by
  rw [expPosEnd_singleVar_conj_psiEnd, psiShiftSeriesOp_apply_eq_finsum]; simp

/-- Single-variable positive bosonic conjugation of `psiStarShiftSeriesOp g m`. -/
theorem expPosEnd_singleVar_conj_psiStarShiftSeriesOp (c : A) (g : PowerSeries A) (m : ℤ) :
    expPosEnd (singleVarCoupling c) * psiStarShiftSeriesOp g m * expPosEnd (-singleVarCoupling c) =
      psiStarShiftSeriesOp (g * (1 - C c * X)) m := by
  have h := expPosEnd_conj_psiStarShiftSeriesOp (singleVarCoupling c) g m
  rw [show -(mk fun n ↦ if n = 0 then 0 else singleVarCoupling c n) =
      -couplingSeries (singleVarCoupling c) from rfl,
    expSeries_neg_couplingSeries_singleVar, mul_comm _ g] at h
  exact h

/-- Inverse single-variable positive bosonic conjugation of `psiStarShiftSeriesOp g m`. -/
theorem expPosEnd_neg_singleVar_conj_psiStarShiftSeriesOp (c : A) (g : PowerSeries A) (m : ℤ) :
    expPosEnd (-singleVarCoupling c) * psiStarShiftSeriesOp g m * expPosEnd (singleVarCoupling c) =
      psiStarShiftSeriesOp (g * mk fun n ↦ c ^ n) m := by
  have h := expPosEnd_conj_psiStarShiftSeriesOp (-singleVarCoupling c) g m
  rw [neg_neg, show -(mk fun n ↦ if n = 0 then 0 else (-singleVarCoupling c) n) =
      -couplingSeries (-singleVarCoupling c) from rfl,
    couplingSeries_neg, neg_neg, expSeries_couplingSeries_singleVar, mul_comm _ g] at h
  exact h

/-- Single-variable positive bosonic conjugation `e^{H_+(c)} ψ*_m e^{-H_+(c)}`. -/
theorem expPosEnd_singleVar_conj_psiStarEnd (c : A) (m : ℤ) :
    expPosEnd (singleVarCoupling c) * psiStarEnd m * expPosEnd (-singleVarCoupling c) =
      psiStarEnd m - c • psiStarEnd (m + 1) := by
  rw [← psiStarShiftSeriesOp_one m, expPosEnd_singleVar_conj_psiStarShiftSeriesOp, one_mul,
    psiStarShiftSeriesOp_sub, psiStarShiftSeriesOp_one, psiStarShiftSeriesOp_mul_X,
    psiStarShiftSeriesOp_C]

/-- Inverse single-variable positive bosonic conjugation `e^{-H_+(c)} ψ*_m e^{H_+(c)}`. -/
theorem expPosEnd_neg_singleVar_conj_psiStarEnd (c : A) (m : ℤ) :
    expPosEnd (-singleVarCoupling c) * psiStarEnd m * expPosEnd (singleVarCoupling c) =
      psiStarShiftSeriesOp (mk fun n ↦ c ^ n) m := by
  rw [← psiStarShiftSeriesOp_one m, expPosEnd_neg_singleVar_conj_psiStarShiftSeriesOp, one_mul]

/-- Pointwise Fock-vector form of `expPosEnd_neg_singleVar_conj_psiStarEnd`. -/
theorem expPosEnd_neg_singleVar_conj_psiStarEnd_apply (c : A) (m : ℤ) (v : FockSpace A) :
    (expPosEnd (-singleVarCoupling c) * psiStarEnd (R := A) m * expPosEnd (singleVarCoupling c)) v =
      ∑ᶠ N : ℕ, c ^ N • psiStarEnd (R := A) (m + (N : ℤ)) v := by
  rw [expPosEnd_neg_singleVar_conj_psiStarEnd, psiStarShiftSeriesOp_apply_eq_finsum]; simp

/-- Multi-variable positive bosonic conjugation of `psiShiftSeriesOp g m`. -/
theorem expPosEnd_powerSum_conj_psiShiftSeriesOp {ι : Type*} [Fintype ι] (X : ι → A)
    (g : PowerSeries A) (m : ℤ) :
    expPosEnd (powerSumCoupling X) * psiShiftSeriesOp g m * expPosEnd (-powerSumCoupling X) =
      psiShiftSeriesOp (g * ∏ i : ι, mk fun n ↦ X i ^ n) m := by
  have h := expPosEnd_conj_psiShiftSeriesOp (powerSumCoupling X) g m
  rw [show (mk fun n ↦ if n = 0 then 0 else powerSumCoupling X n) =
      couplingSeries (powerSumCoupling X) from rfl,
    expSeries_couplingSeries_powerSum, mul_comm _ g] at h
  exact h

/-- Inverse multi-variable positive bosonic conjugation of `psiShiftSeriesOp g m`. -/
theorem expPosEnd_neg_powerSum_conj_psiShiftSeriesOp {ι : Type*} [Fintype ι] (X : ι → A)
    (g : PowerSeries A) (m : ℤ) :
    expPosEnd (-powerSumCoupling X) * psiShiftSeriesOp g m * expPosEnd (powerSumCoupling X) =
      psiShiftSeriesOp (g * ∏ i : ι, (1 - C (X i) * PowerSeries.X)) m := by
  have h := expPosEnd_conj_psiShiftSeriesOp (-powerSumCoupling X) g m
  rw [neg_neg, show (mk fun n ↦ if n = 0 then 0 else (-powerSumCoupling X) n) =
      couplingSeries (-powerSumCoupling X) from rfl,
    couplingSeries_neg, expSeries_neg_couplingSeries_powerSum, mul_comm _ g] at h
  exact h

/-- Multi-variable positive bosonic vertex operator conjugation of `psiEnd`. -/
theorem expPosEnd_powerSum_conj_psiEnd {ι : Type*} [Fintype ι] (X : ι → A) (m : ℤ) :
    expPosEnd (powerSumCoupling X) * psiEnd m * expPosEnd (-powerSumCoupling X) =
      psiShiftSeriesOp (∏ i : ι, mk fun n ↦ X i ^ n) m := by
  rw [← psiShiftSeriesOp_one m, expPosEnd_powerSum_conj_psiShiftSeriesOp, one_mul]

/-- Inverse multi-variable positive bosonic vertex operator conjugation of `psiEnd`. -/
theorem expPosEnd_neg_powerSum_conj_psiEnd {ι : Type*} [Fintype ι] (X : ι → A) (m : ℤ) :
    expPosEnd (-powerSumCoupling X) * psiEnd m * expPosEnd (powerSumCoupling X) =
      psiShiftSeriesOp (∏ i : ι, (1 - C (X i) * PowerSeries.X)) m := by
  rw [← psiShiftSeriesOp_one m, expPosEnd_neg_powerSum_conj_psiShiftSeriesOp, one_mul]

/-- Multi-variable positive bosonic conjugation of `psiStarShiftSeriesOp g m`. -/
theorem expPosEnd_powerSum_conj_psiStarShiftSeriesOp {ι : Type*} [Fintype ι] (X : ι → A)
    (g : PowerSeries A) (m : ℤ) :
    expPosEnd (powerSumCoupling X) * psiStarShiftSeriesOp g m * expPosEnd (-powerSumCoupling X) =
      psiStarShiftSeriesOp (g * ∏ i : ι, (1 - C (X i) * PowerSeries.X)) m := by
  have h := expPosEnd_conj_psiStarShiftSeriesOp (powerSumCoupling X) g m
  rw [show -(mk fun n ↦ if n = 0 then 0 else powerSumCoupling X n) =
      -couplingSeries (powerSumCoupling X) from rfl,
    expSeries_neg_couplingSeries_powerSum, mul_comm _ g] at h
  exact h

/-- Inverse multi-variable positive bosonic conjugation of `psiStarShiftSeriesOp g m`. -/
theorem expPosEnd_neg_powerSum_conj_psiStarShiftSeriesOp {ι : Type*} [Fintype ι] (X : ι → A)
    (g : PowerSeries A) (m : ℤ) :
    expPosEnd (-powerSumCoupling X) * psiStarShiftSeriesOp g m * expPosEnd (powerSumCoupling X) =
      psiStarShiftSeriesOp (g * ∏ i : ι, mk fun n ↦ X i ^ n) m := by
  have h := expPosEnd_conj_psiStarShiftSeriesOp (-powerSumCoupling X) g m
  rw [neg_neg, show -(mk fun n ↦ if n = 0 then 0 else (-powerSumCoupling X) n) =
      -couplingSeries (-powerSumCoupling X) from rfl,
    couplingSeries_neg, neg_neg, expSeries_couplingSeries_powerSum, mul_comm _ g] at h
  exact h

/-- Multi-variable positive bosonic vertex operator conjugation of `psiStarEnd`. -/
theorem expPosEnd_powerSum_conj_psiStarEnd {ι : Type*} [Fintype ι] (X : ι → A) (m : ℤ) :
    expPosEnd (powerSumCoupling X) * psiStarEnd m * expPosEnd (-powerSumCoupling X) =
      psiStarShiftSeriesOp (∏ i : ι, (1 - C (X i) * PowerSeries.X)) m := by
  rw [← psiStarShiftSeriesOp_one m, expPosEnd_powerSum_conj_psiStarShiftSeriesOp, one_mul]

/-- Inverse multi-variable positive bosonic vertex operator conjugation of `psiStarEnd`. -/
theorem expPosEnd_neg_powerSum_conj_psiStarEnd {ι : Type*} [Fintype ι] (X : ι → A) (m : ℤ) :
    expPosEnd (-powerSumCoupling X) * psiStarEnd m * expPosEnd (powerSumCoupling X) =
      psiStarShiftSeriesOp (∏ i : ι, mk fun n ↦ X i ^ n) m := by
  rw [← psiStarShiftSeriesOp_one m, expPosEnd_neg_powerSum_conj_psiStarShiftSeriesOp, one_mul]
end ShiftConj
end PosShiftConjugation

end FreeFermion
