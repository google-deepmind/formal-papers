module

public import PaperLib.LinearAlgebra.TensorProduct.Rank

/-!
# Shifted $W$-State Tensors and Substitution-Method Rank Lower Bounds

This module defines the shifted `d`-qubit `W`-state tensor `Matrix.wStateShift` and standard
`W`-state `Matrix.wState` on `Fin d → Fin 2`, constructs explicit CP decompositions over
commutative semirings, proves the sharp `d ≤ r` substitution-method lower bound over fields
(uniformly including `d = 0`), proves CP rank monotonicity under `Matrix.multilinearContract` and
`Matrix.modeLinearMapContract`, and gives concrete `ℚ` and `ℝ` witnesses in `namespace Matrix`.

## Main declarations

* `Matrix.wStateShift`, `Matrix.wState`: shifted and standard `d`-qubit `W`-state tensors.
* `Matrix.wState_eq_sum_outerProd`, `Matrix.isCPDecomp_wState`, `Matrix.isCPDecomp_wStateShift`,
  `Matrix.isCPDecomp_wStateShift_of_pos`, `Matrix.cpRank_wStateShift_zero_of_ne_zero`: explicit CP
  decompositions and upper bounds over any `[CommSemiring R]`.
* `Matrix.le_of_sum_outerProd_eq_wStateShift`, `Matrix.le_of_isCPDecomp_wStateShift`,
  `Matrix.le_cpRank_wStateShift`, `Matrix.cpRank_wState`, `Matrix.eCPRank_wState`,
  `Matrix.cpRank_wStateShift_of_pos`: substitution lower bounds and exact ranks over `[Field K]`.
* `Matrix.IsCPDecomp.multilinearContract`, `Matrix.cpRank_multilinearContract_le`,
  `Matrix.modeLinearMapContract`, `Matrix.le_cpRank_of_multilinearContract_eq_wStateShift`,
  `Matrix.le_cpRank_of_modeLinearMap_eq_wStateShift`: contraction rank monotonicity and bridges.

## References

* William T. Redman, *On Koopman Mode Decomposition and Tensor Component Analysis*,
  arXiv:2101.00555 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

/-! ### 1. Hamming-weight helpers and shifted `W`-state tensors -/

private lemma sum_val_eq_zero_iff {d : ℕ} {idx : Fin d → Fin 2} :
    ∑ s : Fin d, (idx s).val = 0 ↔ idx = 0 := by
  rw [Finset.sum_eq_zero_iff]
  exact ⟨fun h ↦ funext fun s ↦ Fin.ext (h s (Finset.mem_univ s)), fun h s _ ↦ by subst h; rfl⟩

private lemma sum_val_single_one {d : ℕ} (s : Fin d) :
    ∑ t : Fin d, ((Pi.single s (1 : Fin 2) : Fin d → Fin 2) t).val = 1 := by
  rw [Finset.sum_eq_single s (fun t _ hts ↦ by simp [Pi.single_eq_of_ne hts])
    (fun h ↦ absurd (Finset.mem_univ s) h)]; simp

private lemma sum_val_eq_one_iff {d : ℕ} {idx : Fin d → Fin 2} :
    ∑ s : Fin d, (idx s).val = 1 ↔ ∃ s : Fin d, idx = Pi.single s 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨s, hs⟩ ↦ hs ▸ sum_val_single_one s⟩
  obtain ⟨s, hs⟩ := Function.ne_iff.mp (show idx ≠ 0 from fun h0 ↦ by
    simp [sum_val_eq_zero_iff.mpr h0] at h)
  have hs1 : idx s = 1 := Fin.ext <| by
    have hlt := (idx s).isLt; have hnz : (idx s).val ≠ 0 := fun hz ↦ hs (Fin.ext hz); omega
  refine ⟨s, funext fun t ↦ ?_⟩; by_cases hts : t = s
  · subst hts; simpa using hs1
  · rw [Pi.single_eq_of_ne hts]
    have hsum := Finset.add_sum_erase Finset.univ (fun u : Fin d ↦ (idx u).val) (Finset.mem_univ s)
    have hle : (idx t).val ≤ ∑ u ∈ Finset.univ.erase s, (idx u).val :=
      Finset.single_le_sum (f := fun u : Fin d ↦ (idx u).val) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_erase.mpr ⟨hts, Finset.mem_univ t⟩)
    have hsval : (idx s).val = 1 := by rw [hs1]; rfl
    exact Fin.ext (by omega)

private lemma pi_single_one_injective {d : ℕ} :
    Function.Injective (fun s : Fin d ↦ (Pi.single s (1 : Fin 2) : Fin d → Fin 2)) := fun s t h ↦ by
  by_contra hne; have hs := congr_fun h s; simp [Pi.single_eq_of_ne hne] at hs

section WStateDefs
variable {R : Type*} [Zero R] [One R]

/-- Shifted `d`-qubit `W`-state: `c` at weight `0`, `1` at weight `1`, `0` at weight `≥ 2`. -/
def wStateShift (d : ℕ) (c : R) : (Fin d → Fin 2) → R := fun idx ↦
  if ∑ s : Fin d, (idx s).val = 0 then c else if ∑ s : Fin d, (idx s).val = 1 then 1 else 0

/-- Definitional expansion of `Matrix.wStateShift`. -/
theorem wStateShift_def (d : ℕ) (c : R) : wStateShift d c = fun idx ↦
    if ∑ s : Fin d, (idx s).val = 0 then c else if ∑ s : Fin d, (idx s).val = 1 then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `Matrix.wStateShift`. -/
theorem wStateShift_apply (d : ℕ) (c : R) (idx : Fin d → Fin 2) : wStateShift d c idx =
    if ∑ s : Fin d, (idx s).val = 0 then c else if ∑ s : Fin d, (idx s).val = 1 then 1 else 0 :=
  rfl

/-- Standard `d`-qubit `W`-state coordinate tensor `wStateShift d 0`. -/
def wState (d : ℕ) : (Fin d → Fin 2) → R := wStateShift d 0

/-- Definitional expansion of `Matrix.wState`. -/
theorem wState_def (d : ℕ) : wState (R := R) d = wStateShift d 0 := rfl

/-- Coordinate evaluation of `Matrix.wState` reduces to `Matrix.wStateShift d 0`. -/
@[simp, grind =] theorem wState_apply (d : ℕ) (idx : Fin d → Fin 2) :
    wState (R := R) d idx = wStateShift d 0 idx := rfl

/-- In order `d = 0`, `wStateShift 0 c` is constantly `c`. -/
@[simp, grind =] theorem wStateShift_zero_dim (c : R) (idx : Fin 0 → Fin 2) :
    wStateShift 0 c idx = c := by simp [wStateShift_apply]

/-- At the all-zero multi-index `0`, `wStateShift d c` evaluates to `c`. -/
@[simp, grind =] theorem wStateShift_zero_idx (d : ℕ) (c : R) :
    wStateShift d c 0 = c := by simp [wStateShift_apply]

/-- At any Hamming-weight-`1` index `Pi.single s 1`, `wStateShift d c` evaluates to `1`. -/
@[simp, grind =] theorem wStateShift_single {d : ℕ} (c : R) (s : Fin d) :
    wStateShift d c (Pi.single s 1) = 1 := by rw [wStateShift_apply, sum_val_single_one s]; simp

/-- At any index of Hamming weight at least `2`, `wStateShift d c` vanishes. -/
theorem wStateShift_of_two_le_sum {d : ℕ} (c : R) {idx : Fin d → Fin 2}
    (h : 2 ≤ ∑ s : Fin d, (idx s).val) : wStateShift d c idx = 0 := by
  rw [wStateShift_apply]; split_ifs <;> first | omega | rfl

/-- The `0`-slice of `wStateShift (d + 1) c` on mode `0` is `wStateShift d c`. -/
@[simp, grind =] theorem wStateShift_cons_zero {d : ℕ} (c : R) (idx : Fin d → Fin 2) :
    wStateShift (d + 1) c (Fin.cons (α := fun _ ↦ Fin 2) 0 idx) = wStateShift d c idx := by
  simp [wStateShift_apply, Fin.sum_univ_succ]

/-- The `1`-slice of `wStateShift (d + 1) c` on mode `0` is `1` at `idx = 0` and `0` otherwise. -/
@[simp, grind =] theorem wStateShift_cons_one {d : ℕ} (c : R) (idx : Fin d → Fin 2) :
    wStateShift (d + 1) c (Fin.cons (α := fun _ ↦ Fin 2) 1 idx) = if idx = 0 then 1 else 0 := by
  have hsum : (∑ s : Fin (d + 1), (Fin.cons (α := fun _ ↦ Fin 2) 1 idx s).val) =
      1 + ∑ s : Fin d, (idx s).val := by simp [Fin.sum_univ_succ]
  rw [wStateShift_apply, hsum]
  by_cases h0 : idx = 0
  · subst h0; simp
  · have hpos : ∑ s : Fin d, (idx s).val ≠ 0 := mt sum_val_eq_zero_iff.mp h0
    simp only [h0, ↓reduceIte]; split_ifs <;> first | omega | rfl

end WStateDefs

section WStateAlgebra

/-- The `1`-slice of `wStateShift (d + 1) c` on mode `0` is the all-zeros basis outer product. -/
theorem wStateShift_cons_one_eq_outerProd {R : Type*} [CommSemiring R] {d : ℕ} (c : R) :
    (fun idx : Fin d → Fin 2 ↦ wStateShift (d + 1) c (Fin.cons (α := fun _ ↦ Fin 2) 1 idx)) =
      outerProd (fun _ : Fin d ↦ (Pi.single 0 1 : Fin 2 → R)) := by
  ext idx; rw [wStateShift_cons_one, outerProd_single_one]
  change (if idx = 0 then (1 : R) else 0) =
    (Pi.single (0 : Fin d → Fin 2) (1 : R) : (Fin d → Fin 2) → R) idx
  simp [Pi.single_apply]

/-- `wStateShift d c` decomposes as `wState d + c • outerProd (fun _ ↦ Pi.single 0 1)`. -/
theorem wStateShift_eq_wState_add_smul_e0 {R : Type*} [CommSemiring R] (d : ℕ) (c : R) :
    wStateShift d c = wState d + c • outerProd (fun _ : Fin d ↦ (Pi.single 0 1 : Fin 2 → R)) := by
  ext idx; rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, outerProd_single_one]
  change wStateShift d c idx =
    wState d idx + c * (Pi.single (0 : Fin d → Fin 2) (1 : R) : (Fin d → Fin 2) → R) idx
  by_cases h0 : idx = 0
  · subst h0; simp
  · have hnz : ∑ s : Fin d, (idx s).val ≠ 0 := mt sum_val_eq_zero_iff.mp h0
    simp [wState_apply, wStateShift_apply, hnz, Pi.single_eq_of_ne h0]

/-- Subtracting `μ` times the all-zeros basis outer product shifts `wStateShift d c` to `c - μ`. -/
theorem wStateShift_sub_smul_e0 {R : Type*} [CommRing R] (d : ℕ) (c μ : R) :
    wStateShift d c - μ • outerProd (fun _ : Fin d ↦ (Pi.single 0 1 : Fin 2 → R)) =
      wStateShift d (c - μ) := by
  rw [wStateShift_eq_wState_add_smul_e0 d c, wStateShift_eq_wState_add_smul_e0 d (c - μ),
    add_sub_assoc, ← sub_smul]

end WStateAlgebra

/-! ### 2. Explicit CP decompositions and upper bounds -/

section UpperBounds
variable {R : Type*} [CommSemiring R]

/-- Expansion of `wState d` as the sum of the `d` Hamming-weight-`1` basis outer products. -/
theorem wState_eq_sum_outerProd (d : ℕ) :
    wState (R := R) d = ∑ t : Fin d, outerProd (fun k : Fin d ↦
      (Pi.single ((Pi.single t (1 : Fin 2) : Fin d → Fin 2) k) 1 : Fin 2 → R)) := by
  ext idx; simp only [Finset.sum_apply, outerProd_single_one]
  by_cases h1 : ∃ s : Fin d, idx = Pi.single s 1
  · obtain ⟨s, rfl⟩ := h1
    rw [wState_apply, wStateShift_single, Finset.sum_eq_single s
      (fun t _ hts ↦ Pi.single_eq_of_ne (fun heq ↦ hts (pi_single_one_injective heq).symm) 1)
      (fun h ↦ absurd (Finset.mem_univ s) h)]; simp
  · have hsum1 : ∑ s : Fin d, (idx s).val ≠ 1 := mt sum_val_eq_one_iff.mp h1
    have hzero : ∀ t : Fin d,
        (Pi.single (Pi.single t (1 : Fin 2) : Fin d → Fin 2) (1 : R) : (Fin d → Fin 2) → R) idx =
          0 := fun t ↦ Pi.single_eq_of_ne (fun heq ↦ h1 ⟨t, heq⟩) 1
    simp [wState_apply, wStateShift_apply, hsum1, hzero]

/-- `wState d` admits an explicit CP decomposition of length `d` over any commutative semiring. -/
theorem isCPDecomp_wState (d : ℕ) : IsCPDecomp (wState (R := R) d) d :=
  (isCPDecomp_def _ _).mpr ⟨fun _ ↦ 1, fun t k ↦
    Pi.single ((Pi.single t (1 : Fin 2) : Fin d → Fin 2) k) 1,
    by simpa only [one_smul] using wState_eq_sum_outerProd (R := R) d⟩

/-- `wStateShift d c` admits a CP decomposition of length `d + 1` over any commutative semiring. -/
theorem isCPDecomp_wStateShift (d : ℕ) (c : R) : IsCPDecomp (wStateShift d c) (d + 1) := by
  rw [wStateShift_eq_wState_add_smul_e0]
  exact (isCPDecomp_wState d).add ((isCPDecomp_outerProd _).smul c)

/-- For `0 < d`, `wStateShift d c` admits an optimal CP decomposition of length `d` for any `c`. -/
theorem isCPDecomp_wStateShift_of_pos {d : ℕ} (hd : 0 < d) (c : R) :
    IsCPDecomp (wStateShift d c) d := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  let v0 : Fin (d' + 1) → Fin 2 → R := fun k ↦
    if k = 0 then c • Pi.single 0 1 + Pi.single 1 1 else Pi.single 0 1
  let v : Fin (d' + 1) → Fin (d' + 1) → Fin 2 → R := Fin.cons v0 fun t k ↦
    Pi.single ((Pi.single t.succ (1 : Fin 2) : Fin (d' + 1) → Fin 2) k) 1
  refine (isCPDecomp_def _ _).mpr ⟨fun _ ↦ 1, v, ?_⟩
  have hv0 : outerProd v0 = c • outerProd (fun _ : Fin (d' + 1) ↦ (Pi.single 0 1 : Fin 2 → R)) +
      outerProd (fun k : Fin (d' + 1) ↦ (Pi.single
        ((Pi.single (0 : Fin (d' + 1)) (1 : Fin 2) : Fin (d' + 1) → Fin 2) k) 1 : Fin 2 → R)) := by
    have hupd : v0 = Function.update (fun _ : Fin (d' + 1) ↦ (Pi.single 0 1 : Fin 2 → R)) 0
        (c • Pi.single 0 1 + Pi.single 1 1) := by ext k a; by_cases hk : k = 0 <;> simp [v0, hk]
    rw [hupd, outerProd_update_add, outerProd_update_smul, Function.update_eq_self]
    congr 2; ext k a; by_cases hk : k = 0 <;> simp [hk]
  have hsum : ∑ t : Fin (d' + 1), (1 : R) • outerProd (v t) = outerProd v0 +
      ∑ t : Fin d', outerProd (fun k : Fin (d' + 1) ↦ (Pi.single
        ((Pi.single t.succ (1 : Fin 2) : Fin (d' + 1) → Fin 2) k) 1 : Fin 2 → R)) := by
    simp only [one_smul, Fin.sum_univ_succ, v, Fin.cons_zero, Fin.cons_succ]
  rw [hsum, hv0, wStateShift_eq_wState_add_smul_e0, wState_eq_sum_outerProd, Fin.sum_univ_succ]
  ac_rfl

/-- Upper bound `cpRank (wState d) ≤ d` over any commutative semiring. -/
theorem cpRank_wState_le (d : ℕ) : cpRank (wState (R := R) d) ≤ d :=
  cpRank_le_of_isCPDecomp (isCPDecomp_wState d)

/-- Upper bound `cpRank (wStateShift d c) ≤ d + 1` over any commutative semiring. -/
theorem cpRank_wStateShift_le (d : ℕ) (c : R) : cpRank (wStateShift d c) ≤ d + 1 :=
  cpRank_le_of_isCPDecomp (isCPDecomp_wStateShift d c)

/-- Sharp upper bound `cpRank (wStateShift d c) ≤ d` for positive order `0 < d`. -/
theorem cpRank_wStateShift_le_of_pos {d : ℕ} (hd : 0 < d) (c : R) :
    cpRank (wStateShift d c) ≤ d := cpRank_le_of_isCPDecomp (isCPDecomp_wStateShift_of_pos hd c)

/-- In order `d = 0`, any nonzero shift `c ≠ 0` gives `cpRank (wStateShift 0 c) = 1`. -/
theorem cpRank_wStateShift_zero_of_ne_zero {c : R} (hc : c ≠ 0) :
    cpRank (wStateShift 0 c) = 1 := by
  have hle : cpRank (wStateShift 0 c) ≤ 1 := cpRank_wStateShift_le 0 c
  have hpos : cpRank (wStateShift 0 c) ≠ 0 :=
    mt cpRank_eq_zero_iff.mp fun h ↦ hc (by simpa using congr_fun h Fin.elim0)
  omega

end UpperBounds

/-! ### 3. Substitution-method lower bound over arbitrary fields -/

section LowerBounds
variable {K : Type*} [Field K]

/-- **Substitution-method lower bound** for shifted `d`-qubit `W`-states: over any field `K`,
every decomposition `∑ k : Fin r, outerProd (x k) = wStateShift d c` satisfies `d ≤ r`. -/
theorem le_of_sum_outerProd_eq_wStateShift {d r : ℕ} {c : K} {x : Fin r → Fin d → Fin 2 → K}
    (h : ∑ k : Fin r, outerProd (x k) = wStateShift d c) : d ≤ r := by
  suffices ∀ (d : ℕ) {r : ℕ} (c : K) (x : Fin r → Fin d → Fin 2 → K),
      ∑ k : Fin r, outerProd (x k) = wStateShift d c → d ≤ r from this d c x h
  intro d; induction d with
  | zero => intro r _ _ _; exact Nat.zero_le r
  | succ d ih =>
    intro r c x hx
    have hslice : ∀ (b : Fin 2) (idx : Fin d → Fin 2),
        (∑ k : Fin r, x k 0 b * outerProd (fun s : Fin d ↦ x k s.succ) idx) =
          wStateShift (d + 1) c (Fin.cons (α := fun _ ↦ Fin 2) b idx) := fun b idx ↦ by
      rw [← hx, Finset.sum_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [outerProd_apply, outerProd_apply, Fin.prod_univ_succ]; rfl
    have hsum1 : (∑ k : Fin r, x k 0 1 * outerProd (fun s : Fin d ↦ x k s.succ) 0) = 1 := by
      simpa using hslice 1 0
    obtain ⟨k₀, -, hk₀_prod⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum1.symm ▸ one_ne_zero)
    have hk₀ : x k₀ 0 1 ≠ 0 := left_ne_zero_of_mul hk₀_prod
    cases r with
    | zero => exact k₀.elim0
    | succ r' =>
      cases d with
      | zero => exact Nat.succ_le_succ (Nat.zero_le r')
      | succ d' =>
        let μ : K := x k₀ 0 0 / x k₀ 0 1
        let tail : Fin r' → Fin (d' + 1) → Fin 2 → K := fun j s ↦ x (k₀.succAbove j) s.succ
        let coeff : Fin r' → K := fun j ↦ x (k₀.succAbove j) 0 0 - μ * x (k₀.succAbove j) 0 1
        let y : Fin r' → Fin (d' + 1) → Fin 2 → K := fun j ↦
          Function.update (tail j) 0 (coeff j • tail j 0)
        have hy : ∑ j : Fin r', outerProd (y j) = wStateShift (d' + 1) (c - μ) := by
          rw [← wStateShift_sub_smul_e0 (d' + 1) c μ, ← wStateShift_cons_one_eq_outerProd c]
          ext idx; rw [Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            ← wStateShift_cons_zero c idx, ← hslice 0 idx, ← hslice 1 idx, Finset.mul_sum,
            ← Finset.sum_sub_distrib, show (∑ k : Fin (r' + 1),
              (x k 0 0 * outerProd (fun s : Fin (d' + 1) ↦ x k s.succ) idx -
                μ * (x k 0 1 * outerProd (fun s : Fin (d' + 1) ↦ x k s.succ) idx))) =
              ∑ k : Fin (r' + 1), (x k 0 0 - μ * x k 0 1) *
                outerProd (fun s : Fin (d' + 1) ↦ x k s.succ) idx from
              Finset.sum_congr rfl fun k _ ↦ by ring,
            Fin.sum_univ_succAbove _ k₀,
            show x k₀ 0 0 - μ * x k₀ 0 1 = 0 by
              dsimp only [μ]; rw [div_mul_cancel₀ _ hk₀, sub_self],
            zero_mul, zero_add]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hupd : outerProd (y j) = coeff j • outerProd (tail j) := by
            dsimp only [y]; rw [outerProd_update_smul, Function.update_eq_self]
          rw [hupd, Pi.smul_apply, smul_eq_mul]
        exact Nat.succ_le_succ (ih (c - μ) y hy)

/-- Every CP decomposition of `wStateShift d c` over a field has length at least `d`. -/
theorem le_of_isCPDecomp_wStateShift {d r : ℕ} {c : K} (h : IsCPDecomp (wStateShift d c) r) :
    d ≤ r := by
  cases d with
  | zero => exact Nat.zero_le r
  | succ d' =>
    obtain ⟨u, hu⟩ := (isCPDecomp_iff_unweighted (Nat.succ_pos d')).mp h
    exact le_of_sum_outerProd_eq_wStateShift hu.symm

/-- Lower bound `d ≤ cpRank (wStateShift d c)` over any field. -/
theorem le_cpRank_wStateShift (d : ℕ) (c : K) : d ≤ cpRank (wStateShift d c) :=
  le_cpRank_iff.mpr fun _ hm ↦ le_of_isCPDecomp_wStateShift hm

/-- Extended lower bound `(d : ℕ∞) ≤ eCPRank (wStateShift d c)` over any field. -/
theorem le_eCPRank_wStateShift (d : ℕ) (c : K) : (d : ℕ∞) ≤ eCPRank (wStateShift d c) := by
  rw [← coe_cpRank_eq_eCPRank]; exact Nat.cast_le.mpr (le_cpRank_wStateShift d c)

/-- Exact CP rank of the standard `d`-qubit `W`-state over any field. -/
@[simp, grind =] theorem cpRank_wState (d : ℕ) : cpRank (wState (R := K) d) = d :=
  le_antisymm (cpRank_wState_le d) (by rw [wState_def]; exact le_cpRank_wStateShift d 0)

/-- Exact extended CP rank of the standard `d`-qubit `W`-state over any field. -/
@[simp, grind =] theorem eCPRank_wState (d : ℕ) : eCPRank (wState (R := K) d) = d := by
  rw [← coe_cpRank_eq_eCPRank, cpRank_wState]

/-- Exact CP rank of `wStateShift d c` for positive order `0 < d` over any field. -/
theorem cpRank_wStateShift_of_pos {d : ℕ} (hd : 0 < d) (c : K) : cpRank (wStateShift d c) = d :=
  le_antisymm (cpRank_wStateShift_le_of_pos hd c) (le_cpRank_wStateShift d c)

/-- Exact extended CP rank of `wStateShift d c` for positive order `0 < d` over any field. -/
theorem eCPRank_wStateShift_of_pos {d : ℕ} (hd : 0 < d) (c : K) : eCPRank (wStateShift d c) = d :=
  by rw [← coe_cpRank_eq_eCPRank, cpRank_wStateShift_of_pos hd c]

end LowerBounds

/-! ### 4. Multilinear contraction and mode-wise linear map rank monotonicity -/

section MultilinearContractionRank
variable {d : ℕ} {n m : Fin d → ℕ} {R : Type*} [CommSemiring R]

/-- All-mode multilinear contraction preserves CP decomposition length. -/
theorem IsCPDecomp.multilinearContract {r : ℕ} {A : ((k : Fin d) → Fin (n k)) → R}
    (hA : IsCPDecomp A r) (M : (k : Fin d) → Matrix (Fin (m k)) (Fin (n k)) R) :
    IsCPDecomp (Matrix.multilinearContract M A) r := by
  rcases (isCPDecomp_def A r).mp hA with ⟨c, u, rfl⟩
  refine (isCPDecomp_def _ r).mpr ⟨c, fun t k ↦ (M k) *ᵥ (u t k), ?_⟩
  rw [multilinearContract_sum]
  exact Finset.sum_congr rfl fun t _ ↦ by
    rw [multilinearContract_smul, multilinearContract_outerProd]

/-- All-mode multilinear contraction does not increase `Matrix.cpRank`. -/
theorem cpRank_multilinearContract_le (M : (k : Fin d) → Matrix (Fin (m k)) (Fin (n k)) R)
    (A : ((k : Fin d) → Fin (n k)) → R) : cpRank (multilinearContract M A) ≤ cpRank A :=
  cpRank_le_of_isCPDecomp ((isCPDecomp_cpRank A).multilinearContract M)

/-- All-mode multilinear contraction does not increase `Matrix.eCPRank`. -/
theorem eCPRank_multilinearContract_le (M : (k : Fin d) → Matrix (Fin (m k)) (Fin (n k)) R)
    (A : ((k : Fin d) → Fin (n k)) → R) : eCPRank (multilinearContract M A) ≤ eCPRank A := by
  rw [← coe_cpRank_eq_eCPRank, ← coe_cpRank_eq_eCPRank]
  exact Nat.cast_le.mpr (cpRank_multilinearContract_le M A)

section ModeLinearMap
variable (f : (k : Fin d) → (Fin (n k) → R) →ₗ[R] (Fin (m k) → R))
/-- All-mode contraction of `A` along mode-wise `R`-linear maps `f k`. -/
def modeLinearMapContract (A : ((k : Fin d) → Fin (n k)) → R) : ((k : Fin d) → Fin (m k)) → R :=
  multilinearContract (fun k ↦ Matrix.of fun i j ↦ f k (Pi.single j 1) i) A

/-- Definitional expansion of `Matrix.modeLinearMapContract`. -/
theorem modeLinearMapContract_def (A : ((k : Fin d) → Fin (n k)) → R) : modeLinearMapContract f A =
    multilinearContract (fun k ↦ Matrix.of fun i j ↦ f k (Pi.single j 1) i) A := rfl

/-- Coordinate evaluation of `Matrix.modeLinearMapContract`. -/
@[simp, grind =] theorem modeLinearMapContract_apply (A : ((k : Fin d) → Fin (n k)) → R)
    (ω : (k : Fin d) → Fin (m k)) : modeLinearMapContract f A ω =
      ∑ θ : (k : Fin d) → Fin (n k), (∏ k : Fin d, f k (Pi.single (θ k) 1) (ω k)) * A θ := by
  rw [modeLinearMapContract_def, multilinearContract_apply]; simp only [of_apply]

/-- `Matrix.modeLinearMapContract f` maps `0` to `0`. -/
@[simp, grind =] theorem modeLinearMapContract_zero : modeLinearMapContract f 0 = 0 :=
  multilinearContract_zero _

/-- `Matrix.modeLinearMapContract` is additive in the tensor argument. -/
theorem modeLinearMapContract_add (A₁ A₂ : ((k : Fin d) → Fin (n k)) → R) :
    modeLinearMapContract f (A₁ + A₂) = modeLinearMapContract f A₁ + modeLinearMapContract f A₂ :=
  multilinearContract_add _ A₁ A₂

/-- `Matrix.modeLinearMapContract` commutes with scalar multiplication. -/
theorem modeLinearMapContract_smul (c : R) (A : ((k : Fin d) → Fin (n k)) → R) :
    modeLinearMapContract f (c • A) = c • modeLinearMapContract f A :=
  multilinearContract_smul _ c A

/-- `Matrix.modeLinearMapContract` commutes with finite sums. -/
theorem modeLinearMapContract_sum {α : Type*} (s : Finset α)
    (A : α → ((k : Fin d) → Fin (n k)) → R) :
    modeLinearMapContract f (∑ a ∈ s, A a) = ∑ a ∈ s, modeLinearMapContract f (A a) :=
  multilinearContract_sum s _ A

/-- `Matrix.modeLinearMapContract f` sends `outerProd u` to `outerProd (fun k ↦ f k (u k))`. -/
@[simp, grind =] theorem modeLinearMapContract_outerProd (u : (k : Fin d) → Fin (n k) → R) :
    modeLinearMapContract f (outerProd u) = outerProd (fun k ↦ f k (u k)) := by
  rw [modeLinearMapContract_def, multilinearContract_outerProd]; congr 1; ext k i
  have hu : u k = ∑ j : Fin (n k), u k j • Pi.single j (1 : R) := by
    ext j₀; rw [Finset.sum_apply, Finset.sum_eq_single j₀
      (fun j _ hne ↦ by simp [Pi.single_eq_of_ne hne.symm])
      (fun h ↦ absurd (Finset.mem_univ j₀) h)]; simp
  conv_rhs => rw [hu, map_sum]
  simp only [mulVec, dotProduct, of_apply, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Mode-wise linear map contraction does not increase `Matrix.cpRank`. -/
theorem cpRank_modeLinearMapContract_le (A : ((k : Fin d) → Fin (n k)) → R) :
    cpRank (modeLinearMapContract f A) ≤ cpRank A := cpRank_multilinearContract_le _ A

/-- Mode-wise linear map contraction does not increase `Matrix.eCPRank`. -/
theorem eCPRank_modeLinearMapContract_le (A : ((k : Fin d) → Fin (n k)) → R) :
    eCPRank (modeLinearMapContract f A) ≤ eCPRank A := eCPRank_multilinearContract_le _ A
end ModeLinearMap

/-- Mode-wise linear map contraction preserves CP decomposition length. -/
theorem IsCPDecomp.modeLinearMapContract {r : ℕ} {A : ((k : Fin d) → Fin (n k)) → R}
    (hA : IsCPDecomp A r) (f : (k : Fin d) → (Fin (n k) → R) →ₗ[R] (Fin (m k) → R)) :
    IsCPDecomp (Matrix.modeLinearMapContract f A) r := hA.multilinearContract _
end MultilinearContractionRank

section WStateContractionBounds
variable {d : ℕ} {n : Fin d → ℕ} {K : Type*} [Field K]
/-- If `multilinearContract M A = wStateShift d c` over a field, then `d ≤ cpRank A`. -/
theorem le_cpRank_of_multilinearContract_eq_wStateShift {c : K}
    (M : (k : Fin d) → Matrix (Fin 2) (Fin (n k)) K) {A : ((k : Fin d) → Fin (n k)) → K}
    (h : multilinearContract M A = wStateShift d c) : d ≤ cpRank A :=
  calc d ≤ cpRank (wStateShift d c) := le_cpRank_wStateShift d c
    _ = cpRank (multilinearContract M A) := by rw [h]
    _ ≤ cpRank A := cpRank_multilinearContract_le M A

/-- If `modeLinearMapContract f A = wStateShift d c` over a field, then `d ≤ cpRank A`. -/
theorem le_cpRank_of_modeLinearMap_eq_wStateShift {c : K}
    (f : (k : Fin d) → (Fin (n k) → K) →ₗ[K] (Fin 2 → K)) {A : ((k : Fin d) → Fin (n k)) → K}
    (h : modeLinearMapContract f A = wStateShift d c) : d ≤ cpRank A :=
  le_cpRank_of_multilinearContract_eq_wStateShift _ h
end WStateContractionBounds

/-! ### 5. Concrete non-vacuity and sharpness witnesses -/

section Witnesses
/-- Concrete witness over `ℚ`: the `0`-qubit `W`-state has CP rank `0`. -/
theorem cpRank_wState_zero : cpRank (wState (R := ℚ) 0) = 0 := cpRank_wState 0

/-- Concrete witness over `ℚ`: the `1`-qubit `W`-state has CP rank `1`. -/
theorem cpRank_wState_one : cpRank (wState (R := ℚ) 1) = 1 := cpRank_wState 1

/-- Concrete witness over `ℚ`: the `2`-qubit `W`-state has CP rank `2`. -/
theorem cpRank_wState_two : cpRank (wState (R := ℚ) 2) = 2 := cpRank_wState 2

/-- Concrete witness over `ℝ`: the `3`-qubit `W`-state has CP rank `3`. -/
theorem cpRank_wState_three : cpRank (wState (R := ℝ) 3) = 3 := cpRank_wState 3

/-- Negative witness over `ℝ`: the `3`-qubit `W`-state admits no rank-`2` CP decomposition. -/
theorem not_isCPDecomp_wState_three_two : ¬ IsCPDecomp (wState (R := ℝ) 3) 2 := fun h ↦ by
  have hle := cpRank_le_of_isCPDecomp h; rw [cpRank_wState_three] at hle; omega

/-- Concrete `d = 0` shift witness over `ℚ`: `wStateShift 0 1` has CP rank `1` (`≠ 0`). -/
theorem cpRank_wStateShift_zero_one : cpRank (wStateShift (R := ℚ) 0 1) = 1 :=
  cpRank_wStateShift_zero_of_ne_zero one_ne_zero

/-- Concrete sharpness witness over `ℝ`: `wStateShift 1 1` (`![1, 1]`) has CP rank `1 = d`. -/
theorem cpRank_wStateShift_one_one : cpRank (wStateShift (R := ℝ) 1 1) = 1 :=
  cpRank_wStateShift_of_pos Nat.one_pos 1
end Witnesses

end Matrix
