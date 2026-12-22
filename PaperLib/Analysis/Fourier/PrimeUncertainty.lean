module

public import Mathlib.Analysis.Fourier.ZMod

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Chebotarev's Theorem on Roots of Unity and Tao's Prime-Order Uncertainty Principle

On a cyclic group $\mathbb{Z}/p\mathbb{Z}$ of prime order $p$, every square submatrix of the
$p \times p$ discrete Fourier matrix $(e^{\pm 2\pi i r c / p})_{r, c \in \mathbb{Z}/p\mathbb{Z}}$
is nonsingular. This algebraic rigidity—Chebotarev's theorem on roots of unity—yields Terence
Tao's sharp additive uncertainty principle for non-zero signals $f \colon \mathbb{Z}/p\mathbb{Z}
\to \mathbb{C}$,
$$p + 1 \le |\mathrm{supp}(f)| + |\mathrm{supp}(\mathcal{F} f)|,$$
substantially strengthening the multiplicative Donoho–Stark lower bound on prime-order cyclic
groups.

The proof of Chebotarev's theorem in this module is purely algebraic over $\mathbb{Z}[X]$ via the
Euler derivation $\theta(f) = X f'(X)$: for any injective index tuples $a, b \colon \mathrm{Fin}\,n
\to \{0, \dots, p - 1\}$, the determinant polynomial $P(X) = \det(X^{a_i b_j}) \in \mathbb{Z}[X]$
vanishes to order at least $d = \sum_{i=0}^{n-1} i$ at $X = 1$, and writing $P(X) = (X - 1)^d Q(X)$
gives
$$\left(\prod_{i=0}^{n-1} i!\right) Q(1) = \det V(a) \cdot \det V(b) \in \mathbb{Z}.$$
If $P(\zeta) = 0$ for a primitive $p$-th root of unity $\zeta$ in a characteristic-zero field, then
the $p$-th cyclotomic polynomial $\Phi_p$ divides $Q$ in $\mathbb{Z}[X]$, forcing $p = \Phi_p(1)
\mid Q(1) \mid \det V(a) \cdot \det V(b)$, which contradicts $0 < |a_j - a_i|, |b_j - b_i| < p$.

## Main declarations

* `IsPrimitiveRoot.det_pow_mul_ne_zero`: Chebotarev's theorem on roots of unity over any
  characteristic-zero field $K$.
* `ZMod.det_stdAddChar_submatrix_ne_zero`: nonsingularity of every square submatrix of the
  standard additive character matrix $(\mathrm{stdAddChar}(r_i c_j))$ for prime $p$.
* `ZMod.det_dft_submatrix_ne_zero`: nonsingularity of every square submatrix of the prime-order
  discrete Fourier matrix $(\mathrm{stdAddChar}(-(r_i c_j)))$.
* `ZMod.tao_uncertainty_prime`: Tao's prime-order uncertainty principle
  $p + 1 \le |\mathrm{supp}(f)| + |\mathrm{supp}(\mathcal{F} f)|$ for non-zero
  $f \colon \mathbb{Z}/p\mathbb{Z} \to \mathbb{C}$.
* `ZMod.ncard_support_add_ncard_support_dft_single_zero`,
  `ZMod.tao_uncertainty_prime_saturation_zmodFive`,
  `ZMod.tao_uncertainty_prime_strict_zmodFive`,
  `ZMod.tao_uncertainty_composite_counterexample_zmodFour`: saturation on Dirac impulses and
  $\mathbb{Z}/5\mathbb{Z}$, strictness on a two-point signal in $\mathbb{Z}/5\mathbb{Z}$, and a
  composite-order sharpness counterexample in $\mathbb{Z}/4\mathbb{Z}$.
-/

public section

open scoped Matrix Polynomial ZMod

section ChebotarevHelpers

open Polynomial

/-- The Euler derivation $\theta(f) = X f'(X)$ on univariate polynomials. -/
private noncomputable def eulerDeriv {R : Type*} [CommRing R] (f : R[X]) : R[X] :=
  X * f.derivative

private lemma eulerDeriv_smul {R S : Type*} [CommRing R] [CommRing S] [Module S R]
    [IsScalarTower S R R] (c : S) (f : R[X]) :
    eulerDeriv (c • f) = c • eulerDeriv f := by
  simp [eulerDeriv, mul_smul_comm]

private lemma eulerDeriv_C_mul {R : Type*} [CommRing R] (c : R) (f : R[X]) :
    eulerDeriv (C c * f) = C c * eulerDeriv f := by
  simp only [eulerDeriv, derivative_C_mul]
  ring

private lemma eulerDeriv_sum {R ι : Type*} [CommRing R] (s : Finset ι) (f : ι → R[X]) :
    eulerDeriv (∑ i ∈ s, f i) = ∑ i ∈ s, eulerDeriv (f i) := by
  simp [eulerDeriv, Finset.mul_sum]

private lemma eulerDeriv_mul {R : Type*} [CommRing R] (f g : R[X]) :
    eulerDeriv (f * g) = eulerDeriv f * g + f * eulerDeriv g := by
  simp only [eulerDeriv, derivative_mul]
  ring

private lemma eulerDeriv_prod {R ι : Type*} [CommRing R] [DecidableEq ι]
    (s : Finset ι) (f : ι → R[X]) :
    eulerDeriv (∏ i ∈ s, f i) = ∑ i ∈ s, eulerDeriv (f i) * ∏ j ∈ s.erase i, f j := by
  induction s using Finset.induction with
  | empty =>
    simp [eulerDeriv]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, eulerDeriv_mul, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hia : i ≠ a := fun h ↦ ha (h ▸ hi)
    have ha_erase : a ∉ s.erase i := fun h ↦ ha (Finset.mem_of_mem_erase h)
    rw [Finset.erase_insert_of_ne hia.symm, Finset.prod_insert ha_erase]
    ring

private lemma eulerDeriv_X_pow {R : Type*} [CommRing R] (a : ℕ) :
    eulerDeriv ((X : R[X]) ^ a) = C (a : R) * X ^ a := by
  cases a with
  | zero =>
    simp [eulerDeriv]
  | succ a =>
    simp only [eulerDeriv, derivative_X_pow, Nat.add_sub_cancel]
    ring

private lemma eulerDeriv_iterate_X_pow {R : Type*} [CommRing R] (a k : ℕ) :
    eulerDeriv^[k] ((X : R[X]) ^ a) = C ((a : R) ^ k) * X ^ a := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, eulerDeriv_C_mul, eulerDeriv_X_pow, ← mul_assoc,
      ← map_mul, pow_succ]

private lemma eval_one_eulerDeriv_iterate_X_pow {R : Type*} [CommRing R] (a k : ℕ) :
    (eulerDeriv^[k] ((X : R[X]) ^ a)).eval 1 = (a : R) ^ k := by
  simp [eulerDeriv_iterate_X_pow]

private lemma eulerDeriv_X_sub_one_pow_mul {R : Type*} [CommRing R] (k : ℕ) (g : R[X]) :
    eulerDeriv ((X - 1) ^ (k + 1) * g) =
      (X - 1) ^ k * (C ((k + 1 : ℕ) : R) * X * g + (X - 1) * eulerDeriv g) := by
  rw [eulerDeriv_mul]
  have hpow : eulerDeriv ((X - 1 : R[X]) ^ (k + 1)) =
      (X - 1) ^ k * (C ((k + 1 : ℕ) : R) * X) := by
    simp only [eulerDeriv, derivative_pow, derivative_sub, derivative_X, derivative_one, sub_zero,
      mul_one, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring
  rw [hpow]
  ring

private lemma eval_one_eulerDeriv_iterate_X_sub_one_pow_mul {R : Type*} [CommRing R]
    (k : ℕ) (g : R[X]) :
    (eulerDeriv^[k] ((X - 1) ^ k * g)).eval 1 = (k.factorial : R) * g.eval 1 := by
  induction k generalizing g with
  | zero =>
    simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, eulerDeriv_X_sub_one_pow_mul, ih]
    simp [Nat.factorial_succ]
    ring

private lemma X_sub_one_pow_dvd_of_eval_one_eulerDeriv_iterate_eq_zero {R : Type*}
    [CommRing R] [IsDomain R] [CharZero R] {f : R[X]} {k : ℕ}
    (hf : ∀ m < k, (eulerDeriv^[m] f).eval 1 = 0) :
    (X - 1) ^ k ∣ f := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    obtain ⟨g, rfl⟩ := ih fun m hm ↦ hf m (Nat.lt_succ_of_lt hm)
    have hk := hf k (Nat.lt_succ_self k)
    rw [eval_one_eulerDeriv_iterate_X_sub_one_pow_mul] at hk
    have hfac : (k.factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hg0 : g.eval 1 = 0 := (mul_eq_zero.mp hk).resolve_left hfac
    have hdvd : X - C (1 : R) ∣ g := dvd_iff_isRoot.mpr hg0
    rw [map_one] at hdvd
    obtain ⟨q, rfl⟩ := hdvd
    exact ⟨q, by ring⟩

private lemma eulerDeriv_det {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R[X]) :
    eulerDeriv M.det = ∑ i : Fin n, (M.updateRow i (fun j ↦ eulerDeriv (M i j))).det := by
  have hdet : ∀ A : Matrix (Fin n) (Fin n) R[X],
      A.det = ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin n, A i (σ i) := by
    intro A
    rw [← Matrix.det_transpose, Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [zsmul_eq_mul]
  rw [hdet M, eulerDeriv_sum]
  simp_rw [eulerDeriv_smul, eulerDeriv_prod, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hdet]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ M.updateRow i (fun j ↦ eulerDeriv (M i j)) k
    (σ k)) (Finset.mem_univ i)]
  simp only [Matrix.updateRow_self]
  congr 1
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  rw [Matrix.updateRow_ne (Finset.ne_of_mem_erase hk)]

private def wordCount {m n : ℕ} (w : Fin m → Fin n) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun t : Fin m ↦ w t = i).card

private lemma sum_wordCount {m n : ℕ} (w : Fin m → Fin n) :
    ∑ i : Fin n, wordCount w i = m := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin m)))
    (t := (Finset.univ : Finset (Fin n))) (f := w) (fun _ _ ↦ Finset.mem_univ _)
  simpa [wordCount] using h.symm

private lemma wordCount_cons {m n : ℕ} (i : Fin n) (w : Fin m → Fin n) :
    wordCount (Fin.cons i w) = Function.update (wordCount w) i (wordCount w i + 1) := by
  ext k
  simp only [wordCount, Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  by_cases h : k = i
  · subst h
    simp [add_comm]
  · simp [wordCount, Function.update_of_ne h, Ne.symm h]

private lemma wordCount_comp_perm {m n : ℕ} (σ : Equiv.Perm (Fin n)) (w : Fin m → Fin n)
    (i : Fin n) :
    wordCount (σ ∘ w) i = wordCount w (σ.symm i) := by
  simp [wordCount, ← Equiv.eq_symm_apply]

private noncomputable def diffRows {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R[X]) (c : Fin n → ℕ) : Matrix (Fin n) (Fin n) R[X] :=
  Matrix.of fun i j ↦ eulerDeriv^[c i] (M i j)

private lemma diffRows_update_succ {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R[X]) (c : Fin n → ℕ) (i : Fin n) :
    (diffRows M c).updateRow i (fun j ↦ eulerDeriv (diffRows M c i j)) =
      diffRows M (Function.update c i (c i + 1)) := by
  ext r j
  by_cases h : r = i
  · subst h
    simp [diffRows, Function.iterate_succ_apply']
  · simp [diffRows, Matrix.updateRow_ne h, Function.update_of_ne h]

private lemma eulerDeriv_iterate_det {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R[X]) (m : ℕ) :
    eulerDeriv^[m] M.det = ∑ w : Fin m → Fin n, (diffRows M (wordCount w)).det := by
  induction m with
  | zero =>
    rw [Function.iterate_zero_apply, Fintype.sum_unique]
    congr 1
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, eulerDeriv_sum]
    simp_rw [eulerDeriv_det, diffRows_update_succ]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (m + 1) ↦ Fin n) _ _ fun p ↦ ?_
    simp [wordCount_cons]

private lemma val_le_of_strictMono {n : ℕ} {f : Fin n → ℕ} (hf : StrictMono f) (i : Fin n) :
    (i : ℕ) ≤ f i := by
  obtain ⟨k, hk⟩ := i
  induction k with
  | zero =>
    exact Nat.zero_le _
  | succ k ih =>
    have hlt : (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin n) < ⟨k + 1, hk⟩ := Nat.lt_succ_self k
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hk)) (hf hlt))

private lemma sum_fin_val_le_of_injective {n : ℕ} {c : Fin n → ℕ} (hc : Function.Injective c) :
    ∑ i : Fin n, (i : ℕ) ≤ ∑ i : Fin n, c i := by
  let e : Equiv.Perm (Fin n) := Tuple.sort c
  have hstrict : StrictMono (c ∘ e) :=
    (Tuple.monotone_sort c).strictMono_of_injective (hc.comp e.injective)
  calc
    ∑ i : Fin n, (i : ℕ) ≤ ∑ i : Fin n, (c ∘ e) i :=
      Finset.sum_le_sum fun i _ ↦ val_le_of_strictMono hstrict i
    _ = ∑ i : Fin n, c i :=
      Fintype.sum_equiv e (c ∘ e) c fun _ ↦ rfl

private lemma exists_perm_of_sum_eq_sum_fin_val {n : ℕ} {c : Fin n → ℕ}
    (hc : Function.Injective c) (hsum : ∑ i : Fin n, c i = ∑ i : Fin n, (i : ℕ)) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, c i = (σ i : ℕ) := by
  let e : Equiv.Perm (Fin n) := Tuple.sort c
  have hstrict : StrictMono (c ∘ e) :=
    (Tuple.monotone_sort c).strictMono_of_injective (hc.comp e.injective)
  have hsum' : ∑ i : Fin n, (i : ℕ) = ∑ i : Fin n, (c ∘ e) i := by
    rw [← hsum]
    exact (Fintype.sum_equiv e (c ∘ e) c fun _ ↦ rfl).symm
  have hpoint : ∀ i ∈ (Finset.univ : Finset (Fin n)), (i : ℕ) = (c ∘ e) i :=
    (Finset.sum_eq_sum_iff_of_le fun i _ ↦ val_le_of_strictMono hstrict i).mp hsum'
  refine ⟨e.symm, fun i ↦ ?_⟩
  simpa using (hpoint (e.symm i) (Finset.mem_univ _)).symm

private lemma sigma_fin_cast_eq {n : ℕ} {f : Fin n → ℕ} {i : Fin n}
    (x : Σ k : Fin n, Fin (f k)) (hx : x.1 = i) :
    (⟨i, Fin.cast (congrArg f hx) x.2⟩ : Σ k : Fin n, Fin (f k)) = x := by
  rcases x with ⟨k, r⟩
  dsimp only at hx ⊢
  subst hx
  rfl

private lemma sigma_snd_val_eq_of_eq {n : ℕ} {f : Fin n → ℕ}
    {x y : Σ k : Fin n, Fin (f k)} (h : x = y) : (x.2 : ℕ) = (y.2 : ℕ) := by
  subst h
  rfl

private lemma card_perm_sigma_fst_eq {n : ℕ} (f : Fin n → ℕ) :
    Fintype.card {π : Equiv.Perm (Σ i : Fin n, Fin (f i)) // ∀ x, (π x).1 = x.1} =
      ∏ i : Fin n, (f i).factorial := by
  classical
  let ψ : (∀ i : Fin n, Equiv.Perm (Fin (f i))) →
      {π : Equiv.Perm (Σ i : Fin n, Fin (f i)) // ∀ x, (π x).1 = x.1} :=
    fun g ↦ ⟨Equiv.sigmaCongrRight g, fun _ ↦ rfl⟩
  have hbij : Function.Bijective ψ := by
    refine ⟨?_, ?_⟩
    · intro g₁ g₂ h
      funext i
      refine Equiv.ext fun j ↦ ?_
      have h' := congrArg (fun p ↦ p.val ⟨i, j⟩) h
      simpa [ψ] using h'
    · rintro ⟨π, hπ⟩
      have hπ_symm : ∀ x, (π.symm x).1 = x.1 := fun x ↦ by
        simpa using (hπ (π.symm x)).symm
      let g : ∀ i : Fin n, Equiv.Perm (Fin (f i)) := fun i ↦
        { toFun := fun j ↦ Fin.cast (congrArg f (hπ ⟨i, j⟩)) (π ⟨i, j⟩).2
          invFun := fun j ↦ Fin.cast (congrArg f (hπ_symm ⟨i, j⟩)) (π.symm ⟨i, j⟩).2
          left_inv := fun j ↦ by
            apply Fin.ext
            simp only [Fin.val_cast]
            rw [show (⟨i, Fin.cast (congrArg f (hπ ⟨i, j⟩)) (π ⟨i, j⟩).2⟩ :
              Σ k : Fin n, Fin (f k)) = π ⟨i, j⟩ from sigma_fin_cast_eq (π ⟨i, j⟩) (hπ ⟨i, j⟩)]
            exact sigma_snd_val_eq_of_eq (π.symm_apply_apply ⟨i, j⟩)
          right_inv := fun j ↦ by
            apply Fin.ext
            simp only [Fin.val_cast]
            rw [show (⟨i, Fin.cast (congrArg f (hπ_symm ⟨i, j⟩)) (π.symm ⟨i, j⟩).2⟩ :
              Σ k : Fin n, Fin (f k)) = π.symm ⟨i, j⟩ from
                sigma_fin_cast_eq (π.symm ⟨i, j⟩) (hπ_symm ⟨i, j⟩)]
            exact sigma_snd_val_eq_of_eq (π.apply_symm_apply ⟨i, j⟩) }
      refine ⟨g, Subtype.ext (Equiv.ext fun ⟨i, j⟩ ↦ ?_)⟩
      exact sigma_fin_cast_eq (π ⟨i, j⟩) (hπ ⟨i, j⟩)
  rw [← Fintype.card_of_bijective hbij, Fintype.card_pi]
  simp [Fintype.card_perm]

private lemma card_words_with_count_mul_prod_factorial {n : ℕ} (f : Fin n → ℕ) :
    (Finset.univ.filter fun w : Fin (∑ i : Fin n, f i) → Fin n ↦
        ∀ i, wordCount w i = f i).card * ∏ i : Fin n, (f i).factorial =
      (∑ i : Fin n, f i).factorial := by
  classical
  set d := ∑ i : Fin n, f i
  let e : Fin d ≃ Σ i : Fin n, Fin (f i) :=
    Fintype.equivOfCardEq (by simp [d])
  let w₀ : Fin d → Fin n := fun t ↦ (e t).1
  have hw₀ : ∀ i, wordCount w₀ i = f i := fun i ↦ by
    have heq : {t : Fin d // w₀ t = i} ≃ Fin (f i) :=
      { toFun := fun ⟨t, ht⟩ ↦ Fin.cast (congrArg f ht) (e t).2
        invFun := fun j ↦ ⟨e.symm ⟨i, j⟩, by simp [w₀]⟩
        left_inv := fun ⟨t, ht⟩ ↦ by
          apply Subtype.ext
          apply e.injective
          simpa using sigma_fin_cast_eq (e t) ht
        right_inv := fun j ↦ by
          apply Fin.ext
          simp only [Fin.val_cast]
          exact sigma_snd_val_eq_of_eq (e.apply_symm_apply ⟨i, j⟩) }
    simpa [wordCount, Fintype.card_subtype] using Fintype.card_congr heq
  let S : Finset (Fin d → Fin n) := Finset.univ.filter fun w ↦ ∀ i, wordCount w i = f i
  let Φ : Equiv.Perm (Fin d) → (Fin d → Fin n) := fun τ ↦ w₀ ∘ τ
  have hΦ_mem : ∀ τ ∈ (Finset.univ : Finset (Equiv.Perm (Fin d))), Φ τ ∈ S := fun τ _ ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i
    rw [← hw₀ i]
    simpa [wordCount, Φ] using
      Finset.card_bij (fun t _ ↦ τ t)
        (fun t ht ↦ by simpa using ht)
        (fun t₁ _ t₂ _ h ↦ τ.injective h)
        (fun t ht ↦ ⟨τ.symm t, by simpa using ht, by simp⟩)
  have hfiber : ∀ w ∈ S,
      (Finset.univ.filter fun τ : Equiv.Perm (Fin d) ↦ Φ τ = w).card =
        ∏ i : Fin n, (f i).factorial := fun w hw ↦ by
    have hwc : ∀ i, wordCount w i = f i := (Finset.mem_filter.mp hw).2
    let e_fib : ∀ i : Fin n, Fin (f i) ≃ {t : Fin d // w t = i} := fun i ↦
      Fintype.equivOfCardEq (by simpa [wordCount, Fintype.card_subtype] using (hwc i).symm)
    let τ_w : Equiv.Perm (Fin d) :=
      ((e.trans (Equiv.sigmaCongrRight e_fib)).trans (Equiv.sigmaFiberEquiv w)).symm
    have hτ_w : Φ τ_w = w := by
      funext t
      change (e (e.symm ((Equiv.sigmaCongrRight e_fib).symm
        ((Equiv.sigmaFiberEquiv w).symm t)))).1 = w t
      rw [Equiv.apply_symm_apply]
      rfl
    have heq_fib : {τ : Equiv.Perm (Fin d) // Φ τ = w} ≃
        {π : Equiv.Perm (Σ i : Fin n, Fin (f i)) // ∀ x, (π x).1 = x.1} :=
      { toFun := fun ⟨τ, hτ⟩ ↦
          ⟨(e.symm.trans (τ_w.symm.trans τ)).trans e, fun x ↦ by
            have hx := congrFun (hτ.trans hτ_w.symm) (τ_w.symm (e.symm x))
            simpa [Φ, w₀] using hx⟩
        invFun := fun ⟨π, hπ⟩ ↦
          ⟨τ_w.trans ((e.trans π).trans e.symm), by
            funext t
            have ht := hπ (e (τ_w t))
            have hw' := congrFun hτ_w t
            simpa [Φ, w₀, ← hw'] using ht⟩
        left_inv := fun ⟨τ, _⟩ ↦ by
          apply Subtype.ext
          exact Equiv.ext fun t ↦ by simp
        right_inv := fun ⟨π, _⟩ ↦ by
          apply Subtype.ext
          exact Equiv.ext fun x ↦ by simp }
    rw [← Fintype.card_subtype, Fintype.card_congr heq_fib, card_perm_sigma_fst_eq]
  have hsum := Finset.card_eq_sum_card_fiberwise hΦ_mem
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul] at hsum
  simpa [Fintype.card_perm, Fintype.card_fin] using hsum.symm

private lemma eval_one_diffRows_det {n : ℕ} (a b c : Fin n → ℕ) :
    ((diffRows (Matrix.of fun i j : Fin n ↦ (X : ℤ[X]) ^ (a i * b j)) c).det).eval 1 =
      (∏ i : Fin n, (a i : ℤ) ^ (c i)) *
        (Matrix.of fun i j : Fin n ↦ (b j : ℤ) ^ (c i)).det := by
  let M : Matrix (Fin n) (Fin n) ℤ[X] :=
    diffRows (Matrix.of fun i j : Fin n ↦ (X : ℤ[X]) ^ (a i * b j)) c
  have hmap : M.map (Polynomial.evalRingHom 1) =
      Matrix.diagonal (fun i : Fin n ↦ (a i : ℤ) ^ (c i)) *
        Matrix.of (fun i j : Fin n ↦ (b j : ℤ) ^ (c i)) := by
    ext i j
    simp [M, diffRows, eval_one_eulerDeriv_iterate_X_pow, Matrix.diagonal_mul, mul_pow]
  have heval : M.det.eval 1 = (M.map (Polynomial.evalRingHom 1)).det := by
    simpa using (RingHom.map_det (Polynomial.evalRingHom (1 : ℤ)) M)
  rw [heval, hmap, Matrix.det_mul, Matrix.det_diagonal]

private lemma det_pow_eq_zero_of_not_injective {n : ℕ} (b c : Fin n → ℕ)
    (hc : ¬ Function.Injective c) :
    (Matrix.of fun i j : Fin n ↦ (b j : ℤ) ^ (c i)).det = 0 := by
  simp only [Function.Injective, not_forall] at hc
  obtain ⟨i₁, i₂, heq, hne⟩ := hc
  exact Matrix.det_zero_of_row_eq hne (funext fun j ↦ by simp [heq])

private lemma card_perm_words_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (Finset.univ.filter fun w : Fin (∑ i : Fin n, (i : ℕ)) → Fin n ↦
        ∀ i, wordCount w i = (σ i : ℕ)).card =
      (Finset.univ.filter fun w : Fin (∑ i : Fin n, (i : ℕ)) → Fin n ↦
        ∀ i, wordCount w i = (i : ℕ)).card := by
  refine Finset.card_bij (fun w _ ↦ σ ∘ w) (fun w hw ↦ ?_) (fun w₁ _ w₂ _ h ↦ ?_) (fun w hw ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    intro i
    rw [wordCount_comp_perm, hw]
    simp
  · funext t
    exact σ.injective (congrFun h t)
  · refine ⟨σ.symm ∘ w, ?_, by funext t; simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    intro i
    rw [wordCount_comp_perm, hw]
    simp

private lemma eval_one_eulerDeriv_top_det {n : ℕ} (a b : Fin n → ℕ) :
    (eulerDeriv^[∑ i : Fin n, (i : ℕ)]
        (Matrix.of fun i j : Fin n ↦ (X : ℤ[X]) ^ (a i * b j)).det).eval 1 =
      ((Finset.univ.filter fun w : Fin (∑ i : Fin n, (i : ℕ)) → Fin n ↦
          ∀ i, wordCount w i = (i : ℕ)).card : ℤ) *
        (Matrix.vandermonde fun i : Fin n ↦ (a i : ℤ)).det *
        (Matrix.vandermonde fun j : Fin n ↦ (b j : ℤ)).det := by
  classical
  set d := ∑ i : Fin n, (i : ℕ)
  let S : Equiv.Perm (Fin n) → Finset (Fin d → Fin n) := fun σ ↦
    Finset.univ.filter fun w ↦ ∀ i, wordCount w i = (σ i : ℕ)
  rw [eulerDeriv_iterate_det, eval_finsetSum]
  simp_rw [eval_one_diffRows_det]
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Equiv.Perm (Fin n))) S := by
    intro σ₁ _ σ₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    apply hne
    ext i
    exact ((Finset.mem_filter.mp hw₁).2 i).symm.trans ((Finset.mem_filter.mp hw₂).2 i)
  have hsum_biUnion :
      ∑ w : Fin d → Fin n,
          (∏ i : Fin n, (a i : ℤ) ^ (wordCount w i)) *
            (Matrix.of fun i j : Fin n ↦ (b j : ℤ) ^ (wordCount w i)).det =
        ∑ w ∈ Finset.univ.biUnion S,
          (∏ i : Fin n, (a i : ℤ) ^ (wordCount w i)) *
            (Matrix.of fun i j : Fin n ↦ (b j : ℤ) ^ (wordCount w i)).det := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw ↦ ?_
    have hnotinj : ¬ Function.Injective (wordCount w) := fun hinj ↦ by
      obtain ⟨σ, hσ⟩ := exists_perm_of_sum_eq_sum_fin_val hinj (sum_wordCount w)
      exact hw (Finset.mem_biUnion.mpr ⟨σ, Finset.mem_univ _, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hσ⟩⟩)
    rw [det_pow_eq_zero_of_not_injective b _ hnotinj, mul_zero]
  rw [hsum_biUnion, Finset.sum_biUnion hdisj]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      ∑ w ∈ S σ,
          (∏ i : Fin n, (a i : ℤ) ^ (wordCount w i)) *
            (Matrix.of fun i j : Fin n ↦ (b j : ℤ) ^ (wordCount w i)).det =
        ((S 1).card : ℤ) *
          (((Equiv.Perm.sign σ : ℤ) * ∏ i : Fin n, (a i : ℤ) ^ (σ i : ℕ)) *
            (Matrix.vandermonde fun j : Fin n ↦ (b j : ℤ)).det) := fun σ ↦ by
    have hconst : ∀ w ∈ S σ,
        (∏ i : Fin n, (a i : ℤ) ^ (wordCount w i)) *
            (Matrix.of fun i j : Fin n ↦ (b j : ℤ) ^ (wordCount w i)).det =
          ((Equiv.Perm.sign σ : ℤ) * ∏ i : Fin n, (a i : ℤ) ^ (σ i : ℕ)) *
            (Matrix.vandermonde fun j : Fin n ↦ (b j : ℤ)).det := fun w hw ↦ by
      have hw' := (Finset.mem_filter.mp hw).2
      have hmat : (Matrix.of fun i j : Fin n ↦ (b j : ℤ) ^ (wordCount w i)) =
          ((Matrix.vandermonde fun j : Fin n ↦ (b j : ℤ))ᵀ).submatrix σ id := by
        ext i j
        simp [Matrix.vandermonde, hw' i]
      rw [hmat, Matrix.det_permute, Matrix.det_transpose]
      have hprod : ∏ i : Fin n, (a i : ℤ) ^ (wordCount w i) =
          ∏ i : Fin n, (a i : ℤ) ^ (σ i : ℕ) :=
        Finset.prod_congr rfl fun i _ ↦ by rw [hw' i]
      rw [hprod]
      simp only [Int.cast_id]
      ring
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_perm_words_eq σ, nsmul_eq_mul]
    rfl
  rw [Finset.sum_congr rfl fun σ _ ↦ hterm σ, ← Finset.mul_sum, ← Finset.sum_mul]
  have hvand : ∑ σ : Equiv.Perm (Fin n),
      (Equiv.Perm.sign σ : ℤ) * ∏ i : Fin n, (a i : ℤ) ^ (σ i : ℕ) =
      (Matrix.vandermonde fun i : Fin n ↦ (a i : ℤ)).det := by
    rw [← Matrix.det_transpose, Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [Matrix.vandermonde]
  rw [hvand, mul_assoc]
  rfl

private lemma det_pow_mul_poly_factor {n : ℕ} (a b : Fin n → ℕ) :
    ∃ Q : ℤ[X],
      (Matrix.of fun i j : Fin n ↦ (X : ℤ[X]) ^ (a i * b j)).det =
        (X - 1) ^ (∑ i : Fin n, (i : ℕ)) * Q ∧
      (∏ i : Fin n, ((i : ℕ).factorial : ℤ)) * Q.eval 1 =
        (Matrix.vandermonde fun i : Fin n ↦ (a i : ℤ)).det *
          (Matrix.vandermonde fun j : Fin n ↦ (b j : ℤ)).det := by
  classical
  set d := ∑ i : Fin n, (i : ℕ)
  let M : Matrix (Fin n) (Fin n) ℤ[X] := Matrix.of fun i j ↦ (X : ℤ[X]) ^ (a i * b j)
  have hvanish : ∀ m < d, (eulerDeriv^[m] M.det).eval 1 = 0 := fun m hm ↦ by
    rw [eulerDeriv_iterate_det, eval_finsetSum]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    rw [eval_one_diffRows_det]
    have hnotinj : ¬ Function.Injective (wordCount w) := fun hinj ↦ by
      have hle := sum_fin_val_le_of_injective hinj
      rw [sum_wordCount] at hle
      omega
    rw [det_pow_eq_zero_of_not_injective b _ hnotinj, mul_zero]
  obtain ⟨Q, hQ⟩ := X_sub_one_pow_dvd_of_eval_one_eulerDeriv_iterate_eq_zero hvanish
  refine ⟨Q, hQ, ?_⟩
  have hway1 : (eulerDeriv^[d] M.det).eval 1 = (d.factorial : ℤ) * Q.eval 1 := by
    rw [hQ, eval_one_eulerDeriv_iterate_X_sub_one_pow_mul]
  have hway2 := eval_one_eulerDeriv_top_det a b
  have hcount :
      (Finset.univ.filter fun w : Fin d → Fin n ↦ ∀ i, wordCount w i = (i : ℕ)).card *
        ∏ i : Fin n, (i : ℕ).factorial = d.factorial := by
    simpa [d] using card_words_with_count_mul_prod_factorial (fun i : Fin n ↦ (i : ℕ))
  have hcount_int :
      ((Finset.univ.filter fun w : Fin d → Fin n ↦ ∀ i, wordCount w i = (i : ℕ)).card : ℤ) *
        ∏ i : Fin n, ((i : ℕ).factorial : ℤ) = (d.factorial : ℤ) := by
    exact_mod_cast hcount
  have hmul : (d.factorial : ℤ) * ((∏ i : Fin n, ((i : ℕ).factorial : ℤ)) * Q.eval 1) =
      (d.factorial : ℤ) *
        ((Matrix.vandermonde fun i : Fin n ↦ (a i : ℤ)).det *
          (Matrix.vandermonde fun j : Fin n ↦ (b j : ℤ)).det) := by
    calc
      (d.factorial : ℤ) * ((∏ i : Fin n, ((i : ℕ).factorial : ℤ)) * Q.eval 1)
          = (∏ i : Fin n, ((i : ℕ).factorial : ℤ)) * ((d.factorial : ℤ) * Q.eval 1) := by ring
      _ = (∏ i : Fin n, ((i : ℕ).factorial : ℤ)) *
            (((Finset.univ.filter fun w : Fin d → Fin n ↦
                ∀ i, wordCount w i = (i : ℕ)).card : ℤ) *
              (Matrix.vandermonde fun i : Fin n ↦ (a i : ℤ)).det *
              (Matrix.vandermonde fun j : Fin n ↦ (b j : ℤ)).det) := by
            rw [← hway1]
            exact congrArg _ hway2
      _ = (((Finset.univ.filter fun w : Fin d → Fin n ↦
              ∀ i, wordCount w i = (i : ℕ)).card : ℤ) *
            ∏ i : Fin n, ((i : ℕ).factorial : ℤ)) *
            ((Matrix.vandermonde fun i : Fin n ↦ (a i : ℤ)).det *
              (Matrix.vandermonde fun j : Fin n ↦ (b j : ℤ)).det) := by ring
      _ = (d.factorial : ℤ) *
            ((Matrix.vandermonde fun i : Fin n ↦ (a i : ℤ)).det *
              (Matrix.vandermonde fun j : Fin n ↦ (b j : ℤ)).det) := by rw [hcount_int]
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)) hmul

private lemma not_prime_dvd_det_vandermonde_of_lt {p n : ℕ} [Fact (Nat.Prime p)]
    {a : Fin n → ℕ} (ha : Function.Injective a) (ha_lt : ∀ i, a i < p) :
    ¬ ((p : ℤ) ∣ (Matrix.vandermonde fun i : Fin n ↦ (a i : ℤ)).det) := by
  have hp_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  rw [Matrix.det_vandermonde, Prime.dvd_finsetProd_iff hp_prime]
  rintro ⟨i, _, hi⟩
  rw [Prime.dvd_finsetProd_iff hp_prime] at hi
  obtain ⟨j, hj, hdvd⟩ := hi
  have hij : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp hj)
  have hne : a j ≠ a i := fun h ↦ hij (ha h.symm)
  have hdvd_nat : p ∣ ((a j : ℤ) - (a i : ℤ)).natAbs := Int.ofNat_dvd_left.mp hdvd
  have hpos : 0 < ((a j : ℤ) - (a i : ℤ)).natAbs :=
    Int.natAbs_pos.mpr (sub_ne_zero.mpr (Nat.cast_injective.ne hne))
  have hlt : ((a j : ℤ) - (a i : ℤ)).natAbs < p := by
    have hi_lt := ha_lt i
    have hj_lt := ha_lt j
    omega
  exact not_le_of_gt hlt (Nat.le_of_dvd hpos hdvd_nat)

end ChebotarevHelpers

section Chebotarev

/-- **Chebotarev's theorem on roots of unity**: for any prime $p$, any primitive $p$-th root of
unity $\zeta$ in a characteristic-zero field $K$, and any injective tuples
$a, b \colon \mathrm{Fin}\,n \to \{0, \dots, p - 1\}$, the Vandermonde-type Fourier minor
$(\zeta^{a_i b_j})_{i, j}$ has non-zero determinant. -/
theorem IsPrimitiveRoot.det_pow_mul_ne_zero {K : Type*} [Field K] [CharZero K]
    {p n : ℕ} [Fact (Nat.Prime p)] {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    {a b : Fin n → ℕ} (ha : Function.Injective a) (hb : Function.Injective b)
    (ha_lt : ∀ i, a i < p) (hb_lt : ∀ j, b j < p) :
    (Matrix.of fun i j ↦ ζ ^ (a i * b j)).det ≠ 0 := by
  intro hdet
  obtain ⟨Q, hQ_eq, hQ_eval⟩ := det_pow_mul_poly_factor a b
  have haeval_P :
      Polynomial.aeval ζ (Matrix.of fun i j : Fin n ↦ (Polynomial.X : ℤ[X]) ^ (a i * b j)).det =
        0 := by
    have hmap :
        ((Matrix.of fun i j : Fin n ↦ (Polynomial.X : ℤ[X]) ^ (a i * b j)).map
          (Polynomial.aeval ζ)).det =
          (Matrix.of fun i j ↦ ζ ^ (a i * b j)).det := by
      congr 1
      ext i j
      simp
    rw [← hdet, ← hmap]
    exact RingHom.map_det (Polynomial.aeval (R := ℤ) ζ).toRingHom _
  rw [hQ_eq, map_mul, map_pow, map_sub, Polynomial.aeval_X, map_one] at haeval_P
  have hp : Nat.Prime p := Fact.out
  have hζ_ne_one : ζ ≠ 1 := hζ.ne_one hp.one_lt
  have hQ_zero : Polynomial.aeval ζ Q = 0 :=
    (mul_eq_zero.mp haeval_P).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hζ_ne_one))
  have hcyc_dvd : Polynomial.cyclotomic p ℤ ∣ Q := by
    rw [Polynomial.cyclotomic_eq_minpoly hζ hp.pos]
    exact minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hp.pos) hQ_zero
  have hp_dvd_Q : (p : ℤ) ∣ Q.eval 1 := by
    have hdvd := map_dvd (Polynomial.evalRingHom (1 : ℤ)) hcyc_dvd
    simpa [Polynomial.eval_one_cyclotomic_prime] using hdvd
  have hp_dvd_prod :
      (p : ℤ) ∣ (Matrix.vandermonde fun i : Fin n ↦ (a i : ℤ)).det *
        (Matrix.vandermonde fun j : Fin n ↦ (b j : ℤ)).det := by
    rw [← hQ_eval]
    exact dvd_mul_of_dvd_right hp_dvd_Q _
  have hp_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases hp_prime.dvd_or_dvd hp_dvd_prod with h | h
  · exact not_prime_dvd_det_vandermonde_of_lt ha ha_lt h
  · exact not_prime_dvd_det_vandermonde_of_lt hb hb_lt h

end Chebotarev

namespace ZMod

section PrimeSubmatrices

/-- Every square submatrix of the prime-order standard additive character matrix
$(\mathrm{stdAddChar}(r_i c_j))_{i, j}$ on $\mathbb{Z}/p\mathbb{Z}$ is nonsingular. -/
theorem det_stdAddChar_submatrix_ne_zero {p n : ℕ} [Fact (Nat.Prime p)]
    {r c : Fin n → ZMod p} (hr : Function.Injective r) (hc : Function.Injective c) :
    (Matrix.of fun i j ↦ ZMod.stdAddChar (r i * c j)).det ≠ 0 := by
  have hp : Nat.Prime p := Fact.out
  have hζ : IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod p)) p := by
    have h1 : ZMod.stdAddChar (1 : ZMod p) = Complex.exp (2 * Real.pi * Complex.I / p) := by
      simpa using ZMod.stdAddChar_coe (N := p) 1
    rw [h1]
    exact Complex.isPrimitiveRoot_exp p hp.ne_zero
  have hval_r : Function.Injective (fun i ↦ (r i).val) :=
    fun i j h ↦ hr ((ZMod.val_injective p) h)
  have hval_c : Function.Injective (fun j ↦ (c j).val) :=
    fun i j h ↦ hc ((ZMod.val_injective p) h)
  have hmat :
      (Matrix.of fun i j ↦ ZMod.stdAddChar (r i * c j)) =
        Matrix.of fun i j ↦ (ZMod.stdAddChar (1 : ZMod p)) ^ ((r i).val * (c j).val) := by
    ext i j
    rw [Matrix.of_apply, Matrix.of_apply, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one,
      Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [hmat]
  exact hζ.det_pow_mul_ne_zero hval_r hval_c (fun i ↦ ZMod.val_lt (r i))
    (fun j ↦ ZMod.val_lt (c j))

/-- Every square submatrix of the prime-order discrete Fourier matrix
$(\mathrm{stdAddChar}(-(r_i c_j)))_{i, j}$ on $\mathbb{Z}/p\mathbb{Z}$ is nonsingular. -/
theorem det_dft_submatrix_ne_zero {p n : ℕ} [Fact (Nat.Prime p)]
    {r c : Fin n → ZMod p} (hr : Function.Injective r) (hc : Function.Injective c) :
    (Matrix.of fun i j ↦ ZMod.stdAddChar (-(r i * c j))).det ≠ 0 := by
  have hmat :
      (Matrix.of fun i j ↦ ZMod.stdAddChar (-(r i * c j))) =
        Matrix.of fun i j ↦ ZMod.stdAddChar ((-r i) * c j) := by
    ext i j
    simp [neg_mul]
  rw [hmat]
  exact det_stdAddChar_submatrix_ne_zero (neg_injective.comp hr) hc

/-- **Tao's prime-order uncertainty principle**: for every prime $p$ and every non-zero function
$f \colon \mathbb{Z}/p\mathbb{Z} \to \mathbb{C}$, the spatial and frequency support sizes satisfy
$p + 1 \le |\mathrm{supp}(f)| + |\mathrm{supp}(\mathcal{F} f)|$. -/
theorem tao_uncertainty_prime {p : ℕ} [Fact (Nat.Prime p)]
    {f : ZMod p → ℂ} (hf : f ≠ 0) :
    p + 1 ≤ (Function.support f).ncard + (Function.support (𝓕 f)).ncard := by
  classical
  by_contra hlt
  push Not at hlt
  let A : Finset (ZMod p) := (Function.support f).toFinset
  let B : Finset (ZMod p) := (Function.support (𝓕 f)).toFinset
  let Bc : Finset (ZMod p) := Bᶜ
  have hA : A.card = (Function.support f).ncard := by
    rw [Set.ncard_eq_toFinset_card']
  have hB : B.card = (Function.support (𝓕 f)).ncard := by
    rw [Set.ncard_eq_toFinset_card']
  have hAB : A.card + B.card ≤ p := by omega
  have hle : A.card ≤ Bc.card := by
    have hcompl : Bc.card = p - B.card := by
      rw [Finset.card_compl, ZMod.card]
    omega
  let n : ℕ := A.card
  let eA : Fin n ≃ A := A.equivFin.symm
  let c : Fin n → ZMod p := fun j ↦ (eA j : ZMod p)
  have hc : Function.Injective c := Subtype.coe_injective.comp eA.injective
  let eB : Fin Bc.card ≃ Bc := Bc.equivFin.symm
  let r : Fin n → ZMod p := fun i ↦ (eB (Fin.castLE hle i) : ZMod p)
  have hr : Function.Injective r :=
    Subtype.coe_injective.comp (eB.injective.comp (Fin.castLE_injective hle))
  let M : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ ZMod.stdAddChar (-(r i * c j))
  let v : Fin n → ℂ := fun j ↦ f (c j)
  have hMv : M.mulVec v = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, M, v, Matrix.of_apply]
    have hsumA :
        ∑ j : Fin n, ZMod.stdAddChar (-(r i * c j)) * f (c j) =
          ∑ a ∈ A, ZMod.stdAddChar (-(a * r i)) * f a := by
      rw [← Finset.sum_coe_sort A]
      refine Fintype.sum_equiv eA _ _ fun j ↦ ?_
      simp only [c]
      rw [mul_comm (r i)]
    have hsum_all :
        ∑ a ∈ A, ZMod.stdAddChar (-(a * r i)) * f a =
          ∑ a : ZMod p, ZMod.stdAddChar (-(a * r i)) * f a := by
      refine Finset.sum_subset (Finset.subset_univ A) fun a _ ha ↦ ?_
      have hfa : f a = 0 := by
        simpa [A, Function.mem_support] using ha
      simp [hfa]
    have hr_zero : 𝓕 f (r i) = 0 := by
      have hmem : r i ∈ Bc := (eB (Fin.castLE hle i)).property
      simpa [Bc, B, Finset.mem_compl, Function.mem_support] using hmem
    rw [hsumA, hsum_all]
    simpa [ZMod.dft_apply, smul_eq_mul] using hr_zero
  have hdet : M.det ≠ 0 := det_dft_submatrix_ne_zero hr hc
  have hv0 : v = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hMv
  apply hf
  funext x
  by_cases hx : f x = 0
  · exact hx
  · have hxA : x ∈ A := by
      simpa [A, Function.mem_support] using hx
    have hval := congrFun hv0 (eA.symm ⟨x, hxA⟩)
    simpa [v, c] using hval

end PrimeSubmatrices

section Witnesses

/-- For every non-zero modulus $N$, the unit impulse $\delta_0 = \mathrm{Pi.single}\,0\,1$ on
$\mathbb{Z}/N\mathbb{Z}$ satisfies $|\mathrm{supp}(\delta_0)| +
|\mathrm{supp}(\mathcal{F} \delta_0)| = N + 1$, saturating Tao's uncertainty bound when $N$ is
prime. -/
theorem ncard_support_add_ncard_support_dft_single_zero {N : ℕ} [NeZero N] :
    (Function.support (Pi.single (0 : ZMod N) (1 : ℂ))).ncard +
      (Function.support (𝓕 (Pi.single (0 : ZMod N) (1 : ℂ)))).ncard = N + 1 := by
  have hsupp : Function.support (Pi.single (0 : ZMod N) (1 : ℂ)) = {0} := by
    ext x
    by_cases hx : x = 0
    · simp [hx]
    · simp [hx]
  have hdft : ∀ k : ZMod N, 𝓕 (Pi.single (0 : ZMod N) (1 : ℂ)) k = 1 := fun k ↦ by
    rw [ZMod.dft_apply, Finset.sum_eq_single (0 : ZMod N)]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · intro h0
      exact absurd (Finset.mem_univ 0) h0
  have hsupp_dft : Function.support (𝓕 (Pi.single (0 : ZMod N) (1 : ℂ))) = Set.univ := by
    ext k
    simp [Function.mem_support, hdft k]
  rw [hsupp, hsupp_dft, Set.ncard_singleton, Set.ncard_univ, Nat.card_eq_fintype_card, ZMod.card,
    add_comm]

/-- Saturation witness on $\mathbb{Z}/5\mathbb{Z}$: the unit impulse $\delta_0$ is non-zero and
achieves equality $|\mathrm{supp}(\delta_0)| + |\mathrm{supp}(\mathcal{F} \delta_0)| = 1 + 5 =
5 + 1$. -/
theorem tao_uncertainty_prime_saturation_zmodFive :
    (Pi.single 0 1 : ZMod 5 → ℂ) ≠ 0 ∧
      (Function.support (Pi.single 0 1 : ZMod 5 → ℂ)).ncard +
        (Function.support (𝓕 (Pi.single 0 1 : ZMod 5 → ℂ))).ncard = 5 + 1 := by
  refine ⟨?_, ncard_support_add_ncard_support_dft_single_zero⟩
  intro h0
  have h := congrFun h0 0
  simp at h

/-- Strictness witness on $\mathbb{Z}/5\mathbb{Z}$: the two-point signal $\delta_0 + \delta_1$ is
non-zero with $|\mathrm{supp}(f)| = 2$ and $|\mathrm{supp}(\mathcal{F} f)| = 5$, so
$|\mathrm{supp}(f)| + |\mathrm{supp}(\mathcal{F} f)| = 7 > 5 + 1$. -/
theorem tao_uncertainty_prime_strict_zmodFive :
    (Pi.single 0 1 + Pi.single 1 1 : ZMod 5 → ℂ) ≠ 0 ∧
      (Function.support (Pi.single 0 1 + Pi.single 1 1 : ZMod 5 → ℂ)).ncard = 2 ∧
      (Function.support (𝓕 (Pi.single 0 1 + Pi.single 1 1 : ZMod 5 → ℂ))).ncard = 5 ∧
      5 + 1 < (Function.support (Pi.single 0 1 + Pi.single 1 1 : ZMod 5 → ℂ)).ncard +
        (Function.support (𝓕 (Pi.single 0 1 + Pi.single 1 1 : ZMod 5 → ℂ))).ncard := by
  let f : ZMod 5 → ℂ := Pi.single 0 1 + Pi.single 1 1
  have h01 : (0 : ZMod 5) ≠ 1 := by decide
  have hne : f ≠ 0 := by
    intro h0
    have h := congrFun h0 0
    simp [f, Pi.single_eq_of_ne h01] at h
  have hsupp : Function.support f = {0, 1} := by
    ext x
    by_cases hx0 : x = 0
    · simp [f, hx0, Pi.single_eq_of_ne h01]
    · by_cases hx1 : x = 1
      · simp [f, hx1, Pi.single_eq_of_ne h01.symm]
      · simp [f, hx0, hx1]
  have hcard : (Function.support f).ncard = 2 := by
    rw [hsupp, Set.ncard_pair h01]
  have hdft_ne : ∀ k : ZMod 5, 𝓕 f k ≠ 0 := fun k ↦ by
    have hval : 𝓕 f k = 1 + ZMod.stdAddChar (-k) := by
      rw [show f = Pi.single 0 1 + Pi.single 1 1 from rfl, map_add, Pi.add_apply,
        ZMod.dft_apply, ZMod.dft_apply, Finset.sum_eq_single (0 : ZMod 5),
        Finset.sum_eq_single (1 : ZMod 5)]
      · simp
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · intro h1
        exact absurd (Finset.mem_univ 1) h1
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · intro h0
        exact absurd (Finset.mem_univ 0) h0
    rw [hval]
    intro hzero
    have hneg : ZMod.stdAddChar (-k) = -1 :=
      eq_neg_iff_add_eq_zero.mpr (by rw [add_comm]; exact hzero)
    have hpow : (ZMod.stdAddChar (-k)) ^ 5 = 1 := by
      rw [← AddChar.map_nsmul_eq_pow]
      have h5 : 5 • (-k : ZMod 5) = 0 := by
        rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
      rw [h5, AddChar.map_zero_eq_one]
    rw [hneg] at hpow
    norm_num at hpow
  have hcard_dft : (Function.support (𝓕 f)).ncard = 5 := by
    have hsupp_dft : Function.support (𝓕 f) = Set.univ :=
      Set.eq_univ_iff_forall.mpr hdft_ne
    rw [hsupp_dft, Set.ncard_univ, Nat.card_eq_fintype_card, ZMod.card]
  refine ⟨hne, hcard, hcard_dft, ?_⟩
  change 5 + 1 < (Function.support f).ncard + (Function.support (𝓕 f)).ncard
  omega

/-- Composite-order sharpness counterexample on $\mathbb{Z}/4\mathbb{Z}$: the even-index indicator
$f = \mathbf{1}_{\{0, 2\}}$ is non-zero with $|\mathrm{supp}(f)| = 2$ and
$|\mathrm{supp}(\mathcal{F} f)| = 2$, violating the prime-order bound since
$2 + 2 = 4 < 4 + 1 = 5$. -/
theorem tao_uncertainty_composite_counterexample_zmodFour :
    (fun j : ZMod 4 ↦ if j = 0 ∨ j = 2 then (1 : ℂ) else 0) ≠ 0 ∧
      (Function.support (fun j : ZMod 4 ↦ if j = 0 ∨ j = 2 then (1 : ℂ) else 0)).ncard = 2 ∧
      (Function.support (𝓕 (fun j : ZMod 4 ↦ if j = 0 ∨ j = 2 then (1 : ℂ) else 0))).ncard = 2 ∧
      (Function.support (fun j : ZMod 4 ↦ if j = 0 ∨ j = 2 then (1 : ℂ) else 0)).ncard +
        (Function.support
          (𝓕 (fun j : ZMod 4 ↦ if j = 0 ∨ j = 2 then (1 : ℂ) else 0))).ncard < 4 + 1 := by
  let f : ZMod 4 → ℂ := fun j ↦ if j = 0 ∨ j = 2 then 1 else 0
  have h02 : (0 : ZMod 4) ≠ 2 := by decide
  have hne : f ≠ 0 := by
    intro h0
    have h := congrFun h0 0
    simp [f] at h
  have hsupp : Function.support f = {0, 2} := by
    ext j
    by_cases hj : j = 0 ∨ j = 2
    · simp [f, hj]
    · simp [f, hj]
  have hcard : (Function.support f).ncard = 2 := by
    rw [hsupp, Set.ncard_pair h02]
  have hchar2 : ZMod.stdAddChar (2 : ZMod 4) = -1 := by
    have hsq : (ZMod.stdAddChar (2 : ZMod 4)) ^ 2 = 1 := by
      rw [← AddChar.map_nsmul_eq_pow]
      have h22 : 2 • (2 : ZMod 4) = 0 := by decide
      rw [h22, AddChar.map_zero_eq_one]
    have hne1 : ZMod.stdAddChar (2 : ZMod 4) ≠ 1 := by
      intro h1
      rw [← (ZMod.stdAddChar (N := 4)).map_zero_eq_one] at h1
      exact h02.symm (ZMod.injective_stdAddChar h1)
    exact (sq_eq_one_iff.mp hsq).resolve_left hne1
  have hdft_formula : ∀ k : ZMod 4, 𝓕 f k = 1 + ZMod.stdAddChar (-(2 * k)) := fun k ↦ by
    have huniv : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
    have h01 : (0 : ZMod 4) ≠ 1 := by decide
    have h03 : (0 : ZMod 4) ≠ 3 := by decide
    have h12 : (1 : ZMod 4) ≠ 2 := by decide
    have h13 : (1 : ZMod 4) ≠ 3 := by decide
    have h23 : (2 : ZMod 4) ≠ 3 := by decide
    rw [ZMod.dft_apply, huniv,
      Finset.sum_insert (by simp [h01, h02, h03]),
      Finset.sum_insert (by simp [h12, h13]),
      Finset.sum_insert (by simp [h23]),
      Finset.sum_singleton]
    simp [f, h01.symm, h12, h03.symm, h23.symm]
  have hsupp_dft : Function.support (𝓕 f) = {0, 2} := by
    ext k
    simp only [Function.mem_support, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases k
    · change 𝓕 f 0 ≠ 0 ↔ (0 : ZMod 4) = 0 ∨ (0 : ZMod 4) = 2
      rw [hdft_formula]
      simp
    · change 𝓕 f 1 ≠ 0 ↔ (1 : ZMod 4) = 0 ∨ (1 : ZMod 4) = 2
      have hval : -(2 * (1 : ZMod 4)) = 2 := by decide
      have hne1 : ¬ ((1 : ZMod 4) = 0 ∨ (1 : ZMod 4) = 2) := by decide
      rw [hdft_formula, hval, hchar2]
      simp [hne1]
    · change 𝓕 f 2 ≠ 0 ↔ (2 : ZMod 4) = 0 ∨ (2 : ZMod 4) = 2
      have hval : -(2 * (2 : ZMod 4)) = 0 := by decide
      rw [hdft_formula, hval, AddChar.map_zero_eq_one]
      norm_num
    · change 𝓕 f 3 ≠ 0 ↔ (3 : ZMod 4) = 0 ∨ (3 : ZMod 4) = 2
      have hval : -(2 * (3 : ZMod 4)) = 2 := by decide
      have hne3 : ¬ ((3 : ZMod 4) = 0 ∨ (3 : ZMod 4) = 2) := by decide
      rw [hdft_formula, hval, hchar2]
      simp [hne3]
  have hcard_dft : (Function.support (𝓕 f)).ncard = 2 := by
    rw [hsupp_dft, Set.ncard_pair h02]
  refine ⟨hne, hcard, hcard_dft, ?_⟩
  change (Function.support f).ncard + (Function.support (𝓕 f)).ncard < 4 + 1
  omega

end Witnesses

end ZMod
