module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Discrete Loomis–Whitney and Multilinear Kakeya Inequalities

Under standard Lean axioms, discrete Loomis–Whitney inequality in arbitrary dimension $d \ge 2$
and Guth's
scale-induction proof of the $\varepsilon$-loss multilinear Kakeya inequality for $\nu$-transversal
families of tubes in $\mathbb{R}^d$ (Guth, *Math. Proc. Camb. Phil. Soc.* 159 (2015), 459–469).

## Main declarations

* `MeasureTheory.hitsUnitCube`: $\ell^\infty$ tube-cube incidence predicate at radius $r$, with
  non-vacuity witnesses `MeasureTheory.exists_hitsUnitCube_fin2` and
  `MeasureTheory.exists_not_hitsUnitCube_fin2`.
* `MeasureTheory.discrete_loomis_whitney`: $d$-dimensional discrete Loomis–Whitney inequality.
* `MeasureTheory.multilinearKakeya_axis_aligned`: scale-induction multilinear Kakeya inequality
  for nearly axis-aligned tube families.
* `MeasureTheory.multilinearKakeya_transversal`: general $\nu$-transversal multilinear Kakeya
  inequality in $\mathbb{R}^d$ ($d \ge 2$).
-/

@[expose] public section

namespace MeasureTheory

open Finset

/-! ### Generalized Finite Hölder and Discrete Loomis–Whitney -/

section LoomisWhitney

/-- Power of a finite product of nonnegative reals equals the product of the powers. -/
private lemma prod_rpow_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ) (r : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Generalized $n$-fold discrete Hölder inequality with equal exponent $n$:
$\sum_{x \in s} \prod_{j : \mathrm{Fin}\,n} f_j(x)^{1 / n} \le
\prod_{j : \mathrm{Fin}\,n} \bigl(\sum_{x \in s} f_j(x)\bigr)^{1 / n}$ for $n \ge 1$ and
nonnegative functions. -/
theorem sum_prod_rpow_inv_le {α : Type*} (s : Finset α) :
    ∀ {n : ℕ}, 1 ≤ n → ∀ (f : Fin n → α → ℝ),
      (∀ j, ∀ x ∈ s, 0 ≤ f j x) →
      ∑ x ∈ s, ∏ j : Fin n, (f j x) ^ ((1 : ℝ) / (n : ℝ)) ≤
        ∏ j : Fin n, (∑ x ∈ s, f j x) ^ ((1 : ℝ) / (n : ℝ))
  | 0, hn, _, _ => absurd hn (by omega)
  | 1, _, f, _ => by simp
  | n + 2, _, f, hf => by
    have hn1 : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
    have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have hn2_pos : (0 : ℝ) < (n + 2 : ℕ) := by positivity
    let p : ℝ := ((n + 2 : ℕ) : ℝ)
    let q : ℝ := ((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)
    have hpq : p.HolderConjugate q := Real.holderConjugate_iff.mpr
      ⟨by dsimp [p]; push_cast; linarith,
       by dsimp [p, q]; push_cast; field_simp; ring⟩
    let g₁ : α → ℝ := fun x ↦ (f (Fin.last (n + 1)) x) ^ (1 / p)
    let g₂ : α → ℝ := fun x ↦ ∏ j : Fin (n + 1), (f j.castSucc x) ^ (1 / p)
    have hg₁ : ∀ x ∈ s, 0 ≤ g₁ x := fun x hx ↦
      Real.rpow_nonneg (hf (Fin.last (n + 1)) x hx) _
    have hg₂ : ∀ x ∈ s, 0 ≤ g₂ x := fun x hx ↦
      Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (hf j.castSucc x hx) _
    have hsplit : ∑ x ∈ s, ∏ j : Fin (n + 2), (f j x) ^ ((1 : ℝ) / ((n + 2 : ℕ) : ℝ)) =
        ∑ x ∈ s, g₁ x * g₂ x := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Fin.prod_univ_castSucc, mul_comm]
    have hhold := Real.inner_le_Lp_mul_Lq_of_nonneg s hpq hg₁ hg₂
    have h1 : (∑ x ∈ s, g₁ x ^ p) ^ (1 / p) =
        (∑ x ∈ s, f (Fin.last (n + 1)) x) ^ (1 / p) := by
      congr 1
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      dsimp [g₁]
      rw [← Real.rpow_mul (hf (Fin.last (n + 1)) x hx),
        one_div_mul_cancel (by dsimp [p]; positivity), Real.rpow_one]
    have h2 : ∑ x ∈ s, g₂ x ^ q =
        ∑ x ∈ s, ∏ j : Fin (n + 1), (f j.castSucc x) ^ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      dsimp [g₂]
      rw [prod_rpow_eq _ _ _ fun j _ ↦ Real.rpow_nonneg (hf j.castSucc x hx) _]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← Real.rpow_mul (hf j.castSucc x hx)]
      congr 1; dsimp [p, q]; push_cast; field_simp
    have hih := sum_prod_rpow_inv_le s hn1 (fun j x ↦ f j.castSucc x)
      (fun j x hx ↦ hf j.castSucc x hx)
    have h2' : (∑ x ∈ s, g₂ x ^ q) ^ (1 / q) ≤
        ∏ j : Fin (n + 1), (∑ x ∈ s, f j.castSucc x) ^ (1 / p) := by
      rw [h2]
      calc (∑ x ∈ s, ∏ j : Fin (n + 1), (f j.castSucc x) ^ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ))) ^ (1 / q)
          ≤ (∏ j : Fin (n + 1), (∑ x ∈ s, f j.castSucc x) ^ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ))) ^
              (1 / q) :=
            Real.rpow_le_rpow
              (Finset.sum_nonneg fun x hx ↦ Finset.prod_nonneg fun j _ ↦
                Real.rpow_nonneg (hf j.castSucc x hx) _)
              hih (by dsimp [q]; positivity)
        _ = ∏ j : Fin (n + 1), (∑ x ∈ s, f j.castSucc x) ^ (1 / p) := by
            rw [prod_rpow_eq _ _ _ fun j _ ↦
              Real.rpow_nonneg (Finset.sum_nonneg fun x hx ↦ hf j.castSucc x hx) _]
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            rw [← Real.rpow_mul (Finset.sum_nonneg fun x hx ↦ hf j.castSucc x hx)]
            congr 1; dsimp [p, q]; push_cast; field_simp
    rw [hsplit]
    calc ∑ x ∈ s, g₁ x * g₂ x ≤ (∑ x ∈ s, g₁ x ^ p) ^ (1 / p) * (∑ x ∈ s, g₂ x ^ q) ^ (1 / q) :=
          hhold
      _ ≤ (∑ x ∈ s, f (Fin.last (n + 1)) x) ^ (1 / p) *
            ∏ j : Fin (n + 1), (∑ x ∈ s, f j.castSucc x) ^ (1 / p) := by
          rw [h1]
          exact mul_le_mul_of_nonneg_left h2'
            (Real.rpow_nonneg (Finset.sum_nonneg fun x hx ↦ hf (Fin.last (n + 1)) x hx) _)
      _ = ∏ j : Fin (n + 2), (∑ x ∈ s, f j x) ^ ((1 : ℝ) / ((n + 2 : ℕ) : ℝ)) := by
          symm; rw [Fin.prod_univ_castSucc, mul_comm]

/-- Discrete $d$-dimensional Loomis–Whitney inequality on `Fin d → α` for a finite set
`I : Finset α`:
$\sum_{k \in I^d} \prod_{j : \mathrm{Fin}\,d} A_j(\mathrm{removeNth}\,j\,k)^{1 / (d - 1)} \le
\prod_{j : \mathrm{Fin}\,d} \bigl(\sum_{k' \in I^{d - 1}} A_j(k')\bigr)^{1 / (d - 1)}$. -/
theorem discrete_loomis_whitney {α : Type*} (I : Finset α) :
    ∀ {n : ℕ}, 1 ≤ n → ∀ (A : Fin (n + 1) → (Fin n → α) → ℝ),
      (∀ j, ∀ k ∈ Fintype.piFinset (fun _ : Fin n ↦ I), 0 ≤ A j k) →
      ∑ k ∈ Fintype.piFinset (fun _ : Fin (n + 1) ↦ I),
        ∏ j : Fin (n + 1), (A j (j.removeNth k)) ^ ((1 : ℝ) / (n : ℝ)) ≤
      ∏ j : Fin (n + 1),
        (∑ k' ∈ Fintype.piFinset (fun _ : Fin n ↦ I), A j k') ^ ((1 : ℝ) / (n : ℝ))
  | 0, hn, _, _ => absurd hn (by omega)
  | 1, _, A, _ => by
    classical
    let e : (Fin 2 → α) ≃ (Fin 1 → α) × α :=
      { toFun := fun k ↦ (Fin.init k, k (Fin.last 1)),
        invFun := fun p ↦ Fin.snoc p.1 p.2,
        left_inv := fun k ↦ Fin.snoc_init_self k,
        right_inv := fun ⟨k', x⟩ ↦
          Prod.ext (by simp) (by dsimp; exact Fin.snoc_last (α := fun _ ↦ α) x k') }
    have he_mem : ∀ k : Fin 2 → α,
        k ∈ Fintype.piFinset (fun _ : Fin 2 ↦ I) ↔
          e k ∈ Fintype.piFinset (fun _ : Fin 1 ↦ I) ×ˢ I := by
      intro k
      simp only [e, Equiv.coe_fn_mk, Finset.mem_product, Fintype.mem_piFinset, Fin.forall_fin_two,
        Fin.forall_fin_one, Fin.init_def]
      rfl
    have hsum : ∑ k ∈ Fintype.piFinset (fun _ : Fin 2 ↦ I),
          ∏ j : Fin 2, (A j (j.removeNth k)) ^ ((1 : ℝ) / ((1 : ℕ) : ℝ)) =
        ∑ p ∈ Fintype.piFinset (fun _ : Fin 1 ↦ I) ×ˢ I,
          A 0 (fun _ ↦ p.2) * A 1 p.1 := by
      refine Finset.sum_bij (fun k _ ↦ e k) (fun k hk ↦ (he_mem k).mp hk)
        (fun _ _ _ _ h ↦ e.injective h)
        (fun p hp ↦ ⟨e.symm p, (he_mem _).mpr (by simpa using hp), e.apply_symm_apply p⟩)
        (fun k _ ↦ ?_)
      simp only [Nat.cast_one, div_one, Real.rpow_one, Fin.prod_univ_two, e, Equiv.coe_fn_mk]
      congr 1
      · congr 1; ext i; fin_cases i; rfl
      · congr 1; ext i; fin_cases i; rfl
    rw [hsum, Finset.sum_product, Fin.prod_univ_two]
    simp only [Nat.cast_one, div_one, Real.rpow_one]
    have h0 : ∑ x ∈ I, A 0 (fun _ ↦ x) =
        ∑ k' ∈ Fintype.piFinset (fun _ : Fin 1 ↦ I), A 0 k' := by
      refine Finset.sum_bij (fun x _ ↦ fun _ : Fin 1 ↦ x)
        (fun x hx ↦ Fintype.mem_piFinset.mpr fun _ ↦ hx)
        (fun x₁ _ x₂ _ h ↦ congr_fun h 0)
        (fun k' hk' ↦ ⟨k' 0, Fintype.mem_piFinset.mp hk' 0, by ext i; fin_cases i; rfl⟩)
        (fun _ _ ↦ rfl)
    refine le_of_eq ?_
    calc ∑ x ∈ Fintype.piFinset (fun _ : Fin 1 ↦ I), ∑ y ∈ I, A 0 (fun _ ↦ y) * A 1 x
        = ∑ x ∈ Fintype.piFinset (fun _ : Fin 1 ↦ I), (∑ y ∈ I, A 0 (fun _ ↦ y)) * A 1 x := by
            refine Finset.sum_congr rfl fun x _ ↦ (Finset.sum_mul _ _ _).symm
      _ = (∑ y ∈ I, A 0 (fun _ ↦ y)) * ∑ x ∈ Fintype.piFinset (fun _ : Fin 1 ↦ I), A 1 x := by
            rw [← Finset.mul_sum]
      _ = (∑ k' ∈ Fintype.piFinset (fun _ : Fin 1 ↦ I), A 0 k') *
            ∑ k' ∈ Fintype.piFinset (fun _ : Fin 1 ↦ I), A 1 k' := by rw [h0]
  | n + 2, _, A, hA => by
    classical
    let P_full := Fintype.piFinset (fun _ : Fin (n + 3) ↦ I)
    let P_init := Fintype.piFinset (fun _ : Fin (n + 2) ↦ I)
    let P_sub := Fintype.piFinset (fun _ : Fin (n + 1) ↦ I)
    let e : (Fin (n + 3) → α) ≃ (Fin (n + 2) → α) × α :=
      { toFun := fun k ↦ (Fin.init k, k (Fin.last (n + 2))),
        invFun := fun p ↦ Fin.snoc p.1 p.2,
        left_inv := fun k ↦ Fin.snoc_init_self k,
        right_inv := fun ⟨k', x⟩ ↦ Prod.ext (by simp) (by dsimp; rw [Fin.snoc_last]) }
    have he_mem : ∀ k : Fin (n + 3) → α, k ∈ P_full ↔ e k ∈ P_init ×ˢ I := by
      intro k
      simp only [P_full, P_init, e, Equiv.coe_fn_mk, Finset.mem_product, Fintype.mem_piFinset]
      constructor
      · intro hk
        exact ⟨fun i ↦ hk i.castSucc, hk (Fin.last (n + 2))⟩
      · rintro ⟨h1, h2⟩ i
        refine Fin.lastCases h2 (fun j ↦ h1 j) i
    have hsnoc_mem : ∀ (k' : Fin (n + 1) → α) (y : α),
        k' ∈ P_sub → y ∈ I → Fin.snoc k' y ∈ P_init := by
      intro k' y hk' hy
      rw [Fintype.mem_piFinset] at hk' ⊢
      intro i
      refine Fin.lastCases (by simpa using hy) (fun j ↦ by simpa using hk' j) i
    have hrem_last : ∀ (k' : Fin (n + 2) → α) (y : α),
        (Fin.last (n + 2)).removeNth (α := fun _ ↦ α) (Fin.snoc k' y) = k' := by
      intro k' y; ext i; simp [Fin.removeNth, Fin.snoc_castSucc]
    have hrem_cast : ∀ (j : Fin (n + 2)) (k' : Fin (n + 2) → α) (y : α),
        j.castSucc.removeNth (α := fun _ ↦ α) (Fin.snoc k' y) =
          Fin.snoc (j.removeNth (α := fun _ ↦ α) k') y := by
      intro j k' y
      ext i
      refine Fin.lastCases ?_ ?_ i
      · have h1 : j.castSucc.succAbove (Fin.last (n + 1)) = Fin.last (n + 2) := by
          apply Fin.ext; simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_last]
          split_ifs; · omega
          rfl
        simp [Fin.removeNth, h1]
      · intro t
        have h2 : j.castSucc.succAbove t.castSucc = (j.succAbove t).castSucc := by
          apply Fin.ext; simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]; split_ifs <;> rfl
        simp [Fin.removeNth, h2]
    have hsum_split : ∑ k ∈ P_full,
          ∏ j : Fin (n + 3), (A j (j.removeNth k)) ^ ((1 : ℝ) / ((n + 2 : ℕ) : ℝ)) =
        ∑ k' ∈ P_init,
          (A (Fin.last (n + 2)) k') ^ ((1 : ℝ) / ((n + 2 : ℕ) : ℝ)) *
            ∑ y ∈ I, ∏ j : Fin (n + 2),
              (A j.castSucc (Fin.snoc (j.removeNth k') y)) ^ ((1 : ℝ) / ((n + 2 : ℕ) : ℝ)) := by
      have hbij : ∑ k ∈ P_full,
            ∏ j : Fin (n + 3), (A j (j.removeNth k)) ^ ((1 : ℝ) / ((n + 2 : ℕ) : ℝ)) =
          ∑ p ∈ P_init ×ˢ I,
            (A (Fin.last (n + 2)) p.1) ^ ((1 : ℝ) / ((n + 2 : ℕ) : ℝ)) *
              ∏ j : Fin (n + 2),
                (A j.castSucc (Fin.snoc (j.removeNth p.1) p.2)) ^
                  ((1 : ℝ) / ((n + 2 : ℕ) : ℝ)) := by
        refine Finset.sum_bij (fun k _ ↦ e k) (fun k hk ↦ (he_mem k).mp hk)
          (fun _ _ _ _ h ↦ e.injective h)
          (fun p hp ↦ ⟨e.symm p, (he_mem _).mpr (by simpa using hp), e.apply_symm_apply p⟩)
          (fun k _ ↦ ?_)
        have hk_eq : k = Fin.snoc (e k).1 (e k).2 := (Fin.snoc_init_self k).symm
        conv_lhs => rw [hk_eq, Fin.prod_univ_castSucc, mul_comm]
        rw [hrem_last]
        congr 1
        refine Finset.prod_congr rfl fun j _ ↦ by rw [hrem_cast]
      rw [hbij, Finset.sum_product]
      refine Finset.sum_congr rfl fun k' _ ↦ by dsimp only; exact (Finset.mul_sum _ _ _).symm
    let B : Fin (n + 2) → (Fin (n + 1) → α) → ℝ :=
      fun j k'' ↦ ∑ y ∈ I, A j.castSucc (Fin.snoc k'' y)
    have hB_nn : ∀ j, ∀ k'' ∈ P_sub, 0 ≤ B j k'' := fun j k'' hk'' ↦
      Finset.sum_nonneg fun y hy ↦ hA j.castSucc _ (hsnoc_mem k'' y hk'' hy)
    have hrem_mem : ∀ (j : Fin (n + 2)) (k' : Fin (n + 2) → α),
        k' ∈ P_init → j.removeNth k' ∈ P_sub := by
      intro j k' hk'
      rw [Fintype.mem_piFinset] at hk' ⊢
      intro i; exact hk' (j.succAbove i)
    have hinner : ∀ k' ∈ P_init,
        ∑ y ∈ I, ∏ j : Fin (n + 2),
          (A j.castSucc (Fin.snoc (j.removeNth k') y)) ^ ((1 : ℝ) / ((n + 2 : ℕ) : ℝ)) ≤
        ∏ j : Fin (n + 2), (B j (j.removeNth k')) ^ ((1 : ℝ) / ((n + 2 : ℕ) : ℝ)) := by
      intro k' hk'
      exact sum_prod_rpow_inv_le I (by omega : 1 ≤ n + 2)
        (fun j y ↦ A j.castSucc (Fin.snoc (j.removeNth k') y))
        (fun j y hy ↦ hA j.castSucc _ (hsnoc_mem _ y (hrem_mem j k' hk') hy))
    have hstep1 : ∑ k ∈ P_full,
          ∏ j : Fin (n + 3), (A j (j.removeNth k)) ^ ((1 : ℝ) / ((n + 2 : ℕ) : ℝ)) ≤
        ∑ k' ∈ P_init,
          (A (Fin.last (n + 2)) k') ^ ((1 : ℝ) / ((n + 2 : ℕ) : ℝ)) *
            ∏ j : Fin (n + 2), (B j (j.removeNth k')) ^ ((1 : ℝ) / ((n + 2 : ℕ) : ℝ)) := by
      rw [hsum_split]
      exact Finset.sum_le_sum fun k' hk' ↦ mul_le_mul_of_nonneg_left (hinner k' hk')
        (Real.rpow_nonneg (hA (Fin.last (n + 2)) k' hk') _)
    let p : ℝ := ((n + 2 : ℕ) : ℝ)
    let q : ℝ := ((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)
    have hpq : p.HolderConjugate q := Real.holderConjugate_iff.mpr
      ⟨by dsimp [p]; push_cast; linarith,
       by dsimp [p, q]; push_cast; field_simp; ring⟩
    let g₁ : (Fin (n + 2) → α) → ℝ := fun k' ↦ (A (Fin.last (n + 2)) k') ^ (1 / p)
    let g₂ : (Fin (n + 2) → α) → ℝ := fun k' ↦
      ∏ j : Fin (n + 2), (B j (j.removeNth k')) ^ (1 / p)
    have hhold := Real.inner_le_Lp_mul_Lq_of_nonneg P_init hpq (f := g₁) (g := g₂)
      (fun k' hk' ↦ Real.rpow_nonneg (hA (Fin.last (n + 2)) k' hk') _)
      (fun k' hk' ↦ Finset.prod_nonneg fun j _ ↦
        Real.rpow_nonneg (hB_nn j _ (hrem_mem j k' hk')) _)
    have h1 : (∑ k' ∈ P_init, g₁ k' ^ p) ^ (1 / p) =
        (∑ k' ∈ P_init, A (Fin.last (n + 2)) k') ^ (1 / p) := by
      congr 1
      refine Finset.sum_congr rfl fun k' hk' ↦ ?_
      dsimp [g₁]
      rw [← Real.rpow_mul (hA (Fin.last (n + 2)) k' hk'),
        one_div_mul_cancel (by dsimp [p]; positivity), Real.rpow_one]
    have h2 : ∑ k' ∈ P_init, g₂ k' ^ q =
        ∑ k' ∈ P_init, ∏ j : Fin (n + 2),
          (B j (j.removeNth k')) ^ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
      refine Finset.sum_congr rfl fun k' hk' ↦ ?_
      dsimp [g₂]
      rw [prod_rpow_eq _ _ _ fun j _ ↦
        Real.rpow_nonneg (hB_nn j _ (hrem_mem j k' hk')) _]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← Real.rpow_mul (hB_nn j _ (hrem_mem j k' hk'))]
      congr 1; dsimp [p, q]; push_cast; field_simp
    have hih := discrete_loomis_whitney I (n := n + 1) (by omega) B hB_nn
    have hB_sum : ∀ j : Fin (n + 2),
        ∑ k'' ∈ P_sub, B j k'' = ∑ k' ∈ P_init, A j.castSucc k' := by
      intro j
      dsimp [B]
      rw [← Finset.sum_product']
      let e' : (Fin (n + 1) → α) × α ≃ (Fin (n + 2) → α) :=
        { toFun := fun p ↦ Fin.snoc p.1 p.2,
          invFun := fun k' ↦ (Fin.init k', k' (Fin.last (n + 1))),
          left_inv := fun ⟨k'', y⟩ ↦ Prod.ext (by simp) (by dsimp; rw [Fin.snoc_last]),
          right_inv := fun k' ↦ Fin.snoc_init_self k' }
      refine Finset.sum_bij (fun p _ ↦ e' p)
        (fun p hp ↦ hsnoc_mem p.1 p.2 (Finset.mem_product.mp hp).1 (Finset.mem_product.mp hp).2)
        (fun _ _ _ _ h ↦ e'.injective h)
        (fun k' hk' ↦ ⟨e'.symm k', Finset.mem_product.mpr
          ⟨Fintype.mem_piFinset.mpr fun i ↦ Fintype.mem_piFinset.mp hk' i.castSucc,
           Fintype.mem_piFinset.mp hk' (Fin.last (n + 1))⟩, e'.apply_symm_apply k'⟩)
        (fun _ _ ↦ rfl)
    have h2' : (∑ k' ∈ P_init, g₂ k' ^ q) ^ (1 / q) ≤
        ∏ j : Fin (n + 2), (∑ k' ∈ P_init, A j.castSucc k') ^ (1 / p) := by
      rw [h2]
      calc (∑ k' ∈ P_init, ∏ j : Fin (n + 2),
              (B j (j.removeNth k')) ^ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ))) ^ (1 / q)
          ≤ (∏ j : Fin (n + 2), (∑ k'' ∈ P_sub, B j k'') ^ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ))) ^
              (1 / q) :=
            Real.rpow_le_rpow
              (Finset.sum_nonneg fun k' hk' ↦ Finset.prod_nonneg fun j _ ↦
                Real.rpow_nonneg (hB_nn j _ (hrem_mem j k' hk')) _)
              hih (by dsimp [q]; positivity)
        _ = ∏ j : Fin (n + 2), (∑ k' ∈ P_init, A j.castSucc k') ^ (1 / p) := by
            rw [prod_rpow_eq _ _ _ fun j _ ↦
              Real.rpow_nonneg (Finset.sum_nonneg fun k'' hk'' ↦ hB_nn j k'' hk'') _]
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            rw [← Real.rpow_mul (Finset.sum_nonneg fun k'' hk'' ↦ hB_nn j k'' hk''), hB_sum j]
            congr 1; dsimp [p, q]; push_cast; field_simp
    calc ∑ k ∈ P_full, ∏ j : Fin (n + 3), (A j (j.removeNth k)) ^ ((1 : ℝ) / ((n + 2 : ℕ) : ℝ))
        ≤ ∑ k' ∈ P_init, g₁ k' * g₂ k' := hstep1
      _ ≤ (∑ k' ∈ P_init, g₁ k' ^ p) ^ (1 / p) * (∑ k' ∈ P_init, g₂ k' ^ q) ^ (1 / q) := hhold
      _ ≤ (∑ k' ∈ P_init, A (Fin.last (n + 2)) k') ^ (1 / p) *
            ∏ j : Fin (n + 2), (∑ k' ∈ P_init, A j.castSucc k') ^ (1 / p) := by
          rw [h1]
          exact mul_le_mul_of_nonneg_left h2'
            (Real.rpow_nonneg (Finset.sum_nonneg fun k' hk' ↦ hA (Fin.last (n + 2)) k' hk') _)
      _ = ∏ j : Fin (n + 3),
            (∑ k' ∈ P_init, A j k') ^ ((1 : ℝ) / ((n + 2 : ℕ) : ℝ)) := by
          symm
          rw [Fin.prod_univ_castSucc, mul_comm]

end LoomisWhitney

/-! ### Tube-Cube Incidence and Guth's Scale-Induction Multilinear Kakeya -/

section MultilinearKakeya

open Matrix

/-- $\ell^\infty$ tube-cube incidence predicate: the integer lattice point $k \in \mathbb{Z}^d$
lies within $\ell^\infty$-distance $r$ of the line $a + \mathbb{R} v$. -/
def hitsUnitCube {d : ℕ} (r : ℝ) (a v : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ) : Prop :=
  ∃ t : ℝ, ∀ i : Fin d, |(k i : ℝ) - (a i + t * v i)| ≤ r

/-- Definitional unfolding lemma for `hitsUnitCube`. -/
lemma hitsUnitCube_def {d : ℕ} (r : ℝ) (a v : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ) :
    hitsUnitCube r a v k = (∃ t : ℝ, ∀ i : Fin d, |(k i : ℝ) - (a i + t * v i)| ≤ r) := rfl

/-- Equivalence expanding `hitsUnitCube` into its existential coordinate-distance form. -/
@[grind =]
lemma hitsUnitCube_iff {d : ℕ} {r : ℝ} {a v : EuclideanSpace ℝ (Fin d)} {k : Fin d → ℤ} :
    hitsUnitCube r a v k ↔ ∃ t : ℝ, ∀ i : Fin d, |(k i : ℝ) - (a i + t * v i)| ≤ r := Iff.rfl

/-- Positive non-vacuity witness for `hitsUnitCube` on $\mathbb{R}^2$: the $x_0$-axis line with
radius $1 / 4$ hits lattice point $0$ at $t = 0$. -/
theorem exists_hitsUnitCube_fin2 :
    hitsUnitCube (1 / 4 : ℝ) (0 : EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single 0 1) 0 :=
  ⟨0, fun i ↦ by norm_num⟩

/-- Negative witness refuting `hitsUnitCube` on $\mathbb{R}^2$: the $x_0$-axis line with radius
$1 / 4$ misses the lattice point `![0, 1]`. -/
theorem exists_not_hitsUnitCube_fin2 :
    ¬ hitsUnitCube (1 / 4 : ℝ) (0 : EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single 0 1) ![0, 1] :=
  fun ⟨t, ht⟩ ↦ by
    have h1 := ht 1
    simp at h1
    norm_num at h1

/-- Classical indicator weight `w` when `hitsUnitCube r a v k` holds, and `0` otherwise. -/
noncomputable def hitsIndicator {d : ℕ} (r : ℝ) (a v : EuclideanSpace ℝ (Fin d))
    (k : Fin d → ℤ) (w : ℝ) : ℝ :=
  @ite ℝ (hitsUnitCube r a v k) (Classical.propDecidable _) w 0

/-- `hitsIndicator` evaluates to `w` when the tube hits the lattice cube `k`. -/
lemma hitsIndicator_of_hits {d : ℕ} {r : ℝ} {a v : EuclideanSpace ℝ (Fin d)}
    {k : Fin d → ℤ} {w : ℝ} (h : hitsUnitCube r a v k) :
    hitsIndicator r a v k w = w :=
  (@ite_eq_left_iff ℝ (hitsUnitCube r a v k) (Classical.propDecidable _) w 0).mpr
    fun h' ↦ absurd h h'

/-- `hitsIndicator` evaluates to `0` when the tube misses the lattice cube `k`. -/
lemma hitsIndicator_of_not_hits {d : ℕ} {r : ℝ} {a v : EuclideanSpace ℝ (Fin d)}
    {k : Fin d → ℤ} {w : ℝ} (h : ¬ hitsUnitCube r a v k) :
    hitsIndicator r a v k w = 0 :=
  (@ite_eq_right_iff ℝ (hitsUnitCube r a v k) (Classical.propDecidable _) w 0).mpr
    fun h' ↦ absurd h' h

/-- Nonnegativity of `hitsIndicator` for nonnegative weight `w`. -/
lemma hitsIndicator_nonneg {d : ℕ} {r : ℝ} {a v : EuclideanSpace ℝ (Fin d)}
    {k : Fin d → ℤ} {w : ℝ} (hw : 0 ≤ w) : 0 ≤ hitsIndicator r a v k w := by
  by_cases h : hitsUnitCube r a v k
  · rw [hitsIndicator_of_hits h]; exact hw
  · rw [hitsIndicator_of_not_hits h]

/-- Upper bound `hitsIndicator r a v k w ≤ w` for nonnegative weight `w`. -/
lemma hitsIndicator_le_self {d : ℕ} {r : ℝ} {a v : EuclideanSpace ℝ (Fin d)}
    {k : Fin d → ℤ} {w : ℝ} (hw : 0 ≤ w) : hitsIndicator r a v k w ≤ w := by
  by_cases h : hitsUnitCube r a v k
  · rw [hitsIndicator_of_hits h]
  · rw [hitsIndicator_of_not_hits h]; exact hw

/-- Coordinate drift bound for a nearly axis-aligned tube hitting two lattice points inside a box
of side length $S$. -/
private lemma axis_tube_drift {d : ℕ} {r θ S : ℝ} {j : Fin d}
    {a v : EuclideanSpace ℝ (Fin d)} {k₁ k₂ : Fin d → ℤ}
    (hθ : θ ≤ 1 / 2)
    (hv : ∀ i : Fin d, |v i - (if i = j then 1 else 0)| ≤ θ)
    (hS : |(k₁ j : ℝ) - (k₂ j : ℝ)| ≤ S)
    (h₁ : hitsUnitCube r a v k₁) (h₂ : hitsUnitCube r a v k₂) :
    ∀ i : Fin d, i ≠ j → |(k₁ i : ℝ) - (k₂ i : ℝ)| ≤ 2 * (S + 2 * r) * θ + 2 * r := by
  rcases h₁ with ⟨t₁, ht₁⟩; rcases h₂ with ⟨t₂, ht₂⟩
  have hvj : 1 / 2 ≤ v j := by
    have h := abs_le.mp (hv j); simp only [↓reduceIte] at h; linarith
  have hdt : |t₁ - t₂| ≤ 2 * (S + 2 * r) := by
    have h1 := abs_le.mp (ht₁ j); have h2 := abs_le.mp (ht₂ j); have h3 := abs_le.mp hS
    have hmul : |(t₁ - t₂) * v j| ≤ S + 2 * r := by
      rw [show (t₁ - t₂) * v j =
          ((k₁ j : ℝ) - (k₂ j : ℝ)) - ((k₁ j : ℝ) - (a j + t₁ * v j)) +
            ((k₂ j : ℝ) - (a j + t₂ * v j)) by ring]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_pos (by linarith : 0 < v j)] at hmul
    nlinarith
  intro i hij
  have hvi : |v i| ≤ θ := by
    have h := hv i; simp only [hij, ↓reduceIte, sub_zero] at h; exact h
  have hdiff : |(k₁ i : ℝ) - (k₂ i : ℝ)| ≤ |(t₁ - t₂) * v i| + 2 * r := by
    have heq : (k₁ i : ℝ) - (k₂ i : ℝ) =
        (t₁ - t₂) * v i + ((k₁ i : ℝ) - (a i + t₁ * v i)) -
          ((k₂ i : ℝ) - (a i + t₂ * v i)) := by ring
    rw [heq]
    have h1 := abs_sub ((t₁ - t₂) * v i + ((k₁ i : ℝ) - (a i + t₁ * v i)))
      ((k₂ i : ℝ) - (a i + t₂ * v i))
    have h2 := abs_add_le ((t₁ - t₂) * v i) ((k₁ i : ℝ) - (a i + t₁ * v i))
    linarith [ht₁ i, ht₂ i]
  have hprod : |(t₁ - t₂) * v i| ≤ 2 * (S + 2 * r) * θ := by
    rw [abs_mul]; exact mul_le_mul hdt hvi (abs_nonneg _) (by linarith [abs_nonneg (t₁ - t₂)])
  linarith

/-- Integer box `∏ i, [o i, o i + L)` in `ℤ^d`. -/
def intBox {d : ℕ} (o : Fin d → ℤ) (L : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i ↦ Finset.Ico (o i) (o i + (L : ℤ))

/-- Coordinate membership characterization for the integer box `intBox o L`. -/
@[simp]
lemma mem_intBox_iff {d : ℕ} {o : Fin d → ℤ} {L : ℕ} {k : Fin d → ℤ} :
    k ∈ intBox o L ↔ ∀ i : Fin d, o i ≤ k i ∧ k i < o i + (L : ℤ) := by
  simp [intBox, Fintype.mem_piFinset, Finset.mem_Ico]

/-- Elementary cardinality bound for integer intervals `{m : ℤ | |m - c| ≤ B}`. -/
private lemma card_int_abs_sub_le (I : Finset ℤ) (c : ℤ) (B : ℕ) :
    (I.filter fun m ↦ |m - c| ≤ (B : ℤ)).card ≤ 2 * B + 1 := by
  have hsub : (I.filter fun m ↦ |m - c| ≤ (B : ℤ)) ⊆ Finset.Icc (c - B) (c + B) := by
    intro m hm
    have habs := abs_le.mp (Finset.mem_filter.mp hm).2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  calc (I.filter fun m ↦ |m - c| ≤ (B : ℤ)).card ≤ (Finset.Icc (c - B) (c + B)).card :=
        Finset.card_le_card hsub
    _ = 2 * B + 1 := by rw [Int.card_Icc]; omega

/-- Counting bound on `Fin n → ℤ`: at most `(2 B + 1)^n` tuples in `I^n` lie within `ℓ^∞`-distance
`B` of a given reference tuple `c`. -/
private lemma card_pi_abs_sub_le {n : ℕ} (I : Finset ℤ) (c : Fin n → ℤ) (B : ℕ) :
    ((Fintype.piFinset fun _ : Fin n ↦ I).filter
        fun k ↦ ∀ i : Fin n, |k i - c i| ≤ (B : ℤ)).card ≤ (2 * B + 1) ^ n := by
  have hsub : ((Fintype.piFinset fun _ : Fin n ↦ I).filter
        fun k ↦ ∀ i : Fin n, |k i - c i| ≤ (B : ℤ)) ⊆
      Fintype.piFinset fun i : Fin n ↦ I.filter fun m ↦ |m - c i| ≤ (B : ℤ) := by
    intro k hk
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hk
    rw [Fintype.mem_piFinset]
    intro i; exact Finset.mem_filter.mpr ⟨hk.1 i, hk.2 i⟩
  calc _ ≤ (Fintype.piFinset fun i : Fin n ↦ I.filter fun m ↦ |m - c i| ≤ (B : ℤ)).card :=
        Finset.card_le_card hsub
    _ = ∏ i : Fin n, (I.filter fun m ↦ |m - c i| ≤ (B : ℤ)).card := Fintype.card_piFinset _
    _ ≤ ∏ _i : Fin n, (2 * B + 1) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _) fun i _ ↦ card_int_abs_sub_le I (c i) B
    _ = (2 * B + 1) ^ n := by simp

/-- Discrete column-grouping estimate: if every tube in `T j` hits a box of grid indices `q ∈ I^d`
only within `ℓ^∞`-distance `B` of a tube-dependent transverse index `c j p`, then the multilinear
sum over `q ∈ I^d` is bounded by `(2 B + 1)^d` times the product of total weights. -/
private lemma column_loomis_whitney {n : ℕ} (hn : 1 ≤ n) (I : Finset ℤ)
    {ι : Fin (n + 1) → Type*} (T : ∀ j, Finset (ι j))
    (w : ∀ j, ι j → ℝ) (hw : ∀ j, ∀ p ∈ T j, 0 ≤ w j p)
    (hit : ∀ j, ι j → (Fin (n + 1) → ℤ) → Prop) [∀ j p q, Decidable (hit j p q)]
    (B : ℕ)
    (hdrift : ∀ j, ∀ p ∈ T j, ∃ c : Fin n → ℤ,
      ∀ q ∈ Fintype.piFinset (fun _ : Fin (n + 1) ↦ I),
        hit j p q → ∀ i : Fin n, |j.removeNth q i - c i| ≤ (B : ℤ)) :
    ∑ q ∈ Fintype.piFinset (fun _ : Fin (n + 1) ↦ I),
      (∏ j : Fin (n + 1), ∑ p ∈ T j, if hit j p q then w j p else 0) ^ ((1 : ℝ) / (n : ℝ)) ≤
    ((2 * B + 1 : ℕ) : ℝ) ^ (n + 1) *
      ∏ j : Fin (n + 1), (∑ p ∈ T j, w j p) ^ ((1 : ℝ) / (n : ℝ)) := by
  classical
  let c : ∀ j, ι j → Fin n → ℤ := fun j p ↦
    if hp : p ∈ T j then (hdrift j p hp).choose else 0
  have hc : ∀ j, ∀ p ∈ T j, ∀ q ∈ Fintype.piFinset (fun _ : Fin (n + 1) ↦ I),
      hit j p q → ∀ i : Fin n, |j.removeNth q i - c j p i| ≤ (B : ℤ) := by
    intro j p hp q hq hhit i
    simp only [c, hp, ↓reduceDIte]
    exact (hdrift j p hp).choose_spec q hq hhit i
  let A : Fin (n + 1) → (Fin n → ℤ) → ℝ := fun j q' ↦
    ∑ p ∈ T j, if ∀ i : Fin n, |q' i - c j p i| ≤ (B : ℤ) then w j p else 0
  have hA_nn : ∀ j, ∀ q' ∈ Fintype.piFinset (fun _ : Fin n ↦ I), 0 ≤ A j q' := fun j q' _ ↦
    Finset.sum_nonneg fun p hp ↦ by split_ifs; exacts [hw j p hp, le_rfl]
  have hpt : ∀ q ∈ Fintype.piFinset (fun _ : Fin (n + 1) ↦ I),
      (∏ j : Fin (n + 1), ∑ p ∈ T j, if hit j p q then w j p else 0) ^ ((1 : ℝ) / (n : ℝ)) ≤
      ∏ j : Fin (n + 1), (A j (j.removeNth q)) ^ ((1 : ℝ) / (n : ℝ)) := by
    intro q hq
    rw [prod_rpow_eq _ _ _ fun j _ ↦
      Finset.sum_nonneg fun p hp ↦ by split_ifs; exacts [hw j p hp, le_rfl]]
    refine Finset.prod_le_prod₀
      (fun j _ ↦ Real.rpow_nonneg
        (Finset.sum_nonneg fun p hp ↦ by split_ifs; exacts [hw j p hp, le_rfl]) _)
      fun j _ ↦ Real.rpow_le_rpow
        (Finset.sum_nonneg fun p hp ↦ by split_ifs; exacts [hw j p hp, le_rfl])
        (Finset.sum_le_sum fun p hp ↦ by
          by_cases hhit : hit j p q
          · simp [hhit, hc j p hp q hq hhit]
          · simp only [hhit, ↓reduceIte]
            split_ifs
            · exact hw j p hp
            · exact le_rfl)
        (by positivity)
  have hA_sum : ∀ j : Fin (n + 1),
      ∑ q' ∈ Fintype.piFinset (fun _ : Fin n ↦ I), A j q' ≤
        ((2 * B + 1 : ℕ) : ℝ) ^ n * ∑ p ∈ T j, w j p := by
    intro j
    dsimp [A]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : (((Fintype.piFinset fun _ : Fin n ↦ I).filter
        fun q' ↦ ∀ i : Fin n, |q' i - c j p i| ≤ (B : ℤ)).card : ℝ) ≤
        ((2 * B + 1 : ℕ) : ℝ) ^ n := by
      exact_mod_cast card_pi_abs_sub_le I (c j p) B
    exact mul_le_mul_of_nonneg_right hcard (hw j p hp)
  calc ∑ q ∈ Fintype.piFinset (fun _ : Fin (n + 1) ↦ I),
        (∏ j : Fin (n + 1), ∑ p ∈ T j, if hit j p q then w j p else 0) ^ ((1 : ℝ) / (n : ℝ))
      ≤ ∑ q ∈ Fintype.piFinset (fun _ : Fin (n + 1) ↦ I),
          ∏ j : Fin (n + 1), (A j (j.removeNth q)) ^ ((1 : ℝ) / (n : ℝ)) :=
        Finset.sum_le_sum hpt
    _ ≤ ∏ j : Fin (n + 1),
          (∑ q' ∈ Fintype.piFinset (fun _ : Fin n ↦ I), A j q') ^ ((1 : ℝ) / (n : ℝ)) :=
        discrete_loomis_whitney I hn A hA_nn
    _ ≤ ∏ j : Fin (n + 1),
          (((2 * B + 1 : ℕ) : ℝ) ^ n * ∑ p ∈ T j, w j p) ^ ((1 : ℝ) / (n : ℝ)) := by
        refine Finset.prod_le_prod₀
          (fun j _ ↦ Real.rpow_nonneg (Finset.sum_nonneg fun q' hq' ↦ hA_nn j q' hq') _)
          fun j _ ↦ Real.rpow_le_rpow (Finset.sum_nonneg fun q' hq' ↦ hA_nn j q' hq')
            (hA_sum j) (by positivity)
    _ = ((2 * B + 1 : ℕ) : ℝ) ^ (n + 1) *
          ∏ j : Fin (n + 1), (∑ p ∈ T j, w j p) ^ ((1 : ℝ) / (n : ℝ)) := by
        have hpos : (0 : ℝ) ≤ ((2 * B + 1 : ℕ) : ℝ) := by positivity
        have hfac : ∀ j : Fin (n + 1),
            (((2 * B + 1 : ℕ) : ℝ) ^ n * ∑ p ∈ T j, w j p) ^ ((1 : ℝ) / (n : ℝ)) =
            ((2 * B + 1 : ℕ) : ℝ) * (∑ p ∈ T j, w j p) ^ ((1 : ℝ) / (n : ℝ)) := fun j ↦ by
          rw [Real.mul_rpow (pow_nonneg hpos n) (Finset.sum_nonneg fun p hp ↦ hw j p hp),
            ← Real.rpow_natCast, ← Real.rpow_mul hpos,
            mul_one_div_cancel (by positivity : (n : ℝ) ≠ 0), Real.rpow_one]
        simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]

/-- Union bound for sums of nonnegative functions over `Finset.biUnion`. -/
private lemma sum_biUnion_le {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β)
    (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 : ∑ b ∈ t a ∪ s.biUnion t, f b ≤ ∑ b ∈ t a, f b + ∑ b ∈ s.biUnion t, f b := by
      rw [← Finset.sum_union_inter]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun b _ ↦ hf b)
    linarith

/-- Inductive scale bound for nearly axis-aligned tubes of radius `r` in an arbitrary integer box
`intBox o L` of side length `L ≤ M^k * L₀`. -/
private lemma multilinearKakeya_axis_induct {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r)
    (M : ℕ) (hM : 2 ≤ M) :
    let L₀ : ℕ := max 1 (⌈4 * r⌉₊)
    let θ : ℝ := 1 / (8 * (M : ℝ))
    ∀ (k : ℕ) (L : ℕ) (o : Fin (n + 1) → ℤ),
      L ≤ M ^ k * L₀ →
      ∀ {ι : Fin (n + 1) → Type*} (T : ∀ j, Finset (ι j))
        (a v : ∀ j, ι j → EuclideanSpace ℝ (Fin (n + 1)))
        (w : ∀ j, ι j → ℝ),
        (∀ j, ∀ p ∈ T j, 0 ≤ w j p) →
        (∀ j, ∀ p ∈ T j, ∀ i : Fin (n + 1), |v j p i - (if i = j then 1 else 0)| ≤ θ) →
        ∑ x ∈ intBox o L,
          (∏ j : Fin (n + 1),
            ∑ p ∈ T j, hitsIndicator r (a j p) (v j p) x (w j p)) ^
              ((1 : ℝ) / (n : ℝ)) ≤
        (((2 * (2 * L₀ + 1) + 1 : ℕ) : ℝ) ^ (n + 1) * ((5 : ℝ) ^ (n + 1)) ^ k) *
          ∏ j : Fin (n + 1), (∑ p ∈ T j, w j p) ^ ((1 : ℝ) / (n : ℝ)) := by
  intro L₀ θ k
  have hL₀_pos : 1 ≤ L₀ := le_max_left _ _
  have h4r_le : 4 * r ≤ (L₀ : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈4 * r⌉₊)
  have hθ_le : θ ≤ 1 / 2 := by
    dsimp [θ]
    have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
    rw [div_le_div_iff₀ (by positivity) zero_lt_two]; linarith
  induction k with
  | zero =>
    intro L o hL ι T a v w hw hv
    classical
    simp only [pow_zero, one_mul, mul_one] at hL ⊢
    let I : Finset ℤ := Finset.Ico 0 (L : ℤ)
    let hit : ∀ j, ι j → (Fin (n + 1) → ℤ) → Prop :=
      fun j p q ↦ hitsUnitCube r (a j p) (v j p) (fun i ↦ o i + q i)
    have hbij : ∑ x ∈ intBox o L,
          (∏ j : Fin (n + 1),
            ∑ p ∈ T j, hitsIndicator r (a j p) (v j p) x (w j p)) ^
              ((1 : ℝ) / (n : ℝ)) =
        ∑ q ∈ Fintype.piFinset (fun _ : Fin (n + 1) ↦ I),
          (∏ j : Fin (n + 1), ∑ p ∈ T j, if hit j p q then w j p else 0) ^
            ((1 : ℝ) / (n : ℝ)) := by
      refine Finset.sum_bij (fun x _ i ↦ x i - o i)
        (fun x hx ↦ Fintype.mem_piFinset.mpr fun i ↦ by
          have h := (mem_intBox_iff.mp hx) i; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        (fun x₁ _ x₂ _ h ↦ funext fun i ↦ by have := congr_fun h i; omega)
        (fun q hq ↦ ⟨fun i ↦ o i + q i, mem_intBox_iff.mpr fun i ↦ by
          have h := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hq i); omega,
          funext fun i ↦ by ring⟩)
        (fun x _ ↦ ?_)
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
      have hx_eq : (fun i ↦ o i + (x i - o i)) = x := funext fun i ↦ by ring
      by_cases hh : hitsUnitCube r (a j p) (v j p) x
      · rw [hitsIndicator_of_hits hh]
        have hh' : hit j p (fun i ↦ x i - o i) := by dsimp [hit]; rwa [hx_eq]
        simp [hh']
      · rw [hitsIndicator_of_not_hits hh]
        have hh' : ¬ hit j p (fun i ↦ x i - o i) := by dsimp [hit]; rwa [hx_eq]
        simp [hh']
    rw [hbij]
    refine column_loomis_whitney hn I T w hw hit (2 * L₀ + 1) ?_
    intro j p hp
    by_cases hex : ∃ q₀ ∈ Fintype.piFinset (fun _ : Fin (n + 1) ↦ I), hit j p q₀
    · rcases hex with ⟨q₀, hq₀, hhit₀⟩
      refine ⟨j.removeNth q₀, fun q hq hhit i ↦ ?_⟩
      have hS : |((o j + q j : ℤ) : ℝ) - ((o j + q₀ j : ℤ) : ℝ)| ≤ (L : ℝ) := by
        have h1 := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hq j)
        have h2 := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hq₀ j)
        have h1r : (0 : ℝ) ≤ (q j : ℝ) ∧ (q j : ℝ) ≤ (L : ℝ) :=
          ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2.le⟩
        have h2r : (0 : ℝ) ≤ (q₀ j : ℝ) ∧ (q₀ j : ℝ) ≤ (L : ℝ) :=
          ⟨by exact_mod_cast h2.1, by exact_mod_cast h2.2.le⟩
        push_cast; rw [show (o j : ℝ) + q j - (o j + q₀ j) = q j - q₀ j by ring]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hdrift := axis_tube_drift hθ_le (hv j p hp) hS hhit hhit₀ (j.succAbove i)
        (Fin.succAbove_ne j i)
      have hL_le : (L : ℝ) ≤ (L₀ : ℝ) := by exact_mod_cast hL
      have hbound : 2 * ((L : ℝ) + 2 * r) * θ + 2 * r ≤ ((2 * L₀ + 1 : ℕ) : ℝ) := by
        have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
        have hθ_small : θ ≤ 1 / 16 := by
          dsimp [θ]; rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
        have h1 : 2 * ((L : ℝ) + 2 * r) * θ ≤ 2 * ((L₀ : ℝ) + (L₀ : ℝ)) * (1 / 16) := by
          nlinarith
        push_cast; linarith
      have hsub : |(j.removeNth q i : ℝ) - (j.removeNth q₀ i : ℝ)| ≤ ((2 * L₀ + 1 : ℕ) : ℝ) := by
        have heq : (j.removeNth q i : ℝ) - (j.removeNth q₀ i : ℝ) =
            ((o (j.succAbove i) + q (j.succAbove i) : ℤ) : ℝ) -
              ((o (j.succAbove i) + q₀ (j.succAbove i) : ℤ) : ℝ) := by
          simp [Fin.removeNth]
        rw [heq]; exact hdrift.trans hbound
      exact_mod_cast hsub
    · exact ⟨0, fun q hq hhit ↦ absurd ⟨q, hq, hhit⟩ hex⟩
  | succ k ih =>
    intro L o hL ι T a v w hw hv
    classical
    by_cases hsmall : L ≤ M ^ k * L₀
    · calc _ ≤ (((2 * (2 * L₀ + 1) + 1 : ℕ) : ℝ) ^ (n + 1) * ((5 : ℝ) ^ (n + 1)) ^ k) *
              ∏ j : Fin (n + 1), (∑ p ∈ T j, w j p) ^ ((1 : ℝ) / (n : ℝ)) :=
            ih L o hsmall T a v w hw hv
        _ ≤ (((2 * (2 * L₀ + 1) + 1 : ℕ) : ℝ) ^ (n + 1) * ((5 : ℝ) ^ (n + 1)) ^ (k + 1)) *
              ∏ j : Fin (n + 1), (∑ p ∈ T j, w j p) ^ ((1 : ℝ) / (n : ℝ)) := by
            gcongr
            · exact Finset.prod_nonneg fun j _ ↦
                Real.rpow_nonneg (Finset.sum_nonneg fun p hp ↦ hw j p hp) _
            · exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 5)
            · exact Nat.le_succ k
    · push Not at hsmall
      let s : ℕ := max L₀ ((L + M - 1) / M)
      have hM_pos : 0 < M := by omega
      have hs_ge_L₀ : L₀ ≤ s := le_max_left _ _
      have hs_le : s ≤ M ^ k * L₀ := by
        refine max_le (Nat.le_mul_of_pos_left L₀ (pow_pos hM_pos k)) ?_
        rw [Nat.div_le_iff_le_mul_add_pred hM_pos]
        have h1 : M ^ (k + 1) * L₀ = M * (M ^ k * L₀) := by rw [pow_succ]; ring
        have h2 : L + (M - 1) ≤ M * (M ^ k * L₀) + (M - 1) := Nat.add_le_add_right (h1 ▸ hL) (M - 1)
        have h3 : L + M - 1 = L + (M - 1) := by omega
        rw [h3]; exact h2
      have hL_le_Ms : L ≤ M * s := by
        have h1 : L ≤ M * ((L + M - 1) / M) := by
          have := Nat.div_add_mod (L + M - 1) M
          have := Nat.mod_lt (L + M - 1) hM_pos
          omega
        exact h1.trans (Nat.mul_le_mul_left M (le_max_right L₀ _))
      have hs_pos : 0 < s := lt_of_lt_of_le (by omega) hs_ge_L₀
      let I : Finset ℤ := Finset.Ico 0 (M : ℤ)
      let subBox : (Fin (n + 1) → ℤ) → Finset (Fin (n + 1) → ℤ) :=
        fun m ↦ intBox (fun i ↦ o i + m i * (s : ℤ)) s
      have hcover : intBox o L ⊆
          (Fintype.piFinset fun _ : Fin (n + 1) ↦ I).biUnion subBox := by
        intro x hx
        rw [Finset.mem_biUnion]
        let m : Fin (n + 1) → ℤ := fun i ↦ (((x i - o i).toNat / s : ℕ) : ℤ)
        refine ⟨m, Fintype.mem_piFinset.mpr fun i ↦ ?_, mem_intBox_iff.mpr fun i ↦ ?_⟩
        · have hxi := (mem_intBox_iff.mp hx) i
          have hlt_nat : (x i - o i).toNat < M * s := by
            have : (x i - o i).toNat < L := by omega
            exact lt_of_lt_of_le this hL_le_Ms
          have hdiv_lt : (x i - o i).toNat / s < M :=
            (Nat.div_lt_iff_lt_mul hs_pos).mpr hlt_nat
          dsimp only [m]
          exact Finset.mem_Ico.mpr ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr hdiv_lt⟩
        · have hxi := (mem_intBox_iff.mp hx) i
          have hdm := Nat.div_add_mod (x i - o i).toNat s
          have hml := Nat.mod_lt (x i - o i).toNat hs_pos
          dsimp only [m]
          have hto : ((x i - o i).toNat : ℤ) = x i - o i := Int.toNat_of_nonneg (by omega)
          have hdm_z : (s : ℤ) * (((x i - o i).toNat / s : ℕ) : ℤ) +
              (((x i - o i).toNat % s : ℕ) : ℤ) = x i - o i := by
            rw [← hto]; exact_mod_cast hdm
          have hml_z : (((x i - o i).toNat % s : ℕ) : ℤ) < (s : ℤ) := by exact_mod_cast hml
          have hm0_z : (0 : ℤ) ≤ (((x i - o i).toNat % s : ℕ) : ℤ) := Nat.cast_nonneg _
          constructor <;> nlinarith
      let hitBox : ∀ j, ι j → (Fin (n + 1) → ℤ) → Prop :=
        fun j p m ↦ ∃ x ∈ subBox m, x ∈ intBox o L ∧ hitsUnitCube r (a j p) (v j p) x
      have hsum_le : ∑ x ∈ intBox o L,
            (∏ j : Fin (n + 1),
              ∑ p ∈ T j, hitsIndicator r (a j p) (v j p) x (w j p)) ^
                ((1 : ℝ) / (n : ℝ)) ≤
          ∑ m ∈ Fintype.piFinset (fun _ : Fin (n + 1) ↦ I),
            ∑ x ∈ subBox m,
              (∏ j : Fin (n + 1),
                ∑ p ∈ (T j).filter (fun p ↦ hitBox j p m),
                  hitsIndicator r (a j p) (v j p) x (w j p)) ^
                ((1 : ℝ) / (n : ℝ)) := by
        have hstepA : ∑ x ∈ intBox o L,
              (∏ j : Fin (n + 1),
                ∑ p ∈ T j, hitsIndicator r (a j p) (v j p) x (w j p)) ^
                  ((1 : ℝ) / (n : ℝ)) ≤
            ∑ m ∈ Fintype.piFinset (fun _ : Fin (n + 1) ↦ I),
              ∑ x ∈ subBox m,
                if x ∈ intBox o L then
                  (∏ j : Fin (n + 1),
                    ∑ p ∈ T j, hitsIndicator r (a j p) (v j p) x (w j p)) ^
                      ((1 : ℝ) / (n : ℝ))
                else 0 := by
          calc _ = ∑ x ∈ (Fintype.piFinset fun _ : Fin (n + 1) ↦ I).biUnion subBox,
                if x ∈ intBox o L then
                  (∏ j : Fin (n + 1),
                    ∑ p ∈ T j, hitsIndicator r (a j p) (v j p) x (w j p)) ^
                      ((1 : ℝ) / (n : ℝ))
                else 0 := by
                rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
                  Finset.inter_eq_right.mpr hcover]
            _ ≤ _ := sum_biUnion_le _ _ _ fun x ↦ by
                split_ifs
                · exact Real.rpow_nonneg (Finset.prod_nonneg fun j _ ↦
                    Finset.sum_nonneg fun p hp ↦ hitsIndicator_nonneg (hw j p hp)) _
                · exact le_rfl
        refine hstepA.trans (Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun x hx ↦ ?_)
        by_cases hxL : x ∈ intBox o L
        · simp only [hxL, ↓reduceIte]
          refine Real.rpow_le_rpow
            (Finset.prod_nonneg fun j _ ↦
              Finset.sum_nonneg fun p hp ↦ hitsIndicator_nonneg (hw j p hp))
            (Finset.prod_le_prod₀
              (fun j _ ↦ Finset.sum_nonneg fun p hp ↦ hitsIndicator_nonneg (hw j p hp))
              fun j _ ↦ ?_)
            (by positivity)
          rw [Finset.sum_filter]
          refine Finset.sum_le_sum fun p hp ↦ ?_
          by_cases hh : hitsUnitCube r (a j p) (v j p) x
          · have hhb : hitBox j p m := ⟨x, hx, hxL, hh⟩
            simp [hhb]
          · rw [hitsIndicator_of_not_hits hh]
            split_ifs
            · exact le_rfl
            · exact le_rfl
        · simp only [hxL, ↓reduceIte]
          exact Real.rpow_nonneg (Finset.prod_nonneg fun j _ ↦
            Finset.sum_nonneg fun p hp ↦
              hitsIndicator_nonneg (hw j p (Finset.mem_filter.mp hp).1)) _
      have hih_step : ∀ m ∈ Fintype.piFinset (fun _ : Fin (n + 1) ↦ I),
          ∑ x ∈ subBox m,
            (∏ j : Fin (n + 1),
              ∑ p ∈ (T j).filter (fun p ↦ hitBox j p m),
                hitsIndicator r (a j p) (v j p) x (w j p)) ^
              ((1 : ℝ) / (n : ℝ)) ≤
          (((2 * (2 * L₀ + 1) + 1 : ℕ) : ℝ) ^ (n + 1) * ((5 : ℝ) ^ (n + 1)) ^ k) *
            (∏ j : Fin (n + 1), ∑ p ∈ T j, if hitBox j p m then w j p else 0) ^
              ((1 : ℝ) / (n : ℝ)) := by
        intro m _
        have h1 := ih s (fun i ↦ o i + m i * (s : ℤ)) hs_le
          (fun j ↦ (T j).filter (fun p ↦ hitBox j p m)) a v w
          (fun j p hp ↦ hw j p (Finset.mem_filter.mp hp).1)
          (fun j p hp ↦ hv j p (Finset.mem_filter.mp hp).1)
        refine h1.trans_eq ?_
        congr 1
        rw [prod_rpow_eq _ _ _ fun j _ ↦
          Finset.sum_nonneg fun p hp ↦ by split_ifs; exacts [hw j p hp, le_rfl]]
        refine Finset.prod_congr rfl fun j _ ↦ by rw [Finset.sum_filter]
      have hlw := column_loomis_whitney hn I T w hw hitBox 2 ?_
      · calc _ ≤ ∑ m ∈ Fintype.piFinset (fun _ : Fin (n + 1) ↦ I),
              (((2 * (2 * L₀ + 1) + 1 : ℕ) : ℝ) ^ (n + 1) * ((5 : ℝ) ^ (n + 1)) ^ k) *
                (∏ j : Fin (n + 1), ∑ p ∈ T j, if hitBox j p m then w j p else 0) ^
                  ((1 : ℝ) / (n : ℝ)) :=
            hsum_le.trans (Finset.sum_le_sum hih_step)
          _ = (((2 * (2 * L₀ + 1) + 1 : ℕ) : ℝ) ^ (n + 1) * ((5 : ℝ) ^ (n + 1)) ^ k) *
                ∑ m ∈ Fintype.piFinset (fun _ : Fin (n + 1) ↦ I),
                  (∏ j : Fin (n + 1), ∑ p ∈ T j, if hitBox j p m then w j p else 0) ^
                    ((1 : ℝ) / (n : ℝ)) := (Finset.mul_sum _ _ _).symm
          _ ≤ (((2 * (2 * L₀ + 1) + 1 : ℕ) : ℝ) ^ (n + 1) * ((5 : ℝ) ^ (n + 1)) ^ k) *
                (((2 * 2 + 1 : ℕ) : ℝ) ^ (n + 1) *
                  ∏ j : Fin (n + 1), (∑ p ∈ T j, w j p) ^ ((1 : ℝ) / (n : ℝ))) :=
            mul_le_mul_of_nonneg_left hlw (by positivity)
          _ = (((2 * (2 * L₀ + 1) + 1 : ℕ) : ℝ) ^ (n + 1) * ((5 : ℝ) ^ (n + 1)) ^ (k + 1)) *
                ∏ j : Fin (n + 1), (∑ p ∈ T j, w j p) ^ ((1 : ℝ) / (n : ℝ)) := by
            norm_num; ring
      · intro j p hp
        by_cases hex : ∃ m₀ ∈ Fintype.piFinset (fun _ : Fin (n + 1) ↦ I), hitBox j p m₀
        · rcases hex with ⟨m₀, _, x₀, hx₀_sub, hx₀_L, hhit₀⟩
          refine ⟨j.removeNth m₀, fun m _ hhit i ↦ ?_⟩
          rcases hhit with ⟨x, hx_sub, hx_L, hhitx⟩
          have hS : |(x j : ℝ) - (x₀ j : ℝ)| ≤ (L : ℝ) := by
            have h1 := (mem_intBox_iff.mp hx_L) j; have h2 := (mem_intBox_iff.mp hx₀_L) j
            have h1r : (o j : ℝ) ≤ x j ∧ (x j : ℝ) ≤ (o j : ℝ) + L :=
              ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2.le⟩
            have h2r : (o j : ℝ) ≤ x₀ j ∧ (x₀ j : ℝ) ≤ (o j : ℝ) + L :=
              ⟨by exact_mod_cast h2.1, by exact_mod_cast h2.2.le⟩
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          have hdrift := axis_tube_drift hθ_le (hv j p hp) hS hhitx hhit₀ (j.succAbove i)
            (Fin.succAbove_ne j i)
          have hMs : (L : ℝ) ≤ (M : ℝ) * (s : ℝ) := by exact_mod_cast hL_le_Ms
          have hs_r : 4 * r ≤ (s : ℝ) := h4r_le.trans (by exact_mod_cast hs_ge_L₀)
          have hM_r : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
          have hdrift_s : |(x (j.succAbove i) : ℝ) - (x₀ (j.succAbove i) : ℝ)| ≤ (s : ℝ) := by
            refine hdrift.trans ?_
            have h1 : 2 * ((L : ℝ) + 2 * r) * θ ≤ (s : ℝ) / 2 := by
              dsimp [θ]
              rw [show 2 * ((L : ℝ) + 2 * r) * (1 / (8 * (M : ℝ))) =
                ((L : ℝ) + 2 * r) / (4 * (M : ℝ)) by ring,
                div_le_div_iff₀ (by positivity) zero_lt_two]
              nlinarith
            linarith
          have hx_b := (mem_intBox_iff.mp hx_sub) (j.succAbove i)
          have hx₀_b := (mem_intBox_iff.mp hx₀_sub) (j.succAbove i)
          have hx_br : (o (j.succAbove i) : ℝ) + (m (j.succAbove i) : ℝ) * s ≤ x (j.succAbove i) ∧
              (x (j.succAbove i) : ℝ) < (o (j.succAbove i) : ℝ) + (m (j.succAbove i) : ℝ) * s + s :=
            ⟨by exact_mod_cast hx_b.1, by exact_mod_cast hx_b.2⟩
          have hx₀_br :
              (o (j.succAbove i) : ℝ) + (m₀ (j.succAbove i) : ℝ) * s ≤ x₀ (j.succAbove i) ∧
                (x₀ (j.succAbove i) : ℝ) <
                  (o (j.succAbove i) : ℝ) + (m₀ (j.succAbove i) : ℝ) * s + s :=
            ⟨by exact_mod_cast hx₀_b.1, by exact_mod_cast hx₀_b.2⟩
          have habs_x := abs_le.mp hdrift_s
          have hm_lt : |(j.removeNth m i : ℝ) - (j.removeNth m₀ i : ℝ)| < 2 := by
            simp only [Fin.removeNth]
            have hs_pos_r : (0 : ℝ) < s := by exact_mod_cast hs_pos
            rw [abs_lt]
            constructor <;> nlinarith
          have hm_int : |j.removeNth m i - j.removeNth m₀ i| < 2 := by
            exact_mod_cast hm_lt
          omega
        · exact ⟨0, fun m hm hhit ↦ absurd ⟨m, hm, hhit⟩ hex⟩

/-- Guth's scale-induction multilinear Kakeya inequality for nearly axis-aligned tube families
of radius `r > 0` in `ℝ^d` (`d ≥ 2`). -/
theorem multilinearKakeya_axis_aligned {d : ℕ} (hd : 2 ≤ d) {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    ∃ θ C : ℝ, 0 < θ ∧ 0 < C ∧ ∀ (L : ℕ) (o : Fin d → ℤ), 1 ≤ L →
      ∀ {ι : Fin d → Type*} (T : ∀ j, Finset (ι j))
        (a v : ∀ j, ι j → EuclideanSpace ℝ (Fin d))
        (w : ∀ j, ι j → ℝ),
        (∀ j, ∀ p ∈ T j, 0 ≤ w j p) →
        (∀ j, ∀ p ∈ T j, ∀ i : Fin d, |v j p i - (if i = j then 1 else 0)| ≤ θ) →
        ∑ x ∈ intBox o L,
          (∏ j : Fin d,
            ∑ p ∈ T j, hitsIndicator r (a j p) (v j p) x (w j p)) ^
              ((1 : ℝ) / ((d : ℝ) - 1)) ≤
        C * (L : ℝ) ^ ε *
          ∏ j : Fin d, (∑ p ∈ T j, w j p) ^ ((1 : ℝ) / ((d : ℝ) - 1)) := by
  rcases d with _ | n
  · omega
  have hn : 1 ≤ n := by omega
  let M : ℕ := max 2 ⌈((5 : ℝ) ^ (n + 1)) ^ (1 / ε)⌉₊
  have hM : 2 ≤ M := le_max_left _ _
  have hM_rpow : (5 : ℝ) ^ (n + 1) ≤ (M : ℝ) ^ ε := by
    have hM_ge : ⌈((5 : ℝ) ^ (n + 1)) ^ (1 / ε)⌉₊ ≤ M := le_max_right _ _
    have h1 : ((5 : ℝ) ^ (n + 1)) ^ (1 / ε) ≤ (M : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr hM_ge)
    calc (5 : ℝ) ^ (n + 1) = (((5 : ℝ) ^ (n + 1)) ^ (1 / ε)) ^ ε := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hε.ne', Real.rpow_one]
      _ ≤ (M : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) h1 hε.le
  let L₀ : ℕ := max 1 (⌈4 * r⌉₊)
  let θ : ℝ := 1 / (8 * (M : ℝ))
  let C : ℝ := ((2 * (2 * L₀ + 1) + 1 : ℕ) : ℝ) ^ (n + 1) * (5 : ℝ) ^ (n + 1)
  refine ⟨θ, C, by dsimp [θ]; positivity, by dsimp [C]; positivity, ?_⟩
  intro L o hL ι T a v w hw hv
  have hL₀_pos : 1 ≤ L₀ := le_max_left _ _
  let k : ℕ := Nat.clog M L
  have hL_le : L ≤ M ^ k * L₀ :=
    (Nat.le_pow_clog (by omega : 1 < M) L).trans (Nat.le_mul_of_pos_right _ hL₀_pos)
  have hmain := multilinearKakeya_axis_induct hn hr M hM k L o hL_le T a v w hw hv
  have hexp : ((5 : ℝ) ^ (n + 1)) ^ k ≤ (5 : ℝ) ^ (n + 1) * (L : ℝ) ^ ε := by
    rcases hk : Nat.clog M L with _ | k'
    · rw [show k = 0 from hk, pow_zero]
      have h1 : (1 : ℝ) ≤ (L : ℝ) ^ ε := Real.one_le_rpow (by exact_mod_cast hL) hε.le
      have h5 : (1 : ℝ) ≤ (5 : ℝ) ^ (n + 1) := one_le_pow₀ (by norm_num)
      nlinarith
    · have hL_gt1 : 1 < L := by
        by_contra hle
        have hL1 : L = 1 := by omega
        subst hL1
        simp at hk
      have hlt : M ^ k' < L := by
        have h := Nat.pow_pred_clog_lt_self M hL_gt1
        rwa [hk] at h
      have hMk_le : ((M : ℝ) ^ k') ^ ε ≤ (L : ℝ) ^ ε :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hlt.le) hε.le
      rw [show k = k' + 1 from hk]
      calc ((5 : ℝ) ^ (n + 1)) ^ (k' + 1)
          = (5 : ℝ) ^ (n + 1) * ((5 : ℝ) ^ (n + 1)) ^ k' := by rw [pow_succ, mul_comm]
        _ ≤ (5 : ℝ) ^ (n + 1) * ((M : ℝ) ^ ε) ^ k' :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hM_rpow k') (by positivity)
        _ = (5 : ℝ) ^ (n + 1) * ((M : ℝ) ^ k') ^ ε := by
            congr 1
            rw [← Real.rpow_natCast ((M : ℝ) ^ ε) k', ← Real.rpow_mul (Nat.cast_nonneg M),
              mul_comm, Real.rpow_mul (Nat.cast_nonneg M), Real.rpow_natCast (M : ℝ) k']
        _ ≤ (5 : ℝ) ^ (n + 1) * (L : ℝ) ^ ε :=
            mul_le_mul_of_nonneg_left hMk_le (by positivity)
  have hcast : ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) := by push_cast; ring
  rw [hcast]
  refine hmain.trans ?_
  calc (((2 * (2 * L₀ + 1) + 1 : ℕ) : ℝ) ^ (n + 1) * ((5 : ℝ) ^ (n + 1)) ^ k) *
        ∏ j : Fin (n + 1), (∑ p ∈ T j, w j p) ^ ((1 : ℝ) / (n : ℝ))
      ≤ (((2 * (2 * L₀ + 1) + 1 : ℕ) : ℝ) ^ (n + 1) * ((5 : ℝ) ^ (n + 1) * (L : ℝ) ^ ε)) *
        ∏ j : Fin (n + 1), (∑ p ∈ T j, w j p) ^ ((1 : ℝ) / (n : ℝ)) := by
        gcongr
        exact Finset.prod_nonneg fun j _ ↦
          Real.rpow_nonneg (Finset.sum_nonneg fun p hp ↦ hw j p hp) _
    _ = C * (L : ℝ) ^ ε *
        ∏ j : Fin (n + 1), (∑ p ∈ T j, w j p) ^ ((1 : ℝ) / (n : ℝ)) := by
        dsimp [C]; ring

/-! ### General $\nu$-Transversal Multilinear Kakeya via Linear Pullback -/

/-- Entrywise bound on the inverse of a matrix whose columns are unit vectors with `|det| ≥ ν`. -/
private lemma abs_inv_entry_le_of_unit_cols {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} {ν : ℝ}
    (hν : 0 < ν) (hdet : ν ≤ |M.det|) (hcol : ∀ i j : Fin d, |M i j| ≤ 1) (i j : Fin d) :
    |M⁻¹ i j| ≤ ((Nat.factorial d : ℕ) : ℝ) / ν := by
  have hdet_ne : M.det ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hdet; linarith
  have hinv : M⁻¹ = M.det⁻¹ • M.adjugate := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [hinv, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_inv, inv_mul_eq_div]
  have hadj : |M.adjugate i j| ≤ (Nat.factorial d : ℝ) := by
    rw [Matrix.adjugate_apply, Matrix.det_apply]
    calc |∑ σ : Equiv.Perm (Fin d),
            Equiv.Perm.sign σ • ∏ k, (M.updateRow j (Pi.single i 1)) (σ k) k|
        ≤ ∑ σ : Equiv.Perm (Fin d),
            |Equiv.Perm.sign σ • ∏ k, (M.updateRow j (Pi.single i 1)) (σ k) k| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin d), (1 : ℝ) := by
          refine Finset.sum_le_sum fun σ _ ↦ ?_
          rw [Units.smul_def, zsmul_eq_mul, abs_mul, Finset.abs_prod]
          have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
          rw [hsign, one_mul]
          refine Finset.prod_le_one₀ (fun k _ ↦ abs_nonneg _) fun k _ ↦ ?_
          by_cases hk : σ k = j
          · rw [hk, Matrix.updateRow_self]; by_cases hki : k = i <;> simp [hki]
          · rw [Matrix.updateRow_ne hk]; exact hcol (σ k) k
      _ = (Nat.factorial d : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            nsmul_eq_mul, mul_one]
  calc |M.adjugate i j| / |M.det| ≤ (Nat.factorial d : ℝ) / |M.det| :=
        div_le_div_of_nonneg_right hadj (abs_nonneg _)
    _ ≤ (Nat.factorial d : ℝ) / ν :=
        div_le_div_of_nonneg_left (by positivity) hν hdet

/-- Subadditivity of `x ↦ x ^ r` for `0 < r ≤ 1` on two nonnegative reals. -/
private lemma add_rpow_le_rpow_add {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (a + b) ^ r ≤ a ^ r + b ^ r := by
  by_cases hab : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha0, hb0, Real.zero_rpow hr0.ne']
  · have hab_pos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab)
    have hdiv : ∀ x : ℝ, 0 ≤ x → x ≤ a + b → x / (a + b) ≤ (x / (a + b)) ^ r := fun x hx hle ↦ by
      by_cases hx0 : x = 0
      · simp [hx0, Real.zero_rpow hr0.ne']
      · have hpos : 0 < x / (a + b) := div_pos (lt_of_le_of_ne hx (Ne.symm hx0)) hab_pos
        calc x / (a + b) = (x / (a + b)) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (x / (a + b)) ^ r :=
            Real.rpow_le_rpow_of_exponent_ge hpos ((div_le_one hab_pos).mpr hle) hr1
    have h1 := hdiv a ha (by linarith)
    have h2 := hdiv b hb (by linarith)
    have hsum : 1 ≤ (a / (a + b)) ^ r + (b / (a + b)) ^ r := by
      have : a / (a + b) + b / (a + b) = 1 := by field_simp [hab_pos.ne']
      linarith
    have hmul := mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg hab_pos.le r)
    rw [one_mul, add_mul,
      ← Real.mul_rpow (div_nonneg ha hab_pos.le) hab_pos.le,
      ← Real.mul_rpow (div_nonneg hb hab_pos.le) hab_pos.le,
      div_mul_cancel₀ _ hab_pos.ne', div_mul_cancel₀ _ hab_pos.ne'] at hmul
    exact hmul

/-- Subadditivity of `x ↦ x ^ r` for `0 < r ≤ 1` on finite sums of nonnegative reals. -/
private lemma rpow_sum_le_sum_rpow {α : Type*} (s : Finset α) {f : α → ℝ}
    (hf : ∀ x ∈ s, 0 ≤ f x) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (∑ x ∈ s, f x) ^ r ≤ ∑ x ∈ s, (f x) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hr0.ne']
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∑ x ∈ s, f x := Finset.sum_nonneg fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    have h2 : (f a + ∑ x ∈ s, f x) ^ r ≤ f a ^ r + (∑ x ∈ s, f x) ^ r :=
      add_rpow_le_rpow_add hfa hfs hr0 hr1
    linarith [ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)]

/-- General $\nu$-transversal multilinear Kakeya inequality in $\mathbb{R}^d$ ($d \ge 2$):
for every $\nu, \varepsilon, r > 0$, there exists $C = C(d, \nu, \varepsilon, r) > 0$ such that
for every $S \ge 1$ and every $d$-tuple of weighted families of radius-$r$ unit-direction tubes
satisfying $\lvert \det(v_1, \dots, v_d) \rvert \ge \nu$ across all $d$-tuples,
$\sum_{k \in \{0, \dots, S - 1\}^d} \bigl(\prod_{j = 1}^d \sum_{T \in \mathcal{T}_j} w_T
\mathbf{1}_{T \cap Q_k \ne \emptyset}\bigr)^{1 / (d - 1)} \le C S^\varepsilon \prod_{j = 1}^d
\bigl(\sum_{T \in \mathcal{T}_j} w_T\bigr)^{1 / (d - 1)}$. -/
theorem multilinearKakeya_transversal {d : ℕ} (hd : 2 ≤ d) {ν ε r : ℝ}
    (hν : 0 < ν) (hε : 0 < ε) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : ℕ), 1 ≤ S →
      ∀ {ι : Fin d → Type*} (T : ∀ j, Finset (ι j))
        (a v : ∀ j, ι j → EuclideanSpace ℝ (Fin d))
        (w : ∀ j, ι j → ℝ),
        (∀ j, ∀ p ∈ T j, 0 ≤ w j p) →
        (∀ j, ∀ p ∈ T j, ‖v j p‖ = 1) →
        (∀ (p : ∀ j, ι j), (∀ j, p j ∈ T j) →
          ν ≤ |(Matrix.of fun i j ↦ v j (p j) i).det|) →
        ∑ k : Fin d → Fin S,
          (∏ j : Fin d,
            ∑ p ∈ T j, hitsIndicator r (a j p) (v j p) (fun i ↦ (k i : ℤ)) (w j p)) ^
              ((1 : ℝ) / ((d : ℝ) - 1)) ≤
          C * (S : ℝ) ^ ε *
            ∏ j : Fin d, (∑ p ∈ T j, w j p) ^ ((1 : ℝ) / ((d : ℝ) - 1)) := by
  classical
  let B : ℝ := (d : ℝ) * ((Nat.factorial d : ℕ) : ℝ) / ν
  have hB_pos : 0 < B := by dsimp [B]; positivity
  let r' : ℝ := B * r + 1
  have hr'_pos : 0 < r' := by dsimp [r']; positivity
  obtain ⟨θ, C₀, hθ_pos, hC₀_pos, haxis⟩ := multilinearKakeya_axis_aligned hd hε hr'_pos
  let δ_cov : ℝ := θ / (2 * B)
  have hδ_pos : 0 < δ_cov := by dsimp [δ_cov]; positivity
  have hcomp : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    isCompact_sphere 0 1
  obtain ⟨U, hU_cov⟩ := hcomp.elim_finite_subcover
    (fun u : EuclideanSpace ℝ (Fin d) ↦ Metric.ball u (δ_cov / 2))
    (fun _ ↦ Metric.isOpen_ball)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (by positivity)⟩)
  let K_lat : ℕ := (2 * d + 1) ^ d
  let L_mult : ℕ := ⌈2 * B + 2⌉₊
  have hLm_pos : 1 ≤ L_mult := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  let C_tot : ℝ :=
    ((U.card : ℝ) ^ d + 1) * (K_lat : ℝ) * C₀ * (L_mult : ℝ) ^ ε
  refine ⟨C_tot, by dsimp [C_tot]; positivity, ?_⟩
  intro S hS ι T a v w hw hv hdet
  have hU_mem : ∀ j, ∀ p ∈ T j, ∃ u ∈ U, ‖v j p - u‖ < δ_cov / 2 := by
    intro j p hp
    have hv1 : v j p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      simp [hv j p hp]
    rcases Set.mem_iUnion₂.mp (hU_cov hv1) with ⟨u, hu, hball⟩
    exact ⟨u, hu, by simpa [Metric.mem_ball, dist_eq_norm] using hball⟩
  let capOf : ∀ j, ι j → EuclideanSpace ℝ (Fin d) := fun j p ↦
    if hp : p ∈ T j then (hU_mem j p hp).choose else 0
  have hcap_mem : ∀ j, ∀ p ∈ T j, capOf j p ∈ U ∧ ‖v j p - capOf j p‖ < δ_cov / 2 := by
    intro j p hp
    simp only [capOf, hp, ↓reduceDIte]
    exact (hU_mem j p hp).choose_spec
  let Tsub : ∀ j, EuclideanSpace ℝ (Fin d) → Finset (ι j) := fun j u ↦
    (T j).filter fun p ↦ capOf j p = u
  have hpart : ∀ j, ∀ (f : ι j → ℝ),
      ∑ p ∈ T j, f p = ∑ u ∈ U, ∑ p ∈ Tsub j u, f p := by
    intro j f
    rw [← Finset.sum_fiberwise_of_maps_to (g := capOf j) (t := U)
      (fun p hp ↦ (hcap_mem j p hp).1)]
  let Ud := Fintype.piFinset (fun _ : Fin d ↦ U)
  have hexpand : ∀ k : Fin d → Fin S,
      (∏ j : Fin d, ∑ p ∈ T j, hitsIndicator r (a j p) (v j p) (fun i ↦ (k i : ℤ)) (w j p)) ^
        ((1 : ℝ) / ((d : ℝ) - 1)) ≤
      ∑ u ∈ Ud,
        (∏ j : Fin d, ∑ p ∈ Tsub j (u j),
          hitsIndicator r (a j p) (v j p) (fun i ↦ (k i : ℤ)) (w j p)) ^
            ((1 : ℝ) / ((d : ℝ) - 1)) := by
    intro k
    have hprod_eq : ∏ j : Fin d, ∑ p ∈ T j,
          hitsIndicator r (a j p) (v j p) (fun i ↦ (k i : ℤ)) (w j p) =
        ∑ u ∈ Ud, ∏ j : Fin d, ∑ p ∈ Tsub j (u j),
          hitsIndicator r (a j p) (v j p) (fun i ↦ (k i : ℤ)) (w j p) := by
      simp_rw [hpart]
      have h1 : ∏ j : Fin d, ∑ u ∈ U, ∑ p ∈ Tsub j u,
            hitsIndicator r (a j p) (v j p) (fun i ↦ (k i : ℤ)) (w j p) =
          ∏ j : Fin d, ∑ u : {x // x ∈ U}, ∑ p ∈ Tsub j u.val,
            hitsIndicator r (a j p) (v j p) (fun i ↦ (k i : ℤ)) (w j p) := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_coe_sort U]
      rw [h1, Fintype.prod_sum]
      refine Finset.sum_bij (fun f _ j ↦ (f j).val)
        (fun f _ ↦ Fintype.mem_piFinset.mpr fun j ↦ (f j).property)
        (fun f₁ _ f₂ _ h ↦ funext fun j ↦ Subtype.ext (congr_fun h j))
        (fun u hu ↦ ⟨fun j ↦ ⟨u j, Fintype.mem_piFinset.mp hu j⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hprod_eq]
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    have hd1_le : (1 : ℝ) / ((d : ℝ) - 1) ≤ 1 := (div_le_one hd1_pos).mpr (by linarith)
    exact rpow_sum_le_sum_rpow Ud
      (fun u _ ↦ Finset.prod_nonneg fun j _ ↦
        Finset.sum_nonneg fun p hp ↦ hitsIndicator_nonneg (hw j p (Finset.mem_filter.mp hp).1))
      (by positivity) hd1_le
  have htuple : ∀ u ∈ Ud,
      ∑ k : Fin d → Fin S,
        (∏ j : Fin d, ∑ p ∈ Tsub j (u j),
          hitsIndicator r (a j p) (v j p) (fun i ↦ (k i : ℤ)) (w j p)) ^
            ((1 : ℝ) / ((d : ℝ) - 1)) ≤
      (K_lat : ℝ) * C₀ * (L_mult : ℝ) ^ ε * (S : ℝ) ^ ε *
        ∏ j : Fin d, (∑ p ∈ T j, w j p) ^ ((1 : ℝ) / ((d : ℝ) - 1)) := by
    intro u hu
    by_cases hne : ∀ j : Fin d, (Tsub j (u j)).Nonempty
    · let p₀ : ∀ j : Fin d, ι j := fun j ↦ (hne j).choose
      have hp₀_sub : ∀ j, p₀ j ∈ Tsub j (u j) := fun j ↦ (hne j).choose_spec
      have hp₀_T : ∀ j, p₀ j ∈ T j := fun j ↦ (Finset.mem_filter.mp (hp₀_sub j)).1
      let M : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ v j (p₀ j) i
      have hM_det : ν ≤ |M.det| := hdet p₀ hp₀_T
      have hM_det_ne : M.det ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hM_det; linarith
      have hM_col : ∀ i j : Fin d, |M i j| ≤ 1 := fun i j ↦ by
        have h := PiLp.norm_apply_le (v j (p₀ j)) i
        rw [hv j (p₀ j) (hp₀_T j), Real.norm_eq_abs] at h
        exact h
      have hMinv_entry : ∀ i j : Fin d, |M⁻¹ i j| ≤ ((Nat.factorial d : ℕ) : ℝ) / ν :=
        abs_inv_entry_le_of_unit_cols hν hM_det hM_col
      have hMinv_linf : ∀ (z : Fin d → ℝ) (R : ℝ), 0 ≤ R → (∀ i, |z i| ≤ R) →
          ∀ i, |(M⁻¹ *ᵥ z) i| ≤ B * R := by
        intro z R hR hz i
        rw [Matrix.mulVec, dotProduct]
        calc |∑ j : Fin d, M⁻¹ i j * z j| ≤ ∑ j : Fin d, |M⁻¹ i j * z j| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin d, (((Nat.factorial d : ℕ) : ℝ) / ν * R) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [abs_mul]
              exact mul_le_mul (hMinv_entry i j) (hz j) (abs_nonneg _) (by positivity)
          _ = B * R := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              dsimp [B]; ring
      let a' : ∀ j, ι j → EuclideanSpace ℝ (Fin d) :=
        fun j p ↦ WithLp.toLp 2 (M⁻¹ *ᵥ (WithLp.ofLp (a j p)))
      let v' : ∀ j, ι j → EuclideanSpace ℝ (Fin d) :=
        fun j p ↦ WithLp.toLp 2 (M⁻¹ *ᵥ (WithLp.ofLp (v j p)))
      have hv'_close : ∀ j, ∀ p ∈ Tsub j (u j),
          ∀ i : Fin d, |v' j p i - (if i = j then 1 else 0)| ≤ θ := by
        intro j p hp i
        have hpT : p ∈ T j := (Finset.mem_filter.mp hp).1
        have hcap1 : capOf j p = u j := (Finset.mem_filter.mp hp).2
        have hcap0 : capOf j (p₀ j) = u j := (Finset.mem_filter.mp (hp₀_sub j)).2
        have hvdiff : ‖v j p - v j (p₀ j)‖ < δ_cov := by
          have h1 := (hcap_mem j p hpT).2; rw [hcap1] at h1
          have h2 := (hcap_mem j (p₀ j) (hp₀_T j)).2; rw [hcap0] at h2
          calc ‖v j p - v j (p₀ j)‖ = ‖(v j p - u j) - (v j (p₀ j) - u j)‖ := by abel_nf
            _ ≤ ‖v j p - u j‖ + ‖v j (p₀ j) - u j‖ := norm_sub_le _ _
            _ < δ_cov / 2 + δ_cov / 2 := add_lt_add h1 h2
            _ = δ_cov := add_halves δ_cov
        have hMinv_col : (M⁻¹ *ᵥ WithLp.ofLp (v j (p₀ j))) i = if i = j then 1 else 0 := by
          have h1 : WithLp.ofLp (v j (p₀ j)) = M *ᵥ Pi.single j 1 := by
            ext l; simp [M, Matrix.mulVec_single]
          rw [h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM_det_ne),
            Matrix.one_mulVec, Pi.single_apply]
        have hsub_eq : v' j p i - (if i = j then 1 else 0) =
            (M⁻¹ *ᵥ (fun l ↦ v j p l - v j (p₀ j) l)) i := by
          rw [← hMinv_col]
          change (M⁻¹ *ᵥ WithLp.ofLp (v j p)) i - (M⁻¹ *ᵥ WithLp.ofLp (v j (p₀ j))) i = _
          rw [← Pi.sub_apply, ← Matrix.mulVec_sub]; rfl
        rw [hsub_eq]
        have hcoord : ∀ l, |v j p l - v j (p₀ j) l| ≤ δ_cov := fun l ↦ by
          have h := PiLp.norm_apply_le (v j p - v j (p₀ j)) l
          simpa [Real.norm_eq_abs] using h.trans hvdiff.le
        calc |(M⁻¹ *ᵥ (fun l ↦ v j p l - v j (p₀ j) l)) i| ≤ B * δ_cov :=
              hMinv_linf _ δ_cov hδ_pos.le hcoord i
          _ = θ / 2 := by dsimp [δ_cov]; field_simp [hB_pos.ne']
          _ ≤ θ := by linarith
      let φ : (Fin d → Fin S) → (Fin d → ℤ) :=
        fun k i ↦ ⌊(M⁻¹ *ᵥ fun l ↦ ((k l : ℕ) : ℝ)) i⌋
      let L : ℕ := L_mult * S
      let o : Fin d → ℤ := fun _ ↦ -(⌈B * (S : ℝ)⌉₊ : ℤ) - 1
      have hφ_mem : ∀ k : Fin d → Fin S, φ k ∈ intBox o L := by
        intro k
        rw [mem_intBox_iff]
        intro i
        have hk_le : ∀ l, |((k l : ℕ) : ℝ)| ≤ (S : ℝ) := fun l ↦ by
          rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast (k l).isLt.le
        have hMv := abs_le.mp (hMinv_linf _ (S : ℝ) (Nat.cast_nonneg _) hk_le i)
        have hfl_le : (φ k i : ℝ) ≤ (M⁻¹ *ᵥ fun l ↦ ((k l : ℕ) : ℝ)) i := Int.floor_le _
        have hfl_gt : (M⁻¹ *ᵥ fun l ↦ ((k l : ℕ) : ℝ)) i - 1 < (φ k i : ℝ) := by
          linarith [Int.lt_floor_add_one ((M⁻¹ *ᵥ fun l ↦ ((k l : ℕ) : ℝ)) i)]
        have hceil_ge : B * (S : ℝ) ≤ (⌈B * (S : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
        have hceil_lt : (⌈B * (S : ℝ)⌉₊ : ℝ) < B * (S : ℝ) + 1 :=
          Nat.ceil_lt_add_one (by positivity)
        have hL_ge : 2 * B * (S : ℝ) + 2 * (S : ℝ) ≤ (L : ℝ) := by
          have : (2 * B + 2) * (S : ℝ) ≤ (L_mult : ℝ) * (S : ℝ) :=
            mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _)
          dsimp [L]; push_cast; linarith
        have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
        constructor
        · have : (o i : ℝ) ≤ (φ k i : ℝ) := by dsimp [o]; push_cast; linarith
          exact_mod_cast this
        · have : (φ k i : ℝ) < (o i : ℝ) + (L : ℝ) := by dsimp [o]; push_cast; linarith
          exact_mod_cast this
      have hfiber_card : ∀ x : Fin d → ℤ,
          (Finset.univ.filter fun k : Fin d → Fin S ↦ φ k = x).card ≤ K_lat := by
        intro x
        by_cases hex : (Finset.univ.filter fun k : Fin d → Fin S ↦ φ k = x).Nonempty
        · rcases hex with ⟨k₀, hk₀⟩
          have hk₀_eq : φ k₀ = x := (Finset.mem_filter.mp hk₀).2
          let emb : (Fin d → Fin S) → (Fin d → ℤ) := fun k i ↦ (k i : ℤ)
          have hemb_inj : Function.Injective emb := fun k₁ k₂ h ↦ funext fun i ↦ by
            have h' : (k₁ i : ℤ) = (k₂ i : ℤ) := congr_fun h i
            exact Fin.ext (by omega)
          have hsub : (Finset.univ.filter fun k : Fin d → Fin S ↦ φ k = x).image emb ⊆
              Fintype.piFinset fun i : Fin d ↦
                Finset.Icc ((k₀ i : ℤ) - (d : ℤ)) ((k₀ i : ℤ) + (d : ℤ)) := by
            intro z hz
            rcases Finset.mem_image.mp hz with ⟨k, hk, rfl⟩
            have hk_eq : φ k = φ k₀ := (Finset.mem_filter.mp hk).2.trans hk₀_eq.symm
            rw [Fintype.mem_piFinset]
            intro i
            have hdiff_Mv : ∀ l, |(M⁻¹ *ᵥ fun m ↦ ((k m : ℕ) : ℝ) - ((k₀ m : ℕ) : ℝ)) l| < 1 := by
              intro l
              have h1 : (φ k l : ℝ) ≤ (M⁻¹ *ᵥ fun m ↦ ((k m : ℕ) : ℝ)) l ∧
                  (M⁻¹ *ᵥ fun m ↦ ((k m : ℕ) : ℝ)) l < (φ k l : ℝ) + 1 :=
                ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
              have h2 : (φ k₀ l : ℝ) ≤ (M⁻¹ *ᵥ fun m ↦ ((k₀ m : ℕ) : ℝ)) l ∧
                  (M⁻¹ *ᵥ fun m ↦ ((k₀ m : ℕ) : ℝ)) l < (φ k₀ l : ℝ) + 1 :=
                ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
              have heq_l : (φ k l : ℝ) = (φ k₀ l : ℝ) := by rw [hk_eq]
              have hmul : (M⁻¹ *ᵥ fun m ↦ ((k m : ℕ) : ℝ) - ((k₀ m : ℕ) : ℝ)) l =
                  (M⁻¹ *ᵥ fun m ↦ ((k m : ℕ) : ℝ)) l - (M⁻¹ *ᵥ fun m ↦ ((k₀ m : ℕ) : ℝ)) l := by
                rw [← Pi.sub_apply, ← Matrix.mulVec_sub]; rfl
              rw [hmul, abs_lt]; constructor <;> linarith
            have hk_diff : |((k i : ℕ) : ℝ) - ((k₀ i : ℕ) : ℝ)| ≤ (d : ℝ) := by
              have hmul : ((k i : ℕ) : ℝ) - ((k₀ i : ℕ) : ℝ) =
                  (M *ᵥ (M⁻¹ *ᵥ fun m ↦ ((k m : ℕ) : ℝ) - ((k₀ m : ℕ) : ℝ))) i := by
                rw [Matrix.mulVec_mulVec,
                  Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM_det_ne),
                  Matrix.one_mulVec]
              rw [hmul, Matrix.mulVec, dotProduct]
              calc |∑ l : Fin d, M i l * (M⁻¹ *ᵥ fun m ↦ ((k m : ℕ) : ℝ) - ((k₀ m : ℕ) : ℝ)) l|
                  ≤ ∑ l : Fin d, |M i l * (M⁻¹ *ᵥ fun m ↦ ((k m : ℕ) : ℝ) - ((k₀ m : ℕ) : ℝ)) l| :=
                    Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ _l : Fin d, (1 : ℝ) := by
                    refine Finset.sum_le_sum fun l _ ↦ ?_
                    rw [abs_mul]
                    exact (mul_le_mul (hM_col i l) (hdiff_Mv l).le (abs_nonneg _) zero_le_one).trans
                      (by norm_num)
                _ = (d : ℝ) := by simp
            have hk_int : |(k i : ℤ) - (k₀ i : ℤ)| ≤ (d : ℤ) := by exact_mod_cast hk_diff
            have habs := abs_le.mp hk_int
            dsimp [emb]
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          calc (Finset.univ.filter fun k : Fin d → Fin S ↦ φ k = x).card
              = ((Finset.univ.filter fun k : Fin d → Fin S ↦ φ k = x).image emb).card :=
                (Finset.card_image_of_injective _ hemb_inj).symm
            _ ≤ (Fintype.piFinset fun i : Fin d ↦
                  Finset.Icc ((k₀ i : ℤ) - (d : ℤ)) ((k₀ i : ℤ) + (d : ℤ))).card :=
                Finset.card_le_card hsub
            _ = K_lat := by
                rw [Fintype.card_piFinset]
                have hcard : ∀ i : Fin d,
                    (((k₀ i : ℤ) + (d : ℤ)) + 1 - ((k₀ i : ℤ) - (d : ℤ))).toNat = 2 * d + 1 :=
                  fun i ↦ by omega
                simp [Int.card_Icc, K_lat, hcard]
        · rw [Finset.not_nonempty_iff_eq_empty.mp hex, Finset.card_empty]; exact Nat.zero_le _
      have hinc : ∀ j, ∀ p ∈ Tsub j (u j), ∀ k : Fin d → Fin S,
          hitsUnitCube r (a j p) (v j p) (fun i ↦ (k i : ℤ)) →
          hitsUnitCube r' (a' j p) (v' j p) (φ k) := by
        intro j p _ k ⟨t, ht⟩
        refine ⟨t, fun i ↦ ?_⟩
        have hfl : |(φ k i : ℝ) - (M⁻¹ *ᵥ fun l ↦ ((k l : ℕ) : ℝ)) i| ≤ 1 := by
          rw [abs_le]
          exact ⟨by linarith [Int.lt_floor_add_one ((M⁻¹ *ᵥ fun l ↦ ((k l : ℕ) : ℝ)) i)],
                 by linarith [Int.floor_le ((M⁻¹ *ᵥ fun l ↦ ((k l : ℕ) : ℝ)) i)]⟩
        have hlin : (M⁻¹ *ᵥ fun l ↦ ((k l : ℕ) : ℝ)) i - (a' j p i + t * v' j p i) =
            (M⁻¹ *ᵥ fun l ↦ ((k l : ℕ) : ℝ) - (a j p l + t * v j p l)) i := by
          change (M⁻¹ *ᵥ fun l ↦ ((k l : ℕ) : ℝ)) i -
              ((M⁻¹ *ᵥ WithLp.ofLp (a j p)) i + t * (M⁻¹ *ᵥ WithLp.ofLp (v j p)) i) = _
          have h1 : (fun l ↦ ((k l : ℕ) : ℝ) - (a j p l + t * v j p l)) =
              (fun l ↦ ((k l : ℕ) : ℝ)) - (WithLp.ofLp (a j p) + t • WithLp.ofLp (v j p)) := rfl
          rw [h1, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul]
          simp
        have hdiff : |(M⁻¹ *ᵥ fun l ↦ ((k l : ℕ) : ℝ)) i - (a' j p i + t * v' j p i)| ≤ B * r := by
          rw [hlin]
          exact hMinv_linf _ r hr.le (fun l ↦ by simpa using ht l) i
        have htri : |(φ k i : ℝ) - (a' j p i + t * v' j p i)| ≤
            |(φ k i : ℝ) - (M⁻¹ *ᵥ fun l ↦ ((k l : ℕ) : ℝ)) i| +
              |(M⁻¹ *ᵥ fun l ↦ ((k l : ℕ) : ℝ)) i - (a' j p i + t * v' j p i)| := by
          simpa [sub_add_sub_cancel] using abs_add_le
            ((φ k i : ℝ) - (M⁻¹ *ᵥ fun l ↦ ((k l : ℕ) : ℝ)) i)
            ((M⁻¹ *ᵥ fun l ↦ ((k l : ℕ) : ℝ)) i - (a' j p i + t * v' j p i))
        dsimp [r']; linarith
      have hgroup : ∑ k : Fin d → Fin S,
            (∏ j : Fin d, ∑ p ∈ Tsub j (u j),
              hitsIndicator r (a j p) (v j p) (fun i ↦ (k i : ℤ)) (w j p)) ^
                ((1 : ℝ) / ((d : ℝ) - 1)) ≤
          (K_lat : ℝ) * ∑ x ∈ intBox o L,
            (∏ j : Fin d, ∑ p ∈ Tsub j (u j),
              hitsIndicator r' (a' j p) (v' j p) x (w j p)) ^
                ((1 : ℝ) / ((d : ℝ) - 1)) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := φ) (t := intBox o L)
          (fun k _ ↦ hφ_mem k), Finset.mul_sum]
        refine Finset.sum_le_sum fun x _ ↦ ?_
        calc ∑ k ∈ Finset.univ.filter (fun k : Fin d → Fin S ↦ φ k = x),
              (∏ j : Fin d, ∑ p ∈ Tsub j (u j),
                hitsIndicator r (a j p) (v j p) (fun i ↦ (k i : ℤ)) (w j p)) ^
                  ((1 : ℝ) / ((d : ℝ) - 1))
            ≤ ∑ _k ∈ Finset.univ.filter (fun k : Fin d → Fin S ↦ φ k = x),
              (∏ j : Fin d, ∑ p ∈ Tsub j (u j),
                hitsIndicator r' (a' j p) (v' j p) x (w j p)) ^
                  ((1 : ℝ) / ((d : ℝ) - 1)) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hkx : φ k = x := (Finset.mem_filter.mp hk).2
              refine Real.rpow_le_rpow
                (Finset.prod_nonneg fun j _ ↦ Finset.sum_nonneg fun p hp ↦
                  hitsIndicator_nonneg (hw j p (Finset.mem_filter.mp hp).1))
                (Finset.prod_le_prod₀
                  (fun j _ ↦ Finset.sum_nonneg fun p hp ↦
                    hitsIndicator_nonneg (hw j p (Finset.mem_filter.mp hp).1))
                  fun j _ ↦ Finset.sum_le_sum fun p hp ↦ by
                    by_cases hh : hitsUnitCube r (a j p) (v j p) (fun i ↦ (k i : ℤ))
                    · rw [hitsIndicator_of_hits hh, hitsIndicator_of_hits (hkx ▸ hinc j p hp k hh)]
                    · rw [hitsIndicator_of_not_hits hh]
                      exact hitsIndicator_nonneg (hw j p (Finset.mem_filter.mp hp).1))
                (by
                  have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
                  exact div_nonneg zero_le_one (by linarith))
          _ = ((Finset.univ.filter fun k : Fin d → Fin S ↦ φ k = x).card : ℝ) *
              (∏ j : Fin d, ∑ p ∈ Tsub j (u j),
                hitsIndicator r' (a' j p) (v' j p) x (w j p)) ^
                  ((1 : ℝ) / ((d : ℝ) - 1)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (K_lat : ℝ) *
              (∏ j : Fin d, ∑ p ∈ Tsub j (u j),
                hitsIndicator r' (a' j p) (v' j p) x (w j p)) ^
                  ((1 : ℝ) / ((d : ℝ) - 1)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hfiber_card x)
                (Real.rpow_nonneg (Finset.prod_nonneg fun j _ ↦
                  Finset.sum_nonneg fun p hp ↦
                    hitsIndicator_nonneg (hw j p (Finset.mem_filter.mp hp).1)) _)
      have hax := haxis L o (Nat.mul_pos hLm_pos hS) (fun j ↦ Tsub j (u j)) a' v' w
        (fun j p hp ↦ hw j p (Finset.mem_filter.mp hp).1) hv'_close
      have hsub_w : ∏ j : Fin d, (∑ p ∈ Tsub j (u j), w j p) ^ ((1 : ℝ) / ((d : ℝ) - 1)) ≤
          ∏ j : Fin d, (∑ p ∈ T j, w j p) ^ ((1 : ℝ) / ((d : ℝ) - 1)) := by
        refine Finset.prod_le_prod₀
          (fun j _ ↦ Real.rpow_nonneg
            (Finset.sum_nonneg fun p hp ↦ hw j p (Finset.mem_filter.mp hp).1) _)
          fun j _ ↦ Real.rpow_le_rpow
            (Finset.sum_nonneg fun p hp ↦ hw j p (Finset.mem_filter.mp hp).1)
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun p hp _ ↦ hw j p hp)
            (by
              have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
              exact div_nonneg zero_le_one (by linarith))
      calc _ ≤ (K_lat : ℝ) * (C₀ * (L : ℝ) ^ ε *
              ∏ j : Fin d, (∑ p ∈ Tsub j (u j), w j p) ^ ((1 : ℝ) / ((d : ℝ) - 1))) :=
            hgroup.trans (mul_le_mul_of_nonneg_left hax (Nat.cast_nonneg _))
        _ ≤ (K_lat : ℝ) * (C₀ * (L : ℝ) ^ ε *
              ∏ j : Fin d, (∑ p ∈ T j, w j p) ^ ((1 : ℝ) / ((d : ℝ) - 1))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsub_w (by positivity))
              (Nat.cast_nonneg _)
        _ = (K_lat : ℝ) * C₀ * (L_mult : ℝ) ^ ε * (S : ℝ) ^ ε *
              ∏ j : Fin d, (∑ p ∈ T j, w j p) ^ ((1 : ℝ) / ((d : ℝ) - 1)) := by
            have hLpow : (L : ℝ) ^ ε = (L_mult : ℝ) ^ ε * (S : ℝ) ^ ε := by
              dsimp [L]; rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
            rw [hLpow]; ring
    · push Not at hne
      rcases hne with ⟨j₀, hj₀⟩
      have hzero : ∑ k : Fin d → Fin S,
            (∏ j : Fin d, ∑ p ∈ Tsub j (u j),
              hitsIndicator r (a j p) (v j p) (fun i ↦ (k i : ℤ)) (w j p)) ^
                ((1 : ℝ) / ((d : ℝ) - 1)) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])]
        have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        exact Real.zero_rpow (one_div_ne_zero (by linarith))
      rw [hzero]
      exact mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ ↦
        Real.rpow_nonneg (Finset.sum_nonneg fun p hp ↦ hw j p hp) _)
  calc ∑ k : Fin d → Fin S,
        (∏ j : Fin d, ∑ p ∈ T j, hitsIndicator r (a j p) (v j p) (fun i ↦ (k i : ℤ)) (w j p)) ^
          ((1 : ℝ) / ((d : ℝ) - 1))
      ≤ ∑ k : Fin d → Fin S, ∑ u ∈ Ud,
        (∏ j : Fin d, ∑ p ∈ Tsub j (u j),
          hitsIndicator r (a j p) (v j p) (fun i ↦ (k i : ℤ)) (w j p)) ^
            ((1 : ℝ) / ((d : ℝ) - 1)) := Finset.sum_le_sum fun k _ ↦ hexpand k
    _ = ∑ u ∈ Ud, ∑ k : Fin d → Fin S,
        (∏ j : Fin d, ∑ p ∈ Tsub j (u j),
          hitsIndicator r (a j p) (v j p) (fun i ↦ (k i : ℤ)) (w j p)) ^
            ((1 : ℝ) / ((d : ℝ) - 1)) := Finset.sum_comm
    _ ≤ ∑ _u ∈ Ud,
        ((K_lat : ℝ) * C₀ * (L_mult : ℝ) ^ ε * (S : ℝ) ^ ε *
          ∏ j : Fin d, (∑ p ∈ T j, w j p) ^ ((1 : ℝ) / ((d : ℝ) - 1))) :=
        Finset.sum_le_sum htuple
    _ = (U.card : ℝ) ^ d * ((K_lat : ℝ) * C₀ * (L_mult : ℝ) ^ ε * (S : ℝ) ^ ε *
          ∏ j : Fin d, (∑ p ∈ T j, w j p) ^ ((1 : ℝ) / ((d : ℝ) - 1))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        congr 1
        dsimp [Ud]; rw [Fintype.card_piFinset]; simp
    _ ≤ C_tot * (S : ℝ) ^ ε *
          ∏ j : Fin d, (∑ p ∈ T j, w j p) ^ ((1 : ℝ) / ((d : ℝ) - 1)) := by
        have hW_nn : 0 ≤ ∏ j : Fin d, (∑ p ∈ T j, w j p) ^ ((1 : ℝ) / ((d : ℝ) - 1)) :=
          Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (Finset.sum_nonneg fun p hp ↦ hw j p hp) _
        have h1 : (U.card : ℝ) ^ d ≤ (U.card : ℝ) ^ d + 1 := le_add_of_nonneg_right zero_le_one
        have h2 : (U.card : ℝ) ^ d * ((K_lat : ℝ) * C₀ * (L_mult : ℝ) ^ ε * (S : ℝ) ^ ε) ≤
            C_tot * (S : ℝ) ^ ε := by
          have hpos : (0 : ℝ) ≤ (K_lat : ℝ) * C₀ * (L_mult : ℝ) ^ ε * (S : ℝ) ^ ε := by positivity
          dsimp [C_tot]; nlinarith
        calc _ = ((U.card : ℝ) ^ d * ((K_lat : ℝ) * C₀ * (L_mult : ℝ) ^ ε * (S : ℝ) ^ ε)) *
                ∏ j : Fin d, (∑ p ∈ T j, w j p) ^ ((1 : ℝ) / ((d : ℝ) - 1)) := by ring
          _ ≤ C_tot * (S : ℝ) ^ ε *
                ∏ j : Fin d, (∑ p ∈ T j, w j p) ^ ((1 : ℝ) / ((d : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_right h2 hW_nn

end MultilinearKakeya

end MeasureTheory
