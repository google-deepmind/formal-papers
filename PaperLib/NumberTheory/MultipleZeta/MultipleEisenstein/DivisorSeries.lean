module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

import Mathlib.NumberTheory.TsumDivisorsAntidiagonal

/-!
# Multiple Divisor Generating Series and Absolute Convergence

This module formalizes the $q$-series $g_{k_1, \dots, k_r}(q)$ (multiple divisor generating series)
introduced by Bachmann and Kühn for positive-integer index tuples
$(k_1, \dots, k_r) \in \mathbb{Z}_{\ge 1}^r$ (with the empty tuple `[]` giving
$g_\varnothing(q) = 1$), their unconditional absolute convergence on the open unit disk $\|q\| < 1$
for arbitrary depth $r \ge 0$, and their positive-integer and divisor-sum series expansions:

- `PaperLib.MultipleEisenstein.gSeries`, `PaperLib.MultipleEisenstein.singleGSeries`,
  `PaperLib.MultipleEisenstein.doubleGSeries`: the generating series
  $$g_{k_1, \dots, k_r}(q) = \sum_{\substack{m_1 > \dots > m_r > 0 \\ n_1, \dots, n_r > 0}}
    \frac{n_1^{k_1-1}}{(k_1-1)!} \cdots \frac{n_r^{k_r-1}}{(k_r-1)!}
    q^{m_1 n_1 + \dots + m_r n_r}$$
  for positive integers $k_1, \dots, k_r \ge 1$ (and $g_\varnothing(q) = 1$ for `[]`).
- `PaperLib.MultipleEisenstein.summable_norm_gSeries`,
  `PaperLib.MultipleEisenstein.summable_gSeries`:
  absolute summability on $\|q\| < 1$ in arbitrary depth $r \ge 0$ and for all positive integers
  $k_1, \dots, k_r \in \mathbb{Z}_{\ge 1}$.
- `PaperLib.MultipleEisenstein.singleGSeries_eq_tsum_pnat`,
  `PaperLib.MultipleEisenstein.singleGSeries_eq_tsum_sigma`,
  `PaperLib.MultipleEisenstein.doubleGSeries_eq_tsum_pnat`: positive-integer and divisor-sum
  expansions for $k, a, b \ge 1$.

## Main declarations

- `PaperLib.MultipleEisenstein.gSeries`, `PaperLib.MultipleEisenstein.singleGSeries`,
  `PaperLib.MultipleEisenstein.doubleGSeries`
- `PaperLib.MultipleEisenstein.summable_norm_gSeries`,
  `PaperLib.MultipleEisenstein.summable_gSeries`
- `PaperLib.MultipleEisenstein.summable_singleGSeries_pnat`,
  `PaperLib.MultipleEisenstein.singleGSeries_eq_tsum_pnat`,
  `PaperLib.MultipleEisenstein.singleGSeries_eq_tsum_sigma`
- `PaperLib.MultipleEisenstein.summable_doubleGSeries_pnat`,
  `PaperLib.MultipleEisenstein.doubleGSeries_eq_tsum_pnat`

## References

- H. Bachmann and U. Kühn, *The algebra of generating functions for multiple divisor sums and
  applications to multiple zeta values*, The Ramanujan Journal 40 (2015), no. 3, 605–648,
  doi:10.1007/s11139-015-9707-7.
- H. Bachmann, *The algebra of bi-brackets and regularized multiple Eisenstein series*, Journal of
  Number Theory 200 (2019), 260–294, doi:10.1016/j.jnt.2018.12.006.
- T. M. Apostol, *Modular Functions and Dirichlet Series in Number Theory*, Graduate Texts in
  Mathematics, Springer, 1990, doi:10.1007/978-1-4612-0999-7.
- J. Zhao, *Multiple Zeta Functions, Multiple Polylogarithms and Their Special Values*, Series on
  Number Theory and Its Applications, World Scientific, 2015, doi:10.1142/9634.
* Henrik Bachmann, *A Weighted Sum Formula for Double Eisenstein Series*, arXiv:2607.21358
  (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.MultipleEisenstein

open Complex Filter Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-! ### Section 1: Multiple Divisor Series and Absolute Convergence -/

section DivisorSeriesDef

/-- The multiple divisor generating series
$$g_{k_1, \dots, k_r}(q) = \sum_{\substack{m_1 > \dots > m_r > 0 \\ n_1, \dots, n_r > 0}}
  \frac{n_1^{k_1-1}}{(k_1-1)!} \cdots \frac{n_r^{k_r-1}}{(k_r-1)!}
  q^{m_1 n_1 + \dots + m_r n_r}$$
on the complex plane (convergent on $\|q\| < 1$) for positive-integer indices
$k_1, \dots, k_r \ge 1$ ($k_i \in \mathbb{Z}_{\ge 1}$), with the empty tuple `[]` giving
$g_\varnothing(q) = 1$. -/
noncomputable def gSeries (k : List ℕ) (q : ℂ) : ℂ :=
  ∑' mn : {m : Fin k.length → ℕ // StrictAnti m} × (Fin k.length → ℕ),
    ∏ i : Fin k.length,
      (((mn.2 i + 1 : ℂ) ^ (k[i] - 1)) / (((k[i] - 1).factorial : ℕ) : ℂ)) *
        q ^ ((mn.1.val i + 1) * (mn.2 i + 1))

/-- Explicit series expansion of `PaperLib.MultipleEisenstein.gSeries`. -/
theorem gSeries_def (k : List ℕ) (q : ℂ) :
    gSeries k q =
      ∑' mn : {m : Fin k.length → ℕ // StrictAnti m} × (Fin k.length → ℕ),
        ∏ i : Fin k.length,
          (((mn.2 i + 1 : ℂ) ^ (k[i] - 1)) / (((k[i] - 1).factorial : ℕ) : ℂ)) *
            q ^ ((mn.1.val i + 1) * (mn.2 i + 1)) := by rfl

/-- Depth-$1$ multiple divisor series $g_k(q) = \sum_{m, n > 0} \frac{n^{k-1}}{(k-1)!} q^{mn}$
for a positive integer $k \ge 1$ ($k \in \mathbb{Z}_{\ge 1}$). -/
noncomputable def singleGSeries (k : ℕ) (q : ℂ) : ℂ :=
  gSeries [k] q

/-- Definitional expansion of `PaperLib.MultipleEisenstein.singleGSeries`. -/
theorem singleGSeries_def (k : ℕ) (q : ℂ) :
    singleGSeries k q = gSeries [k] q := by rfl

/-- Depth-$2$ multiple divisor series $g_{a,b}(q)$ for positive integers $a, b \ge 1$
($a, b \in \mathbb{Z}_{\ge 1}$). -/
noncomputable def doubleGSeries (a b : ℕ) (q : ℂ) : ℂ :=
  gSeries [a, b] q

/-- Definitional expansion of `PaperLib.MultipleEisenstein.doubleGSeries`. -/
theorem doubleGSeries_def (a b : ℕ) (q : ℂ) :
    doubleGSeries a b q = gSeries [a, b] q := by rfl

/-- Empty-index normalization: $g_{\varnothing}(q) = 1$. -/
@[simp, grind =]
theorem gSeries_nil (q : ℂ) : gSeries [] q = 1 := by
  rw [gSeries_def]
  dsimp only [List.length_nil]
  let e : ({m : Fin 0 → ℕ // StrictAnti m} × (Fin 0 → ℕ)) ≃ Unit :=
    { toFun _ := ()
      invFun _ := (⟨Fin.elim0, fun i ↦ i.elim0⟩, Fin.elim0)
      left_inv p := by
        ext i
        · exact i.elim0
        · exact i.elim0
      right_inv _ := rfl }
  rw [← e.symm.tsum_eq, tsum_fintype]
  simp

private def prodPNatEquiv : ℕ × ℕ ≃ ℕ+ × ℕ+ where
  toFun mn := (⟨mn.1 + 1, Nat.succ_pos _⟩, ⟨mn.2 + 1, Nat.succ_pos _⟩)
  invFun mn := (mn.1.val - 1, mn.2.val - 1)
  left_inv mn := Prod.ext (Nat.add_sub_cancel mn.1 1) (Nat.add_sub_cancel mn.2 1)
  right_inv mn := Prod.ext (PNat.eq (Nat.sub_add_cancel mn.1.property))
    (PNat.eq (Nat.sub_add_cancel mn.2.property))

private lemma summable_single_gTerm_norm (d : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun mn : ℕ × ℕ ↦
      ‖(((mn.2 + 1 : ℂ) ^ d) / ((d.factorial : ℕ) : ℂ)) *
        q ^ ((mn.1 + 1) * (mn.2 + 1))‖) := by
  have hnorm : ‖(‖q‖ : ℝ)‖ < 1 := by simpa [Real.norm_of_nonneg (norm_nonneg q)] using hq
  have hbase := prodPNatEquiv.summable_iff.mpr (summable_prod_mul_pow d hnorm)
  refine (hbase.mul_left ((d.factorial : ℝ)⁻¹)).congr fun mn ↦ ?_
  dsimp only [Function.comp_apply, prodPNatEquiv, Equiv.coe_fn_mk, PNat.mk_coe]
  have hcast : ((mn.2 : ℂ) + 1) = ((mn.2 + 1 : ℕ) : ℂ) := by push_cast; rfl
  rw [norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_natCast, hcast,
    Complex.norm_natCast, div_eq_mul_inv]
  ring

private def finProdSuccEquiv {α : Type*} (s : ℕ) : α × (Fin s → α) ≃ (Fin (s + 1) → α) where
  toFun p := Fin.cons p.1 p.2
  invFun g := (g 0, Fin.tail g)
  left_inv p := Prod.ext rfl (funext fun i ↦ by simp)
  right_inv g := funext fun i ↦ Fin.cases rfl (fun j ↦ rfl) i

private lemma prod_finProdSuccEquiv {α : Type*} (f : ℕ → α → ℝ) (s : ℕ) (p : α × (Fin s → α)) :
    (∏ i : Fin (s + 1), f i.val (finProdSuccEquiv s p i)) =
      f 0 p.1 * ∏ j : Fin s, f (j.val + 1) (p.2 j) := by
  rw [Fin.prod_univ_succ]
  simp [finProdSuccEquiv]

private lemma summable_fin_prod_nonneg {α : Type*} (f : ℕ → α → ℝ) (hf_nn : ∀ i a, 0 ≤ f i a)
    (hf : ∀ i, Summable (f i)) :
    ∀ s : ℕ, Summable (fun g : Fin s → α ↦ ∏ i : Fin s, f i.val (g i))
  | 0 => (hasSum_fintype _).summable
  | s + 1 => by
    have ih := summable_fin_prod_nonneg (fun i a ↦ f (i + 1) a) (fun i a ↦ hf_nn (i + 1) a)
      (fun i ↦ hf (i + 1)) s
    have hprod : Summable (fun p : α × (Fin s → α) ↦
        f 0 p.1 * ∏ j : Fin s, f (j.val + 1) (p.2 j)) := by
      rw [summable_prod_of_nonneg (fun _ ↦ mul_nonneg (hf_nn _ _)
        (Finset.prod_nonneg fun _ _ ↦ hf_nn _ _))]
      refine ⟨fun a ↦ ih.mul_left (f 0 a), ?_⟩
      simpa only [tsum_mul_left] using (hf 0).mul_right _
    exact (finProdSuccEquiv s).summable_iff.mp
      (hprod.congr fun p ↦ (prod_finProdSuccEquiv f s p).symm)

/-- Unconditional absolute summability of `PaperLib.MultipleEisenstein.gSeries` for $\|q\| < 1$
in arbitrary depth $r \ge 0$ with positive-integer indices $k_1, \dots, k_r \ge 1$. -/
theorem summable_norm_gSeries (k : List ℕ) (hk : ∀ c ∈ k, 1 ≤ c) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun mn : {m : Fin k.length → ℕ // StrictAnti m} × (Fin k.length → ℕ) ↦
      ‖∏ i : Fin k.length,
        (((mn.2 i + 1 : ℂ) ^ (k[i] - 1)) / (((k[i] - 1).factorial : ℕ) : ℂ)) *
          q ^ ((mn.1.val i + 1) * (mn.2 i + 1))‖) := by
  let f : ℕ → (ℕ × ℕ) → ℝ := fun i mn ↦
    if hi : i < k.length then
      ‖(((mn.2 + 1 : ℂ) ^ (k[i] - 1)) / (((k[i] - 1).factorial : ℕ) : ℂ)) *
        q ^ ((mn.1 + 1) * (mn.2 + 1))‖
    else 0
  have hf_nn : ∀ i mn, 0 ≤ f i mn := fun i mn ↦ by dsimp [f]; split_ifs <;> positivity
  have hf_sum : ∀ i, Summable (f i) := fun i ↦ by
    dsimp [f]; split_ifs with hi
    · obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (hk k[i] (List.getElem_mem hi)))
      simpa [hd] using summable_single_gTerm_norm d hq
    · exact summable_zero
  have hprod := summable_fin_prod_nonneg f hf_nn hf_sum k.length
  let emb : {m : Fin k.length → ℕ // StrictAnti m} × (Fin k.length → ℕ) →
      (Fin k.length → ℕ × ℕ) :=
    fun mn i ↦ (mn.1.val i, mn.2 i)
  have hemb_inj : Function.Injective emb := by
    rintro ⟨m₁, n₁⟩ ⟨m₂, n₂⟩ h
    refine Prod.ext (Subtype.ext (funext fun i ↦ congrArg Prod.fst (congrFun h i)))
      (funext fun i ↦ congrArg Prod.snd (congrFun h i))
  refine (hprod.comp_injective hemb_inj).congr fun mn ↦ ?_
  dsimp only [Function.comp_apply, emb]
  rw [norm_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  dsimp only [f]
  rw [dite_eq_left i.isLt]
  rfl

/-- Unconditional summability of `PaperLib.MultipleEisenstein.gSeries` for $\|q\| < 1$ with
positive-integer indices $k_1, \dots, k_r \ge 1$. -/
theorem summable_gSeries (k : List ℕ) (hk : ∀ c ∈ k, 1 ≤ c) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun mn : {m : Fin k.length → ℕ // StrictAnti m} × (Fin k.length → ℕ) ↦
      ∏ i : Fin k.length,
        (((mn.2 i + 1 : ℂ) ^ (k[i] - 1)) / (((k[i] - 1).factorial : ℕ) : ℂ)) *
          q ^ ((mn.1.val i + 1) * (mn.2 i + 1))) :=
  (summable_norm_gSeries k hk hq).of_norm

/-- Positive-integer product summability for depth-$1$
`PaperLib.MultipleEisenstein.singleGSeries` with $k \ge 1$. -/
theorem summable_singleGSeries_pnat (k : ℕ) (hk : 1 ≤ k) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun mn : ℕ+ × ℕ+ ↦
      (((mn.2 : ℂ) ^ (k - 1)) / (((k - 1).factorial : ℕ) : ℂ)) *
        q ^ ((mn.1 : ℕ) * (mn.2 : ℕ))) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h := (summable_prod_mul_pow d hq).mul_left (((d.factorial : ℕ) : ℂ)⁻¹)
  refine h.congr fun mn ↦ ?_
  simp only [Nat.add_sub_cancel]
  ring

private def singleGPNatEquiv :
    ℕ+ × ℕ+ ≃ ({m : Fin 1 → ℕ // StrictAnti m} × (Fin 1 → ℕ)) where
  toFun mn :=
    (⟨fun _ ↦ (mn.1 : ℕ) - 1, fun i j hij ↦ absurd (Subsingleton.elim i j) hij.ne⟩,
      fun _ ↦ (mn.2 : ℕ) - 1)
  invFun mn := (⟨mn.1.val 0 + 1, Nat.succ_pos _⟩, ⟨mn.2 0 + 1, Nat.succ_pos _⟩)
  left_inv mn := Prod.ext (PNat.eq (Nat.sub_add_cancel mn.1.pos))
    (PNat.eq (Nat.sub_add_cancel mn.2.pos))
  right_inv mn := Prod.ext (Subtype.ext (funext fun i ↦ by rw [Fin.eq_zero i]; simp))
    (funext fun i ↦ by rw [Fin.eq_zero i]; simp)

/-- Depth-$1$ series expansion of `PaperLib.MultipleEisenstein.singleGSeries` over $\mathbb{N}_+$
for $k \ge 1$. -/
theorem singleGSeries_eq_tsum_pnat (k : ℕ) (hk : 1 ≤ k) {q : ℂ} (hq : ‖q‖ < 1) :
    singleGSeries k q =
      ∑' m : ℕ+, ∑' n : ℕ+,
        (((n : ℂ) ^ (k - 1)) / (((k - 1).factorial : ℕ) : ℂ)) * q ^ ((m : ℕ) * (n : ℕ)) := by
  rw [singleGSeries_def, gSeries_def]
  dsimp only [List.length_cons, List.length_nil, Nat.zero_add]
  rw [← singleGPNatEquiv.tsum_eq, ← (summable_singleGSeries_pnat k hk hq).tsum_prod']
  · refine tsum_congr fun mn ↦ ?_
    dsimp only [Function.comp_apply, singleGPNatEquiv, Equiv.coe_fn_mk]
    rw [Fin.prod_univ_one]
    have hm : (mn.1 : ℕ) - 1 + 1 = (mn.1 : ℕ) := Nat.sub_add_cancel mn.1.pos
    have hn : (mn.2 : ℕ) - 1 + 1 = (mn.2 : ℕ) := Nat.sub_add_cancel mn.2.pos
    have hnc : (((mn.2 : ℕ) - 1 : ℕ) : ℂ) + 1 = (mn.2 : ℂ) := by exact_mod_cast hn
    simp only [Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero]
    rw [hm, hn, hnc]
  · exact (summable_singleGSeries_pnat k hk hq).prod_factor

/-- Divisor-sum $q$-expansion of `PaperLib.MultipleEisenstein.singleGSeries` for $k \ge 1$:
$$g_k(q) = \frac{1}{(k - 1)!} \sum_{n=1}^\infty \sigma_{k-1}(n)\, q^n.$$ -/
theorem singleGSeries_eq_tsum_sigma (k : ℕ) (hk : 1 ≤ k) {q : ℂ} (hq : ‖q‖ < 1) :
    singleGSeries k q =
      (((k - 1).factorial : ℕ) : ℂ)⁻¹ * ∑' n : ℕ+, (σ (k - 1) n : ℂ) * q ^ (n : ℕ) := by
  rw [singleGSeries_eq_tsum_pnat k hk hq]
  have h1 : ∀ m : ℕ+, (∑' n : ℕ+, (((n : ℂ) ^ (k - 1)) / (((k - 1).factorial : ℕ) : ℂ)) *
      q ^ ((m : ℕ) * (n : ℕ))) =
      (((k - 1).factorial : ℕ) : ℂ)⁻¹ * ∑' n : ℕ+, (n : ℂ) ^ (k - 1) * q ^ ((m : ℕ) * (n : ℕ)) := by
    intro m
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [div_eq_mul_inv, mul_comm ((n : ℂ) ^ (k - 1)), mul_assoc]
  simp_rw [h1, tsum_mul_left]
  rw [tsum_prod_pow_eq_tsum_sigma (k - 1) hq]

private def doubleGPNatEquiv :
    ({m : ℕ+ × ℕ+ // m.2 < m.1} × (ℕ+ × ℕ+)) ≃
      ({m : Fin 2 → ℕ // StrictAnti m} × (Fin 2 → ℕ)) where
  toFun mn :=
    (⟨![(mn.1.val.1 : ℕ) - 1, (mn.1.val.2 : ℕ) - 1], fun i j hij ↦ by
        fin_cases i <;> fin_cases j
        · exact absurd hij (lt_irrefl _)
        · dsimp
          have hlt : (mn.1.val.2 : ℕ) < (mn.1.val.1 : ℕ) := mn.1.property
          have hp : 0 < (mn.1.val.2 : ℕ) := mn.1.val.2.pos
          omega
        · exact absurd hij (by decide)
        · exact absurd hij (lt_irrefl _)⟩,
      ![(mn.2.1 : ℕ) - 1, (mn.2.2 : ℕ) - 1])
  invFun mn :=
    (⟨(⟨mn.1.val 0 + 1, Nat.succ_pos _⟩, ⟨mn.1.val 1 + 1, Nat.succ_pos _⟩),
        by
          change mn.1.val 1 + 1 < mn.1.val 0 + 1
          have := mn.1.property (by decide : (0 : Fin 2) < 1)
          omega⟩,
      (⟨mn.2 0 + 1, Nat.succ_pos _⟩, ⟨mn.2 1 + 1, Nat.succ_pos _⟩))
  left_inv mn := by
    ext1
    · apply Subtype.ext
      exact Prod.ext (PNat.eq (Nat.sub_add_cancel mn.1.val.1.pos))
        (PNat.eq (Nat.sub_add_cancel mn.1.val.2.pos))
    · exact Prod.ext (PNat.eq (Nat.sub_add_cancel mn.2.1.pos))
        (PNat.eq (Nat.sub_add_cancel mn.2.2.pos))
  right_inv mn := by
    ext1
    · apply Subtype.ext; funext i; fin_cases i <;> simp
    · funext i; fin_cases i <;> simp

/-- Positive-integer summability for depth-$2$ `PaperLib.MultipleEisenstein.doubleGSeries`
with $a, b \ge 1$. -/
theorem summable_doubleGSeries_pnat (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun mn : {m : ℕ+ × ℕ+ // m.2 < m.1} × (ℕ+ × ℕ+) ↦
      ((((mn.2.1 : ℂ) ^ (a - 1)) / (((a - 1).factorial : ℕ) : ℂ)) *
          q ^ ((mn.1.val.1 : ℕ) * (mn.2.1 : ℕ))) *
        ((((mn.2.2 : ℂ) ^ (b - 1)) / (((b - 1).factorial : ℕ) : ℂ)) *
          q ^ ((mn.1.val.2 : ℕ) * (mn.2.2 : ℕ)))) := by
  have hab : ∀ c ∈ [a, b], 1 ≤ c := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ha
    · exact hb
  have h := doubleGPNatEquiv.summable_iff.mpr (summable_gSeries [a, b] hab hq)
  refine h.congr fun mn ↦ ?_
  dsimp only [Function.comp_apply, doubleGPNatEquiv, Equiv.coe_fn_mk,
    List.length_cons, List.length_nil, Nat.zero_add]
  rw [Fin.prod_univ_two]
  have hm1 : (mn.1.val.1 : ℕ) - 1 + 1 = (mn.1.val.1 : ℕ) := Nat.sub_add_cancel mn.1.val.1.pos
  have hm2 : (mn.1.val.2 : ℕ) - 1 + 1 = (mn.1.val.2 : ℕ) := Nat.sub_add_cancel mn.1.val.2.pos
  have hn1 : (mn.2.1 : ℕ) - 1 + 1 = (mn.2.1 : ℕ) := Nat.sub_add_cancel mn.2.1.pos
  have hn2 : (mn.2.2 : ℕ) - 1 + 1 = (mn.2.2 : ℕ) := Nat.sub_add_cancel mn.2.2.pos
  have hn1c : (((mn.2.1 : ℕ) - 1 : ℕ) : ℂ) + 1 = (mn.2.1 : ℂ) := by exact_mod_cast hn1
  have hn2c : (((mn.2.2 : ℕ) - 1 : ℕ) : ℂ) + 1 = (mn.2.2 : ℂ) := by exact_mod_cast hn2
  simp only [Fin.getElem_fin, Fin.val_zero, Fin.val_one, List.getElem_cons_zero,
    List.getElem_cons_succ, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hm1, hm2, hn1, hn2, hn1c, hn2c]

/-- Depth-$2$ series expansion of `PaperLib.MultipleEisenstein.doubleGSeries` over $\mathbb{N}_+$
for $a, b \ge 1$. -/
theorem doubleGSeries_eq_tsum_pnat (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) {q : ℂ} (hq : ‖q‖ < 1) :
    doubleGSeries a b q =
      ∑' m : {m : ℕ+ × ℕ+ // m.2 < m.1},
        (∑' n₁ : ℕ+,
          (((n₁ : ℂ) ^ (a - 1)) / (((a - 1).factorial : ℕ) : ℂ)) * q ^ ((m.val.1 : ℕ) * (n₁ : ℕ))) *
        (∑' n₂ : ℕ+,
          (((n₂ : ℂ) ^ (b - 1)) / (((b - 1).factorial : ℕ) : ℂ)) *
            q ^ ((m.val.2 : ℕ) * (n₂ : ℕ))) := by
  rw [doubleGSeries_def, gSeries_def]
  dsimp only [List.length_cons, List.length_nil, Nat.zero_add]
  rw [← doubleGPNatEquiv.tsum_eq]
  have hsum := summable_doubleGSeries_pnat a b ha hb hq
  have hcongr : (∑' mn : {m : ℕ+ × ℕ+ // m.2 < m.1} × (ℕ+ × ℕ+),
      ∏ i : Fin 2,
        ((((doubleGPNatEquiv mn).2 i + 1 : ℂ) ^ ([a, b][i] - 1)) /
          ((([a, b][i] - 1).factorial : ℕ) : ℂ)) *
          q ^ (((doubleGPNatEquiv mn).1.val i + 1) * ((doubleGPNatEquiv mn).2 i + 1))) =
      ∑' mn : {m : ℕ+ × ℕ+ // m.2 < m.1} × (ℕ+ × ℕ+),
        ((((mn.2.1 : ℂ) ^ (a - 1)) / (((a - 1).factorial : ℕ) : ℂ)) *
            q ^ ((mn.1.val.1 : ℕ) * (mn.2.1 : ℕ))) *
          ((((mn.2.2 : ℂ) ^ (b - 1)) / (((b - 1).factorial : ℕ) : ℂ)) *
            q ^ ((mn.1.val.2 : ℕ) * (mn.2.2 : ℕ))) := by
    refine tsum_congr fun mn ↦ ?_
    dsimp only [doubleGPNatEquiv, Equiv.coe_fn_mk]
    rw [Fin.prod_univ_two]
    have hm1 : (mn.1.val.1 : ℕ) - 1 + 1 = (mn.1.val.1 : ℕ) := Nat.sub_add_cancel mn.1.val.1.pos
    have hm2 : (mn.1.val.2 : ℕ) - 1 + 1 = (mn.1.val.2 : ℕ) := Nat.sub_add_cancel mn.1.val.2.pos
    have hn1 : (mn.2.1 : ℕ) - 1 + 1 = (mn.2.1 : ℕ) := Nat.sub_add_cancel mn.2.1.pos
    have hn2 : (mn.2.2 : ℕ) - 1 + 1 = (mn.2.2 : ℕ) := Nat.sub_add_cancel mn.2.2.pos
    have hn1c : (((mn.2.1 : ℕ) - 1 : ℕ) : ℂ) + 1 = (mn.2.1 : ℂ) := by exact_mod_cast hn1
    have hn2c : (((mn.2.2 : ℕ) - 1 : ℕ) : ℂ) + 1 = (mn.2.2 : ℂ) := by exact_mod_cast hn2
    simp only [Fin.getElem_fin, Fin.val_zero, Fin.val_one, List.getElem_cons_zero,
      List.getElem_cons_succ, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hm1, hm2, hn1, hn2, hn1c, hn2c]
  rw [hcongr, hsum.tsum_prod' hsum.prod_factor]
  refine tsum_congr fun m ↦ ?_
  have hrow1_n : Summable (fun n₁ : ℕ+ ↦
      ‖(((n₁ : ℂ) ^ (a - 1)) / (((a - 1).factorial : ℕ) : ℂ)) *
        q ^ ((m.val.1 : ℕ) * (n₁ : ℕ))‖) := by
    have hq1 : ‖q ^ (m.val.1 : ℕ)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq m.val.1.pos.ne'
    have hs := ((summable_norm_pow_mul_geometric_of_norm_lt_one (a - 1) hq1).comp_injective
      PNat.coe_injective).mul_left ‖(((a - 1).factorial : ℕ) : ℂ)⁻¹‖
    refine hs.congr fun n₁ ↦ ?_
    dsimp only [Function.comp_apply]
    rw [← norm_mul, div_eq_mul_inv, mul_comm ((n₁ : ℂ) ^ (a - 1)), mul_assoc, ← pow_mul']
    congr 1
    rw [mul_comm (n₁ : ℕ) (m.val.1 : ℕ)]
    ring
  have hrow2_n : Summable (fun n₂ : ℕ+ ↦
      ‖(((n₂ : ℂ) ^ (b - 1)) / (((b - 1).factorial : ℕ) : ℂ)) *
        q ^ ((m.val.2 : ℕ) * (n₂ : ℕ))‖) := by
    have hq2 : ‖q ^ (m.val.2 : ℕ)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq m.val.2.pos.ne'
    have hs := ((summable_norm_pow_mul_geometric_of_norm_lt_one (b - 1) hq2).comp_injective
      PNat.coe_injective).mul_left ‖(((b - 1).factorial : ℕ) : ℂ)⁻¹‖
    refine hs.congr fun n₂ ↦ ?_
    dsimp only [Function.comp_apply]
    rw [← norm_mul, div_eq_mul_inv, mul_comm ((n₂ : ℂ) ^ (b - 1)), mul_assoc, ← pow_mul']
    congr 1
    rw [mul_comm (n₂ : ℕ) (m.val.2 : ℕ)]
    ring
  exact (tsum_mul_tsum_of_summable_norm hrow1_n hrow2_n).symm

end DivisorSeriesDef

end PaperLib.MultipleEisenstein
