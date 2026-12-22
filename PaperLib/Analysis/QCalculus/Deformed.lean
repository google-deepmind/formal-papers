module

public import PaperLib.Analysis.QCalculus.QBinomial
import PaperLib.Analysis.QCalculus.QGauss

/-!
# Deformed Basic Hypergeometric Series and Deformed $q$-Exponentials

This module develops deformed basic hypergeometric series
${}_r\Phi_s(a_1, \dots, a_r; b_1, \dots, b_s; q, u, z)$, the deformed $q$-exponential
$\mathrm{e}_q(z, u)$ (covering the Rogers--Ramanujan $q$-exponential $\mathcal{R}_q(z)$ and Exton
$q$-exponential $\mathcal{E}_q(z)$), Euler-I/II, Rogers--Ramanujan, and Exton parameter reductions,
and absolute convergence criteria over complete normed fields.

## Main declarations

* Deformed basic hypergeometric series and deformed $q$-exponentials:
  `QCalculus.deformedBasicHypergeomTerm`, `QCalculus.deformedBasicHypergeom`,
  `QCalculus.deformedQExpTerm`, `QCalculus.deformedQExp`, `QCalculus.rogersRamanujanQExp`,
  `QCalculus.extonQExp`, together with `_def`, zero/unit evaluation lemmas, and series
  representations `deformedQExp_eq_tsum`, `deformedQExp_eq_deformedBasicHypergeom_zero`,
  `rogersRamanujanQExp_eq_tsum`, `extonQExp_eq_tsum`.
* Specializations and reductions: `QCalculus.deformedQExp_one_mid`,
  `QCalculus.deformedQExp_self_mid`,
  `QCalculus.deformedBasicHypergeom_eq_basicHypergeom_of_eq_succ`,
  `QCalculus.deformedBasicHypergeom_sq_mul_eq_basicHypergeom`,
  `QCalculus.deformedBasicHypergeom_exton_eq_basicHypergeom`,
  `QCalculus.deformedQExp_of_sq_eq_phi11`, `QCalculus.extonQExp_eq_phi11`.
* Summability: `QCalculus.summable_norm_deformedBasicHypergeomTerm_of_le`,
  `QCalculus.summable_deformedBasicHypergeomTerm_of_le`,
  `QCalculus.summable_norm_deformedBasicHypergeomTerm_of_eq_succ`,
  `QCalculus.summable_deformedBasicHypergeomTerm_of_eq_succ`,
  `QCalculus.summable_norm_deformedQExpTerm`, `QCalculus.summable_deformedQExpTerm`.
* Non-vacuity and sharpness witnesses: `QCalculus.deformedQExp_half_half_gt_one`,
  `QCalculus.not_summable_deformedQExp_witness_at_one`,
  `QCalculus.deformedBasicHypergeom_one_zero_gt_one`.

## References

* Ronald Orozco López, *Interesting Deformed $q$-Series Involving The Central Fibonomial
  Coefficient*, arXiv:2504.07352 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace QCalculus

/-! ### Definitions and basic evaluations of deformed basic hypergeometric series -/

section Definitions

variable {𝕜 : Type*} [NormedField 𝕜]

/-- The $k$-th term of the deformed basic hypergeometric series
${}_r\Phi_s(a_1, \dots, a_r; b_1, \dots, b_s; q, u, z)$, given by multiplying
`basicHypergeomTerm a b q z k` by $u^{\binom{k}{2}}$. -/
noncomputable def deformedBasicHypergeomTerm {r s : ℕ} (a : Fin r → 𝕜) (b : Fin s → 𝕜)
    (q u z : 𝕜) (k : ℕ) : 𝕜 :=
  u ^ (k.choose 2) * basicHypergeomTerm a b q z k

/-- Defining formula for `QCalculus.deformedBasicHypergeomTerm`. -/
theorem deformedBasicHypergeomTerm_def {r s : ℕ} (a : Fin r → 𝕜) (b : Fin s → 𝕜)
    (q u z : 𝕜) (k : ℕ) :
    deformedBasicHypergeomTerm a b q u z k =
      u ^ (k.choose 2) * basicHypergeomTerm a b q z k :=
  rfl

/-- At $k = 0$, the deformed basic hypergeometric term evaluates to `1`. -/
@[simp, grind =]
theorem deformedBasicHypergeomTerm_zero {r s : ℕ} (a : Fin r → 𝕜) (b : Fin s → 𝕜)
    (q u z : 𝕜) : deformedBasicHypergeomTerm a b q u z 0 = 1 := by
  simp [deformedBasicHypergeomTerm_def]

/-- Euler-I specialization ($u = 1$): `deformedBasicHypergeomTerm` reduces to
`basicHypergeomTerm`. -/
@[simp, grind =]
theorem deformedBasicHypergeomTerm_one_left {r s : ℕ} (a : Fin r → 𝕜) (b : Fin s → 𝕜)
    (q z : 𝕜) (k : ℕ) :
    deformedBasicHypergeomTerm a b q 1 z k = basicHypergeomTerm a b q z k := by
  simp [deformedBasicHypergeomTerm_def]

/-- Deformed basic hypergeometric series
${}_r\Phi_s(a_1, \dots, a_r; b_1, \dots, b_s; q, u, z) =
\sum_{k = 0}^\infty u^{\binom{k}{2}} \frac{(a_1, \dots, a_r; q)_k}{(q, b_1, \dots, b_s; q)_k}
((-1)^k q^{\binom{k}{2}})^{1 + s - r} z^k$ over `𝕜`. -/
noncomputable def deformedBasicHypergeom {r s : ℕ} (a : Fin r → 𝕜) (b : Fin s → 𝕜)
    (q u z : 𝕜) : 𝕜 :=
  ∑' k : ℕ, deformedBasicHypergeomTerm a b q u z k

/-- Defining series formula for `QCalculus.deformedBasicHypergeom`. -/
theorem deformedBasicHypergeom_def {r s : ℕ} (a : Fin r → 𝕜) (b : Fin s → 𝕜)
    (q u z : 𝕜) :
    deformedBasicHypergeom a b q u z =
      ∑' k : ℕ, deformedBasicHypergeomTerm a b q u z k :=
  rfl

/-- Euler-I specialization ($u = 1$): ${}_r\Phi_s(a; b; q, 1, z) = {}_r\phi_s(a; b; q, z)$. -/
@[simp, grind =]
theorem deformedBasicHypergeom_one_left {r s : ℕ} (a : Fin r → 𝕜) (b : Fin s → 𝕜)
    (q z : 𝕜) : deformedBasicHypergeom a b q 1 z = basicHypergeom a b q z := by
  simp [deformedBasicHypergeom_def, basicHypergeom_def]

/-- At $z = 0$, the deformed basic hypergeometric series evaluates to `1`. -/
@[simp, grind =]
theorem deformedBasicHypergeom_zero_right {r s : ℕ} (a : Fin r → 𝕜) (b : Fin s → 𝕜)
    (q u : 𝕜) : deformedBasicHypergeom a b q u 0 = 1 := by
  rw [deformedBasicHypergeom_def, tsum_eq_single 0]
  · exact deformedBasicHypergeomTerm_zero a b q u 0
  · intro k hk
    rw [deformedBasicHypergeomTerm_def, basicHypergeomTerm_def, zero_pow hk, mul_zero, mul_zero]

/-- Explicit `tsum` formula for ${}_1\Phi_0(a; -; q, u, z)$. -/
theorem deformedBasicHypergeom_one_zero_eq_tsum (a q u z : 𝕜) :
    deformedBasicHypergeom ![a] ![] q u z =
      ∑' k : ℕ, u ^ (k.choose 2) *
        (TauCeti.qPochhammer a q k / TauCeti.qPochhammer q q k * z ^ k) := by
  rw [deformedBasicHypergeom_def]
  refine tsum_congr fun k ↦ ?_
  rw [deformedBasicHypergeomTerm_def, basicHypergeomTerm_def, Fin.prod_univ_one, Fin.prod_univ_zero,
    mul_one]
  have hexp : ((1 : ℤ) + (0 : ℕ) - (1 : ℕ)) = (0 : ℤ) := rfl
  rw [hexp, zpow_zero, mul_one]
  simp only [Matrix.cons_val_zero]

/-- The $n$-th term $u^{\binom{n}{2}} \frac{z^n}{(q; q)_n}$ of the deformed $q$-exponential
series. -/
noncomputable def deformedQExpTerm (q u z : 𝕜) (n : ℕ) : 𝕜 :=
  u ^ (n.choose 2) * (z ^ n / TauCeti.qPochhammer q q n)

/-- Defining formula for `QCalculus.deformedQExpTerm`. -/
theorem deformedQExpTerm_def (q u z : 𝕜) (n : ℕ) :
    deformedQExpTerm q u z n = u ^ (n.choose 2) * (z ^ n / TauCeti.qPochhammer q q n) :=
  rfl

/-- At $n = 0$, the deformed $q$-exponential term evaluates to `1`. -/
@[simp, grind =]
theorem deformedQExpTerm_zero (q u z : 𝕜) : deformedQExpTerm q u z 0 = 1 := by
  simp [deformedQExpTerm_def]

/-- The deformed $q$-exponential $\mathrm{e}_q(z, u)$, defined by $1 + \frac{z}{1 - q}$ when
$u = 0$ and $\sum_{n = 0}^\infty u^{\binom{n}{2}} \frac{z^n}{(q; q)_n}$ when $u \ne 0$. -/
noncomputable def deformedQExp (q u z : 𝕜) : 𝕜 := by
  classical
  exact if u = 0 then 1 + z / (1 - q) else ∑' n : ℕ, deformedQExpTerm q u z n

/-- Defining piecewise formula for `QCalculus.deformedQExp`. -/
theorem deformedQExp_def (q u z : 𝕜) :
    deformedQExp q u z =
      by classical exact if u = 0 then 1 + z / (1 - q) else ∑' n : ℕ, deformedQExpTerm q u z n :=
  rfl

/-- Series formula for `QCalculus.deformedQExp` when $u \ne 0$. -/
theorem deformedQExp_of_ne_zero {q u : 𝕜} (hu : u ≠ 0) (z : 𝕜) :
    deformedQExp q u z = ∑' n : ℕ, deformedQExpTerm q u z n := by
  classical
  exact ite_eq_right_iff.mpr fun h ↦ (hu h).elim

/-- Evaluation at $u = 0$: $\mathrm{e}_q(z, 0) = 1 + \frac{z}{1 - q}$. -/
@[simp, grind =]
theorem deformedQExp_zero_mid (q z : 𝕜) : deformedQExp q 0 z = 1 + z / (1 - q) := by
  classical
  exact ite_eq_left_iff.mpr fun h ↦ (h rfl).elim

/-- Evaluation at $z = 0$: $\mathrm{e}_q(0, u) = 1$. -/
@[simp, grind =]
theorem deformedQExp_zero_right (q u : 𝕜) : deformedQExp q u 0 = 1 := by
  classical
  by_cases hu : u = 0
  · subst hu; simp
  · rw [deformedQExp_of_ne_zero hu, tsum_eq_single 0]
    · exact deformedQExpTerm_zero q u 0
    · intro n hn
      rw [deformedQExpTerm_def, zero_pow hn, zero_div, mul_zero]

/-- Unconditional series representation of `QCalculus.deformedQExp` valid for all $u \in \mathbb{k}$
(including $u = 0$): $\mathrm{e}_q(z, u) = \sum_{n = 0}^\infty u^{\binom{n}{2}}
\frac{z^n}{(q; q)_n}$. -/
theorem deformedQExp_eq_tsum (q u z : 𝕜) :
    deformedQExp q u z = ∑' n : ℕ, deformedQExpTerm q u z n := by
  classical
  by_cases hu : u = 0
  · subst hu
    rw [deformedQExp_zero_mid, tsum_eq_sum (s := Finset.range 2)]
    · simp [Finset.sum_range_succ, deformedQExpTerm_def, TauCeti.qPochhammer_succ]
    · intro n hn
      rw [Finset.mem_range, not_lt] at hn
      have hpos : 0 < n.choose 2 := by
        rw [Nat.choose_two_right]
        have hm : 2 ≤ n * (n - 1) := by
          rcases n with _ | _ | k
          · omega
          · omega
          · simp only [Nat.add_one_sub_one]; nlinarith
        exact Nat.div_pos hm (by norm_num)
      rw [deformedQExpTerm_def, zero_pow hpos.ne', zero_mul]
  · exact deformedQExp_of_ne_zero hu z

/-- Basic hypergeometric representation $\mathrm{e}_q(z, u) = {}_1\Phi_0(0; -; q, u, z)$, valid
for all $q, u, z \in \mathbb{k}$. -/
theorem deformedQExp_eq_deformedBasicHypergeom_zero (q u z : 𝕜) :
    deformedQExp q u z = deformedBasicHypergeom ![0] ![] q u z := by
  rw [deformedQExp_eq_tsum, deformedBasicHypergeom_one_zero_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  rw [deformedQExpTerm_def, TauCeti.qPochhammer_zero_left, one_div_mul_eq_div]

/-- The Rogers--Ramanujan $q$-exponential function
$\mathcal{R}_q(z) = \mathrm{e}_q(q z, q^2) = \sum_{n = 0}^\infty q^{n^2} \frac{z^n}{(q; q)_n}$. -/
noncomputable def rogersRamanujanQExp (q z : 𝕜) : 𝕜 :=
  deformedQExp q (q ^ 2) (q * z)

/-- Defining formula for `QCalculus.rogersRamanujanQExp`. -/
theorem rogersRamanujanQExp_def (q z : 𝕜) :
    rogersRamanujanQExp q z = deformedQExp q (q ^ 2) (q * z) :=
  rfl

/-- Evaluation at $z = 0$: $\mathcal{R}_q(0) = 1$. -/
@[simp, grind =]
theorem rogersRamanujanQExp_zero_right (q : 𝕜) : rogersRamanujanQExp q 0 = 1 := by
  rw [rogersRamanujanQExp_def, mul_zero, deformedQExp_zero_right]

/-- Explicit series formula $\mathcal{R}_q(z) = \sum_{n = 0}^\infty q^{n^2} \frac{z^n}{(q; q)_n}$
for all $q, z \in \mathbb{k}$. -/
theorem rogersRamanujanQExp_eq_tsum (q z : 𝕜) :
    rogersRamanujanQExp q z = ∑' n : ℕ, q ^ (n ^ 2) * (z ^ n / TauCeti.qPochhammer q q n) := by
  rw [rogersRamanujanQExp_def, deformedQExp_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [deformedQExpTerm_def, ← pow_mul, mul_pow, mul_div_assoc', mul_div_assoc', ← mul_assoc,
    ← pow_add]
  have hcho : 2 * n.choose 2 + n = n ^ 2 := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
    cases n with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel]; ring
  rw [hcho]

end Definitions

section ExtonDefinition

/-- The Exton $q$-exponential function
$\mathcal{E}_q(z) = \mathrm{e}_q(z, q^{1 / 2})$ over $\mathbb{C}$. -/
noncomputable def extonQExp (q z : ℂ) : ℂ :=
  deformedQExp q (q ^ (1 / 2 : ℂ)) z

/-- Defining formula for `QCalculus.extonQExp`. -/
theorem extonQExp_def (q z : ℂ) :
    extonQExp q z = deformedQExp q (q ^ (1 / 2 : ℂ)) z :=
  rfl

/-- Evaluation at $z = 0$: $\mathcal{E}_q(0) = 1$. -/
@[simp, grind =]
theorem extonQExp_zero_right (q : ℂ) : extonQExp q 0 = 1 := by
  rw [extonQExp_def, deformedQExp_zero_right]

/-- Explicit series formula
$\mathcal{E}_q(z) = \sum_{n = 0}^\infty q^{\frac{1}{2}\binom{n}{2}} \frac{z^n}{(q; q)_n}$
over $\mathbb{C}$. -/
theorem extonQExp_eq_tsum (q z : ℂ) :
    extonQExp q z =
      ∑' n : ℕ, q ^ ((n.choose 2 : ℂ) / 2) * (z ^ n / TauCeti.qPochhammer q q n) := by
  rw [extonQExp_def, deformedQExp_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [deformedQExpTerm_def, ← Complex.cpow_nat_mul]
  congr 2
  ring

end ExtonDefinition

/-! ### Reduction identities for deformed $q$-exponentials and ${}_{r + 1}\Phi_r$ -/

section Reductions

private lemma cpow_half_sq' (w : ℂ) : (w ^ (1 / 2 : ℂ)) ^ (2 : ℕ) = w := by
  rw [← Complex.cpow_nat_mul]; norm_num

private def doubleParityEquiv (n : ℕ) : Fin (2 * n) ≃ Fin n × Fin 2 where
  toFun j := (⟨j.val / 2, by omega⟩, ⟨j.val % 2, by omega⟩)
  invFun p := ⟨2 * p.1.val + p.2.val, by omega⟩
  left_inv j := Fin.ext (by dsimp only; omega)
  right_inv p := Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))

private lemma prod_double_signed_qPochhammer {𝕜 : Type*} [CommRing 𝕜] {n : ℕ}
    {sa a : Fin n → 𝕜} (hsa : ∀ i, sa i ^ 2 = a i) {sqq q : 𝕜} (hsq : sqq ^ 2 = q) (k : ℕ) :
    (∏ j : Fin (2 * n), TauCeti.qPochhammer
        (if j.val % 2 = 0 then sa ⟨j.val / 2, by omega⟩ else -sa ⟨j.val / 2, by omega⟩) sqq k) =
      ∏ i : Fin n, TauCeti.qPochhammer (a i) q k := by
  rw [← Equiv.prod_comp (doubleParityEquiv n).symm, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Fin.prod_univ_two]
  have h0 : (doubleParityEquiv n).symm (i, 0) = ⟨2 * i.val, by omega⟩ := rfl
  have h1 : (doubleParityEquiv n).symm (i, 1) = ⟨2 * i.val + 1, by omega⟩ := rfl
  rw [h0, h1]
  have hm0 : (2 * i.val) % 2 = 0 := by omega
  have hd0 : (2 * i.val) / 2 = i.val := by omega
  have hm1 : (2 * i.val + 1) % 2 ≠ 0 := by omega
  have hd1 : (2 * i.val + 1) / 2 = i.val := by omega
  simp only [hm0, ↓reduceIte, hm1, hd0, hd1, Fin.eta]
  rw [← qPochhammer_sq_sq (sa i) sqq k, hsa i, hsq]

variable {𝕜 : Type*} [NormedField 𝕜]

/-- Euler-I $q$-exponential specialization ($u = 1$):
$\mathrm{e}_q(z, 1) = (z; q)_\infty^{-1}$ for $\lVert q \rVert < 1$ and $\lVert z \rVert < 1$ in a
complete normed field `𝕜`. -/
theorem deformedQExp_one_mid [CompleteSpace 𝕜] {q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    deformedQExp q 1 z = (TauCeti.qPochhammerInf z q)⁻¹ := by
  rw [deformedQExp_eq_tsum]
  simpa only [deformedQExpTerm_def, one_pow, one_mul, one_div] using
    tsum_inv_qPochhammer_mul_pow hq hz

/-- Euler-II $q$-exponential specialization ($u = q$):
$\mathrm{e}_q(-z, q) = (z; q)_\infty$ for $\lVert q \rVert < 1$ and arbitrary $z \in \mathbb{k}$
in a complete normed field `𝕜`. -/
theorem deformedQExp_self_mid [CompleteSpace 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) (z : 𝕜) :
    deformedQExp q q (-z) = TauCeti.qPochhammerInf z q := by
  rw [deformedQExp_eq_tsum, ← tsum_euler_qPochhammerInf hq z]
  refine tsum_congr fun n ↦ ?_
  rw [deformedQExpTerm_def, neg_pow, mul_comm ((-1 : 𝕜) ^ n) (z ^ n)]
  ring

/-- Euler-II reduction ($u = q$):
${}_{r + 1}\Phi_r(a; b; q, q, z) = {}_{r + 1}\phi_{r + 1}(a; b, 0; q, -z)$ for all
$a : \mathrm{Fin}\,(r + 1) \to \mathbb{k}$, $b : \mathrm{Fin}\,r \to \mathbb{k}$, and
$q, z \in \mathbb{k}$. -/
theorem deformedBasicHypergeom_eq_basicHypergeom_of_eq_succ {r : ℕ}
    (a : Fin (r + 1) → 𝕜) (b : Fin r → 𝕜) (q z : 𝕜) :
    deformedBasicHypergeom a b q q z = basicHypergeom a (Fin.snoc b 0) q (-z) := by
  rw [deformedBasicHypergeom_def, basicHypergeom_def]
  refine tsum_congr fun k ↦ ?_
  rw [deformedBasicHypergeomTerm_def, basicHypergeomTerm_def, basicHypergeomTerm_def]
  have hsnoc :
      (∏ j : Fin (r + 1), TauCeti.qPochhammer (Fin.snoc b 0 j) q k) =
        ∏ j : Fin r, TauCeti.qPochhammer (b j) q k := by
    rw [Fin.prod_univ_castSucc, Fin.snoc_last, TauCeti.qPochhammer_zero_left, mul_one]
    exact Finset.prod_congr rfl fun x _ ↦ by rw [Fin.snoc_castSucc]
  rw [hsnoc]
  have hexp0 : ((1 : ℤ) + (r : ℕ) - ((r + 1 : ℕ) : ℤ)) = (0 : ℤ) := by omega
  have hexp1 : ((1 : ℤ) + ((r + 1 : ℕ) : ℤ) - ((r + 1 : ℕ) : ℤ)) = (1 : ℤ) := by omega
  rw [hexp0, hexp1, zpow_zero, zpow_one, mul_one, neg_pow z k]
  have h1 : (-1 : 𝕜) ^ k * (-1 : 𝕜) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hsqq :
      ((-1 : 𝕜) ^ k * q ^ k.choose 2) * ((-1 : 𝕜) ^ k * z ^ k) = q ^ k.choose 2 * z ^ k := by
    calc ((-1 : 𝕜) ^ k * q ^ k.choose 2) * ((-1 : 𝕜) ^ k * z ^ k)
        = ((-1 : 𝕜) ^ k * (-1 : 𝕜) ^ k) * (q ^ k.choose 2 * z ^ k) := by ring
      _ = q ^ k.choose 2 * z ^ k := by rw [h1, one_mul]
  calc q ^ k.choose 2 *
          ((∏ i : Fin (r + 1), TauCeti.qPochhammer (a i) q k) /
            (TauCeti.qPochhammer q q k * ∏ j : Fin r, TauCeti.qPochhammer (b j) q k) * z ^ k)
      = (∏ i : Fin (r + 1), TauCeti.qPochhammer (a i) q k) /
            (TauCeti.qPochhammer q q k * ∏ j : Fin r, TauCeti.qPochhammer (b j) q k) *
          (q ^ k.choose 2 * z ^ k) := by ring
    _ = (∏ i : Fin (r + 1), TauCeti.qPochhammer (a i) q k) /
            (TauCeti.qPochhammer q q k * ∏ j : Fin r, TauCeti.qPochhammer (b j) q k) *
          (((-1 : 𝕜) ^ k * q ^ k.choose 2) * ((-1 : 𝕜) ^ k * z ^ k)) := by rw [hsqq]
    _ = _ := by ring

/-- Rogers--Ramanujan reduction ($u = q^2$):
${}_{r + 1}\Phi_r(a; b; q, q^2, q z) = {}_{r + 1}\phi_{r + 2}(a; b, 0, 0; q, q z)$ for all
$a : \mathrm{Fin}\,(r + 1) \to \mathbb{k}$, $b : \mathrm{Fin}\,r \to \mathbb{k}$, and
$q, z \in \mathbb{k}$. -/
theorem deformedBasicHypergeom_sq_mul_eq_basicHypergeom {r : ℕ}
    (a : Fin (r + 1) → 𝕜) (b : Fin r → 𝕜) (q z : 𝕜) :
    deformedBasicHypergeom a b q (q ^ 2) (q * z) =
      basicHypergeom a (Fin.snoc (Fin.snoc b 0) 0) q (q * z) := by
  rw [deformedBasicHypergeom_def, basicHypergeom_def]
  refine tsum_congr fun k ↦ ?_
  rw [deformedBasicHypergeomTerm_def, basicHypergeomTerm_def, basicHypergeomTerm_def]
  have hsnoc :
      (∏ j : Fin (r + 2), TauCeti.qPochhammer (Fin.snoc (Fin.snoc b 0) 0 j) q k) =
        ∏ j : Fin r, TauCeti.qPochhammer (b j) q k := by
    rw [Fin.prod_univ_castSucc, Fin.snoc_last, TauCeti.qPochhammer_zero_left, mul_one,
      Fin.prod_univ_castSucc]
    have hlast :
        TauCeti.qPochhammer
            (Fin.snoc (α := fun _ ↦ 𝕜) (Fin.snoc (α := fun _ ↦ 𝕜) b 0) 0
              (Fin.last r).castSucc) q k = 1 := by
      have harg :
          Fin.snoc (α := fun _ ↦ 𝕜) (Fin.snoc (α := fun _ ↦ 𝕜) b 0) 0
            (Fin.castSucc (Fin.last r)) = 0 := by
        rw [Fin.snoc_castSucc, Fin.snoc_last]
      rw [harg, TauCeti.qPochhammer_zero_left]
    rw [hlast, mul_one]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    have harg :
        Fin.snoc (α := fun _ ↦ 𝕜) (Fin.snoc (α := fun _ ↦ 𝕜) b 0) 0
          (Fin.castSucc (Fin.castSucc x)) = b x := by
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
    rw [harg]
  rw [hsnoc]
  have hexp0 : ((1 : ℤ) + (r : ℕ) - ((r + 1 : ℕ) : ℤ)) = (0 : ℤ) := by omega
  have hexp2 : ((1 : ℤ) + ((r + 2 : ℕ) : ℤ) - ((r + 1 : ℕ) : ℤ)) = (2 : ℤ) := by omega
  rw [hexp0, hexp2, zpow_zero, mul_one, zpow_two, ← pow_mul q 2]
  have hsqq :
      ((-1 : 𝕜) ^ k * q ^ k.choose 2) * ((-1 : 𝕜) ^ k * q ^ k.choose 2) =
        q ^ (2 * k.choose 2) := by
    have h1 : (-1 : 𝕜) ^ k * (-1 : 𝕜) ^ k = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    calc ((-1 : 𝕜) ^ k * q ^ k.choose 2) * ((-1 : 𝕜) ^ k * q ^ k.choose 2)
        = ((-1 : 𝕜) ^ k * (-1 : 𝕜) ^ k) * (q ^ k.choose 2 * q ^ k.choose 2) := by ring
      _ = 1 * q ^ (k.choose 2 + k.choose 2) := by rw [h1, ← pow_add]
      _ = q ^ (2 * k.choose 2) := by rw [one_mul, ← two_mul]
  rw [hsqq]
  ring

/-- Exton reduction ($u = \sqrt{q}$): whenever `sqq ^ 2 = q`, `∀ i, sa i ^ 2 = a i`, and
`∀ j, sb j ^ 2 = b j`,
${}_{r + 1}\Phi_r(a; b; q, \sqrt{q}, z) = {}_{2 r + 2}\phi_{2 r + 2}
(\pm \sqrt{a}; \pm \sqrt{b}, -\sqrt{q}, 0; \sqrt{q}, -z)$. -/
theorem deformedBasicHypergeom_exton_eq_basicHypergeom {r : ℕ}
    {a : Fin (r + 1) → 𝕜} {b : Fin r → 𝕜} {q sqq : 𝕜}
    {sa : Fin (r + 1) → 𝕜} {sb : Fin r → 𝕜}
    (hsq : sqq ^ 2 = q) (hsa : ∀ i, sa i ^ 2 = a i) (hsb : ∀ j, sb j ^ 2 = b j) (z : 𝕜) :
    deformedBasicHypergeom a b q sqq z =
      basicHypergeom
        (fun i : Fin (2 * (r + 1)) ↦
          if i.val % 2 = 0 then sa ⟨i.val / 2, by omega⟩ else -sa ⟨i.val / 2, by omega⟩)
        (Fin.snoc
          (Fin.snoc
            (fun j : Fin (2 * r) ↦
              if j.val % 2 = 0 then sb ⟨j.val / 2, by omega⟩ else -sb ⟨j.val / 2, by omega⟩)
            (-sqq))
          0)
        sqq (-z) := by
  rw [deformedBasicHypergeom_def, basicHypergeom_def]
  refine tsum_congr fun k ↦ ?_
  let sb2 : Fin (2 * r) → 𝕜 := fun j ↦
    if j.val % 2 = 0 then sb ⟨j.val / 2, by omega⟩ else -sb ⟨j.val / 2, by omega⟩
  rw [deformedBasicHypergeomTerm_def, basicHypergeomTerm_def, basicHypergeomTerm_def]
  have hsnoc :
      (∏ j : Fin (2 * r + 2),
        TauCeti.qPochhammer (Fin.snoc (Fin.snoc sb2 (-sqq)) 0 j) sqq k) =
        (∏ j : Fin (2 * r), TauCeti.qPochhammer (sb2 j) sqq k) *
          TauCeti.qPochhammer (-sqq) sqq k := by
    rw [Fin.prod_univ_castSucc, Fin.snoc_last, TauCeti.qPochhammer_zero_left, mul_one,
      Fin.prod_univ_castSucc]
    have hlast :
        Fin.snoc (α := fun _ ↦ 𝕜) (Fin.snoc (α := fun _ ↦ 𝕜) sb2 (-sqq)) 0
          (Fin.castSucc (Fin.last (2 * r))) = -sqq := by
      rw [Fin.snoc_castSucc, Fin.snoc_last]
    rw [hlast]
    congr 1
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    have harg :
        Fin.snoc (α := fun _ ↦ 𝕜) (Fin.snoc (α := fun _ ↦ 𝕜) sb2 (-sqq)) 0
          (Fin.castSucc (Fin.castSucc x)) = sb2 x := by
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
    rw [harg]
  change sqq ^ k.choose 2 * ((∏ i : Fin (r + 1), TauCeti.qPochhammer (a i) q k) /
      (TauCeti.qPochhammer q q k * ∏ j : Fin r, TauCeti.qPochhammer (b j) q k) *
      ((-1 : 𝕜) ^ k * q ^ k.choose 2) ^ ((1 : ℤ) + (r : ℕ) - ((r + 1 : ℕ) : ℤ)) * z ^ k) =
    (∏ i : Fin (2 * (r + 1)), TauCeti.qPochhammer
      (if i.val % 2 = 0 then sa ⟨i.val / 2, by omega⟩ else -sa ⟨i.val / 2, by omega⟩) sqq k) /
      (TauCeti.qPochhammer sqq sqq k * ∏ j : Fin (2 * r + 2),
        TauCeti.qPochhammer (Fin.snoc (Fin.snoc sb2 (-sqq)) 0 j) sqq k) *
      ((-1 : 𝕜) ^ k * sqq ^ k.choose 2) ^
        ((1 : ℤ) + ((2 * r + 2 : ℕ) : ℤ) - ((2 * (r + 1) : ℕ) : ℤ)) * (-z) ^ k
  rw [hsnoc, prod_double_signed_qPochhammer hsa hsq k,
    prod_double_signed_qPochhammer hsb hsq k]
  have hqfac :
      TauCeti.qPochhammer sqq sqq k *
          ((∏ j : Fin r, TauCeti.qPochhammer (b j) q k) * TauCeti.qPochhammer (-sqq) sqq k) =
        TauCeti.qPochhammer q q k * ∏ j : Fin r, TauCeti.qPochhammer (b j) q k := by
    rw [← mul_assoc, mul_right_comm (TauCeti.qPochhammer sqq sqq k),
      ← qPochhammer_sq_sq sqq sqq k, hsq]
  rw [hqfac]
  have hexp0 : ((1 : ℤ) + (r : ℕ) - ((r + 1 : ℕ) : ℤ)) = (0 : ℤ) := by omega
  have hexp1 : ((1 : ℤ) + ((2 * r + 2 : ℕ) : ℤ) - ((2 * (r + 1) : ℕ) : ℤ)) = (1 : ℤ) := by omega
  rw [hexp0, hexp1, zpow_zero, zpow_one, mul_one, neg_pow z k]
  have h1 : (-1 : 𝕜) ^ k * (-1 : 𝕜) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hsqq :
      ((-1 : 𝕜) ^ k * sqq ^ k.choose 2) * ((-1 : 𝕜) ^ k * z ^ k) =
        sqq ^ k.choose 2 * z ^ k := by
    calc ((-1 : 𝕜) ^ k * sqq ^ k.choose 2) * ((-1 : 𝕜) ^ k * z ^ k)
        = ((-1 : 𝕜) ^ k * (-1 : 𝕜) ^ k) * (sqq ^ k.choose 2 * z ^ k) := by ring
      _ = sqq ^ k.choose 2 * z ^ k := by rw [h1, one_mul]
  calc sqq ^ k.choose 2 * ((∏ i : Fin (r + 1), TauCeti.qPochhammer (a i) q k) /
          (TauCeti.qPochhammer q q k * ∏ j : Fin r, TauCeti.qPochhammer (b j) q k) * z ^ k)
      = (∏ i : Fin (r + 1), TauCeti.qPochhammer (a i) q k) /
            (TauCeti.qPochhammer q q k * ∏ j : Fin r, TauCeti.qPochhammer (b j) q k) *
          (sqq ^ k.choose 2 * z ^ k) := by ring
    _ = (∏ i : Fin (r + 1), TauCeti.qPochhammer (a i) q k) /
            (TauCeti.qPochhammer q q k * ∏ j : Fin r, TauCeti.qPochhammer (b j) q k) *
          (((-1 : 𝕜) ^ k * sqq ^ k.choose 2) * ((-1 : 𝕜) ^ k * z ^ k)) := by rw [hsqq]
    _ = _ := by ring

/-- Basic hypergeometric ${}_1\phi_1$ representation of `QCalculus.deformedQExp` when `sqq ^ 2 = q`:
$\mathrm{e}_q(z, \sqrt{q}) = {}_1\phi_1(0; -\sqrt{q}; \sqrt{q}, -z)$. -/
theorem deformedQExp_of_sq_eq_phi11 {q sqq : 𝕜} (hsq : sqq ^ 2 = q) (z : 𝕜) :
    deformedQExp q sqq z = phi11 0 (-sqq) sqq (-z) := by
  rw [deformedQExp_eq_deformedBasicHypergeom_zero,
    deformedBasicHypergeom_exton_eq_basicHypergeom hsq
      (a := ![0]) (b := ![]) (sa := ![0]) (sb := ![])
      (fun i ↦ by fin_cases i; simp) (fun j ↦ Fin.elim0 j) z,
    phi11_def, basicHypergeom_def, basicHypergeom_def]
  refine tsum_congr fun k ↦ ?_
  let a2 : Fin (2 * (0 + 1)) → 𝕜 := fun i ↦
    if i.val % 2 = 0 then (![0] : Fin 1 → 𝕜) ⟨i.val / 2, by omega⟩
    else -(![0] : Fin 1 → 𝕜) ⟨i.val / 2, by omega⟩
  let sb0 : Fin (2 * 0) → 𝕜 := fun j ↦
    if j.val % 2 = 0 then (![] : Fin 0 → 𝕜) ⟨j.val / 2, by omega⟩
    else -(![] : Fin 0 → 𝕜) ⟨j.val / 2, by omega⟩
  let b2 : Fin (2 * 0 + 2) → 𝕜 := Fin.snoc (Fin.snoc sb0 (-sqq)) 0
  have ha2 : a2 = ![0, 0] := by ext i; fin_cases i <;> simp [a2]
  have hb2 : b2 = ![-sqq, 0] := by
    ext j; fin_cases j
    · dsimp [b2]; rfl
    · dsimp [b2]; rfl
  change basicHypergeomTerm a2 b2 sqq (-z) k = basicHypergeomTerm ![0] ![-sqq] sqq (-z) k
  rw [ha2, hb2, basicHypergeomTerm_def, basicHypergeomTerm_def,
    Fin.prod_univ_two, Fin.prod_univ_one, Fin.prod_univ_two, Fin.prod_univ_one]
  have hexp1 : ((1 : ℤ) + (1 : ℕ) - (1 : ℕ)) = (1 : ℤ) := rfl
  have hexp2 : ((1 : ℤ) + (2 : ℕ) - (2 : ℕ)) = (1 : ℤ) := rfl
  rw [hexp1, hexp2]
  simp

/-- Basic hypergeometric representation of the Exton $q$-exponential function:
$\mathcal{E}_q(z) = {}_1\phi_1(0; -q^{1 / 2}; q^{1 / 2}, -z)$ for all $q, z \in \mathbb{C}$. -/
theorem extonQExp_eq_phi11 (q z : ℂ) :
    extonQExp q z = phi11 0 (-(q ^ (1 / 2 : ℂ))) (q ^ (1 / 2 : ℂ)) (-z) :=
  deformedQExp_of_sq_eq_phi11 (cpow_half_sq' q) z

end Reductions

/-! ### Absolute convergence of deformed basic hypergeometric series -/

section Convergence

variable {𝕜 : Type*} [NormedField 𝕜]

private lemma summable_norm_pow_choose_two_mul_pow' {u : 𝕜} (hu : ‖u‖ < 1) (z : 𝕜) :
    Summable fun k : ℕ ↦ ‖u‖ ^ (k.choose 2) * ‖z‖ ^ k := by
  have hlim : Filter.Tendsto (fun k : ℕ ↦ ‖u‖ ^ k * ‖z‖) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg u) hu).mul_const ‖z‖
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with k hk
  have hch : (k + 1).choose 2 = k.choose 2 + k := by
    rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right, add_comm]
  have hnn : 0 ≤ ‖u‖ ^ (k.choose 2) * ‖z‖ ^ k := by positivity
  have hnn1 : 0 ≤ ‖u‖ ^ ((k + 1).choose 2) * ‖z‖ ^ (k + 1) := by positivity
  rw [Real.norm_of_nonneg hnn1, Real.norm_of_nonneg hnn, hch, pow_add, pow_succ]
  calc ‖u‖ ^ (k.choose 2) * ‖u‖ ^ k * (‖z‖ ^ k * ‖z‖)
      = (‖u‖ ^ k * ‖z‖) * (‖u‖ ^ (k.choose 2) * ‖z‖ ^ k) := by ring
    _ ≤ (1 / 2) * (‖u‖ ^ (k.choose 2) * ‖z‖ ^ k) := mul_le_mul_of_nonneg_right hk.le hnn

variable [CompleteSpace 𝕜]

private lemma eventually_norm_qPochhammer_ratio_le' {r s : ℕ} (a : Fin r → 𝕜) {b : Fin s → 𝕜}
    {q : 𝕜} (hq : ‖q‖ < 1) (hb : ∀ j : Fin s, ∀ k : ℕ, b j * q ^ k ≠ 1) :
    ∃ C > (0 : ℝ), ∀ᶠ k : ℕ in Filter.atTop,
      ‖(∏ i : Fin r, TauCeti.qPochhammer (a i) q k) /
        (TauCeti.qPochhammer q q k * ∏ j : Fin s, TauCeti.qPochhammer (b j) q k)‖ ≤ C := by
  have hnum : Filter.Tendsto (fun k : ℕ ↦ ∏ i : Fin r, TauCeti.qPochhammer (a i) q k)
      Filter.atTop (nhds (∏ i : Fin r, TauCeti.qPochhammerInf (a i) q)) :=
    tendsto_finsetProd Finset.univ fun i _ ↦ TauCeti.tendsto_qPochhammer hq (a i)
  have hden : Filter.Tendsto
      (fun k : ℕ ↦ TauCeti.qPochhammer q q k * ∏ j : Fin s, TauCeti.qPochhammer (b j) q k)
      Filter.atTop
      (nhds (TauCeti.qPochhammerInf q q * ∏ j : Fin s, TauCeti.qPochhammerInf (b j) q)) :=
    (TauCeti.tendsto_qPochhammer hq q).mul
      (tendsto_finsetProd Finset.univ fun j _ ↦ TauCeti.tendsto_qPochhammer hq (b j))
  have hden_ne : TauCeti.qPochhammerInf q q * ∏ j : Fin s, TauCeti.qPochhammerInf (b j) q ≠ 0 :=
    mul_ne_zero (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ TauCeti.qPochhammerInf_ne_zero hq (hb j))
  set L := (∏ i : Fin r, TauCeti.qPochhammerInf (a i) q) /
    (TauCeti.qPochhammerInf q q * ∏ j : Fin s, TauCeti.qPochhammerInf (b j) q)
  refine ⟨‖L‖ + 1, by positivity, ?_⟩
  filter_upwards [(hnum.div hden hden_ne).eventually (Metric.ball_mem_nhds L one_pos)] with k hk
  have hk' :
      ‖(∏ i : Fin r, TauCeti.qPochhammer (a i) q k) /
          (TauCeti.qPochhammer q q k * ∏ j : Fin s, TauCeti.qPochhammer (b j) q k) - L‖ < 1 := by
    simpa [Metric.mem_ball, dist_eq_norm] using hk
  exact (norm_le_norm_sub_add _ L).trans (by linarith [hk'])

/-- Absolute summability of deformed basic hypergeometric series ${}_r\Phi_s$ for $r \le s$,
$\lVert q \rVert < 1$, $\lVert u \rVert \le 1$, and $b_j q^k \ne 1$, for every $z$. -/
theorem summable_norm_deformedBasicHypergeomTerm_of_le {r s : ℕ} (hrs : r ≤ s) (a : Fin r → 𝕜)
    {b : Fin s → 𝕜} {q u : 𝕜} (hq : ‖q‖ < 1) (hu : ‖u‖ ≤ 1)
    (hb : ∀ j : Fin s, ∀ k : ℕ, b j * q ^ k ≠ 1) (z : 𝕜) :
    Summable fun k : ℕ ↦ ‖deformedBasicHypergeomTerm a b q u z k‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (summable_norm_basicHypergeomTerm_of_le hrs a hq hb z)
  rw [deformedBasicHypergeomTerm_def, norm_mul, norm_pow]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg u) hu)

/-- Summability of deformed basic hypergeometric series ${}_r\Phi_s$ for $r \le s$,
$\lVert q \rVert < 1$, $\lVert u \rVert \le 1$, and $b_j q^k \ne 1$, for every $z$. -/
theorem summable_deformedBasicHypergeomTerm_of_le {r s : ℕ} (hrs : r ≤ s) (a : Fin r → 𝕜)
    {b : Fin s → 𝕜} {q u : 𝕜} (hq : ‖q‖ < 1) (hu : ‖u‖ ≤ 1)
    (hb : ∀ j : Fin s, ∀ k : ℕ, b j * q ^ k ≠ 1) (z : 𝕜) :
    Summable (deformedBasicHypergeomTerm a b q u z) :=
  (summable_norm_deformedBasicHypergeomTerm_of_le hrs a hq hu hb z).of_norm

/-- Absolute summability of deformed basic hypergeometric series ${}_{s + 1}\Phi_s$ for
$\lVert q \rVert < 1$, $b_j q^k \ne 1$, and either $\lVert u \rVert < 1$ (entire in $z$) or
$\lVert u \rVert \le 1$ and $\lVert z \rVert < 1$. -/
theorem summable_norm_deformedBasicHypergeomTerm_of_eq_succ {r s : ℕ} (hrs : r = s + 1)
    (a : Fin r → 𝕜) {b : Fin s → 𝕜} {q u z : 𝕜} (hq : ‖q‖ < 1)
    (hb : ∀ j : Fin s, ∀ k : ℕ, b j * q ^ k ≠ 1)
    (huz : ‖u‖ < 1 ∨ (‖u‖ ≤ 1 ∧ ‖z‖ < 1)) :
    Summable fun k : ℕ ↦ ‖deformedBasicHypergeomTerm a b q u z k‖ := by
  rcases huz with hu | ⟨hu, hz⟩
  · obtain ⟨C, _, hC⟩ := eventually_norm_qPochhammer_ratio_le' a hq hb
    have hexp : ((1 : ℤ) + (s : ℤ) - (r : ℤ)) = 0 := by omega
    refine Summable.of_norm_bounded_eventually
      ((summable_norm_pow_choose_two_mul_pow' hu z).mul_left C) ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hC] with k hk
    rw [norm_norm, deformedBasicHypergeomTerm_def, basicHypergeomTerm_def, hexp, zpow_zero,
      mul_one, norm_mul, norm_mul, norm_pow, norm_pow]
    calc ‖u‖ ^ (k.choose 2) *
            (‖(∏ i : Fin r, TauCeti.qPochhammer (a i) q k) /
              (TauCeti.qPochhammer q q k * ∏ j : Fin s, TauCeti.qPochhammer (b j) q k)‖ *
              ‖z‖ ^ k)
        ≤ ‖u‖ ^ (k.choose 2) * (C * ‖z‖ ^ k) := by gcongr
      _ = C * (‖u‖ ^ (k.choose 2) * ‖z‖ ^ k) := by ring
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (summable_norm_basicHypergeomTerm_of_eq_succ hrs a hq hz hb)
    rw [deformedBasicHypergeomTerm_def, norm_mul, norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg u) hu)

/-- Summability of deformed basic hypergeometric series ${}_{s + 1}\Phi_s$ for
$\lVert q \rVert < 1$, $b_j q^k \ne 1$, and either $\lVert u \rVert < 1$ or
$\lVert u \rVert \le 1$ and $\lVert z \rVert < 1$. -/
theorem summable_deformedBasicHypergeomTerm_of_eq_succ {r s : ℕ} (hrs : r = s + 1)
    (a : Fin r → 𝕜) {b : Fin s → 𝕜} {q u z : 𝕜} (hq : ‖q‖ < 1)
    (hb : ∀ j : Fin s, ∀ k : ℕ, b j * q ^ k ≠ 1)
    (huz : ‖u‖ < 1 ∨ (‖u‖ ≤ 1 ∧ ‖z‖ < 1)) :
    Summable (deformedBasicHypergeomTerm a b q u z) :=
  (summable_norm_deformedBasicHypergeomTerm_of_eq_succ hrs a hq hb huz).of_norm

/-- Absolute summability of the deformed $q$-exponential series for $\lVert q \rVert < 1$ and
either $\lVert u \rVert < 1$ or $\lVert u \rVert \le 1$ and $\lVert z \rVert < 1$. -/
theorem summable_norm_deformedQExpTerm {q u z : 𝕜} (hq : ‖q‖ < 1)
    (huz : ‖u‖ < 1 ∨ (‖u‖ ≤ 1 ∧ ‖z‖ < 1)) :
    Summable fun n : ℕ ↦ ‖deformedQExpTerm q u z n‖ := by
  refine (summable_norm_deformedBasicHypergeomTerm_of_eq_succ (r := 1) (s := 0) rfl
    ![0] (b := ![]) hq (fun j ↦ Fin.elim0 j) huz).congr fun n ↦ ?_
  rw [deformedBasicHypergeomTerm_def, deformedQExpTerm_def, basicHypergeomTerm_def,
    Fin.prod_univ_one, Fin.prod_univ_zero, mul_one]
  have hexp : ((1 : ℤ) + (0 : ℕ) - (1 : ℕ)) = (0 : ℤ) := rfl
  simp only [Matrix.cons_val_zero, TauCeti.qPochhammer_zero_left, hexp, zpow_zero, mul_one,
    one_div, norm_mul, norm_div, norm_inv, norm_pow]
  rw [mul_comm ‖TauCeti.qPochhammer q q n‖⁻¹ (‖z‖ ^ n), div_eq_mul_inv]

/-- Summability of the deformed $q$-exponential series for $\lVert q \rVert < 1$ and either
$\lVert u \rVert < 1$ or $\lVert u \rVert \le 1$ and $\lVert z \rVert < 1$. -/
theorem summable_deformedQExpTerm {q u z : 𝕜} (hq : ‖q‖ < 1)
    (huz : ‖u‖ < 1 ∨ (‖u‖ ≤ 1 ∧ ‖z‖ < 1)) :
    Summable (deformedQExpTerm q u z) :=
  (summable_norm_deformedQExpTerm hq huz).of_norm

end Convergence

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma qPochhammer_half_pos (n : ℕ) : 0 < TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) n := by
  rw [TauCeti.qPochhammer_def]
  refine Finset.prod_pos fun k _ ↦ sub_pos.mpr ?_
  have hpow : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

/-- Concrete non-triviality witness on $\mathbb{R}$:
$\mathrm{e}_{1/2}(1/2, 1/2) > 1$ (in particular nonzero and distinct from `1`). -/
theorem deformedQExp_half_half_gt_one : 1 < deformedQExp (1 / 2 : ℝ) (1 / 2) (1 / 2) := by
  have hq : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hsum := summable_deformedQExpTerm (q := (1 / 2 : ℝ)) (u := 1 / 2) (z := 1 / 2) hq
    (Or.inl hq)
  rw [deformedQExp_eq_tsum]
  have hnonneg : ∀ n : ℕ, 0 ≤ deformedQExpTerm (1 / 2 : ℝ) (1 / 2) (1 / 2) n := fun n ↦ by
    rw [deformedQExpTerm_def]
    have hqp := qPochhammer_half_pos n
    positivity
  have hle := hsum.sum_le_tsum (Finset.range 2) fun n _ ↦ hnonneg n
  have hval : (∑ n ∈ Finset.range 2, deformedQExpTerm (1 / 2 : ℝ) (1 / 2) (1 / 2) n) = 2 := by
    simp [Finset.sum_range_succ, deformedQExpTerm_def, TauCeti.qPochhammer_succ]
    norm_num
  linarith

/-- Sharpness divergence witness at the convergence boundary $(u, z) = (1, 1)$ over $\mathbb{C}$:
the deformed $q$-exponential series with $q = 1/2$ diverges at $(u, z) = (1, 1)$. -/
theorem not_summable_deformedQExp_witness_at_one :
    ¬ Summable (deformedQExpTerm (1 / 2 : ℂ) 1 1) := by
  have hdiv := not_summable_qBinomial_witness_at_one
  intro hs
  apply hdiv
  refine hs.congr fun k ↦ ?_
  rw [deformedQExpTerm_def, one_pow, one_mul, TauCeti.qPochhammer_zero_left, one_pow, mul_one,
    one_div]

/-- Concrete convergence witness outside the classical unit disk on $\mathbb{R}$:
${}_1\Phi_0(1/2; -; 1/2, 1/2, 1) > 1$ (since $\lvert u \rvert = 1/2 < 1$ yields absolute
convergence at $z = 1$). -/
theorem deformedBasicHypergeom_one_zero_gt_one :
    1 < deformedBasicHypergeom ![(1 / 2 : ℝ)] ![] (1 / 2) (1 / 2) 1 := by
  have hq : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  rw [deformedBasicHypergeom_one_zero_eq_tsum]
  have hsum : Summable fun k : ℕ ↦
      (1 / 2 : ℝ) ^ (k.choose 2) *
        (TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) k / TauCeti.qPochhammer (1 / 2) (1 / 2) k *
          (1 : ℝ) ^ k) :=
    (summable_deformedBasicHypergeomTerm_of_eq_succ (r := 1) (s := 0) rfl
      ![(1 / 2 : ℝ)] (b := ![]) hq (fun j ↦ Fin.elim0 j) (Or.inl hq)).congr fun k ↦ by
        rw [deformedBasicHypergeomTerm_def, basicHypergeomTerm_def, Fin.prod_univ_one,
          Fin.prod_univ_zero, mul_one]
        have hexp : ((1 : ℤ) + (0 : ℕ) - (1 : ℕ)) = (0 : ℤ) := rfl
        rw [hexp, zpow_zero, mul_one, Matrix.cons_val_zero]
  have hnonneg : ∀ k : ℕ, 0 ≤ (1 / 2 : ℝ) ^ (k.choose 2) *
      (TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) k / TauCeti.qPochhammer (1 / 2) (1 / 2) k *
        (1 : ℝ) ^ k) := fun k ↦ by
    have hqp := qPochhammer_half_pos k
    positivity
  have hle := hsum.sum_le_tsum (Finset.range 2) fun k _ ↦ hnonneg k
  have hval : (∑ k ∈ Finset.range 2, (1 / 2 : ℝ) ^ (k.choose 2) *
      (TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) k / TauCeti.qPochhammer (1 / 2) (1 / 2) k *
        (1 : ℝ) ^ k)) = 2 := by
    simp [Finset.sum_range_succ, TauCeti.qPochhammer_succ]
    norm_num
  have hle' : (2 : ℝ) ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ (k.choose 2) *
      (TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) k / TauCeti.qPochhammer (1 / 2) (1 / 2) k *
        (1 : ℝ) ^ k) := by
    simpa only [hval] using hle
  linarith

end Witnesses

end QCalculus
