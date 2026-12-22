module

public import PaperLib.NumberTheory.SelbergDelange.DivisorPower
public import PaperLib.NumberTheory.Sieve.SquarefreeTuple

import PaperLib.NumberTheory.EulerProduct.MoebiusFactor
import PaperLib.NumberTheory.EulerProduct.PositiveMertensProduct
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Data.Fin.Tuple.Finset

/-!
# Squarefree Tuple Sieves in Multiplicative Boxes and Box-Sieve Euler Products

Develops the general-$q$ squarefree tuple sieve in multiplicative boxes
$\prod_{i=1}^q (A_i, \lambda A_i]$, local modulo-$m$ congruence counts, and the Euler product
$\Delta_q = \prod_p (1 - 1/p)^q (1 + q/p)$.

## Main declarations

- `Nat.squarefree_prod_iff_pairwise_coprime`,
  `Nat.isAdmissibleSquarefreeTuple_true_iff_squarefree_prod`,
  `Nat.sum_moebius_sq_dvd_eq_ite_squarefree`, `Nat.exists_tuple_mul_eq_of_dvd_prod`,
  `Nat.divisorTupleFinset`, `Nat.card_divisorTupleFinset_eq_divisorPow`,
  `Nat.exists_card_divisorTupleFinset_sq_le_rpow`
- `Nat.sqDivTupleCount`, `Nat.sqDivTupleCount_mul_of_coprime`,
  `Nat.one_sub_sqDivTupleCount_prime_sq_div`, `Nat.sqDivTupleCount_prime_sq_div_bounds`
- `EulerProduct.squarefreeBoxDelta`, `EulerProduct.multipliable_squarefreeBoxDelta`,
  `EulerProduct.squarefreeBoxDelta_pos`, `EulerProduct.squarefreeBoxDelta_one_eq`,
  `EulerProduct.squarefreeBoxDelta_two_eq`, `EulerProduct.squarefreeBoxDelta_three_eq`,
  `EulerProduct.summable_norm_moebius_sqDivTupleCount`,
  `EulerProduct.hasSum_moebius_sqDivTupleCount_eq_squarefreeBoxDelta`
- `Nat.squarefreeTupleBoxCount`, `Nat.squarefreeTupleBoxCount_eq_card_filter_piFinset`,
  `Nat.tendsto_squarefreeTupleBoxCount_div`, `Nat.tendsto_squarefreeTupleBoxCount_div_one`,
  `Nat.tendsto_squarefreeTupleBoxCount_div_two`

## References

* Quan-Hui Yang, Lilu Zhao, *Products of Two Integers Avoiding Perfect Powers*, arXiv:2608.11921
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ArithmeticFunction ArithmeticFunction.zeta ArithmeticFunction.Moebius Topology

/-! ### Part 1: Squarefree Tuple Equivalence, Möbius Indicator, and Divisor Factorization -/

namespace Nat

/-- A finite product $\prod_i u_i$ is squarefree iff each $u_i$ is squarefree and distinct
coordinates are pairwise coprime. -/
theorem squarefree_prod_iff_pairwise_coprime {ι : Type*} [Fintype ι] {u : ι → ℕ} :
    Squarefree (∏ i, u i) ↔
      (∀ i, Squarefree (u i)) ∧ Pairwise (fun i j ↦ (u i).Coprime (u j)) := by
  classical
  refine ⟨fun hsq ↦ ⟨fun i ↦ hsq.squarefree_of_dvd (Finset.dvd_prod_of_mem u (Finset.mem_univ i)),
    fun i j hij ↦ Nat.coprime_of_squarefree_mul (hsq.squarefree_of_dvd ?_)⟩,
    fun ⟨hsq, hcop⟩ ↦ squarefree_prod_of_pairwise_coprime (fun i _ ↦ hsq i)
      fun _ _ _ _ hij ↦ hcop hij⟩
  rw [← Finset.mul_prod_erase Finset.univ u (Finset.mem_univ i)]
  exact mul_dvd_mul_left (u i)
    (Finset.dvd_prod_of_mem u (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩))

/-- Equivalence between `Squarefree (∏ i, u i)` and `Nat.IsAdmissibleSquarefreeTuple` with the
trivial prime relation. -/
theorem isAdmissibleSquarefreeTuple_true_iff_squarefree_prod {ι : Type*} [Fintype ι] {u : ι → ℕ} :
    IsAdmissibleSquarefreeTuple (fun _ _ ↦ True) u ↔ Squarefree (∏ i, u i) := by
  rw [isAdmissibleSquarefreeTuple_iff, squarefree_prod_iff_pairwise_coprime]
  exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, fun _ _ _ _ ↦ trivial⟩⟩

/-- Positive witness: `![3, 2]` has squarefree product. -/
theorem squarefree_prod_fin2_three_two : Squarefree (∏ i : Fin 2, (![3, 2] : Fin 2 → ℕ) i) :=
  squarefree_prod_iff_pairwise_coprime.mpr
    ⟨fun i ↦ by fin_cases i <;> [exact Nat.prime_three.squarefree; exact Nat.prime_two.squarefree],
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide⟩

/-- Negative witness: `![2, 6]` has squarefree entries yet product $12$ is not squarefree. -/
theorem not_squarefree_prod_fin2_two_six : ¬ Squarefree (∏ i : Fin 2, (![2, 6] : Fin 2 → ℕ) i) :=
  fun h ↦ (by norm_num : ¬ Nat.Coprime 2 6)
    ((squarefree_prod_iff_pairwise_coprime.mp h).2 (by decide : (0 : Fin 2) ≠ 1))

/-- Möbius square-divisor indicator identity: for $0 < u$,
$\sum_{1 \le t \le u,\, t^2 \mid u} \mu(t)$ equals $1$ if $u$ is squarefree and $0$ otherwise. -/
theorem sum_moebius_sq_dvd_eq_ite_squarefree {u : ℕ} (hu : 0 < u) :
    (∑ t ∈ (Finset.Icc 1 u).filter (fun t ↦ t ^ 2 ∣ u), μ t) =
      if Squarefree u then 1 else 0 := by
  obtain ⟨a, b, ha, hb, hab, hsq⟩ := Nat.sq_mul_squarefree_of_pos hu
  have hfilter : (Finset.Icc 1 u).filter (fun t ↦ t ^ 2 ∣ u) = b.divisors := by
    ext t; rw [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    refine ⟨fun ⟨⟨ht1, _⟩, htd⟩ ↦ ⟨?_, hb.ne'⟩, fun ⟨htb, _⟩ ↦ ⟨⟨Nat.pos_of_dvd_of_pos htb hb,
      (Nat.le_of_dvd hb htb).trans ((Nat.le_self_pow two_ne_zero b).trans
        ((Nat.le_mul_of_pos_right (b ^ 2) ha).trans_eq hab))⟩,
      (pow_dvd_pow_of_dvd htb 2).trans ⟨a, hab.symm⟩⟩⟩
    have ht0 : t ≠ 0 := by omega
    rw [← Nat.factorization_le_iff_dvd ht0 hb.ne']; intro p
    have hfac := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 ht0) hu.ne').mpr htd p
    rw [← hab, Nat.factorization_mul (pow_ne_zero 2 hb.ne') ha.ne', add_apply,
      Nat.factorization_pow, Nat.factorization_pow, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul] at hfac
    have hsqp := hsq.natFactorization_le_one p; omega
  rw [hfilter, ← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
    ArithmeticFunction.one_apply]
  have hb1 : b = 1 ↔ Squarefree u :=
    ⟨fun h ↦ by rwa [show u = a by rw [← hab, h, one_pow, one_mul]],
      fun h ↦ Nat.isUnit_iff.mp (h b (by rw [← sq]; exact ⟨a, hab.symm⟩))⟩
  simp only [hb1]

/-- Positive witness for `Nat.sum_moebius_sq_dvd_eq_ite_squarefree` at $u = 6$. -/
theorem sum_moebius_sq_dvd_six : (∑ t ∈ (Finset.Icc 1 6).filter (fun t ↦ t ^ 2 ∣ 6), μ t) = 1 :=
  (sum_moebius_sq_dvd_eq_ite_squarefree (by omega)).trans (ite_eq_left
    ((Nat.squarefree_mul (by decide : Nat.Coprime 2 3)).mpr
      ⟨Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩))

/-- Negative witness for `Nat.sum_moebius_sq_dvd_eq_ite_squarefree` at $u = 12$. -/
theorem sum_moebius_sq_dvd_twelve :
    (∑ t ∈ (Finset.Icc 1 12).filter (fun t ↦ t ^ 2 ∣ 12), μ t) = 0 :=
  (sum_moebius_sq_dvd_eq_ite_squarefree (by omega)).trans
    (ite_eq_right fun h ↦ (by decide : ¬ IsUnit 2) (h 2 (by decide)))

/-- General divisor-tuple decomposition: if $0 < m$ divides $\prod_{i < q} u_i$ with $u_i > 0$,
then $\exists d : \mathrm{Fin}\,q \to \mathbb{N}$ with $0 < d_i$, $d_i \mid u_i$, and
$\prod_i d_i = m$. -/
theorem exists_tuple_mul_eq_of_dvd_prod_of_pos {q m : ℕ} (hm : 0 < m) {u : Fin q → ℕ}
    (hu : ∀ i, 0 < u i) (hdvd : m ∣ ∏ i, u i) :
    ∃ d : Fin q → ℕ, (∀ i, 0 < d i ∧ d i ∣ u i) ∧ ∏ i, d i = m := by
  induction q generalizing m with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Nat.dvd_one] at hdvd
    exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, by simpa using hdvd.symm⟩
  | succ q ih =>
    rw [Fin.prod_univ_succ] at hdvd
    obtain ⟨d₀, m', hd₀u, hm'prod, hm_eq⟩ := exists_dvd_and_dvd_of_dvd_mul hdvd
    have hd₀_pos : 0 < d₀ := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hm_eq; omega
    have hm'_pos : 0 < m' := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hm_eq; omega
    obtain ⟨d', hd', hd'prod⟩ := ih hm'_pos (fun i ↦ hu i.succ) hm'prod
    refine ⟨Fin.cons d₀ d', fun i ↦ Fin.cases ⟨hd₀_pos, hd₀u⟩ (fun j ↦ hd' j) i, ?_⟩
    rw [Fin.prod_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ]; rw [hd'prod, ← hm_eq]

/-- Square-divisor tuple decomposition: if $0 < t$, $\forall i,\, 0 < u_i$, and
$t^2 \mid \prod_i u_i$, then $\exists d : \mathrm{Fin}\,q \to \mathbb{N}$ with
$(\forall i,\, 0 < d_i \land d_i \mid u_i)$ and $\prod_i d_i = t^2$. -/
theorem exists_tuple_mul_eq_of_dvd_prod {q t : ℕ} (ht : 0 < t) {u : Fin q → ℕ}
    (hu : ∀ i, 0 < u i) (hdvd : t ^ 2 ∣ ∏ i, u i) :
    ∃ d : Fin q → ℕ, (∀ i, 0 < d i ∧ d i ∣ u i) ∧ ∏ i, d i = t ^ 2 :=
  exists_tuple_mul_eq_of_dvd_prod_of_pos (pow_pos ht 2) hu hdvd

/-- Finite set of positive $q$-tuples $d : \mathrm{Fin}\,q \to \mathbb{N}$ with
$\prod_i d_i = m$. -/
def divisorTupleFinset (q m : ℕ) : Finset (Fin q → ℕ) :=
  (Fintype.piFinset fun _ : Fin q ↦ Finset.Icc 1 m).filter (fun d ↦ ∏ i, d i = m)

/-- Membership characterization of `Nat.divisorTupleFinset`. -/
@[simp, grind =] theorem mem_divisorTupleFinset {q m : ℕ} {d : Fin q → ℕ} :
    d ∈ divisorTupleFinset q m ↔ (∀ i, 0 < d i) ∧ ∏ i, d i = m := by
  rw [divisorTupleFinset, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ (Finset.mem_Icc.mp (h1 i)).1, h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ Finset.mem_Icc.mpr ⟨h1 i, ?_⟩, h2⟩⟩
  rcases eq_or_ne m 0 with rfl | hm0
  · exact absurd h2 (Finset.prod_pos fun j _ ↦ h1 j).ne'
  · exact Nat.le_of_dvd (Nat.pos_of_ne_zero hm0)
      (h2 ▸ Finset.dvd_prod_of_mem d (Finset.mem_univ i))

private lemma card_divisorTupleFinset_eq_zeta_pow (q m : ℕ) :
    (divisorTupleFinset q m).card = ((ζ : ArithmeticFunction ℕ) ^ q) m := by
  induction q generalizing m with
  | zero =>
    rw [pow_zero, ArithmeticFunction.one_apply]; split_ifs with hm1
    · subst hm1; rw [show divisorTupleFinset 0 1 = {Fin.elim0} from by
        ext d; simp [Subsingleton.elim d Fin.elim0], Finset.card_singleton]
    · rw [show divisorTupleFinset 0 m = ∅ from by ext d; simp [Ne.symm hm1], Finset.card_empty]
  | succ q ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · rw [show divisorTupleFinset (q + 1) 0 = ∅ from by
        ext d; simp only [mem_divisorTupleFinset, Finset.notMem_empty, iff_false, not_and]
        exact fun hp hpr ↦ (Finset.prod_pos fun i _ ↦ hp i).ne' hpr, Finset.card_empty,
        ArithmeticFunction.map_zero]
    · rw [pow_succ, ArithmeticFunction.mul_apply]
      let ins (z : ℕ) : (Fin q → ℕ) ↪ (Fin (q + 1) → ℕ) :=
        ⟨fun d' ↦ Fin.cons z d', fun _ _ hab ↦ by
          ext i; have h := congrFun hab i.succ; simpa using h⟩
      have hins (z : ℕ) (d' : Fin q → ℕ) : ins z d' = Fin.cons z d' := rfl
      have hbi : divisorTupleFinset (q + 1) m = m.divisorsAntidiagonal.biUnion fun x ↦
          (divisorTupleFinset q x.1).map (ins x.2) := by
        ext d; rw [Finset.mem_biUnion, mem_divisorTupleFinset]; constructor
        · rintro ⟨hpos, hprod⟩; rw [Fin.prod_univ_succ] at hprod
          exact ⟨(∏ j : Fin q, d j.succ, d 0), Nat.mem_divisorsAntidiagonal.mpr
            ⟨by rw [mul_comm, hprod], hm0⟩, Finset.mem_map.mpr ⟨fun j ↦ d j.succ,
            mem_divisorTupleFinset.mpr ⟨fun j ↦ hpos j.succ, rfl⟩,
            by rw [hins]; ext i; exact Fin.cases rfl (fun _ ↦ rfl) i⟩⟩
        · rintro ⟨x, hx, hmem⟩; rcases Finset.mem_map.mp hmem with ⟨d', hd', rfl⟩
          rw [mem_divisorTupleFinset] at hd'; rw [hins]
          rcases Nat.mem_divisorsAntidiagonal.mp hx with ⟨hmul, _⟩
          have hx2 : 0 < x.2 := Nat.pos_of_ne_zero fun h ↦ by
            rw [h, mul_zero] at hmul; exact hm0 hmul.symm
          refine ⟨fun i ↦ Fin.cases hx2 (fun j ↦ hd'.1 j) i, ?_⟩
          rw [Fin.prod_univ_succ, Fin.cons_zero]
          simp only [Fin.cons_succ]; rw [hd'.2, mul_comm, hmul]
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [Finset.card_map, ih x.1, ArithmeticFunction.zeta_apply_ne
          (Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hx)).ne', mul_one]
      · intro x _ y _ hxy; simp only [Function.onFun, Finset.disjoint_left]; intro d hdx hdy
        rcases Finset.mem_map.mp hdx with ⟨d₁, hd₁, rfl⟩
        rcases Finset.mem_map.mp hdy with ⟨d₂, hd₂, heq⟩; rw [hins, hins] at heq
        have hx2 : x.2 = y.2 := by simpa using congrFun heq.symm 0
        have hd_eq : d₁ = d₂ := by ext j; simpa using congrFun heq.symm j.succ
        subst hd_eq; rw [mem_divisorTupleFinset] at hd₁ hd₂
        exact hxy (Prod.ext (hd₁.2.symm.trans hd₂.2) hx2)

/-- Exact equality `(divisorTupleFinset q m).card = ArithmeticFunction.divisorPow (q : ℝ) m`. -/
theorem card_divisorTupleFinset_eq_divisorPow (q m : ℕ) :
    ((divisorTupleFinset q m).card : ℝ) = ArithmeticFunction.divisorPow (q : ℝ) m := by
  have hcoe : ∀ k n : ℕ, (((ζ : ArithmeticFunction ℕ) ^ k) n : ℝ) =
      ((ζ : ArithmeticFunction ℝ) ^ k) n := fun k ↦ by
    induction k with
    | zero => intro n; simp [ArithmeticFunction.one_apply]
    | succ k ih =>
      intro n; rw [pow_succ, pow_succ, ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply,
        Nat.cast_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by
        rw [Nat.cast_mul, ih x.1]; simp [ArithmeticFunction.natCoe_apply]
  rw [card_divisorTupleFinset_eq_zeta_pow, ArithmeticFunction.divisorPow_natCast, hcoe]

/-- Cardinality of `{d : Fin q → ℕ // (∀ i, 0 < d i) ∧ ∏ i, d i = m}` equals
`(divisorTupleFinset q m).card`. -/
theorem card_subtype_pos_prod_eq (q m : ℕ) :
    Nat.card {d : Fin q → ℕ // (∀ i, 0 < d i) ∧ ∏ i, d i = m} = (divisorTupleFinset q m).card := by
  classical
  let e : {d : Fin q → ℕ // (∀ i, 0 < d i) ∧ ∏ i, d i = m} ≃
      {d : Fin q → ℕ // d ∈ divisorTupleFinset q m} :=
    ⟨fun d ↦ ⟨d.val, mem_divisorTupleFinset.mpr d.property⟩,
      fun d ↦ ⟨d.val, mem_divisorTupleFinset.mp d.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Subpolynomial bound $O_q(t^{1/2})$ for `divisorTupleFinset q (t ^ 2)`. -/
theorem exists_card_divisorTupleFinset_sq_le_rpow (q : ℕ) :
    ∃ C > 0, ∀ t : ℕ, 0 < t →
      ((divisorTupleFinset q (t ^ 2)).card : ℝ) ≤ C * (t : ℝ) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, hbound⟩ :=
    ArithmeticFunction.exists_abs_divisorPow_le_mul_rpow (q : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)
  refine ⟨C, hC, fun t ht ↦ ?_⟩
  have h1 := hbound (t ^ 2) (pow_ne_zero 2 ht.ne')
  rw [abs_of_nonneg (ArithmeticFunction.divisorPow_nonneg (Nat.cast_nonneg q) (t ^ 2)),
    ← card_divisorTupleFinset_eq_divisorPow] at h1
  exact h1.trans_eq (by
    rw [Nat.cast_pow, ← Real.rpow_natCast (t : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg t)]; norm_num)

end Nat

/-! ### Part 2: Local Modulo-$m$ Product-Zero Congruence Count -/

namespace Nat

/-- Local congruence count $\rho_q(m) := \#\{v : \mathrm{Fin}\,q \to \mathbb{Z}/m\mathbb{Z} \mid
\prod_{i} v_i = 0\}$ for $m \ne 0$, guarded by $0$ at $m = 0$. -/
def sqDivTupleCount (q m : ℕ) : ℕ :=
  if h : m = 0 then 0
  else let _ : NeZero m := ⟨h⟩; (Finset.univ.filter fun v : Fin q → ZMod m ↦ ∏ i, v i = 0).card

/-- Explicit definition of `Nat.sqDivTupleCount`. -/
theorem sqDivTupleCount_def (q m : ℕ) :
    sqDivTupleCount q m = if h : m = 0 then 0 else let _ : NeZero m := ⟨h⟩
      (Finset.univ.filter fun v : Fin q → ZMod m ↦ ∏ i, v i = 0).card := rfl

/-- At modulus $0$, `Nat.sqDivTupleCount` vanishes. -/
@[simp, grind =] theorem sqDivTupleCount_zero (q : ℕ) : sqDivTupleCount q 0 = 0 := by
  simp [sqDivTupleCount_def]

/-- At modulus $1$, every residue tuple has product $0$, so `Nat.sqDivTupleCount q 1 = 1`. -/
@[simp, grind =] theorem sqDivTupleCount_one (q : ℕ) : sqDivTupleCount q 1 = 1 := by
  rw [sqDivTupleCount_def, dite_eq_right one_ne_zero]
  have hu : (Finset.univ.filter fun v : Fin q → ZMod 1 ↦ ∏ i, v i = 0) = Finset.univ := by
    ext v; simp [Subsingleton.elim (∏ i, v i) 0]
  rw [hu, Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ, ZMod.card,
    one_pow]

/-- Unfolding `Nat.sqDivTupleCount` for positive moduli (`[NeZero m]`). -/
theorem sqDivTupleCount_apply_neZero (q m : ℕ) [NeZero m] :
    sqDivTupleCount q m = (Finset.univ.filter fun v : Fin q → ZMod m ↦ ∏ i, v i = 0).card :=
  dite_eq_right (NeZero.ne m)

/-- Chinese remainder multiplicativity: `sqDivTupleCount q (a * b) = sqDivTupleCount q a *
sqDivTupleCount q b` for coprime $a, b$. -/
theorem sqDivTupleCount_mul_of_coprime (q : ℕ) {a b : ℕ} (hab : a.Coprime b) :
    sqDivTupleCount q (a * b) = sqDivTupleCount q a * sqDivTupleCount q b := by
  rcases eq_or_ne a 0 with rfl | ha; · simp
  rcases eq_or_ne b 0 with rfl | hb; · simp
  have : NeZero a := ⟨ha⟩; have : NeZero b := ⟨hb⟩; have : NeZero (a * b) := ⟨mul_ne_zero ha hb⟩
  rw [sqDivTupleCount_apply_neZero, sqDivTupleCount_apply_neZero, sqDivTupleCount_apply_neZero,
    ← Finset.card_product]
  let e : ZMod (a * b) ≃+* ZMod a × ZMod b := ZMod.chineseRemainder hab
  refine Finset.card_bij (fun v _ ↦ (fun i ↦ (e (v i)).1, fun i ↦ (e (v i)).2)) ?_ ?_ ?_
  · intro v hv
    have h1 := map_prod ((RingHom.fst (ZMod a) (ZMod b)).comp e.toRingHom) v Finset.univ
    have h2 := map_prod ((RingHom.snd (ZMod a) (ZMod b)).comp e.toRingHom) v Finset.univ
    have hv' := (Finset.mem_filter.mp hv).2
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hv'] using h1.symm⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hv'] using h2.symm⟩⟩
  · intro v₁ _ v₂ _ h; ext i
    exact e.injective (Prod.ext (congrFun (congrArg Prod.fst h) i)
      (congrFun (congrArg Prod.snd h) i))
  · rintro ⟨v₁, v₂⟩ hv; rcases Finset.mem_product.mp hv with ⟨hv₁, hv₂⟩
    rw [Finset.mem_filter] at hv₁ hv₂
    refine ⟨fun i ↦ e.symm (v₁ i, v₂ i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      by ext i <;> simp⟩
    have h1 := (map_prod e.symm (fun i ↦ (v₁ i, v₂ i)) Finset.univ).symm
    have hfst : (∏ i, (v₁ i, v₂ i)).1 = 0 :=
      (map_prod (RingHom.fst (ZMod a) (ZMod b)) (fun i ↦ (v₁ i, v₂ i)) Finset.univ).trans hv₁.2
    have hsnd : (∏ i, (v₁ i, v₂ i)).2 = 0 :=
      (map_prod (RingHom.snd (ZMod a) (ZMod b)) (fun i ↦ (v₁ i, v₂ i)) Finset.univ).trans hv₂.2
    have h2 : (∏ i, (v₁ i, v₂ i)) = (0, 0) := Prod.ext hfst hsnd
    dsimp only; rw [h1, h2]; exact map_zero e.symm

private lemma card_filter_dvd_val_zmod_sq {p : ℕ} (hp : p.Prime) [NeZero (p ^ 2)] :
    (Finset.univ.filter fun x : ZMod (p ^ 2) ↦ p ∣ x.val).card = p := by
  have hbij : (Finset.univ.filter fun x : ZMod (p ^ 2) ↦ p ∣ x.val).card =
      (Finset.univ : Finset (Fin p)).card := by
    refine Finset.card_bij (fun x _ ↦ ⟨x.val / p, Nat.div_lt_of_lt_mul (by
        simpa only [sq] using ZMod.val_lt x)⟩) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro x₁ hx₁ x₂ hx₂ h
      have hdiv : x₁.val / p = x₂.val / p := congrArg Fin.val h
      exact ZMod.val_injective (p ^ 2) (by
        rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hx₁).2,
          ← Nat.mul_div_cancel' (Finset.mem_filter.mp hx₂).2, hdiv])
    · intro k _
      have hlt : p * k.val < p ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_left k.isLt hp.pos
      refine ⟨((p * k.val : ℕ) : ZMod (p ^ 2)), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [ZMod.val_natCast_of_lt hlt]; exact dvd_mul_right p k.val⟩, ?_⟩
      ext; dsimp only; rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_right _ hp.pos]
  simpa using hbij

private lemma card_filter_not_dvd_val_zmod_sq {p : ℕ} (hp : p.Prime) [NeZero (p ^ 2)] :
    (Finset.univ.filter fun x : ZMod (p ^ 2) ↦ ¬ p ∣ x.val).card = p ^ 2 - p := by
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (ZMod (p ^ 2)))) (p := fun x ↦ p ∣ x.val)
  rw [card_filter_dvd_val_zmod_sq hp, Finset.card_univ, ZMod.card] at hpart; omega

private lemma prod_zmod_sq_ne_zero_iff {q p : ℕ} (hp : p.Prime) [NeZero (p ^ 2)]
    (v : Fin q → ZMod (p ^ 2)) :
    ∏ i, v i ≠ 0 ↔ (∀ i, ¬ p ∣ (v i).val) ∨
      ∃ i₀ : Fin q, (p ∣ (v i₀).val ∧ v i₀ ≠ 0) ∧ ∀ j ≠ i₀, ¬ p ∣ (v j).val := by
  have hzero_iff : ∏ i, v i = 0 ↔ p ^ 2 ∣ ∏ i, (v i).val := by
    have hcast : ((∏ i, (v i).val : ℕ) : ZMod (p ^ 2)) = ∏ i, v i := by
      rw [Nat.cast_prod]; exact Finset.prod_congr rfl fun i _ ↦ ZMod.natCast_zmod_val (v i)
    rw [← hcast, ZMod.natCast_eq_zero_iff]
  rw [ne_eq, hzero_iff]; constructor
  · intro hndvd; by_cases hall : ∀ i, ¬ p ∣ (v i).val
    · exact Or.inl hall
    · push Not at hall; obtain ⟨i₀, hi₀⟩ := hall
      refine Or.inr ⟨i₀, ⟨hi₀, fun h0 ↦ hndvd ?_⟩, fun j hj hpj ↦ hndvd ?_⟩
      · rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [h0])]; exact dvd_zero _
      · have hmul : (v i₀).val * (v j).val ∣ ∏ k, (v k).val := by
          rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ (v k).val) (Finset.mem_univ i₀)]
          exact mul_dvd_mul_left _
            (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩))
        have hpsq : p ^ 2 ∣ (v i₀).val * (v j).val := by
          simpa only [← pow_two] using mul_dvd_mul hi₀ hpj
        exact hpsq.trans hmul
  · rintro (hall | ⟨i₀, ⟨⟨b, hb⟩, hne₀⟩, hrest⟩) hdvd
    · obtain ⟨i, _, hpi⟩ := (hp.prime.dvd_finsetProd_iff (fun i ↦ (v i).val)).mp
        ((dvd_pow_self p two_ne_zero).trans hdvd)
      exact hall i hpi
    · have hnb : ¬ p ∣ b := fun ⟨c, hc⟩ ↦ hne₀ <| ZMod.val_injective (p ^ 2) <| by
        have hcast : ((v i₀).val : ZMod (p ^ 2)) = 0 :=
          (ZMod.natCast_eq_zero_iff (v i₀).val (p ^ 2)).mpr ⟨c, by rw [hb, hc]; ring⟩
        simpa [ZMod.natCast_zmod_val] using hcast
      have hnprod : ¬ p ∣ ∏ j ∈ Finset.univ.erase i₀, (v j).val := fun hpd ↦ by
        obtain ⟨j, hj, hpj⟩ := (hp.prime.dvd_finsetProd_iff (fun j ↦ (v j).val)).mp hpd
        exact hrest j (Finset.mem_erase.mp hj).1 hpj
      have hsplit : ∏ i, (v i).val = p * (b * ∏ j ∈ Finset.univ.erase i₀, (v j).val) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ (v i).val) (Finset.mem_univ i₀), hb]; ring
      have hdvd' : p * p ∣ p * (b * ∏ j ∈ Finset.univ.erase i₀, (v j).val) := by
        have h2 : p * p ∣ ∏ i, (v i).val := by simpa only [← pow_two] using hdvd
        rwa [hsplit] at h2
      exact (hp.dvd_mul.mp ((Nat.mul_dvd_mul_iff_left hp.pos).mp hdvd')).elim hnb hnprod

private lemma sqDivTupleCount_prime_sq_compl (q : ℕ) {p : ℕ} (hp : p.Prime) :
    p ^ (2 * q) - sqDivTupleCount q (p ^ 2) =
      (p ^ 2 - p) ^ q + if q = 0 then 0 else q * (p - 1) * (p ^ 2 - p) ^ (q - 1) := by
  classical
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hcomp := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin q → ZMod (p ^ 2)))) (p := fun v ↦ ∏ i, v i = 0)
  rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ZMod.card, ← pow_mul, ← sqDivTupleCount_apply_neZero] at hcomp
  let S₀ : Finset (Fin q → ZMod (p ^ 2)) := Finset.univ.filter fun v ↦ ∀ i, ¬ p ∣ (v i).val
  let S₁ : Fin q → Finset (Fin q → ZMod (p ^ 2)) := fun i₀ ↦
    Finset.univ.filter fun v ↦ (p ∣ (v i₀).val ∧ v i₀ ≠ 0) ∧ ∀ j ≠ i₀, ¬ p ∣ (v j).val
  have hset : (Finset.univ.filter fun v : Fin q → ZMod (p ^ 2) ↦ ¬ ∏ i, v i = 0) =
      S₀ ∪ Finset.univ.biUnion S₁ := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_biUnion, S₀, S₁]; exact prod_zmod_sq_ne_zero_iff hp v
  have hdisj0 : Disjoint S₀ (Finset.univ.biUnion S₁) := by
    rw [Finset.disjoint_left]; intro v hv0 hv1
    rcases Finset.mem_biUnion.mp hv1 with ⟨i₀, _, hi₀⟩
    exact (Finset.mem_filter.mp hv0).2 i₀ (Finset.mem_filter.mp hi₀).2.1.1
  have hdisj1 : Set.PairwiseDisjoint (Finset.univ : Finset (Fin q)) S₁ := by
    intro i₁ _ i₂ _ hne; simp only [Function.onFun, Finset.disjoint_left]; intro v hv₁ hv₂
    exact (Finset.mem_filter.mp hv₂).2.2 i₁ hne (Finset.mem_filter.mp hv₁).2.1.1
  have hcard0 : S₀.card = (p ^ 2 - p) ^ q := by
    rw [show S₀ = Fintype.piFinset fun _ : Fin q ↦
      Finset.univ.filter fun x : ZMod (p ^ 2) ↦ ¬ p ∣ x.val from by ext v; simp [S₀],
      Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      card_filter_not_dvd_val_zmod_sq hp]
  have hcard_nz : (Finset.univ.filter fun x : ZMod (p ^ 2) ↦ p ∣ x.val ∧ x ≠ 0).card = p - 1 := by
    have h0 : (0 : ZMod (p ^ 2)) ∈ Finset.univ.filter (fun x : ZMod (p ^ 2) ↦ p ∣ x.val) := by
      simp
    rw [show (Finset.univ.filter fun x : ZMod (p ^ 2) ↦ p ∣ x.val ∧ x ≠ 0) =
      (Finset.univ.filter fun x : ZMod (p ^ 2) ↦ p ∣ x.val).erase 0 from by
      ext x; simp [Finset.mem_erase, and_comm], Finset.card_erase_of_mem h0,
      card_filter_dvd_val_zmod_sq hp]
  have hcard1 : ∀ i₀ : Fin q, S₁ i₀ = Fintype.piFinset fun j : Fin q ↦
      if j = i₀ then Finset.univ.filter fun x : ZMod (p ^ 2) ↦ p ∣ x.val ∧ x ≠ 0
      else Finset.univ.filter fun x : ZMod (p ^ 2) ↦ ¬ p ∣ x.val := fun i₀ ↦ by
    ext v; simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    refine ⟨fun ⟨hi₀, hr⟩ j ↦ ?_, fun h ↦ ⟨by simpa using h i₀, fun j hj ↦ by simpa [hj] using h j⟩⟩
    by_cases h : j = i₀
    · subst h; simp [hi₀]
    · simp [h, hr j h]
  have hsum1 : (Finset.univ.biUnion S₁).card =
      if q = 0 then 0 else q * (p - 1) * (p ^ 2 - p) ^ (q - 1) := by
    rw [Finset.card_biUnion (fun i _ j _ hij ↦ hdisj1 (Finset.mem_univ i) (Finset.mem_univ j) hij)]
    rcases eq_or_ne q 0 with rfl | hq0; · simp
    · rw [ite_eq_right hq0]
      have hterm : ∀ i₀ : Fin q, (S₁ i₀).card = (p - 1) * (p ^ 2 - p) ^ (q - 1) := fun i₀ ↦ by
        rw [hcard1 i₀, Fintype.card_piFinset,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), ite_eq_left rfl, hcard_nz,
          Finset.prod_congr rfl fun j hj ↦ by
            rw [ite_eq_right (Finset.mem_erase.mp hj).1, card_filter_not_dvd_val_zmod_sq hp],
          Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
          Finset.card_univ, Fintype.card_fin]
      rw [Finset.sum_congr rfl (fun i₀ _ ↦ hterm i₀), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]; ring
  rw [hset, Finset.card_union_of_disjoint hdisj0, hcard0, hsum1] at hcomp; omega

/-- Exact prime-square local density formula: for every $q \in \mathbb{N}$ and prime $p$,
$1 - \frac{\rho_q(p^2)}{p^{2q}} = \left(1 - \frac{1}{p}\right)^q \left(1 + \frac{q}{p}\right)$. -/
theorem one_sub_sqDivTupleCount_prime_sq_div (q : ℕ) {p : ℕ} (hp : p.Prime) :
    1 - (sqDivTupleCount q (p ^ 2) : ℝ) / (p : ℝ) ^ (2 * q) =
      (1 - 1 / (p : ℝ)) ^ q * (1 + (q : ℝ) / (p : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp2_ne : (p : ℝ) ^ (2 * q) ≠ 0 := pow_ne_zero _ hp_pos.ne'
  have hle : sqDivTupleCount q (p ^ 2) ≤ p ^ (2 * q) := by
    have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
    rw [sqDivTupleCount_apply_neZero]
    exact (Finset.card_filter_le _ _).trans_eq (by
      rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ZMod.card, ← pow_mul])
  have hcomp := congrArg (Nat.cast (R := ℝ)) (sqDivTupleCount_prime_sq_compl q hp)
  rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_add, Nat.cast_pow,
    Nat.cast_sub (by nlinarith [hp.two_le] : p ≤ p ^ 2), Nat.cast_pow] at hcomp
  rcases eq_or_ne q 0 with rfl | hq0
  · simp only [mul_zero, pow_zero, ↓reduceIte, Nat.cast_zero, add_zero] at hcomp
    simp only [mul_zero, pow_zero, div_one, Nat.cast_zero, zero_div, add_zero, one_mul]; linarith
  · rw [ite_eq_right hq0, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_sub (by nlinarith [hp.two_le] : p ≤ p ^ 2), Nat.cast_sub hp.one_le,
      Nat.cast_pow, Nat.cast_one] at hcomp
    rw [show (1 : ℝ) - (sqDivTupleCount q (p ^ 2) : ℝ) / (p : ℝ) ^ (2 * q) =
      ((p : ℝ) ^ (2 * q) - (sqDivTupleCount q (p ^ 2) : ℝ)) / (p : ℝ) ^ (2 * q) by field_simp,
      hcomp]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hq0
    rw [Nat.add_sub_cancel]; simp only [Nat.cast_add, Nat.cast_one]
    have hfac1 : ((p : ℝ) ^ 2 - (p : ℝ)) / (p : ℝ) ^ 2 = 1 - 1 / (p : ℝ) := by field_simp
    have hpow2 : (p : ℝ) ^ (2 * (m + 1)) = ((p : ℝ) ^ 2) ^ (m + 1) := by rw [← pow_mul]
    have hpow2' : (p : ℝ) ^ (2 * (m + 1)) = (p : ℝ) ^ 2 * ((p : ℝ) ^ 2) ^ m := by
      rw [hpow2, pow_add, pow_one, mul_comm]
    rw [add_div, hpow2, ← div_pow, hfac1]
    have hterm2 : (((m : ℝ) + 1) * ((p : ℝ) - 1) * ((p : ℝ) ^ 2 - (p : ℝ)) ^ m) /
        ((p : ℝ) ^ 2) ^ (m + 1) = ((m : ℝ) + 1) / (p : ℝ) * (1 - 1 / (p : ℝ)) ^ (m + 1) := by
      rw [← hpow2, hpow2']
      calc (((m : ℝ) + 1) * ((p : ℝ) - 1) * ((p : ℝ) ^ 2 - (p : ℝ)) ^ m) /
            ((p : ℝ) ^ 2 * ((p : ℝ) ^ 2) ^ m)
          = (((m : ℝ) + 1) / (p : ℝ)) * ((((p : ℝ) - 1) / (p : ℝ)) *
              (((p : ℝ) ^ 2 - (p : ℝ)) / (p : ℝ) ^ 2) ^ m) := by rw [div_pow]; field_simp
        _ = ((m : ℝ) + 1) / (p : ℝ) * ((1 - 1 / (p : ℝ)) * (1 - 1 / (p : ℝ)) ^ m) := by
            rw [hfac1]; congr 2; field_simp
        _ = ((m : ℝ) + 1) / (p : ℝ) * (1 - 1 / (p : ℝ)) ^ (m + 1) := by
            rw [pow_add ((1 : ℝ) - 1 / (p : ℝ)) m 1, pow_one, mul_comm ((1 : ℝ) - 1 / (p : ℝ))]
    rw [hterm2]; ring

private lemma one_sub_pow_mul_one_add_ge {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (q : ℕ) :
    1 - (q * (q + 1) : ℝ) / 2 * x ^ 2 ≤ (1 - x) ^ q * (1 + (q : ℝ) * x) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hpow : (1 - x) ^ q ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hstep : (1 - x) ^ q * (1 + (q : ℝ) * x) -
        (1 - x) ^ (q + 1) * (1 + ((q + 1 : ℕ) : ℝ) * x) =
        ((q + 1 : ℕ) : ℝ) * x ^ 2 * (1 - x) ^ q := by push_cast; ring
    have hdiff : ((q + 1 : ℕ) : ℝ) * x ^ 2 * (1 - x) ^ q ≤ ((q + 1 : ℕ) : ℝ) * x ^ 2 :=
      mul_le_of_le_one_right (by positivity) hpow
    push_cast at hstep hdiff ⊢; linarith

/-- Nonnegativity and quadratic prime-square bound: for every $q \in \mathbb{N}$ and prime $p$,
$0 \le \frac{\rho_q(p^2)}{p^{2q}} \le \frac{q(q + 1)}{2 p^2}$. -/
theorem sqDivTupleCount_prime_sq_div_bounds (q : ℕ) {p : ℕ} (hp : p.Prime) :
    0 ≤ (sqDivTupleCount q (p ^ 2) : ℝ) / (p : ℝ) ^ (2 * q) ∧
      (sqDivTupleCount q (p ^ 2) : ℝ) / (p : ℝ) ^ (2 * q) ≤
        (q * (q + 1) : ℝ) / (2 * (p : ℝ) ^ 2) := by
  refine ⟨by positivity, ?_⟩
  have h1 := one_sub_sqDivTupleCount_prime_sq_div q hp
  have hx1 : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hp.one_le) (by positivity)
  have h2 := one_sub_pow_mul_one_add_ge (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ)) hx1 q
  rw [mul_one_div, ← h1] at h2
  calc (sqDivTupleCount q (p ^ 2) : ℝ) / (p : ℝ) ^ (2 * q)
      ≤ (q * (q + 1) : ℝ) / 2 * (1 / (p : ℝ)) ^ 2 := by linarith
    _ = (q * (q + 1) : ℝ) / (2 * (p : ℝ) ^ 2) := by ring

/-- Concrete witness: `sqDivTupleCount 1 4 = 1`. -/
theorem sqDivTupleCount_one_four : sqDivTupleCount 1 4 = 1 := by rw [sqDivTupleCount_def]; decide

/-- Concrete witness: `sqDivTupleCount 2 4 = 8`. -/
theorem sqDivTupleCount_two_four : sqDivTupleCount 2 4 = 8 := by rw [sqDivTupleCount_def]; decide

/-- Boundary witness: `sqDivTupleCount 0 4 = 0`. -/
theorem sqDivTupleCount_zero_four : sqDivTupleCount 0 4 = 0 := by rw [sqDivTupleCount_def]; decide

end Nat

/-! ### Part 3: Box-Sieve Euler Product and Möbius Series Identity -/

namespace EulerProduct

/-- The $q$-tuple squarefree box-sieve Euler product
$\Delta_q := \prod_p \bigl(1 - \frac{1}{p}\bigr)^q \bigl(1 + \frac{q}{p}\bigr)$. -/
noncomputable def squarefreeBoxDelta (q : ℕ) : ℝ :=
  ∏' p : Nat.Primes, (1 - 1 / (p : ℝ)) ^ q * (1 + (q : ℝ) / (p : ℝ))

/-- Explicit definition of `EulerProduct.squarefreeBoxDelta`. -/
theorem squarefreeBoxDelta_def (q : ℕ) :
    squarefreeBoxDelta q =
      ∏' p : Nat.Primes, (1 - 1 / (p : ℝ)) ^ q * (1 + (q : ℝ) / (p : ℝ)) := rfl

private noncomputable def sqDivDensityTerm (q t : ℕ) : ℝ :=
  if t = 0 then 0 else (Nat.sqDivTupleCount q (t ^ 2) : ℝ) / (t : ℝ) ^ (2 * q)

private lemma sqDivDensityTerm_nonneg (q t : ℕ) : 0 ≤ sqDivDensityTerm q t := by
  rw [sqDivDensityTerm]; split_ifs <;> positivity

private lemma sqDivDensityTerm_mul_of_coprime (q : ℕ) {m n : ℕ} (hmn : m.Coprime n) :
    sqDivDensityTerm q (m * n) = sqDivDensityTerm q m * sqDivDensityTerm q n := by
  rcases eq_or_ne m 0 with rfl | hm0; · simp [sqDivDensityTerm]
  rcases eq_or_ne n 0 with rfl | hn0; · simp [sqDivDensityTerm]
  rw [sqDivDensityTerm, sqDivDensityTerm, sqDivDensityTerm,
    ite_eq_right (mul_ne_zero hm0 hn0), ite_eq_right hm0, ite_eq_right hn0,
    mul_pow, Nat.sqDivTupleCount_mul_of_coprime q (hmn.pow 2 2), Nat.cast_mul, Nat.cast_mul,
    mul_pow]; ring

private lemma sqDivDensityTerm_eq_prod_primeFactors (q : ℕ) {t : ℕ} (ht : Squarefree t) :
    sqDivDensityTerm q t = ∏ p ∈ t.primeFactors, sqDivDensityTerm q p := by
  let f : ArithmeticFunction ℝ := ⟨sqDivDensityTerm q, by simp [sqDivDensityTerm]⟩
  have hf : f.IsMultiplicative := by
    rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
    exact ⟨by simp [f, sqDivDensityTerm], fun {_ _} _ _ hmn ↦ sqDivDensityTerm_mul_of_coprime q hmn⟩
  change f t = ∏ p ∈ t.primeFactors, f p
  rw [hf.multiplicative_factorization f ht.ne_zero, Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hge := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd ht.ne_zero
    (Nat.dvd_of_mem_primeFactors hp)
  have hle := ht.natFactorization_le_one p
  rw [show t.factorization p = 1 by omega, pow_one]

private lemma exists_abs_moebius_sqDivDensityTerm_le_rpow_neg (q : ℕ) :
    ∃ C > 0, ∀ t : ℕ, 0 < t →
      |(μ t : ℝ) * sqDivDensityTerm q t| ≤ C * ((t : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
  let K : ℕ := q * (q + 1)
  obtain ⟨C, hC, hbound⟩ :=
    ArithmeticFunction.exists_abs_divisorPow_le_mul_rpow (K : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨max C 1, by positivity, fun t ht ↦ ?_⟩
  by_cases hsq : Squarefree t
  · have hprod : sqDivDensityTerm q t ≤ ArithmeticFunction.divisorPow (K : ℝ) t / (t : ℝ) ^ 2 := by
      rw [sqDivDensityTerm_eq_prod_primeFactors q hsq]
      have hsub1 : ∀ p ∈ t.primeFactors, sqDivDensityTerm q p ≤ (K : ℝ) / (p : ℝ) ^ 2 :=
        fun p hp ↦ by
          have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
          have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpp.pos
          rw [sqDivDensityTerm, ite_eq_right hpp.ne_zero]
          refine (Nat.sqDivTupleCount_prime_sq_div_bounds q hpp).2.trans ?_
          rw [show (K : ℝ) = (q * (q + 1) : ℝ) by push_cast [K]; ring]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
      refine (Finset.prod_le_prod₀ (fun _ _ ↦ sqDivDensityTerm_nonneg q _) hsub1).trans_eq ?_
      rw [Finset.prod_div_distrib,
        ArithmeticFunction.divisorPow_apply_of_ne_zero (K : ℝ) hsq.ne_zero]
      congr 1
      · refine Finset.prod_congr rfl fun p hp ↦ ?_
        have hge := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hsq.ne_zero
          (Nat.dvd_of_mem_primeFactors hp)
        have hle := hsq.natFactorization_le_one p
        rw [show t.factorization p = 1 by omega, Ring.multichoose_one_right]
      · simp_rw [← Nat.cast_pow]
        rw [← Nat.cast_prod, Finset.prod_pow, Nat.prod_primeFactors_of_squarefree hsq, Nat.cast_pow]
    have hdiv_le := hbound t ht.ne'
    rw [abs_of_nonneg (ArithmeticFunction.divisorPow_nonneg (Nat.cast_nonneg K) t)] at hdiv_le
    have habs_mu : |(μ t : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := t)
    calc |(μ t : ℝ) * sqDivDensityTerm q t|
        = |(μ t : ℝ)| * sqDivDensityTerm q t := by
          rw [abs_mul, abs_of_nonneg (sqDivDensityTerm_nonneg q t)]
      _ ≤ 1 * (ArithmeticFunction.divisorPow (K : ℝ) t / (t : ℝ) ^ 2) :=
          mul_le_mul habs_mu hprod (sqDivDensityTerm_nonneg q t) zero_le_one
      _ ≤ (C * (t : ℝ) ^ (1 / 2 : ℝ)) / (t : ℝ) ^ 2 := by
          rw [one_mul]; exact div_le_div_of_nonneg_right hdiv_le (by positivity)
      _ = C * ((t : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
          rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_natCast (t : ℝ) 2,
            ← Real.rpow_neg (Nat.cast_nonneg t), ← Real.rpow_neg (Nat.cast_nonneg t),
            ← Real.rpow_add (Nat.cast_pos.mpr ht)]; norm_num
      _ ≤ max C 1 * ((t : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity)
  · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq,
      show 0 ≤ max C 1 * ((t : ℝ) ^ (3 / 2 : ℝ))⁻¹ by positivity]

/-- Absolute summability of the Möbius series
$\sum_{t \ge 1} \left|\mu(t)\,\frac{\rho_q(t^2)}{t^{2q}}\right|$ for every $q \in \mathbb{N}$. -/
theorem summable_norm_moebius_sqDivTupleCount (q : ℕ) :
    Summable (fun t : ℕ ↦ ‖if t = 0 then (0 : ℝ) else
      (μ t : ℝ) * (Nat.sqDivTupleCount q (t ^ 2) : ℝ) / (t : ℝ) ^ (2 * q)‖) := by
  obtain ⟨C, _, hbound⟩ := exists_abs_moebius_sqDivDensityTerm_le_rpow_neg q
  refine ((Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left
    C).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun t ↦ ?_
  rcases eq_or_ne t 0 with rfl | ht0
  · simp only [↓reduceIte, norm_zero]; positivity
  · rw [ite_eq_right ht0, Real.norm_eq_abs, mul_div_assoc]
    simpa only [sqDivDensityTerm, ite_eq_right ht0] using hbound t (Nat.pos_of_ne_zero ht0)

private lemma summable_norm_moebius_sqDivDensityTerm_complex (q : ℕ) :
    Summable (fun t : ℕ ↦ ‖((sqDivDensityTerm q t : ℝ) : ℂ) * (μ t : ℂ)‖) := by
  refine (summable_norm_moebius_sqDivTupleCount q).congr fun t ↦ ?_
  rcases eq_or_ne t 0 with rfl | ht0
  · simp [sqDivDensityTerm]
  · simp only [ite_eq_right ht0, Real.norm_eq_abs, ← Complex.ofReal_intCast, ← Complex.ofReal_mul,
      Complex.norm_real, sqDivDensityTerm, mul_div_assoc]; rw [mul_comm (μ t : ℝ)]

private lemma one_sub_sqDivDensityTerm_eq_factor (q : ℕ) (p : Nat.Primes) :
    1 - sqDivDensityTerm q p = (1 - 1 / (p : ℝ)) ^ q * (1 + (q : ℝ) / (p : ℝ)) := by
  rw [sqDivDensityTerm, ite_eq_right p.property.ne_zero]
  exact Nat.one_sub_sqDivTupleCount_prime_sq_div q p.property

/-- For $q \in \mathbb{N}$, `EulerProduct.squarefreeBoxDelta q` is multipliable in $\mathbb{R}$. -/
theorem multipliable_squarefreeBoxDelta (q : ℕ) :
    Multipliable (fun p : Nat.Primes ↦ (1 - 1 / (p : ℝ)) ^ q * (1 + (q : ℝ) / (p : ℝ))) := by
  have hsum_c := summable_norm_primes_of_summable_mul_moebius
    (summable_norm_moebius_sqDivDensityTerm_complex q)
  have hsum_r : Summable (fun p : Nat.Primes ↦ ‖sqDivDensityTerm q p‖) :=
    hsum_c.congr fun p ↦ by simp [Complex.norm_real]
  exact (multipliable_one_sub_of_summable hsum_r).congr fun p ↦
    one_sub_sqDivDensityTerm_eq_factor q p

private lemma tprod_one_sub_sqDivDensityTerm_complex (q : ℕ) :
    (∏' p : Nat.Primes, (1 - ((sqDivDensityTerm q p : ℝ) : ℂ))) =
      ((squarefreeBoxDelta q : ℝ) : ℂ) := by
  have hmap := (multipliable_squarefreeBoxDelta q).hasProd.map
    Complex.ofRealHom Complex.continuous_ofReal
  exact (hmap.congr_fun fun p ↦ by
    dsimp only [Function.comp_def]; rw [← one_sub_sqDivDensityTerm_eq_factor q p]; simp).tprod_eq

/-- For every $q \in \mathbb{N}$, `EulerProduct.squarefreeBoxDelta q` equals the Möbius series
$\sum_{t = 1}^\infty \mu(t)\,\frac{\rho_q(t^2)}{t^{2q}}$ (`HasSum` form). -/
theorem hasSum_moebius_sqDivTupleCount_eq_squarefreeBoxDelta (q : ℕ) :
    HasSum (fun t : ℕ ↦ if t = 0 then (0 : ℝ) else
      (μ t : ℝ) * (Nat.sqDivTupleCount q (t ^ 2) : ℝ) / (t : ℝ) ^ (2 * q))
      (squarefreeBoxDelta q) := by
  have hsum_r := (summable_norm_moebius_sqDivTupleCount q).of_norm
  have hc := tsum_mul_moebius_eq_tprod
    (G := fun t : ℕ ↦ ((sqDivDensityTerm q t : ℝ) : ℂ)) (by simp [sqDivDensityTerm])
    (fun {_ _} _ _ hmn ↦ by rw [sqDivDensityTerm_mul_of_coprime q hmn, Complex.ofReal_mul])
    (summable_norm_moebius_sqDivDensityTerm_complex q)
  have hlhs : (∑' t : ℕ, ((sqDivDensityTerm q t : ℝ) : ℂ) * (μ t : ℂ)) =
      ((∑' t : ℕ, if t = 0 then (0 : ℝ) else
        (μ t : ℝ) * (Nat.sqDivTupleCount q (t ^ 2) : ℝ) / (t : ℝ) ^ (2 * q) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]; refine tsum_congr fun t ↦ ?_
    rcases eq_or_ne t 0 with rfl | ht0
    · simp [sqDivDensityTerm]
    · simp only [ite_eq_right ht0, sqDivDensityTerm, mul_div_assoc, ← Complex.ofReal_intCast,
        ← Complex.ofReal_mul]; rw [mul_comm (μ t : ℝ)]
  have htsum_eq : (∑' t : ℕ, if t = 0 then (0 : ℝ) else
      (μ t : ℝ) * (Nat.sqDivTupleCount q (t ^ 2) : ℝ) / (t : ℝ) ^ (2 * q)) =
      squarefreeBoxDelta q := Complex.ofReal_injective
    (hlhs.symm.trans (hc.trans (tprod_one_sub_sqDivDensityTerm_complex q)))
  exact htsum_eq ▸ hsum_r.hasSum

/-- Strict positivity: for every $q \in \mathbb{N}$, `0 < EulerProduct.squarefreeBoxDelta q`. -/
theorem squarefreeBoxDelta_pos (q : ℕ) : 0 < squarefreeBoxDelta q := by
  have hsum_c := summable_norm_primes_of_summable_mul_moebius
    (summable_norm_moebius_sqDivDensityTerm_complex q)
  have hne : ∀ p : Nat.Primes, ((sqDivDensityTerm q p : ℝ) : ℂ) ≠ 1 := fun p hp ↦ by
    have hre := congrArg Complex.re hp; simp only [Complex.ofReal_re, Complex.one_re] at hre
    have hfac := one_sub_sqDivDensityTerm_eq_factor q p; rw [hre, sub_self] at hfac
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.property.two_le
    have h1 : 0 < 1 - 1 / (p : ℝ) := by
      have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2; linarith
    linarith [mul_pos (pow_pos h1 q) (by positivity : 0 < 1 + (q : ℝ) / (p : ℝ))]
  have hprod_ne_c := (tprod_one_sub_ne_zero_iff_of_summable_norm hsum_c).mpr hne
  have hne_r : squarefreeBoxDelta q ≠ 0 := fun h0 ↦
    hprod_ne_c (by rw [tprod_one_sub_sqDivDensityTerm_complex q, h0, Complex.ofReal_zero])
  have hnonneg : 0 ≤ squarefreeBoxDelta q := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds
      (multipliable_squarefreeBoxDelta q).hasProd ?_
    filter_upwards with s; refine Finset.prod_nonneg fun p _ ↦ ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.property.two_le
    have h1 : 0 ≤ 1 - 1 / (p : ℝ) := by
      have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2; linarith
    exact mul_nonneg (pow_nonneg h1 q) (by positivity)
  exact lt_of_le_of_ne hnonneg hne_r.symm

/-- At $q = 0$, `squarefreeBoxDelta 0 = 1`. -/
theorem squarefreeBoxDelta_zero_eq : squarefreeBoxDelta 0 = 1 := by
  rw [squarefreeBoxDelta_def]; simp

/-- At $q = 1$, `squarefreeBoxDelta 1 = 6 / Real.pi ^ 2`. -/
theorem squarefreeBoxDelta_one_eq : squarefreeBoxDelta 1 = 6 / Real.pi ^ 2 := by
  have hprod : HasProd ((fun p : ℕ ↦ 1 - 1 / (p : ℝ) ^ 2) ∘
      Subtype.val (p := (· ∈ {x | Nat.Prime x}))) (squarefreeBoxDelta 1) :=
    (multipliable_squarefreeBoxDelta 1).hasProd.congr_fun fun p ↦ by
      dsimp only [Function.comp_def]; push_cast; ring
  have hnat : Filter.Tendsto
      (fun N : ℕ ↦ ∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 - 1 / (p : ℝ) ^ 2))
      Filter.atTop (𝓝 (squarefreeBoxDelta 1)) := by
    have hmul := (hasProd_subtype_iff_mulIndicator.mp hprod).tendsto_prod_nat.comp
      (Filter.tendsto_add_atTop_nat 1)
    refine hmul.congr fun N ↦ ?_
    dsimp only [Function.comp_def]; rw [Finset.prod_mulIndicator_eq_prod_filter]
    refine Finset.prod_congr ?_ fun _ _ ↦ rfl
    ext p; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hpN, hp⟩ ↦ ⟨⟨hp.one_le, Nat.lt_succ_iff.mp hpN⟩, hp⟩,
      fun ⟨⟨_, hpN⟩, hp⟩ ↦ ⟨Nat.lt_succ_of_le hpN, hp⟩⟩
  exact tendsto_nhds_unique hnat tendsto_prod_prime_one_sub_inv_sq_nat

/-- Expanded Euler product at $q = 2$:
$\Delta_2 = \prod_p \bigl(1 - \frac{3}{p^2} + \frac{2}{p^3}\bigr)$. -/
theorem squarefreeBoxDelta_two_eq :
    squarefreeBoxDelta 2 = ∏' p : Nat.Primes, (1 - 3 / (p : ℝ) ^ 2 + 2 / (p : ℝ) ^ 3) := by
  rw [squarefreeBoxDelta_def]; refine tprod_congr fun p ↦ ?_; push_cast; ring

/-- Expanded Euler product at $q = 3$:
$\Delta_3 = \prod_p \bigl(1 - \frac{6}{p^2} + \frac{8}{p^3} - \frac{3}{p^4}\bigr)$. -/
theorem squarefreeBoxDelta_three_eq :
    squarefreeBoxDelta 3 =
      ∏' p : Nat.Primes, (1 - 6 / (p : ℝ) ^ 2 + 8 / (p : ℝ) ^ 3 - 3 / (p : ℝ) ^ 4) := by
  rw [squarefreeBoxDelta_def]; refine tprod_congr fun p ↦ ?_; push_cast; ring

end EulerProduct

/-! ### Part 4: Uniform Squarefree Sieve in Multiplicative Boxes -/

namespace Nat

/-- Count of $q$-tuples $u : \mathrm{Fin}\,q \to \mathbb{N}$ in $\prod_{i < q} (A_i, \lambda A_i]$
whose product $\prod_i u_i$ is squarefree. -/
noncomputable def squarefreeTupleBoxCount (q : ℕ) (A : Fin q → ℝ) (lam : ℝ) : ℕ :=
  Nat.card {u : Fin q → ℕ //
    (∀ i, A i < (u i : ℝ) ∧ (u i : ℝ) ≤ lam * A i) ∧ Squarefree (∏ i, u i)}

/-- Explicit definition of `Nat.squarefreeTupleBoxCount`. -/
theorem squarefreeTupleBoxCount_def (q : ℕ) (A : Fin q → ℝ) (lam : ℝ) :
    squarefreeTupleBoxCount q A lam =
      Nat.card {u : Fin q → ℕ //
        (∀ i, A i < (u i : ℝ) ∧ (u i : ℝ) ≤ lam * A i) ∧ Squarefree (∏ i, u i)} := rfl

/-- When $A_i \ge 0$ for all $i$, `Nat.squarefreeTupleBoxCount` equals the cardinality of the
filtered `Fintype.piFinset` of integer intervals `Finset.Ioc ⌊A i⌋₊ ⌊lam * A i⌋₊`. -/
theorem squarefreeTupleBoxCount_eq_card_filter_piFinset {q : ℕ} {A : Fin q → ℝ} {lam : ℝ}
    (hA : ∀ i, 0 ≤ A i) :
    squarefreeTupleBoxCount q A lam =
      ((Fintype.piFinset fun i : Fin q ↦ Finset.Ioc ⌊A i⌋₊ ⌊lam * A i⌋₊).filter
        fun u ↦ Squarefree (∏ i, u i)).card := by
  classical
  let e : {u : Fin q → ℕ // (∀ i, A i < (u i : ℝ) ∧ (u i : ℝ) ≤ lam * A i) ∧
      Squarefree (∏ i, u i)} ≃ {u : Fin q → ℕ //
        u ∈ (Fintype.piFinset fun i : Fin q ↦ Finset.Ioc ⌊A i⌋₊ ⌊lam * A i⌋₊).filter
          fun u ↦ Squarefree (∏ i, u i)} :=
    { toFun := fun u ↦ ⟨u.val, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦
        Finset.mem_Ioc.mpr ⟨(Nat.floor_lt (hA i)).mpr (u.property.1 i).1,
          (Nat.le_floor_iff (lt_of_le_of_lt (hA i)
            ((u.property.1 i).1.trans_le (u.property.1 i).2)).le).mpr
                (u.property.1 i).2⟩, u.property.2⟩⟩
      invFun := fun u ↦ ⟨u.val, fun i ↦ by
        have hm := Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp u.property).1 i)
        have hfl_pos : 0 < ⌊lam * A i⌋₊ :=
          (lt_of_le_of_lt (Nat.zero_le _) hm.1).trans_le hm.2
        have hlam : 0 ≤ lam * A i := by
          by_contra hneg
          have h0 : ⌊lam * A i⌋₊ = 0 := Nat.floor_of_nonpos (le_of_not_ge hneg); omega
        exact ⟨(Nat.floor_lt (hA i)).mp hm.1, (Nat.le_floor_iff hlam).mp hm.2⟩,
        (Finset.mem_filter.mp u.property).2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [squarefreeTupleBoxCount_def, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

private lemma abs_card_Ioc_filter_zmod_sub_div_le_one {a b m : ℕ} (hab : a ≤ b) (hm : 0 < m)
    (v : ZMod m) :
    |(((Finset.Ioc a b).filter fun u : ℕ ↦ (u : ZMod m) = v).card : ℝ) -
        ((b - a : ℕ) : ℝ) / (m : ℝ)| ≤ 1 := by
  have : NeZero m := ⟨hm.ne'⟩
  set N := b - a; set k := N / m; set r := N % m
  have hr : r < m := Nat.mod_lt N hm
  have hdiv_mod : m * k + r = N := Nat.div_add_mod N m
  let w : ZMod m := v - ((a + 1 : ℕ) : ZMod m); let w₀ : ℕ := w.val
  have hw₀ : w₀ < m := ZMod.val_lt w
  have hshift : ((Finset.Ioc a b).filter fun u : ℕ ↦ (u : ZMod m) = v).card =
      ((Finset.range N).filter fun j : ℕ ↦ (j : ZMod m) = w).card := by
    refine Finset.card_bij (fun u _ ↦ u - (a + 1)) ?_ ?_ ?_
    · intro u hu; rcases Finset.mem_filter.mp hu with ⟨hu_ioc, huv⟩
      rcases Finset.mem_Ioc.mp hu_ioc with ⟨hau, hub⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), eq_sub_of_add_eq ?_⟩
      have hu_eq : (u - (a + 1)) + (a + 1) = u := by omega
      rw [← Nat.cast_add, hu_eq, huv]
    · intro u₁ hu₁ u₂ hu₂ h
      have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hu₁).1).1
      have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hu₂).1).1; omega
    · intro j hj; rcases Finset.mem_filter.mp hj with ⟨hj_rng, hjw⟩
      rw [Finset.mem_range] at hj_rng
      exact ⟨a + 1 + j, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩,
        by rw [Nat.cast_add, add_comm, hjw, sub_add_cancel]⟩, by omega⟩
  have hmod_iff : ∀ j : ℕ, (j : ZMod m) = w ↔ j % m = w₀ := fun j ↦
    ⟨fun h ↦ by have hv := congrArg ZMod.val h; rwa [ZMod.val_natCast] at hv, fun h ↦ by
      rw [← ZMod.natCast_zmod_val w]; change (j : ZMod m) = (w₀ : ZMod m)
      rw [ZMod.natCast_eq_natCast_iff', h, Nat.mod_eq_of_lt hw₀]⟩
  have hlo : k ≤ ((Finset.range N).filter fun j : ℕ ↦ (j : ZMod m) = w).card := by
    calc k = ((Finset.range k).image fun q' ↦ m * q' + w₀).card := by
          rw [Finset.card_image_of_injective _ fun x y hxy ↦
              Nat.eq_of_mul_eq_mul_left hm (by omega), Finset.card_range]
      _ ≤ ((Finset.range N).filter fun j : ℕ ↦ (j : ZMod m) = w).card :=
          Finset.card_le_card fun j hj ↦ by
            rcases Finset.mem_image.mp hj with ⟨q', hq', rfl⟩; rw [Finset.mem_range] at hq'
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by nlinarith),
              (hmod_iff _).mpr (by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hw₀])⟩
  have hhi : ((Finset.range N).filter fun j : ℕ ↦ (j : ZMod m) = w).card ≤ k + 1 := by
    calc ((Finset.range N).filter fun j : ℕ ↦ (j : ZMod m) = w).card
        ≤ ((Finset.range (k + 1)).image fun q' ↦ m * q' + w₀).card :=
          Finset.card_le_card fun j hj ↦ by
            rcases Finset.mem_filter.mp hj with ⟨hj_rng, hjw⟩; rw [Finset.mem_range] at hj_rng
            refine Finset.mem_image.mpr ⟨j / m, Finset.mem_range.mpr ?_,
              by rw [← (hmod_iff j).mp hjw]; exact Nat.div_add_mod j m⟩
            by_contra hge; have hge' : k + 1 ≤ j / m := Nat.le_of_not_lt hge
            have hcontra : N < m * (j / m) + w₀ := by nlinarith
            linarith [Nat.div_add_mod j m, (hmod_iff j).mp hjw]
      _ ≤ k + 1 := Finset.card_image_le.trans_eq (Finset.card_range _)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hN_eq : (N : ℝ) / (m : ℝ) = (k : ℝ) + (r : ℝ) / (m : ℝ) := by
    have hcast : (N : ℝ) = (m : ℝ) * (k : ℝ) + (r : ℝ) := by exact_mod_cast hdiv_mod.symm
    rw [hcast]; field_simp
  have hr_nn : (0 : ℝ) ≤ (r : ℝ) / (m : ℝ) := by positivity
  have hr_lt : (r : ℝ) / (m : ℝ) < 1 := (div_lt_one hm_pos).mpr (by exact_mod_cast hr)
  have hc_lo : (k : ℝ) ≤ (((Finset.Ioc a b).filter fun u : ℕ ↦ (u : ZMod m) = v).card : ℝ) := by
    exact_mod_cast hshift ▸ hlo
  have hc_hi : (((Finset.Ioc a b).filter fun u : ℕ ↦ (u : ZMod m) = v).card : ℝ) ≤ (k : ℝ) + 1 := by
    exact_mod_cast hshift ▸ hhi
  rw [abs_le]; constructor <;> linarith

private lemma abs_prod_sub_prod_le_of_abs_sub_le {q : ℕ} {x y : Fin q → ℝ} {η : ℝ}
    (hη : 0 ≤ η) (hy : ∀ i, 0 ≤ y i) (hxy : ∀ i, |x i - y i| ≤ η * y i) :
    |∏ i, x i - ∏ i, y i| ≤ ((1 + η) ^ q - 1) * ∏ i, y i := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have htail := ih (fun j ↦ hy j.succ) (fun j ↦ hxy j.succ)
    have hx0 : |x 0| ≤ (1 + η) * y 0 := by
      calc |x 0| = |(x 0 - y 0) + y 0| := by ring_nf
        _ ≤ |x 0 - y 0| + |y 0| := abs_add_le _ _
        _ ≤ η * y 0 + y 0 := by rw [abs_of_nonneg (hy 0)]; linarith [hxy 0]
        _ = (1 + η) * y 0 := by ring
    have hY : 0 ≤ ∏ j : Fin q, y j.succ := Finset.prod_nonneg fun j _ ↦ hy j.succ
    have hA := mul_le_mul hx0 htail (abs_nonneg _) (mul_nonneg (by linarith) (hy 0))
    have hB := mul_le_mul_of_nonneg_right (hxy 0) hY
    have hexpand : x 0 * ∏ j : Fin q, x j.succ - y 0 * ∏ j : Fin q, y j.succ =
        x 0 * (∏ j : Fin q, x j.succ - ∏ j : Fin q, y j.succ) +
          (x 0 - y 0) * ∏ j : Fin q, y j.succ := by ring
    rw [hexpand]
    calc |x 0 * (∏ j : Fin q, x j.succ - ∏ j : Fin q, y j.succ) +
          (x 0 - y 0) * ∏ j : Fin q, y j.succ|
        ≤ |x 0| * |∏ j : Fin q, x j.succ - ∏ j : Fin q, y j.succ| +
            |x 0 - y 0| * ∏ j : Fin q, y j.succ := by
          refine (abs_add_le _ _).trans_eq ?_; rw [abs_mul, abs_mul, abs_of_nonneg hY]
      _ ≤ ((1 + η) * y 0) * (((1 + η) ^ q - 1) * ∏ j : Fin q, y j.succ) +
            (η * y 0) * ∏ j : Fin q, y j.succ := by linarith [hA, hB]
      _ = ((1 + η) ^ (q + 1) - 1) * (y 0 * ∏ j : Fin q, y j.succ) := by
          rw [pow_succ (1 + η) q]; ring

private lemma card_Ioc_filter_dvd_le_div {a b d : ℕ} (hd : 0 < d) :
    ((Finset.Ioc a b).filter fun u : ℕ ↦ d ∣ u).card ≤ b / d := by
  calc ((Finset.Ioc a b).filter fun u : ℕ ↦ d ∣ u).card
      ≤ ((Finset.Icc 1 b).filter fun u : ℕ ↦ d ∣ u).card := Finset.card_le_card fun u hu ↦ by
        rcases Finset.mem_filter.mp hu with ⟨hu_ioc, hdu⟩
        rcases Finset.mem_Ioc.mp hu_ioc with ⟨hau, hub⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hub⟩, hdu⟩
    _ = (Finset.Icc 1 (b / d)).card := by
        refine Finset.card_bij (fun u _ ↦ u / d) ?_ ?_ ?_
        · intro u hu; rcases Finset.mem_filter.mp hu with ⟨hu_icc, hdu⟩
          rcases Finset.mem_Icc.mp hu_icc with ⟨hu1, hub⟩
          exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdu) hd,
            Nat.div_le_div_right hub⟩
        · intro u₁ hu₁ u₂ hu₂ h
          rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hu₁).2,
            ← Nat.mul_div_cancel' (Finset.mem_filter.mp hu₂).2, h]
        · intro k hk; rcases Finset.mem_Icc.mp hk with ⟨hk1, hkbd⟩
          exact ⟨d * k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith,
            (Nat.mul_le_mul_left d hkbd).trans (Nat.mul_div_le b d)⟩, dvd_mul_right d k⟩,
            Nat.mul_div_right k hd⟩
    _ = b / d := by simp

private lemma box_moebius_expansion {q : ℕ} {A : Fin q → ℝ} {lam : ℝ} (hA : ∀ i, 0 ≤ A i) :
    (squarefreeTupleBoxCount q A lam : ℝ) =
      ∑ t ∈ Finset.Icc 1 (∏ i, ⌊lam * A i⌋₊),
        (μ t : ℝ) * (((Fintype.piFinset fun i : Fin q ↦ Finset.Ioc ⌊A i⌋₊ ⌊lam * A i⌋₊).filter
          fun u ↦ t ^ 2 ∣ ∏ i, u i).card : ℝ) := by
  let B : Fin q → Finset ℕ := fun i ↦ Finset.Ioc ⌊A i⌋₊ ⌊lam * A i⌋₊
  let Box := Fintype.piFinset B; let U_max := ∏ i, ⌊lam * A i⌋₊
  have hu_pos : ∀ u ∈ Box, 0 < ∏ i, u i := fun u hu ↦ Finset.prod_pos fun i _ ↦
    lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hu i)).1
  have hu_le : ∀ u ∈ Box, ∏ i, u i ≤ U_max := fun u hu ↦
    Finset.prod_le_prod fun i _ ↦ (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hu i)).2
  rw [squarefreeTupleBoxCount_eq_card_filter_piFinset hA, Finset.card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hterm : ∑ u ∈ Box, (if Squarefree (∏ i, u i) then (1 : ℝ) else 0) =
      ∑ u ∈ Box, ∑ t ∈ Finset.Icc 1 U_max, (if t ^ 2 ∣ ∏ i, u i then (μ t : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hmoeb := congrArg (Int.cast (R := ℝ))
      (Nat.sum_moebius_sq_dvd_eq_ite_squarefree (hu_pos u hu))
    simp only [Int.cast_sum, Int.cast_ite, Int.cast_one, Int.cast_zero] at hmoeb
    have hsub : (∑ t ∈ Finset.Icc 1 (∏ i, u i),
          if t ^ 2 ∣ ∏ i, u i then (μ t : ℝ) else 0) =
        ∑ t ∈ Finset.Icc 1 U_max, if t ^ 2 ∣ ∏ i, u i then (μ t : ℝ) else 0 := by
      refine Finset.sum_subset_zero_on_sdiff (Finset.Icc_subset_Icc_right (hu_le u hu))
        (fun t ht ↦ ?_) (fun _ _ ↦ rfl)
      rcases Finset.mem_sdiff.mp ht with ⟨ht1, ht2⟩
      by_cases htd : t ^ 2 ∣ ∏ i, u i
      · exfalso
        exact ht2 (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht1).1,
          (Nat.le_self_pow two_ne_zero t).trans (Nat.le_of_dvd (hu_pos u hu) htd)⟩)
      · simp [htd]
    rw [← hmoeb, Finset.sum_filter, hsub]
  rw [hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_; split_ifs <;> ring

private lemma box_tail_sum_le {q : ℕ} {A : Fin q → ℝ} {lam r_lam C₁ ε : ℝ} {D : ℕ}
    (hlam : 1 < lam) (hA_nn : ∀ i, 0 ≤ A i) (hr_lam : 0 < r_lam) (hC₁ : 0 < C₁)
    (hlamA : ∀ i, lam * A i ≤ r_lam * ((Finset.Ioc ⌊A i⌋₊ ⌊lam * A i⌋₊).card : ℝ))
    (hdiv : ∀ t : ℕ, 0 < t →
      ((Nat.divisorTupleFinset q (t ^ 2)).card : ℝ) ≤ C₁ * (t : ℝ) ^ (1 / 2 : ℝ))
    (hD_tail : (∑' t : ℕ, ((t : ℝ) ^ (3 / 2 : ℝ))⁻¹) -
      ∑ t ∈ Finset.range (D + 1), ((t : ℝ) ^ (3 / 2 : ℝ))⁻¹ ≤ ε / (3 * (C₁ * r_lam ^ q))) :
    let B : Fin q → Finset ℕ := fun i ↦ Finset.Ioc ⌊A i⌋₊ ⌊lam * A i⌋₊
    |∑ t ∈ Finset.Ioc D (∏ i, ⌊lam * A i⌋₊),
        (μ t : ℝ) * (((Fintype.piFinset B).filter fun u ↦ t ^ 2 ∣ ∏ i, u i).card : ℝ)| ≤
      (ε / 3) * ∏ i, ((B i).card : ℝ) := by
  intro B; let Box := Fintype.piFinset B; let N : Fin q → ℝ := fun i ↦ ((B i).card : ℝ)
  let K_tail := C₁ * r_lam ^ q; have hK_pos : 0 < K_tail := mul_pos hC₁ (pow_pos hr_lam q)
  have hu_pos : ∀ u ∈ Box, ∀ i, 0 < u i := fun u hu i ↦
    lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hu i)).1
  have hprod_lamA : ∏ i, (lam * A i) ≤ r_lam ^ q * ∏ i, N i := by
    calc ∏ i, (lam * A i) ≤ ∏ i, (r_lam * N i) :=
          Finset.prod_le_prod₀ (fun i _ ↦ mul_nonneg (by linarith) (hA_nn i)) fun i _ ↦ hlamA i
      _ = r_lam ^ q * ∏ i, N i := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hterm_le : ∀ t ∈ Finset.Ioc D (∏ i, ⌊lam * A i⌋₊),
      |(μ t : ℝ) * (((Box.filter fun u ↦ t ^ 2 ∣ ∏ i, u i).card : ℕ) : ℝ)| ≤
        K_tail * ((t : ℝ) ^ (3 / 2 : ℝ))⁻¹ * ∏ i, N i := fun t ht ↦ by
    have ht_pos : 0 < t := lt_of_le_of_lt (Nat.zero_le D) (Finset.mem_Ioc.mp ht).1
    have hsub_u : Box.filter (fun u ↦ t ^ 2 ∣ ∏ i, u i) ⊆
        (Nat.divisorTupleFinset q (t ^ 2)).biUnion fun d ↦ Box.filter fun u ↦ ∀ i, d i ∣ u i := by
      intro u hu; rcases Finset.mem_filter.mp hu with ⟨hu_box, htd⟩
      obtain ⟨d, hd, hdprod⟩ := Nat.exists_tuple_mul_eq_of_dvd_prod ht_pos (hu_pos u hu_box) htd
      exact Finset.mem_biUnion.mpr ⟨d, Nat.mem_divisorTupleFinset.mpr ⟨fun i ↦ (hd i).1, hdprod⟩,
        Finset.mem_filter.mpr ⟨hu_box, fun i ↦ (hd i).2⟩⟩
    have hcard_d : ∀ d ∈ Nat.divisorTupleFinset q (t ^ 2),
        ((Box.filter fun u ↦ ∀ i, d i ∣ u i).card : ℝ) ≤ (∏ i, (lam * A i)) / (t : ℝ) ^ 2 := by
      intro d hd; rw [Nat.mem_divisorTupleFinset] at hd
      have hpi_d : Box.filter (fun u ↦ ∀ i, d i ∣ u i) =
          Fintype.piFinset fun i ↦ (B i).filter fun u_i ↦ d i ∣ u_i := by
        ext u; simp only [Finset.mem_filter, Fintype.mem_piFinset, Box]
        exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨h1 i, h2 i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩
      rw [hpi_d, Fintype.card_piFinset, Nat.cast_prod]
      have hcoord : ∀ i, (((B i).filter fun u_i ↦ d i ∣ u_i).card : ℝ) ≤
          (lam * A i) / (d i : ℝ) := fun i ↦ by
        have hd_pos : (0 : ℝ) < (d i : ℝ) := Nat.cast_pos.mpr (hd.1 i)
        calc (((B i).filter fun u_i ↦ d i ∣ u_i).card : ℝ)
            ≤ ((⌊lam * A i⌋₊ / d i : ℕ) : ℝ) := by
              exact_mod_cast card_Ioc_filter_dvd_le_div (hd.1 i)
          _ ≤ (⌊lam * A i⌋₊ : ℝ) / (d i : ℝ) := by
              rw [le_div_iff₀ hd_pos]; exact_mod_cast Nat.div_mul_le_self ⌊lam * A i⌋₊ (d i)
          _ ≤ (lam * A i) / (d i : ℝ) := div_le_div_of_nonneg_right
              (Nat.floor_le (mul_nonneg (by linarith) (hA_nn i))) hd_pos.le
      calc ∏ i, (((B i).filter fun u_i ↦ d i ∣ u_i).card : ℝ)
          ≤ ∏ i, ((lam * A i) / (d i : ℝ)) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun i _ ↦ hcoord i
        _ = (∏ i, (lam * A i)) / (t : ℝ) ^ 2 := by
            rw [Finset.prod_div_distrib, ← Nat.cast_prod, hd.2, Nat.cast_pow]
    have hcard_box : ((Box.filter fun u ↦ t ^ 2 ∣ ∏ i, u i).card : ℝ) ≤
        ((Nat.divisorTupleFinset q (t ^ 2)).card : ℝ) * ((∏ i, (lam * A i)) / (t : ℝ) ^ 2) := by
      calc ((Box.filter fun u ↦ t ^ 2 ∣ ∏ i, u i).card : ℝ)
          ≤ ∑ d ∈ Nat.divisorTupleFinset q (t ^ 2),
              ((Box.filter fun u ↦ ∀ i, d i ∣ u i).card : ℝ) := by
            exact_mod_cast (Finset.card_le_card hsub_u).trans Finset.card_biUnion_le
        _ ≤ ∑ _d ∈ Nat.divisorTupleFinset q (t ^ 2), (∏ i, (lam * A i)) / (t : ℝ) ^ 2 :=
            Finset.sum_le_sum hcard_d
        _ = ((Nat.divisorTupleFinset q (t ^ 2)).card : ℝ) *
              ((∏ i, (lam * A i)) / (t : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hmu : |(μ t : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := t)
    have hlamA_nn : 0 ≤ (∏ i, (lam * A i)) / (t : ℝ) ^ 2 :=
      _root_.div_nonneg (Finset.prod_nonneg fun i _ ↦ mul_nonneg (by linarith) (hA_nn i))
        (by positivity)
    have hbox_nn : 0 ≤ ((Box.filter fun u ↦ t ^ 2 ∣ ∏ i, u i).card : ℝ) := by positivity
    rw [abs_mul, abs_of_nonneg hbox_nn]
    calc |(μ t : ℝ)| * ((Box.filter fun u ↦ t ^ 2 ∣ ∏ i, u i).card : ℝ)
        ≤ 1 * (((Nat.divisorTupleFinset q (t ^ 2)).card : ℝ) *
            ((∏ i, (lam * A i)) / (t : ℝ) ^ 2)) :=
          mul_le_mul hmu hcard_box (Nat.cast_nonneg _) zero_le_one
      _ ≤ (C₁ * (t : ℝ) ^ (1 / 2 : ℝ)) * ((r_lam ^ q * ∏ i, N i) / (t : ℝ) ^ 2) := by
          rw [one_mul]; exact mul_le_mul (hdiv t ht_pos)
            (div_le_div_of_nonneg_right hprod_lamA (by positivity)) hlamA_nn
            (mul_nonneg hC₁.le (Real.rpow_nonneg (Nat.cast_nonneg t) _))
      _ = K_tail * ((t : ℝ) ^ (3 / 2 : ℝ))⁻¹ * ∏ i, N i := by
          have hpow_t : (t : ℝ) ^ (1 / 2 : ℝ) / (t : ℝ) ^ 2 = ((t : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
            rw [div_eq_mul_inv, ← Real.rpow_natCast (t : ℝ) 2,
              ← Real.rpow_neg (Nat.cast_nonneg t), ← Real.rpow_neg (Nat.cast_nonneg t),
              ← Real.rpow_add (Nat.cast_pos.mpr ht_pos)]; norm_num
          rw [show (C₁ * (t : ℝ) ^ (1 / 2 : ℝ)) * ((r_lam ^ q * ∏ i, N i) / (t : ℝ) ^ 2) =
            (C₁ * r_lam ^ q) * ((t : ℝ) ^ (1 / 2 : ℝ) / (t : ℝ) ^ 2) * ∏ i, N i by ring, hpow_t]
  have hsum_rpow : Summable (fun t : ℕ ↦ ((t : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)
  have hsum_tail_inv : ∑ t ∈ Finset.Ioc D (∏ i, ⌊lam * A i⌋₊), ((t : ℝ) ^ (3 / 2 : ℝ))⁻¹ ≤
      (∑' t : ℕ, ((t : ℝ) ^ (3 / 2 : ℝ))⁻¹) -
        ∑ t ∈ Finset.range (D + 1), ((t : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
    have hdisj_r : Disjoint (Finset.range (D + 1)) (Finset.Ioc D (∏ i, ⌊lam * A i⌋₊)) := by
      rw [Finset.disjoint_left]; intro t ht1 ht2
      rw [Finset.mem_range] at ht1; rw [Finset.mem_Ioc] at ht2; omega
    have hle := hsum_rpow.sum_le_tsum
      (Finset.range (D + 1) ∪ Finset.Ioc D (∏ i, ⌊lam * A i⌋₊)) fun _ _ ↦ by positivity
    rw [Finset.sum_union hdisj_r] at hle; linarith
  have hN_prod_nn : 0 ≤ ∏ i, N i := Finset.prod_nonneg fun i _ ↦ Nat.cast_nonneg _
  calc |∑ t ∈ Finset.Ioc D (∏ i, ⌊lam * A i⌋₊),
          (μ t : ℝ) * (((Box.filter fun u ↦ t ^ 2 ∣ ∏ i, u i).card : ℕ) : ℝ)|
      ≤ ∑ t ∈ Finset.Ioc D (∏ i, ⌊lam * A i⌋₊),
          |(μ t : ℝ) * (((Box.filter fun u ↦ t ^ 2 ∣ ∏ i, u i).card : ℕ) : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t ∈ Finset.Ioc D (∏ i, ⌊lam * A i⌋₊), K_tail * ((t : ℝ) ^ (3 / 2 : ℝ))⁻¹ * ∏ i, N i :=
        Finset.sum_le_sum hterm_le
    _ = K_tail * (∑ t ∈ Finset.Ioc D (∏ i, ⌊lam * A i⌋₊),
          ((t : ℝ) ^ (3 / 2 : ℝ))⁻¹) * ∏ i, N i := by rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ K_tail * (ε / (3 * K_tail)) * ∏ i, N i :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hsum_tail_inv.trans hD_tail) hK_pos.le) hN_prod_nn
    _ = (ε / 3) * ∏ i, N i := by field_simp [hK_pos.ne']

private lemma box_head_sum_le {q : ℕ} {A : Fin q → ℝ} {lam η ε : ℝ} {D : ℕ}
    (hη : 0 ≤ η) (hlamA : ∀ i, ⌊A i⌋₊ ≤ ⌊lam * A i⌋₊)
    (hN_pos : ∀ i, 0 < ((Finset.Ioc ⌊A i⌋₊ ⌊lam * A i⌋₊).card : ℝ))
    (hm_eta : ∀ t ∈ Finset.Icc 1 D, ∀ i,
      ((t ^ 2 : ℕ) : ℝ) / ((Finset.Ioc ⌊A i⌋₊ ⌊lam * A i⌋₊).card : ℝ) ≤ η)
    (hS_bound : ((1 + η) ^ q - 1) * (∑' t : ℕ, ‖if t = 0 then (0 : ℝ) else
      (μ t : ℝ) * (Nat.sqDivTupleCount q (t ^ 2) : ℝ) / (t : ℝ) ^ (2 * q)‖) ≤ ε / 3) :
    let B : Fin q → Finset ℕ := fun i ↦ Finset.Ioc ⌊A i⌋₊ ⌊lam * A i⌋₊
    let N : Fin q → ℝ := fun i ↦ ((B i).card : ℝ)
    |∑ t ∈ Finset.Icc 1 D, (μ t : ℝ) *
        (((Fintype.piFinset B).filter fun u ↦ t ^ 2 ∣ ∏ i, u i).card : ℝ) -
        (∑ t ∈ Finset.Icc 1 D, (μ t : ℝ) * (Nat.sqDivTupleCount q (t ^ 2) : ℝ) /
          (t : ℝ) ^ (2 * q)) * ∏ i, N i| ≤ (ε / 3) * ∏ i, N i := by
  intro B N; let Box := Fintype.piFinset B
  have hprod_N_nn : 0 ≤ ∏ i, N i := Finset.prod_nonneg fun i _ ↦ (hN_pos i).le
  have hterm_t : ∀ t ∈ Finset.Icc 1 D,
      |(μ t : ℝ) * (((Box.filter fun u ↦ t ^ 2 ∣ ∏ i, u i).card : ℕ) : ℝ) -
          ((μ t : ℝ) * (Nat.sqDivTupleCount q (t ^ 2) : ℝ) / (t : ℝ) ^ (2 * q)) * ∏ i, N i| ≤
        ((1 + η) ^ q - 1) * |(μ t : ℝ) * (Nat.sqDivTupleCount q (t ^ 2) : ℝ) /
          (t : ℝ) ^ (2 * q)| * ∏ i, N i := fun t ht ↦ by
    have ht_pos : 0 < t := (Finset.mem_Icc.mp ht).1
    let m := t ^ 2; have hm_pos : 0 < m := pow_pos ht_pos 2; have : NeZero m := ⟨hm_pos.ne'⟩
    let V : Finset (Fin q → ZMod m) := Finset.univ.filter fun v ↦ ∏ i, v i = 0
    have hV_card : V.card = Nat.sqDivTupleCount q m := (Nat.sqDivTupleCount_apply_neZero q m).symm
    have hpart : Box.filter (fun u ↦ m ∣ ∏ i, u i) = V.biUnion fun v ↦
        Fintype.piFinset fun i ↦ (B i).filter fun u_i : ℕ ↦ (u_i : ZMod m) = v i := by
      ext u; simp only [Finset.mem_filter, Finset.mem_biUnion, Fintype.mem_piFinset, Box, V]
      constructor
      · rintro ⟨hu_box, hmd⟩
        refine ⟨fun i ↦ (u i : ZMod m), ⟨Finset.mem_univ _, ?_⟩, fun i ↦ ⟨hu_box i, rfl⟩⟩
        rw [← Nat.cast_prod, ZMod.natCast_eq_zero_iff]; exact hmd
      · rintro ⟨v, hv, huv⟩; refine ⟨fun i ↦ (huv i).1, ?_⟩
        rw [← ZMod.natCast_eq_zero_iff (∏ i, u i) m, Nat.cast_prod]
        calc ∏ i, (u i : ZMod m) = ∏ i, v i := Finset.prod_congr rfl fun i _ ↦ (huv i).2
          _ = 0 := hv.2
    have hdisj : Set.PairwiseDisjoint (V : Set (Fin q → ZMod m)) fun v ↦
        Fintype.piFinset fun i ↦ (B i).filter fun u_i : ℕ ↦ (u_i : ZMod m) = v i := by
      intro v₁ _ v₂ _ hne; simp only [Function.onFun, Finset.disjoint_left]; intro u hu₁ hu₂
      rw [Fintype.mem_piFinset] at hu₁ hu₂; apply hne; ext i
      exact (Finset.mem_filter.mp (hu₁ i)).2.symm.trans (Finset.mem_filter.mp (hu₂ i)).2
    have hcard_u : ((Box.filter fun u ↦ m ∣ ∏ i, u i).card : ℝ) =
        ∑ v ∈ V, ∏ i, (((B i).filter fun u_i : ℕ ↦ (u_i : ZMod m) = v i).card : ℝ) := by
      rw [hpart, Finset.card_biUnion hdisj, Nat.cast_sum]
      exact Finset.sum_congr rfl fun v _ ↦ by rw [Fintype.card_piFinset, Nat.cast_prod]
    have hv_err : ∀ v ∈ V,
        |∏ i, (((B i).filter fun u_i : ℕ ↦ (u_i : ZMod m) = v i).card : ℝ) -
            (∏ i, N i) / (t : ℝ) ^ (2 * q)| ≤
          ((1 + η) ^ q - 1) * ((∏ i, N i) / (t : ℝ) ^ (2 * q)) := fun v _ ↦ by
      have hy_prod : ∏ i, (N i / (m : ℝ)) = (∏ i, N i) / (t : ℝ) ^ (2 * q) := by
        rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        congr 1; dsimp only [m]; rw [← Nat.cast_pow, ← pow_mul, Nat.cast_pow]
      rw [← hy_prod]
      refine abs_prod_sub_prod_le_of_abs_sub_le hη
        (fun i ↦ _root_.div_nonneg (hN_pos i).le (Nat.cast_nonneg m)) fun i ↦ ?_
      have hcard_1 := abs_card_Ioc_filter_zmod_sub_div_le_one (hlamA i) hm_pos (v i)
      have hNi_eq : N i = ((⌊lam * A i⌋₊ - ⌊A i⌋₊ : ℕ) : ℝ) := by simp only [N, B, Nat.card_Ioc]
      rw [← hNi_eq] at hcard_1
      calc |(((B i).filter fun u_i : ℕ ↦ (u_i : ZMod m) = v i).card : ℝ) - N i / (m : ℝ)|
          ≤ 1 := hcard_1
        _ = ((m : ℝ) / N i) * (N i / (m : ℝ)) := by
            field_simp [(hN_pos i).ne', (Nat.cast_pos.mpr hm_pos).ne']; rw [div_self (hN_pos i).ne']
        _ ≤ η * (N i / (m : ℝ)) := mul_le_mul_of_nonneg_right (hm_eta t ht i)
            (_root_.div_nonneg (hN_pos i).le (Nat.cast_nonneg m))
    have hS_err : |((Box.filter fun u ↦ m ∣ ∏ i, u i).card : ℝ) -
          (Nat.sqDivTupleCount q (t ^ 2) : ℝ) / (t : ℝ) ^ (2 * q) * ∏ i, N i| ≤
        ((1 + η) ^ q - 1) * ((Nat.sqDivTupleCount q (t ^ 2) : ℝ) / (t : ℝ) ^ (2 * q)) *
          ∏ i, N i := by
      rw [hcard_u]
      have hmain : (Nat.sqDivTupleCount q (t ^ 2) : ℝ) / (t : ℝ) ^ (2 * q) * ∏ i, N i =
          ∑ _v ∈ V, (∏ i, N i) / (t : ℝ) ^ (2 * q) := by
        rw [Finset.sum_const, nsmul_eq_mul, hV_card]; dsimp only [m]; ring
      rw [hmain, ← Finset.sum_sub_distrib]
      calc |∑ v ∈ V, (∏ i, (((B i).filter fun u_i : ℕ ↦ (u_i : ZMod m) = v i).card : ℝ) -
              (∏ i, N i) / (t : ℝ) ^ (2 * q))|
          ≤ ∑ v ∈ V, |∏ i, (((B i).filter fun u_i : ℕ ↦ (u_i : ZMod m) = v i).card : ℝ) -
              (∏ i, N i) / (t : ℝ) ^ (2 * q)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _v ∈ V, ((1 + η) ^ q - 1) * ((∏ i, N i) / (t : ℝ) ^ (2 * q)) :=
            Finset.sum_le_sum hv_err
        _ = ((1 + η) ^ q - 1) * ((Nat.sqDivTupleCount q (t ^ 2) : ℝ) / (t : ℝ) ^ (2 * q)) *
              ∏ i, N i := by rw [Finset.sum_const, nsmul_eq_mul, hV_card]; dsimp only [m]; ring
    have hfactor : (μ t : ℝ) * ((Box.filter fun u ↦ m ∣ ∏ i, u i).card : ℝ) -
          ((μ t : ℝ) * (Nat.sqDivTupleCount q (t ^ 2) : ℝ) / (t : ℝ) ^ (2 * q)) * ∏ i, N i =
        (μ t : ℝ) * (((Box.filter fun u ↦ m ∣ ∏ i, u i).card : ℝ) -
          (Nat.sqDivTupleCount q (t ^ 2) : ℝ) / (t : ℝ) ^ (2 * q) * ∏ i, N i) := by ring
    rw [hfactor, abs_mul]
    calc |(μ t : ℝ)| * |((Box.filter fun u ↦ m ∣ ∏ i, u i).card : ℝ) -
            (Nat.sqDivTupleCount q (t ^ 2) : ℝ) / (t : ℝ) ^ (2 * q) * ∏ i, N i|
        ≤ |(μ t : ℝ)| * (((1 + η) ^ q - 1) *
            ((Nat.sqDivTupleCount q (t ^ 2) : ℝ) / (t : ℝ) ^ (2 * q)) * ∏ i, N i) :=
          mul_le_mul_of_nonneg_left hS_err (abs_nonneg _)
      _ = ((1 + η) ^ q - 1) * |(μ t : ℝ) * (Nat.sqDivTupleCount q (t ^ 2) : ℝ) /
            (t : ℝ) ^ (2 * q)| * ∏ i, N i := by
          rw [mul_div_assoc, abs_mul, abs_of_nonneg (by positivity :
            0 ≤ (Nat.sqDivTupleCount q (t ^ 2) : ℝ) / (t : ℝ) ^ (2 * q))]; ring
  have hsum_abs_le : ∑ t ∈ Finset.Icc 1 D, |(μ t : ℝ) * (Nat.sqDivTupleCount q (t ^ 2) : ℝ) /
      (t : ℝ) ^ (2 * q)| ≤ ∑' t : ℕ, ‖if t = 0 then (0 : ℝ) else
      (μ t : ℝ) * (Nat.sqDivTupleCount q (t ^ 2) : ℝ) / (t : ℝ) ^ (2 * q)‖ := by
    refine le_trans (Finset.sum_le_sum fun t ht ↦ ?_)
      ((EulerProduct.summable_norm_moebius_sqDivTupleCount q).sum_le_tsum (Finset.Icc 1 D)
        fun _ _ ↦ norm_nonneg _)
    rw [ite_eq_right (by have := (Finset.mem_Icc.mp ht).1; omega), Real.norm_eq_abs]
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  calc |∑ t ∈ Finset.Icc 1 D, ((μ t : ℝ) * (((Box.filter fun u ↦ t ^ 2 ∣ ∏ i, u i).card : ℕ) : ℝ) -
          (μ t : ℝ) * (Nat.sqDivTupleCount q (t ^ 2) : ℝ) / (t : ℝ) ^ (2 * q) * ∏ i, N i)|
      ≤ ∑ t ∈ Finset.Icc 1 D, |(μ t : ℝ) * (((Box.filter fun u ↦ t ^ 2 ∣ ∏ i, u i).card : ℕ) : ℝ) -
          (μ t : ℝ) * (Nat.sqDivTupleCount q (t ^ 2) : ℝ) / (t : ℝ) ^ (2 * q) * ∏ i, N i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t ∈ Finset.Icc 1 D, ((1 + η) ^ q - 1) *
          |(μ t : ℝ) * (Nat.sqDivTupleCount q (t ^ 2) : ℝ) / (t : ℝ) ^ (2 * q)| * ∏ i, N i :=
        Finset.sum_le_sum hterm_t
    _ = ((1 + η) ^ q - 1) * (∑ t ∈ Finset.Icc 1 D, |(μ t : ℝ) *
          (Nat.sqDivTupleCount q (t ^ 2) : ℝ) / (t : ℝ) ^ (2 * q)|) * ∏ i, N i := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ (ε / 3) * ∏ i, N i := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hsum_abs_le
          (sub_nonneg.mpr (one_le_pow₀ (by linarith)))).trans hS_bound) hprod_N_nn

/-- **Uniform Squarefree Sieve in Multiplicative Boxes**
: for fixed $q \ge 1$ and $\lambda > 1$, uniformly as
$\min_i A_i \to \infty$,
$\#\{u \in \prod_{i} (A_i, \lambda A_i] \cap \mathbb{N}^q \mid \mathrm{Squarefree}(\prod_i u_i)\}
= (\Delta_q + o_{q, \lambda}(1)) \prod_i \#((A_i, \lambda A_i] \cap \mathbb{N})$. -/
theorem tendsto_squarefreeTupleBoxCount_div {q : ℕ} (hq : 1 ≤ q) {lam : ℝ} (hlam : 1 < lam) :
    ∀ ε > 0, ∃ M > 0, ∀ A : Fin q → ℝ, (∀ i, M ≤ A i) →
      |(squarefreeTupleBoxCount q A lam : ℝ) -
        EulerProduct.squarefreeBoxDelta q * ∏ i, ((Finset.Ioc ⌊A i⌋₊ ⌊lam * A i⌋₊).card : ℝ)| ≤
        ε * ∏ i, ((Finset.Ioc ⌊A i⌋₊ ⌊lam * A i⌋₊).card : ℝ) := by
  intro ε hε
  obtain ⟨C₁, hC₁_pos, hdiv_bound⟩ := Nat.exists_card_divisorTupleFinset_sq_le_rpow q
  let r_lam : ℝ := 2 * lam / (lam - 1)
  have h2lam : (0 : ℝ) < 2 * lam := by linarith
  have hr_lam_pos : 0 < r_lam := _root_.div_pos h2lam (sub_pos.mpr hlam)
  let K_tail : ℝ := C₁ * r_lam ^ q
  have hK_tail_pos : 0 < K_tail := mul_pos hC₁_pos (pow_pos hr_lam_pos q)
  have hsum_rpow : Summable (fun t : ℕ ↦ ((t : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)
  have htend_tail : Filter.Tendsto (fun D : ℕ ↦ (∑' t : ℕ, ((t : ℝ) ^ (3 / 2 : ℝ))⁻¹) -
      ∑ t ∈ Finset.range (D + 1), ((t : ℝ) ^ (3 / 2 : ℝ))⁻¹) Filter.atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := ∑' t : ℕ, ((t : ℝ) ^ (3 / 2 : ℝ))⁻¹)).sub
      (hsum_rpow.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1))
    rwa [sub_self] at h1
  have htend_head :=
    (EulerProduct.hasSum_moebius_sqDivTupleCount_eq_squarefreeBoxDelta q).tendsto_sum_nat.comp
      (Filter.tendsto_add_atTop_nat 1)
  obtain ⟨D₁, hD₁⟩ := Filter.eventually_atTop.mp
    (htend_head.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 3)))
  obtain ⟨D₂, hD₂⟩ := Filter.eventually_atTop.mp
    (htend_tail.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / (3 * K_tail))))
  let D₀ : ℕ := max D₁ D₂
  let S_abs : ℝ := ∑' t : ℕ, ‖if t = 0 then (0 : ℝ) else
    (μ t : ℝ) * (Nat.sqDivTupleCount q (t ^ 2) : ℝ) / (t : ℝ) ^ (2 * q)‖
  have hcont_eta : ContinuousAt (fun x : ℝ ↦ ((1 + (2 / (lam - 1)) * x) ^ q - 1) * S_abs) 0 := by
    fun_prop
  have htend_eta : Filter.Tendsto
      (fun M : ℝ ↦ ((1 + (2 / (lam - 1)) * M ^ (-(1 / 3 : ℝ))) ^ q - 1) * S_abs)
      Filter.atTop (𝓝 0) := by
    have hcomp := hcont_eta.tendsto.comp (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3))
    have h0 : ((1 + (2 / (lam - 1)) * 0) ^ q - 1) * S_abs = 0 := by norm_num
    rwa [h0] at hcomp
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp
    (htend_eta.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 3)))
  let M : ℝ := max (max 8 (2 / (lam - 1))) (max M₁ (((D₀ : ℝ) + 1) ^ 3))
  have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hM_8 : 8 ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hM_lam : 2 / (lam - 1) ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hM_M₁ : M₁ ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hM_D₀ : ((D₀ : ℝ) + 1) ^ 3 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨M, hM_pos, fun A hA ↦ ?_⟩
  have hA_pos : ∀ i, 0 < A i := fun i ↦ lt_of_lt_of_le hM_pos (hA i)
  have hA_nn : ∀ i, 0 ≤ A i := fun i ↦ (hA_pos i).le
  let B : Fin q → Finset ℕ := fun i ↦ Finset.Ioc ⌊A i⌋₊ ⌊lam * A i⌋₊
  let Box := Fintype.piFinset B; let N : Fin q → ℝ := fun i ↦ ((B i).card : ℝ)
  have hlamA_ge : ∀ i, ⌊A i⌋₊ ≤ ⌊lam * A i⌋₊ := fun i ↦
    Nat.floor_mono (le_mul_of_one_le_left (hA_nn i) hlam.le)
  have h2_lam_M : 2 ≤ (lam - 1) * M := by
    rw [mul_comm]; exact (div_le_iff₀ (sub_pos.mpr hlam)).mp hM_lam
  have hN_lo : ∀ i, ((lam - 1) / 2) * A i ≤ N i := fun i ↦ by
    have hcast : N i = (⌊lam * A i⌋₊ : ℝ) - (⌊A i⌋₊ : ℝ) := by
      simp only [N, B, Nat.card_Ioc, Nat.cast_sub (hlamA_ge i)]
    have h1_le : 1 ≤ ((lam - 1) / 2) * A i := by nlinarith [hA i]
    linarith [Nat.sub_one_lt_floor (lam * A i), Nat.floor_le (hA_nn i)]
  have hN_pos : ∀ i, 0 < N i := fun i ↦
    lt_of_lt_of_le (mul_pos (_root_.div_pos (sub_pos.mpr hlam) two_pos) (hA_pos i)) (hN_lo i)
  have hprod_N_nn : 0 ≤ ∏ i, N i := Finset.prod_nonneg fun i _ ↦ (hN_pos i).le
  have hlamA_le_N : ∀ i, lam * A i ≤ r_lam * N i := fun i ↦ by
    have heq : r_lam * (((lam - 1) / 2) * A i) = lam * A i := by
      dsimp only [r_lam]; field_simp [ne_of_gt (sub_pos.mpr hlam)]
    exact heq ▸ mul_le_mul_of_nonneg_left (hN_lo i) hr_lam_pos.le
  let D : ℕ := ⌊M ^ (1 / 3 : ℝ)⌋₊
  have hD_ge_D₀ : D₀ ≤ D := by
    have h1 := Real.rpow_le_rpow (by positivity) hM_D₀ (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_natCast ((D₀ : ℝ) + 1) 3, ← Real.rpow_mul (by positivity)] at h1
    exact le_trans (Nat.le_succ D₀) (Nat.le_floor (by simpa using h1))
  have hD_le_M : (D : ℝ) ≤ M ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
  have hD_le_U_max : D ≤ ∏ i, ⌊lam * A i⌋₊ := by
    obtain ⟨i₀⟩ : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
    have hD_M_lin : (D : ℝ) ≤ M :=
      hD_le_M.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans_eq
        (Real.rpow_one M))
    have hfloor_ge : ∀ i, M ≤ (⌊lam * A i⌋₊ : ℝ) := fun i ↦ by
      have h2 : M + 1 ≤ lam * A i - 1 := by nlinarith [hA i]
      linarith [Nat.sub_one_lt_floor (lam * A i)]
    have hpos_all : ∀ i, 0 < ⌊lam * A i⌋₊ := fun i ↦ by
      have : (8 : ℝ) ≤ (⌊lam * A i⌋₊ : ℝ) := hM_8.trans (hfloor_ge i)
      exact_mod_cast (by linarith : (0 : ℝ) < (⌊lam * A i⌋₊ : ℝ))
    exact (by exact_mod_cast hD_M_lin.trans (hfloor_ge i₀) : D ≤ ⌊lam * A i₀⌋₊).trans
      (Nat.le_of_dvd (Finset.prod_pos fun i _ ↦ hpos_all i)
        (Finset.dvd_prod_of_mem _ (Finset.mem_univ i₀)))
  have hIcc_split : Finset.Icc 1 (∏ i, ⌊lam * A i⌋₊) =
      Finset.Icc 1 D ∪ Finset.Ioc D (∏ i, ⌊lam * A i⌋₊) := by
    ext t; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hIcc_disj : Disjoint (Finset.Icc 1 D) (Finset.Ioc D (∏ i, ⌊lam * A i⌋₊)) := by
    rw [Finset.disjoint_left]; intro t ht1 ht2
    rw [Finset.mem_Icc] at ht1; rw [Finset.mem_Ioc] at ht2; omega
  rw [box_moebius_expansion hA_nn, hIcc_split, Finset.sum_union hIcc_disj]
  have hD_ball := hD₂ D (le_trans (le_max_right D₁ D₂) hD_ge_D₀)
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by
    linarith [hsum_rpow.sum_le_tsum (Finset.range (D + 1)) fun _ _ ↦ by positivity])] at hD_ball
  have htail_err := box_tail_sum_le hlam hA_nn hr_lam_pos hC₁_pos hlamA_le_N hdiv_bound hD_ball.le
  let η : ℝ := (2 / (lam - 1)) * M ^ (-(1 / 3 : ℝ))
  have hm_eta : ∀ t ∈ Finset.Icc 1 D, ∀ i, ((t ^ 2 : ℕ) : ℝ) / N i ≤ η := fun t ht i ↦ by
    have ht_le : (t : ℝ) ≤ M ^ (1 / 3 : ℝ) :=
      (by exact_mod_cast (Finset.mem_Icc.mp ht).2 : (t : ℝ) ≤ (D : ℝ)).trans hD_le_M
    have hm_le : ((t ^ 2 : ℕ) : ℝ) ≤ M ^ (2 / 3 : ℝ) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast (t : ℝ) 2]
      exact (Real.rpow_le_rpow (Nat.cast_nonneg t) ht_le (by norm_num)).trans_eq
        (by rw [← Real.rpow_mul hM_pos.le]; norm_num)
    have hNi_lo : ((lam - 1) / 2) * M ≤ N i :=
      (mul_le_mul_of_nonneg_left (hA i) (div_nonneg (sub_pos.mpr hlam).le two_pos.le)).trans
        (hN_lo i)
    have hM_eq : M ^ (2 / 3 : ℝ) / (((lam - 1) / 2) * M) =
        (2 / (lam - 1)) * (M ^ (2 / 3 : ℝ) * M⁻¹) := by field_simp [(sub_pos.mpr hlam).ne']
    calc ((t ^ 2 : ℕ) : ℝ) / N i ≤ M ^ (2 / 3 : ℝ) / (((lam - 1) / 2) * M) :=
          div_le_div₀ (by positivity) hm_le
            (mul_pos (_root_.div_pos (sub_pos.mpr hlam) two_pos) hM_pos) hNi_lo
      _ = η := by rw [hM_eq, ← Real.rpow_neg_one M, ← Real.rpow_add hM_pos]; norm_num [η]
  have hM_ball := hM₁ M hM_M₁
  have hη_nn : (0 : ℝ) ≤ (2 / (lam - 1)) * M ^ (-(1 / 3 : ℝ)) := by positivity
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by linarith)))
      (tsum_nonneg fun _ ↦ norm_nonneg _))] at hM_ball
  have hhead_approx := box_head_sum_le hη_nn hlamA_ge hN_pos hm_eta hM_ball.le
  have hdelta_approx :
      |(∑ t ∈ Finset.Icc 1 D, (μ t : ℝ) * (Nat.sqDivTupleCount q (t ^ 2) : ℝ) /
          (t : ℝ) ^ (2 * q)) * ∏ i, N i - EulerProduct.squarefreeBoxDelta q * ∏ i, N i| ≤
        (ε / 3) * ∏ i, N i := by
    have hD1_ball := hD₁ D (le_trans (le_max_left D₁ D₂) hD_ge_D₀)
    rw [dist_eq_norm, Real.norm_eq_abs] at hD1_ball
    have hrange_eq : ∑ t ∈ Finset.range (D + 1), (if t = 0 then (0 : ℝ) else
        (μ t : ℝ) * (Nat.sqDivTupleCount q (t ^ 2) : ℝ) / (t : ℝ) ^ (2 * q)) =
        ∑ t ∈ Finset.Icc 1 D, (μ t : ℝ) * (Nat.sqDivTupleCount q (t ^ 2) : ℝ) /
          (t : ℝ) ^ (2 * q) := by
      rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos D), ite_eq_left rfl, zero_add]
      have hIco : Finset.Ico 1 (D + 1) = Finset.Icc 1 D := by
        ext t; simp [Finset.mem_Ico, Finset.mem_Icc]
      rw [hIco]; exact Finset.sum_congr rfl fun t ht ↦
        ite_eq_right (by have := (Finset.mem_Icc.mp ht).1; omega)
    dsimp only [Function.comp_def] at hD1_ball; rw [hrange_eq] at hD1_ball
    rw [← sub_mul, abs_mul, abs_of_nonneg hprod_N_nn]
    exact mul_le_mul_of_nonneg_right hD1_ball.le hprod_N_nn
  have hsplit_tri (a b c d : ℝ) : |(a + b) - d| ≤ |a - c| + |c - d| + |b| := by
    rw [show (a + b) - d = (a - c) + (c - d) + b by ring]
    linarith [abs_add_le ((a - c) + (c - d)) b, abs_add_le (a - c) (c - d)]
  dsimp only [Box, N] at hhead_approx htail_err ⊢
  linarith [hsplit_tri
    (∑ t ∈ Finset.Icc 1 D, (μ t : ℝ) *
      (((Fintype.piFinset B).filter fun u ↦ t ^ 2 ∣ ∏ i, u i).card : ℝ))
    (∑ t ∈ Finset.Ioc D (∏ i, ⌊lam * A i⌋₊), (μ t : ℝ) *
      (((Fintype.piFinset B).filter fun u ↦ t ^ 2 ∣ ∏ i, u i).card : ℝ))
    ((∑ t ∈ Finset.Icc 1 D, (μ t : ℝ) * (Nat.sqDivTupleCount q (t ^ 2) : ℝ) /
      (t : ℝ) ^ (2 * q)) * ∏ i, ((B i).card : ℝ))
    (EulerProduct.squarefreeBoxDelta q * ∏ i, ((B i).card : ℝ)),
    hhead_approx, hdelta_approx, htail_err]

/-- Specialization of `Nat.tendsto_squarefreeTupleBoxCount_div` at $q = 1$, recovering the classical
density $6 / \pi^2$ of squarefree integers in scaling intervals $(A, \lambda A]$. -/
theorem tendsto_squarefreeTupleBoxCount_div_one {lam : ℝ} (hlam : 1 < lam) :
    ∀ ε > 0, ∃ M > 0, ∀ A : Fin 1 → ℝ, (∀ i, M ≤ A i) →
      |(squarefreeTupleBoxCount 1 A lam : ℝ) -
        (6 / Real.pi ^ 2) * ∏ i, ((Finset.Ioc ⌊A i⌋₊ ⌊lam * A i⌋₊).card : ℝ)| ≤
        ε * ∏ i, ((Finset.Ioc ⌊A i⌋₊ ⌊lam * A i⌋₊).card : ℝ) := by
  simpa only [EulerProduct.squarefreeBoxDelta_one_eq] using
    tendsto_squarefreeTupleBoxCount_div (q := 1) le_rfl hlam

/-- Specialization of `Nat.tendsto_squarefreeTupleBoxCount_div` at $q = 2$, yielding the density
$\Delta_2$ of coprime squarefree pairs in $(A_0, \lambda A_0] \times (A_1, \lambda A_1]$. -/
theorem tendsto_squarefreeTupleBoxCount_div_two {lam : ℝ} (hlam : 1 < lam) :
    ∀ ε > 0, ∃ M > 0, ∀ A : Fin 2 → ℝ, (∀ i, M ≤ A i) →
      |(squarefreeTupleBoxCount 2 A lam : ℝ) -
        EulerProduct.squarefreeBoxDelta 2 * ∏ i, ((Finset.Ioc ⌊A i⌋₊ ⌊lam * A i⌋₊).card : ℝ)| ≤
        ε * ∏ i, ((Finset.Ioc ⌊A i⌋₊ ⌊lam * A i⌋₊).card : ℝ) :=
  tendsto_squarefreeTupleBoxCount_div (q := 2) (by omega) hlam

/-- Concrete $q = 1$ box witness: `squarefreeTupleBoxCount 1 ![1] 4 = 2`. -/
theorem squarefreeTupleBoxCount_one_witness : squarefreeTupleBoxCount 1 ![1] 4 = 2 := by
  rw [squarefreeTupleBoxCount_eq_card_filter_piFinset (fun i ↦ by fin_cases i; norm_num)]
  have hfl : (fun i : Fin 1 ↦ Finset.Ioc ⌊(![1] : Fin 1 → ℝ) i⌋₊
      ⌊(4 : ℝ) * (![1] : Fin 1 → ℝ) i⌋₊) = fun _ ↦ Finset.Ioc 1 4 := funext fun i ↦ by
    fin_cases i
    change Finset.Ioc ⌊(1 : ℝ)⌋₊ ⌊(4 : ℝ) * 1⌋₊ = Finset.Ioc 1 4
    rw [show (4 : ℝ) * 1 = (4 : ℕ) by norm_num, Nat.floor_one, Nat.floor_natCast 4]
  rw [hfl]
  have hbij : ((Fintype.piFinset fun _ : Fin 1 ↦ Finset.Ioc 1 4).filter
      fun u ↦ Squarefree (∏ i, u i)).card = ({2, 3} : Finset ℕ).card := by
    refine Finset.card_bij (fun u _ ↦ u 0) ?_ (fun _ _ _ _ h ↦ by ext i; fin_cases i; exact h) ?_
    · intro u hu; have hm := Finset.mem_filter.mp hu
      have hu0 := Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hm.1 0)
      have hsq : Squarefree (u 0) := by simpa using hm.2
      have hle4 : u 0 ≤ 4 := hu0.2; have hgt1 : 1 < u 0 := hu0.1
      interval_cases u 0 <;> [simp; simp; exact ((by decide : ¬ IsUnit 2) (hsq 2 dvd_rfl)).elim]
    · intro x hx; refine ⟨fun _ ↦ x, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun _ ↦
        Finset.mem_Ioc.mpr ?_, ?_⟩, rfl⟩
      · rcases Finset.mem_insert.mp hx with rfl | hx'
        · omega
        · rw [Finset.mem_singleton.mp hx']; omega
      · rcases Finset.mem_insert.mp hx with rfl | hx'
        · simpa using Nat.prime_two.squarefree
        · rw [Finset.mem_singleton.mp hx']; simpa using Nat.prime_three.squarefree
  rw [hbij]; decide

/-- Concrete $q = 2$ box witness: `squarefreeTupleBoxCount 2 ![1, 1] 3 = 2`. -/
theorem squarefreeTupleBoxCount_two_witness : squarefreeTupleBoxCount 2 ![1, 1] 3 = 2 := by
  rw [squarefreeTupleBoxCount_eq_card_filter_piFinset (fun i ↦ by fin_cases i <;> norm_num)]
  have hfl : (fun i : Fin 2 ↦ Finset.Ioc ⌊(![1, 1] : Fin 2 → ℝ) i⌋₊
      ⌊(3 : ℝ) * (![1, 1] : Fin 2 → ℝ) i⌋₊) = fun _ ↦ Finset.Ioc 1 3 := funext fun i ↦ by
    fin_cases i <;>
      · change Finset.Ioc ⌊(1 : ℝ)⌋₊ ⌊(3 : ℝ) * 1⌋₊ = Finset.Ioc 1 3
        rw [show (3 : ℝ) * 1 = (3 : ℕ) by norm_num, Nat.floor_one, Nat.floor_natCast 3]
  rw [hfl]
  have hbij : ((Fintype.piFinset fun _ : Fin 2 ↦ Finset.Ioc 1 3).filter
      fun u ↦ Squarefree (∏ i, u i)).card = ({(2, 3), (3, 2)} : Finset (ℕ × ℕ)).card := by
    refine Finset.card_bij (fun u _ ↦ (u 0, u 1)) ?_
      (fun u₁ _ u₂ _ h ↦ by
        ext i; fin_cases i <;> [exact congrArg Prod.fst h; exact congrArg Prod.snd h]) ?_
    · intro u hu; have hm := Finset.mem_filter.mp hu
      have h0 := Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hm.1 0)
      have h1 := Finset.mem_Ioc.mp (Fintype.mem_piFinset.mp hm.1 1)
      have hsq : Squarefree (u 0 * u 1) := by simpa [Fin.prod_univ_two] using hm.2
      have ha : u 0 = 2 ∨ u 0 = 3 := by omega
      have hb : u 1 = 2 ∨ u 1 = 3 := by omega
      rcases ha with ha2 | ha3 <;> rcases hb with hb2 | hb3
      · exfalso; rw [ha2, hb2] at hsq; exact (by decide : ¬ IsUnit 2) (hsq 2 dvd_rfl)
      · simp [ha2, hb3]
      · simp [ha3, hb2]
      · exfalso; rw [ha3, hb3] at hsq; exact (by decide : ¬ IsUnit 3) (hsq 3 dvd_rfl)
    · rintro ⟨a, b⟩ hab
      refine ⟨![a, b], Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_, ?_⟩, rfl⟩
      · rcases Finset.mem_insert.mp hab with h | h
        · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; fin_cases i <;> simp
        · rcases Prod.mk.inj (Finset.mem_singleton.mp h) with ⟨rfl, rfl⟩; fin_cases i <;> simp
      · rcases Finset.mem_insert.mp hab with h | h
        · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          simpa [Fin.prod_univ_two] using (Nat.squarefree_mul (by decide : Nat.Coprime 2 3)).mpr
            ⟨Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩
        · rcases Prod.mk.inj (Finset.mem_singleton.mp h) with ⟨rfl, rfl⟩
          simpa [Fin.prod_univ_two] using (Nat.squarefree_mul (by decide : Nat.Coprime 3 2)).mpr
            ⟨Nat.prime_three.squarefree, Nat.prime_two.squarefree⟩
  rw [hbij]; decide

/-- Boundary witness: `squarefreeTupleBoxCount 1 ![5] (1 / 2) = 0`. -/
theorem squarefreeTupleBoxCount_empty_witness : squarefreeTupleBoxCount 1 ![5] (1 / 2) = 0 := by
  rw [squarefreeTupleBoxCount_eq_card_filter_piFinset (fun i ↦ by fin_cases i; norm_num)]
  have hfl : (fun i : Fin 1 ↦ Finset.Ioc ⌊(![5] : Fin 1 → ℝ) i⌋₊
      ⌊(1 / 2 : ℝ) * (![5] : Fin 1 → ℝ) i⌋₊) = fun _ ↦ ∅ := funext fun i ↦ by
    fin_cases i
    change Finset.Ioc ⌊(5 : ℝ)⌋₊ ⌊(1 / 2 : ℝ) * 5⌋₊ = ∅
    rw [show ⌊(5 : ℝ)⌋₊ = 5 from Nat.floor_natCast 5,
      show ⌊(1 / 2 : ℝ) * 5⌋₊ = 2 from
        Nat.floor_eq_iff (by norm_num) |>.mpr ⟨by norm_num, by norm_num⟩]
    simp
  rw [hfl]; simp

end Nat
