module

public import PaperLib.Computability.Circuit.UnboundedFanIn
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Variables
import TauCeti.Algebra.MvPolynomial.Degrees

/-!
# Razborov--Smolensky Parity Lower Bound for $\mathsf{AC}^0$

This module proves the Razborov (1987) -- Smolensky (1987) polynomial-method lower bound over
$\mathbb{Z}/3\mathbb{Z}$ under standard Lean axioms, showing that $n$-variable Boolean parity cannot
be computed by constant-depth polynomial-size unbounded-fan-in circuits and separating
$\mathsf{NC}^1$ from $\mathsf{AC}^0$.

## Main declarations

- `BooleanCircuit.boolToZMod3`: embedding of `Bool` into `ZMod 3` (`false ↦ 0`, `true ↦ 1`), with
  definitional and `simp` evaluation lemmas.
- `BooleanCircuit.exists_mvPolynomial_zmod3_approx_unboundedCircuit`: probabilistic-method
  polynomial approximation of any `UnboundedCircuit (Fin n)` over `ZMod 3` of total degree at
  most `(2 * ℓ) ^ C.altDepth` erring on at most `C.size * 2 ^ n / 3 ^ ℓ` inputs.
- `BooleanCircuit.card_agree_parity_mvPolynomial_zmod3_le`,
  `BooleanCircuit.card_agree_parity_mvPolynomial_zmod3_le_binom`,
  `BooleanCircuit.mul_centralBinom_sq_le`, `BooleanCircuit.mul_choose_middle_sq_le`:
  Smolensky's dimension bound via multilinear reduction over
  $\{1, 2\}^n \subset (\mathbb{Z}/3\mathbb{Z})^n$ and elementary central binomial inequalities.
- `BooleanCircuit.not_computes_parity_of_unboundedCircuit`,
  `BooleanCircuit.parity_not_in_ac0`, `BooleanCircuit.nc1_not_subset_ac0`: quantitative
  finite-$n$ parity lower bound, $\mathrm{PARITY} \notin \mathsf{AC}^0$, and
  $\mathsf{NC}^1 \not\subseteq \mathsf{AC}^0$.

## References

* Karen Sargsyan, *Functorial Neural Architectures from Higher Inductive Types*,
  arXiv:2603.16123 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace BooleanCircuit

/-! ### Boolean Embedding into $\mathbb{Z}/3\mathbb{Z}$ -/

/-- Canonical embedding of Boolean truth values into `ZMod 3` sending `false` to `0` and `true` to
`1`. -/
def boolToZMod3 : Bool → ZMod 3
  | false => 0
  | true => 1

/-- Definitional unfolding of `boolToZMod3`. -/
lemma boolToZMod3_def (b : Bool) : boolToZMod3 b = if b then 1 else 0 := by cases b <;> rfl

/-- `boolToZMod3` maps `false` to `0 : ZMod 3`. -/
@[simp, grind =] lemma boolToZMod3_false : boolToZMod3 false = 0 := by
  unfold boolToZMod3; rfl

/-- `boolToZMod3` maps `true` to `1 : ZMod 3`. -/
@[simp, grind =] lemma boolToZMod3_true : boolToZMod3 true = 1 := by
  unfold boolToZMod3; rfl

/-- `boolToZMod3` maps Boolean negation `!b` to `1 - boolToZMod3 b` in `ZMod 3`. -/
@[simp, grind =] lemma boolToZMod3_not (b : Bool) : boolToZMod3 (!b) = 1 - boolToZMod3 b := by
  cases b <;> decide

/-- Elements of `{0, 1} ⊂ ZMod 3` are idempotent under squaring. -/
@[simp, grind =] lemma boolToZMod3_sq (b : Bool) : (boolToZMod3 b) ^ 2 = boolToZMod3 b := by
  cases b <;> decide

/-- `boolToZMod3` is injective on `Bool`. -/
lemma boolToZMod3_inj {a b : Bool} : boolToZMod3 a = boolToZMod3 b ↔ a = b := by
  cases a <;> cases b <;> decide

/-! ### Private Algebraic and Counting Helpers in `ZMod 3` -/

private lemma zmod3_sq_eq_one_of_ne_zero {x : ZMod 3} (hx : x ≠ 0) : x ^ 2 = 1 :=
  (by decide : ∀ y : ZMod 3, y ≠ 0 → y ^ 2 = 1) x hx

private lemma exists_le_of_sum_le_const {α : Type*} {s : Finset α} (hs : s.Nonempty)
    {f : α → ℕ} {c : ℕ} (hsum : ∑ x ∈ s, f x ≤ s.card * c) : ∃ x ∈ s, f x ≤ c := by
  by_contra h
  push Not at h
  have hlt : s.card * c < ∑ x ∈ s, f x := by
    calc s.card * c = ∑ _x ∈ s, c := by rw [Finset.sum_const, smul_eq_mul]
      _ < ∑ x ∈ s, f x := Finset.sum_lt_sum_of_nonempty hs fun x hx ↦ h x hx
  omega

private lemma eval_boolToZMod3_compl_poly {n : ℕ} (P : MvPolynomial (Fin n) (ZMod 3))
    (v : Fin n → Bool) (b : Bool)
    (h : MvPolynomial.eval (fun i ↦ boolToZMod3 (v i)) P = boolToZMod3 b) :
    MvPolynomial.eval (fun i ↦ boolToZMod3 (v i)) (1 - P) = boolToZMod3 (!b) := by
  simp [h]

private lemma card_linear_kernel_eq {α : Type*} [Fintype α] [DecidableEq α]
    (a : α → ZMod 3) {w₀ : α} (hw₀ : a w₀ = 1) :
    (Finset.univ.filter (fun f : α → ZMod 3 ↦ ∑ w : α, f w * a w = 0)).card * 3 =
      Fintype.card (α → ZMod 3) := by
  let rest := {w : α // w ≠ w₀}
  let e : (α → ZMod 3) ≃ ZMod 3 × (rest → ZMod 3) :=
    { toFun := fun f ↦ (∑ w : α, f w * a w, fun w ↦ f w.val)
      invFun := fun p w ↦
        if hw : w = w₀ then p.1 - ∑ u : rest, p.2 u * a u.val else p.2 ⟨w, hw⟩
      left_inv := fun f ↦ by
        ext w
        by_cases hw : w = w₀
        · subst hw
          simp only [↓reduceDIte]
          have hsum : ∑ u : α, f u * a u = f w + ∑ u : rest, f u.val * a u.val := by
            rw [← Finset.add_sum_erase Finset.univ (fun u ↦ f u * a u) (Finset.mem_univ w),
              hw₀, mul_one]
            congr 1
            refine Finset.sum_bij (fun u hu ↦ ⟨u, (Finset.mem_erase.mp hu).1⟩)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ by simpa using congrArg Subtype.val h)
              (fun u _ ↦ ⟨u.val, Finset.mem_erase.mpr ⟨u.property, Finset.mem_univ _⟩, rfl⟩)
              (fun _ _ ↦ rfl)
          rw [hsum]; ring
        · simp [hw]
      right_inv := fun p ↦ by
        ext x
        · dsimp
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ w₀)]
          simp only [↓reduceDIte, hw₀, mul_one]
          have hrest :
              ∑ u ∈ Finset.univ.erase w₀,
                (if hu : u = w₀ then p.1 - ∑ v : rest, p.2 v * a v.val else p.2 ⟨u, hu⟩) * a u =
              ∑ u : rest, p.2 u * a u.val := by
            refine Finset.sum_bij (fun u hu ↦ ⟨u, (Finset.mem_erase.mp hu).1⟩)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ by simpa using congrArg Subtype.val h)
              (fun u _ ↦ ⟨u.val, Finset.mem_erase.mpr ⟨u.property, Finset.mem_univ _⟩, rfl⟩)
              (fun u hu ↦ by simp [(Finset.mem_erase.mp hu).1])
          rw [hrest]; ring
        · simp [x.property] }
  let S := Finset.univ.filter (fun f : α → ZMod 3 ↦ ∑ w : α, f w * a w = 0)
  let T : Finset (ZMod 3 × (rest → ZMod 3)) := Finset.univ.filter (fun p ↦ p.1 = 0)
  have hST : S.card = T.card := by
    refine Finset.card_bij (fun f _ ↦ e f) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
    · intro f hf
      simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and, e] at hf ⊢
      exact hf
    · intro p hp
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      have hfst : (e (e.symm p)).1 = 0 := by rw [e.apply_symm_apply]; exact hp
      exact hfst
  have hT : T.card = Fintype.card (rest → ZMod 3) := by
    have hbij : T = (Finset.univ : Finset (rest → ZMod 3)).map
        ⟨fun g ↦ (0, g), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩ := by
      ext ⟨c, g⟩
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Prod.ext_iff]
      exact ⟨fun h ↦ ⟨g, h.symm, rfl⟩, fun ⟨_, h, _⟩ ↦ h.symm⟩
    rw [hbij, Finset.card_map, Finset.card_univ]
  have hcard : Fintype.card (α → ZMod 3) = 3 * Fintype.card (rest → ZMod 3) := by
    rw [Fintype.card_congr e, Fintype.card_prod, ZMod.card]
  rw [hST, hT, hcard, mul_comm]

private lemma card_sup_poly_bad_le {n ℓ : ℕ} {α : Type*} [DecidableEq α]
    (s : Finset α) (val : α → Bool) (P : α → MvPolynomial (Fin n) (ZMod 3))
    (v : Fin n → Bool) (hP : ∀ w ∈ s, MvPolynomial.eval (fun i ↦ boolToZMod3 (v i)) (P w) =
      boolToZMod3 (val w)) :
    (Finset.univ.filter (fun r : Fin ℓ → s → ZMod 3 ↦
      MvPolynomial.eval (fun i ↦ boolToZMod3 (v i))
        (1 - ∏ t : Fin ℓ, (1 - (∑ w : s, MvPolynomial.C (r t w) * P w.val) ^ 2)) ≠
        boolToZMod3 (s.sup val))).card * 3 ^ ℓ ≤ Fintype.card (Fin ℓ → s → ZMod 3) := by
  by_cases htrue : ∃ w₀ ∈ s, val w₀ = true
  · rcases htrue with ⟨w₀, hw₀, hval₀⟩
    have hsup : s.sup val = true :=
      le_antisymm (Bool.le_true _) (by simpa [hval₀] using Finset.le_sup (f := val) hw₀)
    let badOne : Finset (s → ZMod 3) :=
      Finset.univ.filter (fun f : s → ZMod 3 ↦ ∑ w : s, f w * boolToZMod3 (val w.val) = 0)
    have hsub :
        Finset.univ.filter (fun r : Fin ℓ → s → ZMod 3 ↦
          MvPolynomial.eval (fun i ↦ boolToZMod3 (v i))
            (1 - ∏ t : Fin ℓ, (1 - (∑ w : s, MvPolynomial.C (r t w) * P w.val) ^ 2)) ≠
            boolToZMod3 (s.sup val)) ⊆
        Finset.univ.filter (fun r : Fin ℓ → s → ZMod 3 ↦ ∀ t : Fin ℓ, r t ∈ badOne) := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsup, boolToZMod3_true] at hr ⊢
      rw [map_sub, map_one, map_prod] at hr
      intro t
      simp only [badOne, Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hnz
      have hsq :
          (∑ w : s, r t w * MvPolynomial.eval (fun i ↦ boolToZMod3 (v i)) (P w.val)) ^ 2 = 1 := by
        have heq : ∑ w : s, r t w * MvPolynomial.eval (fun i ↦ boolToZMod3 (v i)) (P w.val) =
            ∑ w : s, r t w * boolToZMod3 (val w.val) :=
          Finset.sum_congr rfl fun w _ ↦ by rw [hP w.val w.property]
        rw [heq]
        exact zmod3_sq_eq_one_of_ne_zero hnz
      have hzero : MvPolynomial.eval (fun i ↦ boolToZMod3 (v i))
          (1 - (∑ w : s, MvPolynomial.C (r t w) * P w.val) ^ 2) = 0 := by
        rw [map_sub, map_one, map_pow, map_sum]
        simp_rw [map_mul, MvPolynomial.eval_C]
        rw [hsq, sub_self]
      exact hr (by rw [Finset.prod_eq_zero (Finset.mem_univ t) hzero, sub_zero])
    have hcard_one : badOne.card * 3 = Fintype.card (s → ZMod 3) :=
      card_linear_kernel_eq (fun w : s ↦ boolToZMod3 (val w.val)) (w₀ := ⟨w₀, hw₀⟩)
        (by simp [hval₀])
    have hcard_pi :
        (Finset.univ.filter (fun r : Fin ℓ → s → ZMod 3 ↦ ∀ t : Fin ℓ, r t ∈ badOne)).card =
          badOne.card ^ ℓ := by
      have heq :
          (Finset.univ.filter (fun r : Fin ℓ → s → ZMod 3 ↦ ∀ t : Fin ℓ, r t ∈ badOne)).card =
            Fintype.card (Fin ℓ → badOne) := by
        refine Finset.card_bij (fun r hr t ↦ ⟨r t, (Finset.mem_filter.mp hr).2 t⟩)
          (fun _ _ ↦ Finset.mem_univ _) ?_
          (fun f _ ↦ ⟨fun t ↦ (f t).val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t ↦
              (f t).property⟩,
            rfl⟩)
        intro r₁ r₂ _ _ h
        ext t w
        exact congrFun (congrArg Subtype.val (congrFun h t)) w
      rw [heq, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    calc
      (Finset.univ.filter (fun r : Fin ℓ → s → ZMod 3 ↦
        MvPolynomial.eval (fun i ↦ boolToZMod3 (v i))
          (1 - ∏ t : Fin ℓ, (1 - (∑ w : s, MvPolynomial.C (r t w) * P w.val) ^ 2)) ≠
          boolToZMod3 (s.sup val))).card * 3 ^ ℓ
          ≤ badOne.card ^ ℓ * 3 ^ ℓ := by
            rw [← hcard_pi]
            exact Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
      _ = (badOne.card * 3) ^ ℓ := by rw [← mul_pow]
      _ = (Fintype.card (s → ZMod 3)) ^ ℓ := by rw [hcard_one]
      _ = Fintype.card (Fin ℓ → s → ZMod 3) := by rw [@Fintype.card_fun (Fin ℓ), Fintype.card_fin]
  · push Not at htrue
    have hfalse : ∀ w ∈ s, val w = false := fun w hw ↦ Bool.eq_false_iff.mpr (htrue w hw)
    have hsup : s.sup val = false :=
      le_antisymm (Finset.sup_le fun w hw ↦ by simp [hfalse w hw]) (Bool.false_le _)
    have hempty :
        Finset.univ.filter (fun r : Fin ℓ → s → ZMod 3 ↦
          MvPolynomial.eval (fun i ↦ boolToZMod3 (v i))
            (1 - ∏ t : Fin ℓ, (1 - (∑ w : s, MvPolynomial.C (r t w) * P w.val) ^ 2)) ≠
            boolToZMod3 (s.sup val)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro r _
      push Not
      rw [hsup, boolToZMod3_false, map_sub, map_one, map_prod]
      have hprod : ∏ t : Fin ℓ, MvPolynomial.eval (fun i ↦ boolToZMod3 (v i))
          (1 - (∑ w : s, MvPolynomial.C (r t w) * P w.val) ^ 2) = 1 := by
        refine Finset.prod_eq_one fun t _ ↦ ?_
        rw [map_sub, map_one, map_pow, map_sum]
        have hzero : ∑ w : s, MvPolynomial.eval (fun i ↦ boolToZMod3 (v i))
            (MvPolynomial.C (r t w) * P w.val) = 0 := by
          refine Finset.sum_eq_zero fun w _ ↦ ?_
          rw [map_mul, MvPolynomial.eval_C, hP w.val w.property, hfalse w.val w.property,
              boolToZMod3_false, mul_zero]
        rw [hzero]; norm_num
      rw [hprod, sub_self]
    rw [hempty, Finset.card_empty, zero_mul]
    exact Nat.zero_le _

/-! ### Smolensky Polynomial Approximation of Unbounded-Fan-In Circuits -/

private def gateInputs {n k : ℕ} : UnboundedGate (Fin n) k → Finset (Wire (Fin n) k)
  | .compl _ => ∅
  | .inf s => s
  | .sup s => s

private abbrev GateChoice {n : ℕ} (C : UnboundedCircuit (Fin n)) (ℓ : ℕ)
    (k : Fin C.size) : Type :=
  Fin ℓ → gateInputs (C.gates k) → ZMod 3

private noncomputable def gatePolyStep {n ℓ k : ℕ} :
    (g : UnboundedGate (Fin n) k) →
    (Wire (Fin n) k → MvPolynomial (Fin n) (ZMod 3)) →
    (Fin ℓ → gateInputs g → ZMod 3) →
    MvPolynomial (Fin n) (ZMod 3)
  | .compl w, wireP, _ => 1 - wireP w
  | .sup s, wireP, rk =>
    1 - ∏ t : Fin ℓ, (1 - (∑ w : s, MvPolynomial.C (rk t w) * wireP w.val) ^ 2)
  | .inf s, wireP, rk =>
    ∏ t : Fin ℓ, (1 - (∑ w : s, MvPolynomial.C (rk t w) * (1 - wireP w.val)) ^ 2)

private noncomputable def gatePoly {n : ℕ} (C : UnboundedCircuit (Fin n)) (ℓ : ℕ)
    (r : (k : Fin C.size) → GateChoice C ℓ k) (k : Fin C.size) :
    MvPolynomial (Fin n) (ZMod 3) :=
  gatePolyStep (C.gates k)
    (fun w ↦ match w with
      | .const b => MvPolynomial.C (boolToZMod3 b)
      | .input i => MvPolynomial.X i
      | .gate j => gatePoly C ℓ r ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩)
    (r k)
termination_by k.val

private noncomputable def wirePoly {n : ℕ} (C : UnboundedCircuit (Fin n)) (ℓ : ℕ)
    (r : (k : Fin C.size) → GateChoice C ℓ k) {m : ℕ} (hm : m ≤ C.size) :
    Wire (Fin n) m → MvPolynomial (Fin n) (ZMod 3)
  | .const b => MvPolynomial.C (boolToZMod3 b)
  | .input i => MvPolynomial.X i
  | .gate j => gatePoly C ℓ r ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩

private lemma gatePoly_eq {n : ℕ} (C : UnboundedCircuit (Fin n)) (ℓ : ℕ)
    (r : (k : Fin C.size) → GateChoice C ℓ k) (k : Fin C.size) :
    gatePoly C ℓ r k =
      gatePolyStep (C.gates k) (wirePoly C ℓ r (Nat.le_of_lt k.isLt)) (r k) := by
  rw [gatePoly]
  congr 1
  funext w
  cases w <;> rfl

private lemma gatePoly_congr {n : ℕ} (C : UnboundedCircuit (Fin n)) (ℓ : ℕ)
    {r₁ r₂ : (k : Fin C.size) → GateChoice C ℓ k} {m : ℕ}
    (hr : ∀ k : Fin C.size, k.val < m → r₁ k = r₂ k) (k : Fin C.size) (hk : k.val < m) :
    gatePoly C ℓ r₁ k = gatePoly C ℓ r₂ k := by
  induction hn : k.val using Nat.strongRecOn generalizing k with
  | ind d ih =>
    subst hn
    rw [gatePoly_eq, gatePoly_eq, hr k hk]
    congr 1
    funext w
    cases w with
    | const _ => rfl
    | input _ => rfl
    | gate j =>
      exact ih j.val j.isLt ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ (Nat.lt_trans j.isLt hk) rfl

private lemma wirePoly_congr {n : ℕ} (C : UnboundedCircuit (Fin n)) (ℓ : ℕ)
    {r₁ r₂ : (k : Fin C.size) → GateChoice C ℓ k} {m : ℕ} (hm : m ≤ C.size)
    (hr : ∀ k : Fin C.size, k.val < m → r₁ k = r₂ k) (w : Wire (Fin n) m) :
    wirePoly C ℓ r₁ hm w = wirePoly C ℓ r₂ hm w := by
  cases w with
  | const _ => rfl
  | input _ => rfl
  | gate j => exact gatePoly_congr C ℓ hr _ j.isLt

private lemma totalDegree_gatePolyStep_le {n ℓ k : ℕ} (hℓ : 1 ≤ ℓ)
    (g : UnboundedGate (Fin n) k) (wireP : Wire (Fin n) k → MvPolynomial (Fin n) (ZMod 3))
    (prev : Fin k → ℕ)
    (hw : ∀ w : Wire (Fin n) k, (wireP w).totalDegree ≤ (2 * ℓ) ^ (w.depthVal prev))
    (rk : Fin ℓ → gateInputs g → ZMod 3) :
    (gatePolyStep g wireP rk).totalDegree ≤ (2 * ℓ) ^ (g.altDepthVal prev) := by
  have hdeg_prod : ∀ {M : ℕ} (s : Finset (Wire (Fin n) k))
      (f : Wire (Fin n) k → MvPolynomial (Fin n) (ZMod 3))
      (hf : ∀ w ∈ s, (f w).totalDegree ≤ M) (c : Fin ℓ → s → ZMod 3),
      (∏ t : Fin ℓ, (1 - (∑ w : s, MvPolynomial.C (c t w) * f w.val) ^ 2)).totalDegree ≤
        2 * ℓ * M := by
    intro M s f hf c
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc
      ∑ t : Fin ℓ, (1 - (∑ w : s, MvPolynomial.C (c t w) * f w.val) ^ 2).totalDegree
          ≤ ∑ _t : Fin ℓ, (2 * M) := by
            refine Finset.sum_le_sum fun t _ ↦ (MvPolynomial.totalDegree_sub _ _).trans
              (max_le (by simp) ?_)
            refine (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left 2 ?_)
            refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun w _ ↦ ?_)
            refine (MvPolynomial.totalDegree_mul _ _).trans ?_
            rw [MvPolynomial.totalDegree_C, zero_add]
            exact hf w.val w.property
      _ = 2 * ℓ * M := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
  cases g with
  | compl w =>
    simp only [gatePolyStep, UnboundedGate.altDepthVal_compl]
    exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) (hw w))
  | sup s =>
    simp only [gatePolyStep, UnboundedGate.altDepthVal_sup]
    rw [pow_succ']
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
    exact hdeg_prod s wireP
      (fun w hws ↦ le_trans (hw w) (Nat.pow_le_pow_right (by omega) (Finset.le_sup hws))) rk
  | inf s =>
    simp only [gatePolyStep, UnboundedGate.altDepthVal_inf]
    rw [pow_succ']
    refine hdeg_prod s (fun w ↦ 1 - wireP w) (fun w hws ↦ ?_) rk
    exact (MvPolynomial.totalDegree_sub _ _).trans
      (max_le (by simp) (le_trans (hw w) (Nat.pow_le_pow_right (by omega) (Finset.le_sup hws))))

private lemma totalDegree_gatePoly_le {n : ℕ} (C : UnboundedCircuit (Fin n)) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (r : (k : Fin C.size) → GateChoice C ℓ k) (k : Fin C.size) :
    (gatePoly C ℓ r k).totalDegree ≤ (2 * ℓ) ^ (C.gateAltDepth k) := by
  induction hn : k.val using Nat.strongRecOn generalizing k with
  | ind d ih =>
    subst hn
    rw [gatePoly_eq, UnboundedCircuit.gateAltDepth_eq]
    refine totalDegree_gatePolyStep_le hℓ (C.gates k) (wirePoly C ℓ r (Nat.le_of_lt k.isLt))
      (fun j : Fin k.val ↦ C.gateAltDepth ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) (fun w ↦ ?_) (r k)
    cases w with
    | const b => simp [wirePoly]
    | input i => simp [wirePoly, MvPolynomial.totalDegree_X]
    | gate j =>
      simpa [wirePoly] using ih j.val j.isLt ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ rfl

private lemma not_finset_inf_bool {α : Type*} (s : Finset α) (f : α → Bool) :
    Bool.not (s.inf f) = s.sup (fun w ↦ Bool.not (f w)) := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s _ ih =>
    rw [Finset.inf_cons, Finset.sup_cons, ← ih]
    cases f a <;> cases s.inf f <;> rfl

private lemma card_bad_gatePolyStep_le {n ℓ k : ℕ} (g : UnboundedGate (Fin n) k)
    (wireP : Wire (Fin n) k → MvPolynomial (Fin n) (ZMod 3))
    (v : Fin n → Bool) (prev : Fin k → Bool)
    (hw : ∀ w : Wire (Fin n) k,
      MvPolynomial.eval (fun i ↦ boolToZMod3 (v i)) (wireP w) =
        boolToZMod3 (w.evalVal v prev)) :
    (Finset.univ.filter (fun rk : Fin ℓ → gateInputs g → ZMod 3 ↦
      MvPolynomial.eval (fun i ↦ boolToZMod3 (v i)) (gatePolyStep g wireP rk) ≠
        boolToZMod3 (g.evalVal v prev))).card * 3 ^ ℓ ≤
      Fintype.card (Fin ℓ → gateInputs g → ZMod 3) := by
  cases g with
  | compl w =>
    have hempty :
        Finset.univ.filter (fun rk : Fin ℓ → gateInputs (.compl w) → ZMod 3 ↦
          MvPolynomial.eval (fun i ↦ boolToZMod3 (v i)) (gatePolyStep (.compl w) wireP rk) ≠
            boolToZMod3 ((UnboundedGate.compl w).evalVal v prev)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro rk _
      push Not
      simp only [gatePolyStep, UnboundedGate.evalVal_compl, Bool.compl_eq_bnot]
      exact eval_boolToZMod3_compl_poly (wireP w) v (w.evalVal v prev) (hw w)
    rw [hempty, Finset.card_empty, zero_mul]
    exact Nat.zero_le _
  | sup s =>
    dsimp only [gatePolyStep, gateInputs]
    rw [UnboundedGate.evalVal_sup]
    exact card_sup_poly_bad_le (ℓ := ℓ) s (fun w ↦ w.evalVal v prev) wireP v (fun w _ ↦ hw w)
  | inf s =>
    have hbool : ∀ b : Bool, boolToZMod3 b = 1 - boolToZMod3 (!b) := fun b ↦ by cases b <;> decide
    have hiff : ∀ rk : Fin ℓ → gateInputs (.inf s) → ZMod 3,
        (MvPolynomial.eval (fun i ↦ boolToZMod3 (v i)) (gatePolyStep (.inf s) wireP rk) ≠
          boolToZMod3 ((UnboundedGate.inf s).evalVal v prev)) ↔
        (MvPolynomial.eval (fun i ↦ boolToZMod3 (v i))
          (1 - ∏ t : Fin ℓ, (1 - (∑ w : s, MvPolynomial.C (rk t w) * (1 - wireP w.val)) ^ 2)) ≠
          boolToZMod3 (s.sup fun w ↦ !(w.evalVal v prev))) := by
      intro rk
      have hcompl : boolToZMod3 ((UnboundedGate.inf s).evalVal v prev) =
          1 - boolToZMod3 (s.sup fun w ↦ !(w.evalVal v prev)) := by
        rw [UnboundedGate.evalVal_inf, ← not_finset_inf_bool, hbool (s.inf _)]
      have hev : MvPolynomial.eval (fun i ↦ boolToZMod3 (v i)) (gatePolyStep (.inf s) wireP rk) =
          1 - MvPolynomial.eval (fun i ↦ boolToZMod3 (v i))
            (1 - ∏ t : Fin ℓ, (1 - (∑ w : s, MvPolynomial.C (rk t w) * (1 -
                wireP w.val)) ^ 2)) := by
        simp only [gatePolyStep, map_sub, map_one]; ring
      rw [hev, hcompl]
      exact not_congr sub_right_inj
    have hcard :
        (Finset.univ.filter (fun rk : Fin ℓ → gateInputs (.inf s) → ZMod 3 ↦
          MvPolynomial.eval (fun i ↦ boolToZMod3 (v i)) (gatePolyStep (.inf s) wireP rk) ≠
            boolToZMod3 ((UnboundedGate.inf s).evalVal v prev))).card =
          (Finset.univ.filter (fun rk : Fin ℓ → s → ZMod 3 ↦
            MvPolynomial.eval (fun i ↦ boolToZMod3 (v i))
              (1 - ∏ t : Fin ℓ,
                (1 - (∑ w : s, MvPolynomial.C (rk t w) * (1 - wireP w.val)) ^ 2)) ≠
              boolToZMod3 (s.sup fun w ↦ !(w.evalVal v prev)))).card := by
      refine Finset.card_bij (fun rk _ ↦ rk) ?_ (fun _ _ _ _ h ↦ h) ?_
      · intro rk hr
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff rk).mp (Finset.mem_filter.mp hr).2⟩
      · intro rk hr
        exact ⟨rk, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (hiff rk).mpr (Finset.mem_filter.mp hr).2⟩, rfl⟩
    rw [hcard]
    exact card_sup_poly_bad_le (ℓ := ℓ) s (fun w ↦ !(w.evalVal v prev))
      (fun w ↦ 1 - wireP w) v
      (fun w _ ↦ eval_boolToZMod3_compl_poly (wireP w) v (w.evalVal v prev) (hw w))

/-- **Smolensky Polynomial Approximation**: For every unbounded-fan-in circuit `C` over `Fin n`
and error parameter `ℓ ≥ 1`, there exists a polynomial `P : MvPolynomial (Fin n) (ZMod 3)` of
total degree at most `(2 * ℓ) ^ C.altDepth` that disagrees with `C` on at most
`C.size * 2 ^ n / 3 ^ ℓ` Boolean inputs. -/
theorem exists_mvPolynomial_zmod3_approx_unboundedCircuit (n : ℕ)
    (C : UnboundedCircuit (Fin n)) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∃ P : MvPolynomial (Fin n) (ZMod 3),
      P.totalDegree ≤ (2 * ℓ) ^ C.altDepth ∧
      (Finset.univ.filter (fun v : Fin n → Bool ↦
        MvPolynomial.eval (fun i ↦ boolToZMod3 (v i)) P ≠
          boolToZMod3 (C.eval v))).card * 3 ^ ℓ ≤ C.size * 2 ^ n := by
  classical
  let R := (k : Fin C.size) → GateChoice C ℓ k
  let wireOut (r : R) : MvPolynomial (Fin n) (ZMod 3) := wirePoly C ℓ r le_rfl C.output
  let badPairs : Finset (R × (Fin n → Bool)) :=
    Finset.univ.filter (fun p ↦
      MvPolynomial.eval (fun i ↦ boolToZMod3 (p.2 i)) (wireOut p.1) ≠
        boolToZMod3 (C.eval p.2))
  let localBad (k : Fin C.size) : Finset (R × (Fin n → Bool)) :=
    Finset.univ.filter (fun p ↦
      (∀ j : Fin k.val,
        MvPolynomial.eval (fun i ↦ boolToZMod3 (p.2 i))
          (gatePoly C ℓ p.1 ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) =
          boolToZMod3 (C.gateVal p.2 ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩)) ∧
      MvPolynomial.eval (fun i ↦ boolToZMod3 (p.2 i)) (gatePoly C ℓ p.1 k) ≠
        boolToZMod3 (C.gateVal p.2 k))
  have hcover : badPairs ⊆ Finset.univ.biUnion localBad := by
    intro ⟨r, v⟩ hp
    simp only [badPairs, Finset.mem_filter, Finset.mem_univ, true_and, wireOut,
      UnboundedCircuit.eval_def] at hp
    cases hout : C.output with
    | const b => rw [hout] at hp; cases b <;> simp [wirePoly] at hp
    | input i => rw [hout] at hp; simp [wirePoly] at hp
    | gate j₀ =>
      rw [hout] at hp
      simp only [wirePoly, UnboundedCircuit.wireVal_gate] at hp
      let P_bad : ℕ → Prop := fun m ↦ ∃ hm : m < C.size,
        MvPolynomial.eval (fun i ↦ boolToZMod3 (v i)) (gatePoly C ℓ r ⟨m, hm⟩) ≠
          boolToZMod3 (C.gateVal v ⟨m, hm⟩)
      have hex : ∃ m, P_bad m := ⟨j₀.val, j₀.isLt, hp⟩
      let k₀ := Nat.find hex
      rcases Nat.find_spec hex with ⟨hk₀_lt, hk₀_ne⟩
      refine Finset.mem_biUnion.mpr ⟨⟨k₀, hk₀_lt⟩, Finset.mem_univ _, ?_⟩
      simp only [localBad, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun j ↦ ?_, hk₀_ne⟩
      by_contra hj_ne
      exact Nat.find_min hex j.isLt ⟨Nat.lt_trans j.isLt hk₀_lt, hj_ne⟩
  have hlocal_bound : ∀ k : Fin C.size,
      (localBad k).card * 3 ^ ℓ ≤ Fintype.card R * 2 ^ n := by
    intro k
    let Other := (j : {j : Fin C.size // j ≠ k}) → GateChoice C ℓ j
    let eR : R ≃ GateChoice C ℓ k × Other :=
      { toFun := fun r ↦ (r k, fun j ↦ r j.val)
        invFun := fun p j ↦ if h : j = k then h ▸ p.1 else p.2 ⟨j, h⟩
        left_inv := fun r ↦ by
          ext j
          by_cases h : j = k
          · subst h; simp
          · simp [h]
        right_inv := fun p ↦ by
          ext x
          · simp
          · simp [x.property] }
    let eProd : R × (Fin n → Bool) ≃ (Other × (Fin n → Bool)) × GateChoice C ℓ k :=
      { toFun := fun p ↦ ((fun j ↦ p.1 j.val, p.2), p.1 k)
        invFun := fun q ↦ (eR.symm (q.2, q.1.1), q.1.2)
        left_inv := fun p ↦ Prod.ext (eR.left_inv p.1) rfl
        right_inv := fun ⟨⟨r', v⟩, rk⟩ ↦
          Prod.ext (Prod.ext (funext fun j ↦ by simp [eR, j.property]) rfl) (by simp [eR]) }
    have hcard_eq : (localBad k).card =
        ∑ q : Other × (Fin n → Bool),
          (Finset.univ.filter (fun rk : GateChoice C ℓ k ↦
            eProd.symm (q, rk) ∈ localBad k)).card := by
      have hmap : (localBad k).card =
          (Finset.univ.filter (fun x : (Other × (Fin n → Bool)) × GateChoice C ℓ k ↦
            eProd.symm x ∈ localBad k)).card := by
        refine Finset.card_bij (fun p _ ↦ eProd p)
          (fun p hp ↦ by simpa [eProd.symm_apply_apply] using hp)
          (fun _ _ _ _ h ↦ eProd.injective h)
          (fun x hx ↦ ⟨eProd.symm x, (Finset.mem_filter.mp hx).2, eProd.apply_symm_apply x⟩)
      rw [hmap, Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.card_filter]
    have hfiber : ∀ q : Other × (Fin n → Bool),
        (Finset.univ.filter (fun rk : GateChoice C ℓ k ↦
          eProd.symm (q, rk) ∈ localBad k)).card * 3 ^ ℓ ≤
          Fintype.card (GateChoice C ℓ k) := by
      intro ⟨r', v⟩
      let r0 : R := eR.symm (fun _ _ ↦ 0, r')
      have heq_lt : ∀ rk : GateChoice C ℓ k, ∀ j : Fin C.size, j.val < k.val →
          eR.symm (rk, r') j = r0 j := by
        intro rk j hj
        have hne : j ≠ k := fun h ↦ by subst h; exact Nat.lt_irrefl _ hj
        simp only [eR, Equiv.coe_fn_symm_mk, hne, ↓reduceDIte, r0]
      by_cases hprev : ∀ j : Fin k.val,
          MvPolynomial.eval (fun i ↦ boolToZMod3 (v i))
            (gatePoly C ℓ r0 ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) =
            boolToZMod3 (C.gateVal v ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩)
      · have hwire_acc : ∀ w : Wire (Fin n) k.val,
            MvPolynomial.eval (fun i ↦ boolToZMod3 (v i))
              (wirePoly C ℓ r0 (Nat.le_of_lt k.isLt) w) =
              boolToZMod3 (w.evalVal v
                (fun j : Fin k.val ↦ C.gateVal v ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩)) := by
          intro w
          cases w with
          | const b => cases b <;> simp [wirePoly]
          | input i => simp [wirePoly]
          | gate j => simpa [wirePoly] using hprev j
        have hsub : Finset.univ.filter (fun rk : GateChoice C ℓ k ↦
              eProd.symm ((r', v), rk) ∈ localBad k) =
            Finset.univ.filter (fun rk : GateChoice C ℓ k ↦
              MvPolynomial.eval (fun i ↦ boolToZMod3 (v i))
                (gatePolyStep (C.gates k) (wirePoly C ℓ r0 (Nat.le_of_lt k.isLt)) rk) ≠
                boolToZMod3 ((C.gates k).evalVal v
                  (fun j : Fin k.val ↦ C.gateVal v ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩))) := by
          ext rk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          dsimp only [localBad]
          rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
          have hr_eq : (eProd.symm ((r', v), rk)).1 = eR.symm (rk, r') := rfl
          have hv_eq : (eProd.symm ((r', v), rk)).2 = v := rfl
          rw [hr_eq, hv_eq]
          have hgate_eq : gatePoly C ℓ (eR.symm (rk, r')) k =
              gatePolyStep (C.gates k) (wirePoly C ℓ r0 (Nat.le_of_lt k.isLt)) rk := by
            rw [gatePoly_eq]
            have h1 : wirePoly C ℓ (eR.symm (rk, r')) (Nat.le_of_lt k.isLt) =
                wirePoly C ℓ r0 (Nat.le_of_lt k.isLt) := by
              funext w; exact wirePoly_congr C ℓ (Nat.le_of_lt k.isLt) (heq_lt rk) w
            have h2 : eR.symm (rk, r') k = rk := by simp [eR]
            rw [h1, h2]
          have hprev_iff : ∀ j : Fin k.val,
              MvPolynomial.eval (fun i ↦ boolToZMod3 (v i))
                (gatePoly C ℓ (eR.symm (rk, r')) ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) =
                boolToZMod3 (C.gateVal v ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) := fun j ↦ by
            rw [gatePoly_congr C ℓ (heq_lt rk) _ j.isLt]; exact hprev j
          rw [hgate_eq, UnboundedCircuit.gateVal_eq]
          simp [hprev_iff]
        rw [hsub]
        exact card_bad_gatePolyStep_le (C.gates k) (wirePoly C ℓ r0 (Nat.le_of_lt k.isLt))
          v (fun j : Fin k.val ↦ C.gateVal v ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) hwire_acc
      · have hempty : Finset.univ.filter (fun rk : GateChoice C ℓ k ↦
            eProd.symm ((r', v), rk) ∈ localBad k) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro rk _
          simp only [localBad, Finset.mem_filter, Finset.mem_univ, true_and]
          rintro ⟨h1, _⟩
          apply hprev
          intro j
          have hcong := gatePoly_congr C ℓ (heq_lt rk)
            ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ j.isLt
          have h1j : MvPolynomial.eval (fun i ↦ boolToZMod3 (v i))
              (gatePoly C ℓ (eR.symm (rk, r')) ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) =
            boolToZMod3 (C.gateVal v ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) := h1 j
          rwa [hcong] at h1j
        rw [hempty, Finset.card_empty, zero_mul]
        exact Nat.zero_le _
    calc
      (localBad k).card * 3 ^ ℓ
          = ∑ q : Other × (Fin n → Bool),
              (Finset.univ.filter (fun rk : GateChoice C ℓ k ↦
                eProd.symm (q, rk) ∈ localBad k)).card * 3 ^ ℓ := by
            rw [hcard_eq, Finset.sum_mul]
      _ ≤ ∑ _q : Other × (Fin n → Bool), Fintype.card (GateChoice C ℓ k) :=
            Finset.sum_le_sum fun q _ ↦ hfiber q
      _ = Fintype.card (Other × (Fin n → Bool)) * Fintype.card (GateChoice C ℓ k) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ = Fintype.card R * 2 ^ n := by
            rw [Fintype.card_prod, Fintype.card_congr eR, Fintype.card_prod,
              BooleanFunction.card_boolCube]; ring
  have hbad_total : badPairs.card * 3 ^ ℓ ≤ Fintype.card R * (C.size * 2 ^ n) := by
    calc
      badPairs.card * 3 ^ ℓ
          ≤ (Finset.univ.biUnion localBad).card * 3 ^ ℓ :=
            Nat.mul_le_mul_right _ (Finset.card_le_card hcover)
      _ ≤ (∑ k : Fin C.size, (localBad k).card) * 3 ^ ℓ :=
            Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ k : Fin C.size, (localBad k).card * 3 ^ ℓ := Finset.sum_mul _ _ _
      _ ≤ ∑ _k : Fin C.size, Fintype.card R * 2 ^ n :=
            Finset.sum_le_sum fun k _ ↦ hlocal_bound k
      _ = Fintype.card R * (C.size * 2 ^ n) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
  have hsum_r :
      ∑ r : R, (Finset.univ.filter (fun v : Fin n → Bool ↦
          MvPolynomial.eval (fun i ↦ boolToZMod3 (v i)) (wireOut r) ≠
            boolToZMod3 (C.eval v))).card * 3 ^ ℓ ≤
        (Finset.univ : Finset R).card * (C.size * 2 ^ n) := by
    have hpart : badPairs.card = ∑ r : R,
        (Finset.univ.filter (fun v : Fin n → Bool ↦
          MvPolynomial.eval (fun i ↦ boolToZMod3 (v i)) (wireOut r) ≠
            boolToZMod3 (C.eval v))).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.card_filter]
    rw [← Finset.sum_mul, ← hpart, Finset.card_univ]
    exact hbad_total
  rcases exists_le_of_sum_le_const (⟨fun _ _ _ ↦ 0, Finset.mem_univ _⟩) hsum_r with
    ⟨r, _, hr_bound⟩
  refine ⟨wireOut r, ?_, hr_bound⟩
  dsimp only [wireOut]
  rw [UnboundedCircuit.altDepth_def, UnboundedCircuit.wireAltDepth_def]
  cases hout : C.output with
  | const b => simp [wirePoly]
  | input i => simp [wirePoly, MvPolynomial.totalDegree_X]
  | gate j => simpa [wirePoly] using totalDegree_gatePoly_le C hℓ r j

/-! ### Smolensky Dimension Bound Against Parity -/

private def boolToSignZMod3 : Bool → ZMod 3
  | false => 1
  | true => 2

@[simp] private lemma boolToSignZMod3_sq (b : Bool) : (boolToSignZMod3 b) ^ 2 = 1 := by
  cases b <;> decide

private lemma two_add_boolToSignZMod3 (b : Bool) : 2 + boolToSignZMod3 b = boolToZMod3 b := by
  cases b <;> decide

private lemma one_add_boolToZMod3_parity {n : ℕ} (v : Fin n → Bool) :
    1 + boolToZMod3 (BooleanFunction.parity v) = ∏ i : Fin n, boolToSignZMod3 (v i) := by
  let S := BooleanFunction.boolSupport v
  have hprod : ∏ i : Fin n, boolToSignZMod3 (v i) = (2 : ZMod 3) ^ S.card := by
    have hite : (fun i : Fin n ↦ boolToSignZMod3 (v i)) =
        (fun i : Fin n ↦ if i ∈ S then (2 : ZMod 3) else 1) := by
      ext i
      cases hi : v i <;> simp [S, BooleanFunction.mem_boolSupport_iff, hi, boolToSignZMod3]
    rw [hite, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  have hpow : (2 : ZMod 3) ^ S.card = (2 : ZMod 3) ^ (S.card % 2) := by
    conv_lhs => rw [← Nat.div_add_mod S.card 2]
    rw [pow_add, pow_mul, show (2 : ZMod 3) ^ 2 = 1 by decide, one_pow, one_mul]
  rw [hprod, hpow, BooleanFunction.parity_def]
  change 1 + boolToZMod3 (decide (S.card % 2 = 1)) = (2 : ZMod 3) ^ (S.card % 2)
  rcases Nat.mod_two_eq_zero_or_one S.card with h | h
  · rw [h]; decide
  · rw [h]; decide

private def oddSupp {n : ℕ} (m : Fin n →₀ ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ m i % 2 = 1)

private lemma card_oddSupp_le_sum {n : ℕ} (m : Fin n →₀ ℕ) :
    (oddSupp m).card ≤ m.sum (fun _ e ↦ e) := by
  calc
    (oddSupp m).card = ∑ _i ∈ oddSupp m, 1 := Finset.card_eq_sum_ones _
    _ ≤ ∑ i ∈ oddSupp m, m i := Finset.sum_le_sum fun i hi ↦ by
        simp only [oddSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega
    _ ≤ ∑ i ∈ m.support, m i := Finset.sum_le_sum_of_subset fun i hi ↦ by
        simp only [oddSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finsupp.mem_support_iff.mpr (by omega)
    _ = m.sum (fun _ e ↦ e) := rfl

private lemma eval_sign_monomial {n : ℕ} (v : Fin n → Bool) (m : Fin n →₀ ℕ) (c : ZMod 3) :
    MvPolynomial.eval (fun i ↦ boolToSignZMod3 (v i)) (MvPolynomial.monomial m c) =
      c * ∏ i ∈ oddSupp m, boolToSignZMod3 (v i) := by
  rw [MvPolynomial.eval_monomial, Finsupp.prod]
  congr 1
  have hsupp : (∏ i ∈ m.support, boolToSignZMod3 (v i) ^ m i) =
      ∏ i : Fin n, boolToSignZMod3 (v i) ^ m i :=
    Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ by
      rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
  have hpow : (fun i : Fin n ↦ boolToSignZMod3 (v i) ^ m i) =
      fun i : Fin n ↦ if i ∈ oddSupp m then boolToSignZMod3 (v i) else 1 := by
    ext i
    conv_lhs => rw [← Nat.div_add_mod (m i) 2]
    rw [pow_add, pow_mul, boolToSignZMod3_sq, one_pow, one_mul]
    rcases Nat.mod_two_eq_zero_or_one (m i) with h | h <;> simp [oddSupp, h]
  rw [hsupp, hpow, Finset.prod_ite_mem, Finset.univ_inter]

private noncomputable def mlCoeffs {n : ℕ} (p : MvPolynomial (Fin n) (ZMod 3))
    (I : Finset (Fin n)) : ZMod 3 :=
  ∑ m ∈ p.support, if oddSupp m = I then p.coeff m else 0

private lemma mlCoeffs_eq_zero_of_totalDegree_lt {n : ℕ}
    (p : MvPolynomial (Fin n) (ZMod 3)) {I : Finset (Fin n)} (hI : p.totalDegree < I.card) :
    mlCoeffs p I = 0 := by
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  split_ifs with h
  · exfalso
    have hle : (oddSupp m).card ≤ p.totalDegree :=
      le_trans (card_oddSupp_le_sum m) (MvPolynomial.le_totalDegree hm)
    rw [h] at hle; omega
  · rfl

private lemma eval_sign_eq_sum_mlCoeffs {n : ℕ} (p : MvPolynomial (Fin n) (ZMod 3))
    (v : Fin n → Bool) :
    MvPolynomial.eval (fun i ↦ boolToSignZMod3 (v i)) p =
      ∑ I : Finset (Fin n), mlCoeffs p I * ∏ i ∈ I, boolToSignZMod3 (v i) := by
  conv_lhs => rw [p.as_sum, MvPolynomial.eval_sum]
  calc
    ∑ m ∈ p.support, MvPolynomial.eval (fun i ↦ boolToSignZMod3 (v i))
        (MvPolynomial.monomial m (p.coeff m))
        = ∑ m ∈ p.support, p.coeff m * ∏ i ∈ oddSupp m, boolToSignZMod3 (v i) :=
          Finset.sum_congr rfl fun m _ ↦ eval_sign_monomial v m (p.coeff m)
    _ = ∑ m ∈ p.support, ∑ I : Finset (Fin n),
          (if oddSupp m = I then p.coeff m else 0) * ∏ i ∈ I, boolToSignZMod3 (v i) :=
          Finset.sum_congr rfl fun m _ ↦ by simp
    _ = ∑ I : Finset (Fin n), ∑ m ∈ p.support,
          (if oddSupp m = I then p.coeff m else 0) * ∏ i ∈ I, boolToSignZMod3 (v i) :=
          Finset.sum_comm
    _ = ∑ I : Finset (Fin n), mlCoeffs p I * ∏ i ∈ I, boolToSignZMod3 (v i) :=
          Finset.sum_congr rfl fun I _ ↦ by rw [← Finset.sum_mul]; rfl

private lemma eval_lagrange_indicator {n : ℕ} (w v : Fin n → Bool) :
    MvPolynomial.eval (fun i ↦ boolToSignZMod3 (v i))
      (∏ i : Fin n, (MvPolynomial.C (2 : ZMod 3) *
        (1 + MvPolynomial.C (boolToSignZMod3 (w i)) * MvPolynomial.X i))) =
      if v = w then 1 else 0 := by
  rw [MvPolynomial.eval_prod]
  by_cases h : v = w
  · subst h
    simp only [↓reduceIte, map_mul, MvPolynomial.eval_C, map_add, map_one, MvPolynomial.eval_X]
    exact Finset.prod_eq_one fun i _ ↦ by cases v i <;> decide
  · simp only [h, ↓reduceIte]
    have hex : ∃ i : Fin n, v i ≠ w i := by
      by_contra h'; push Not at h'; exact h (funext h')
    rcases hex with ⟨i₀, hi₀⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    simp only [map_mul, MvPolynomial.eval_C, map_add, map_one, MvPolynomial.eval_X]
    cases hv : v i₀ <;> cases hw : w i₀
    · exfalso; exact hi₀ (hv.trans hw.symm)
    · decide
    · decide
    · exfalso; exact hi₀ (hv.trans hw.symm)

/-- **Smolensky Dimension Bound**: Any polynomial `P : MvPolynomial (Fin n) (ZMod 3)` of total
degree at most `Δ` agrees with `BooleanFunction.parity` on at most the number of subsets of
`Fin n` of size at most `n / 2 + Δ`. -/
theorem card_agree_parity_mvPolynomial_zmod3_le (n Δ : ℕ)
    (P : MvPolynomial (Fin n) (ZMod 3)) (hP : P.totalDegree ≤ Δ) :
    (Finset.univ.filter (fun v : Fin n → Bool ↦
      MvPolynomial.eval (fun i ↦ boolToZMod3 (v i)) P =
        boolToZMod3 (BooleanFunction.parity v))).card ≤
      (Finset.univ.filter (fun I : Finset (Fin n) ↦ I.card ≤ n / 2 + Δ)).card := by
  let G := Finset.univ.filter (fun v : Fin n → Bool ↦
    MvPolynomial.eval (fun i ↦ boolToZMod3 (v i)) P =
      boolToZMod3 (BooleanFunction.parity v))
  let S := Finset.univ.filter (fun I : Finset (Fin n) ↦ I.card ≤ n / 2 + Δ)
  let Q : MvPolynomial (Fin n) (ZMod 3) :=
    1 + MvPolynomial.aeval (fun i ↦ MvPolynomial.C 2 + MvPolynomial.X i) P
  have hQ_deg : Q.totalDegree ≤ Δ := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    have hsub := MvPolynomial.totalDegree_aeval_le
      (f := fun i : Fin n ↦ MvPolynomial.C (2 : ZMod 3) + MvPolynomial.X i) (D := 1) P
      (fun i _ ↦ (MvPolynomial.totalDegree_add _ _).trans
        (max_le (by simp) (by rw [MvPolynomial.totalDegree_X])))
    exact le_trans hsub (by simpa using hP)
  have hQ_eval : ∀ v ∈ G,
      MvPolynomial.eval (fun i ↦ boolToSignZMod3 (v i)) Q =
        ∏ i : Fin n, boolToSignZMod3 (v i) := by
    intro v hv
    simp only [G, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    simp only [Q, map_add, map_one]
    rw [← MvPolynomial.aeval_eq_eval, MvPolynomial.comp_aeval_apply]
    simp only [MvPolynomial.aeval_eq_eval, map_add, MvPolynomial.eval_C, MvPolynomial.eval_X]
    have hsub : (fun i ↦ (2 : ZMod 3) + boolToSignZMod3 (v i)) =
        (fun i ↦ boolToZMod3 (v i)) := funext fun i ↦ two_add_boolToSignZMod3 (v i)
    rw [hsub, hv, one_add_boolToZMod3_parity]
  let evalSubset : (S → ZMod 3) → (G → ZMod 3) :=
    fun c v ↦ ∑ I : S, c I * ∏ i ∈ I.val, boolToSignZMod3 (v.val i)
  have hsurj : Function.Surjective evalSubset := by
    intro f
    let fExt : (Fin n → Bool) → ZMod 3 := fun v ↦ if hv : v ∈ G then f ⟨v, hv⟩ else 0
    let R : MvPolynomial (Fin n) (ZMod 3) :=
      ∑ w : Fin n → Bool, MvPolynomial.C (fExt w) *
        ∏ i : Fin n, (MvPolynomial.C (2 : ZMod 3) *
          (1 + MvPolynomial.C (boolToSignZMod3 (w i)) * MvPolynomial.X i))
    have hR_eval : ∀ (v : Fin n → Bool) (hv : v ∈ G),
        MvPolynomial.eval (fun i ↦ boolToSignZMod3 (v i)) R = f ⟨v, hv⟩ := by
      intro v hv
      simp only [R, map_sum, map_mul, MvPolynomial.eval_C]
      have hite : ∀ w : Fin n → Bool,
          fExt w * MvPolynomial.eval (fun i ↦ boolToSignZMod3 (v i))
            (∏ i : Fin n, (MvPolynomial.C (2 : ZMod 3) *
              (1 + MvPolynomial.C (boolToSignZMod3 (w i)) * MvPolynomial.X i))) =
            if w = v then f ⟨v, hv⟩ else 0 := fun w ↦ by
        rw [eval_lagrange_indicator w v]
        by_cases hvw : w = v
        · subst hvw; simp [fExt, hv]
        · simp [hvw, Ne.symm hvw]
      simp_rw [hite]
      simp
    let polyCompl (I : Finset (Fin n)) : MvPolynomial (Fin n) (ZMod 3) :=
      Q * ∏ i ∈ Iᶜ, MvPolynomial.X i
    have hpolyCompl_deg : ∀ I : Finset (Fin n), n / 2 < I.card →
        (polyCompl I).totalDegree ≤ n / 2 + Δ := by
      intro I hI
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have hprod_deg : (∏ i ∈ Iᶜ, (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 3))).totalDegree ≤
          Iᶜ.card := by
        refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
        calc
          ∑ i ∈ Iᶜ, (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 3)).totalDegree
              ≤ ∑ _i ∈ Iᶜ, 1 := Finset.sum_le_sum fun i _ ↦ by rw [MvPolynomial.totalDegree_X]
          _ = Iᶜ.card := by simp
      have hcompl_card : Iᶜ.card = n - I.card := by rw [Finset.card_compl, Fintype.card_fin]
      omega
    have hprod_compl : ∀ (I : Finset (Fin n)) (v : Fin n → Bool), v ∈ G →
        ∏ i ∈ I, boolToSignZMod3 (v i) =
          MvPolynomial.eval (fun i ↦ boolToSignZMod3 (v i)) (polyCompl I) := by
      intro I v hv
      simp only [polyCompl, map_mul, map_prod, MvPolynomial.eval_X, hQ_eval v hv]
      have hsplit : (∏ i : Fin n, boolToSignZMod3 (v i)) =
          (∏ i ∈ I, boolToSignZMod3 (v i)) * (∏ i ∈ Iᶜ, boolToSignZMod3 (v i)) := by
        rw [← Finset.prod_compl_mul_prod I (fun i ↦ boolToSignZMod3 (v i)), mul_comm]
      rw [hsplit, mul_assoc, ← Finset.prod_mul_distrib]
      have hones : (∏ i ∈ Iᶜ, boolToSignZMod3 (v i) * boolToSignZMod3 (v i)) = 1 :=
        Finset.prod_eq_one fun i _ ↦ by rw [← sq, boolToSignZMod3_sq]
      rw [hones, mul_one]
    let c : S → ZMod 3 := fun J ↦
      (if J.val.card ≤ n / 2 then mlCoeffs R J.val else 0) +
      ∑ I : Finset (Fin n),
        if n / 2 < I.card then mlCoeffs R I * mlCoeffs (polyCompl I) J.val else 0
    refine ⟨c, funext fun ⟨v, hv⟩ ↦ ?_⟩
    have hbig :
        ∑ I : Finset (Fin n), mlCoeffs R I * ∏ i ∈ I, boolToSignZMod3 (v i) =
          (∑ I : Finset (Fin n),
            if I.card ≤ n / 2 then mlCoeffs R I * ∏ i ∈ I, boolToSignZMod3 (v i) else 0) +
          (∑ I : Finset (Fin n),
            if n / 2 < I.card then mlCoeffs R I * ∏ i ∈ I, boolToSignZMod3 (v i) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      by_cases hI : I.card ≤ n / 2
      · simp [hI, show ¬ (n / 2 < I.card) by omega]
      · simp [hI, show n / 2 < I.card by omega]
    have hlow :
        (∑ I : Finset (Fin n),
          if I.card ≤ n / 2 then mlCoeffs R I * ∏ i ∈ I, boolToSignZMod3 (v i) else 0) =
          ∑ J : S, (if J.val.card ≤ n / 2 then mlCoeffs R J.val else 0) *
            ∏ i ∈ J.val, boolToSignZMod3 (v i) := by
      rw [Finset.sum_coe_sort S (fun I ↦ (if I.card ≤ n / 2 then mlCoeffs R I else 0) *
        ∏ i ∈ I, boolToSignZMod3 (v i))]
      refine (Finset.sum_subset (Finset.subset_univ S) fun I _ hIS ↦ ?_).symm.trans
        (Finset.sum_congr rfl fun I _ ↦ by split_ifs <;> simp)
      have hnot : ¬ (I.card ≤ n / 2) := fun hle ↦
        hIS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
      simp [hnot]
    have hhigh :
        (∑ I : Finset (Fin n),
          if n / 2 < I.card then mlCoeffs R I * ∏ i ∈ I, boolToSignZMod3 (v i) else 0) =
          ∑ J : S, (∑ I : Finset (Fin n),
            if n / 2 < I.card then mlCoeffs R I * mlCoeffs (polyCompl I) J.val else 0) *
            ∏ i ∈ J.val, boolToSignZMod3 (v i) := by
      calc
        (∑ I : Finset (Fin n),
            if n / 2 < I.card then mlCoeffs R I * ∏ i ∈ I, boolToSignZMod3 (v i) else 0)
            = ∑ I : Finset (Fin n), ∑ J : S,
                (if n / 2 < I.card then mlCoeffs R I * mlCoeffs (polyCompl I) J.val else 0) *
                  ∏ i ∈ J.val, boolToSignZMod3 (v i) := by
              refine Finset.sum_congr rfl fun I _ ↦ ?_
              by_cases hI : n / 2 < I.card
              · simp only [hI, ↓reduceIte]
                rw [hprod_compl I v hv, eval_sign_eq_sum_mlCoeffs, Finset.mul_sum,
                  Finset.sum_coe_sort S (fun J ↦ mlCoeffs R I * mlCoeffs (polyCompl I) J *
                    ∏ i ∈ J, boolToSignZMod3 (v i))]
                refine (Finset.sum_subset (Finset.subset_univ S) fun J _ hJS ↦ ?_).symm.trans
                  (Finset.sum_congr rfl fun J _ ↦ by ring)
                have hgt : (polyCompl I).totalDegree < J.card := by
                  have hnot : ¬ (J.card ≤ n / 2 + Δ) := fun hle ↦
                    hJS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
                  exact lt_of_le_of_lt (hpolyCompl_deg I hI) (by omega)
                rw [mlCoeffs_eq_zero_of_totalDegree_lt _ hgt, zero_mul, mul_zero]
              · simp [hI]
        _ = ∑ J : S, ∑ I : Finset (Fin n),
              (if n / 2 < I.card then mlCoeffs R I * mlCoeffs (polyCompl I) J.val else 0) *
                ∏ i ∈ J.val, boolToSignZMod3 (v i) := Finset.sum_comm
        _ = ∑ J : S, (∑ I : Finset (Fin n),
              if n / 2 < I.card then mlCoeffs R I * mlCoeffs (polyCompl I) J.val else 0) *
              ∏ i ∈ J.val, boolToSignZMod3 (v i) :=
            Finset.sum_congr rfl fun J _ ↦ by rw [← Finset.sum_mul]
    calc
      evalSubset c ⟨v, hv⟩
          = (∑ J : S, (if J.val.card ≤ n / 2 then mlCoeffs R J.val else 0) *
              ∏ i ∈ J.val, boolToSignZMod3 (v i)) +
            (∑ J : S, (∑ I : Finset (Fin n),
              if n / 2 < I.card then mlCoeffs R I * mlCoeffs (polyCompl I) J.val else 0) *
              ∏ i ∈ J.val, boolToSignZMod3 (v i)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun J _ ↦ ?_
            dsimp [c]; ring
      _ = MvPolynomial.eval (fun i ↦ boolToSignZMod3 (v i)) R := by
            rw [← hlow, ← hhigh, ← hbig, ← eval_sign_eq_sum_mlCoeffs R v]
      _ = f ⟨v, hv⟩ := hR_eval v hv
  have hcard_le := Fintype.card_le_of_surjective evalSubset hsurj
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, ZMod.card] at hcard_le
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < 3)).mp hcard_le

private lemma card_subsets_card_le_add (n Δ : ℕ) :
    (Finset.univ.filter (fun I : Finset (Fin n) ↦ I.card ≤ n / 2 + Δ)).card ≤
      2 ^ (n - 1) + (Δ + 1) * Nat.choose n (n / 2) := by
  cases n with
  | zero =>
    have hle : (Finset.univ.filter (fun I : Finset (Fin 0) ↦ I.card ≤ 0 / 2 + Δ)).card ≤ 1 :=
      le_trans (Finset.card_filter_le _ _)
        (by rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin, pow_zero])
    simp only [Nat.zero_sub, pow_zero, Nat.zero_div, Nat.choose_zero_right, mul_one]
    exact le_trans hle (by omega)
  | succ m =>
    let n := m + 1
    let S₁ := Finset.univ.filter (fun I : Finset (Fin n) ↦ 2 * I.card < n)
    let S₂ := Finset.univ.filter (fun I : Finset (Fin n) ↦ n ≤ 2 * I.card ∧ I.card ≤ n / 2 + Δ)
    have hsplit : Finset.univ.filter (fun I : Finset (Fin n) ↦ I.card ≤ n / 2 + Δ) ⊆
        S₁ ∪ S₂ := fun I hI ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI
      simp only [Finset.mem_union, S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hS₁ : S₁.card ≤ 2 ^ (n - 1) := by
      have hdisj : Disjoint S₁ (S₁.image compl) := by
        rw [Finset.disjoint_left]
        intro I hI hIc
        rcases Finset.mem_image.mp hIc with ⟨J, hJ, rfl⟩
        simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hI hJ
        rw [Finset.card_compl, Fintype.card_fin] at hI
        omega
      have hunion : (S₁ ∪ S₁.image compl).card ≤ 2 ^ n := by
        calc (S₁ ∪ S₁.image compl).card ≤ (Finset.univ : Finset (Finset (Fin n))).card :=
              Finset.card_le_univ _
          _ = 2 ^ n := by rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective S₁ compl_injective]
        at hunion
      have hpow : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
        change 2 ^ (m + 1) = 2 ^ m + 2 ^ m; rw [pow_succ']; omega
      omega
    have hS₂ : S₂.card ≤ (Δ + 1) * Nat.choose n (n / 2) := by
      have hsub : S₂ ⊆ (Finset.Icc (n / 2) (n / 2 + Δ)).biUnion
          (fun k ↦ Finset.powersetCard k (Finset.univ : Finset (Fin n))) := fun I hI ↦ by
        simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hI
        refine Finset.mem_biUnion.mpr ⟨I.card, Finset.mem_Icc.mpr ⟨by omega, hI.2⟩, ?_⟩
        simp [Finset.mem_powersetCard]
      calc
        S₂.card ≤ ((Finset.Icc (n / 2) (n / 2 + Δ)).biUnion
              (fun k ↦ Finset.powersetCard k (Finset.univ : Finset (Fin n)))).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ k ∈ Finset.Icc (n / 2) (n / 2 + Δ),
              (Finset.powersetCard k (Finset.univ : Finset (Fin n))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _k ∈ Finset.Icc (n / 2) (n / 2 + Δ), Nat.choose n (n / 2) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
            exact Nat.choose_le_middle k n
        _ = (Δ + 1) * Nat.choose n (n / 2) := by
            rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]; congr 1; omega
    calc
      (Finset.univ.filter (fun I : Finset (Fin n) ↦ I.card ≤ n / 2 + Δ)).card
          ≤ (S₁ ∪ S₂).card := Finset.card_le_card hsplit
      _ ≤ S₁.card + S₂.card := Finset.card_union_le _ _
      _ ≤ 2 ^ (n - 1) + (Δ + 1) * Nat.choose n (n / 2) := Nat.add_le_add hS₁ hS₂

/-- **Smolensky Binomial Bound**: Any polynomial `P : MvPolynomial (Fin n) (ZMod 3)` of total
degree at most `Δ` agrees with `BooleanFunction.parity` on at most
`2 ^ (n - 1) + (Δ + 1) * Nat.choose n (n / 2)` Boolean inputs. -/
theorem card_agree_parity_mvPolynomial_zmod3_le_binom (n Δ : ℕ)
    (P : MvPolynomial (Fin n) (ZMod 3)) (hP : P.totalDegree ≤ Δ) :
    (Finset.univ.filter (fun v : Fin n → Bool ↦
      MvPolynomial.eval (fun i ↦ boolToZMod3 (v i)) P =
        boolToZMod3 (BooleanFunction.parity v))).card ≤
      2 ^ (n - 1) + (Δ + 1) * Nat.choose n (n / 2) :=
  le_trans (card_agree_parity_mvPolynomial_zmod3_le n Δ P hP) (card_subsets_card_le_add n Δ)

private lemma mul_choose_succ (n k : ℕ) :
    (k + 1) * Nat.choose (n + 1) (k + 1) = (n + 1) * Nat.choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 2)]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      have h1 := ih k
      have h2 := ih (k + 1)
      have hp := Nat.choose_succ_succ n k
      rw [Nat.choose_succ_succ (n + 1) (k + 1)]
      nlinarith

/-- Elementary central binomial bound `(2 * m + 1) * (Nat.choose (2 * m) m) ^ 2 ≤ 4 ^ (2 * m)`. -/
theorem mul_centralBinom_sq_le (m : ℕ) :
    (2 * m + 1) * (Nat.choose (2 * m) m) ^ 2 ≤ 4 ^ (2 * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hrec : (m + 1) * Nat.choose (2 * (m + 1)) (m + 1) =
        2 * (2 * m + 1) * Nat.choose (2 * m) m := by
      have h1 := mul_choose_succ (2 * m) m
      have h2 : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
        have := Nat.choose_succ_right_eq (2 * m + 1) m
        have hsub : 2 * m + 1 - m = m + 1 := by omega
        rw [hsub] at this
        exact Nat.eq_of_mul_eq_mul_right (by omega) this
      have h3 := Nat.choose_succ_succ (2 * m + 1) m
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, h3, h2, ← two_mul]
      nlinarith
    have hsq : (m + 1) ^ 2 * ((2 * (m + 1) + 1) * (Nat.choose (2 * (m + 1)) (m + 1)) ^ 2) ≤
        (m + 1) ^ 2 * 4 ^ (2 * (m + 1)) := by
      calc
        (m + 1) ^ 2 * ((2 * (m + 1) + 1) * (Nat.choose (2 * (m + 1)) (m + 1)) ^ 2)
            = (2 * m + 3) * ((m + 1) * Nat.choose (2 * (m + 1)) (m + 1)) ^ 2 := by ring
        _ = 4 * (2 * m + 1) * (2 * m + 3) * ((2 * m + 1) * (Nat.choose (2 * m) m) ^ 2) := by
            rw [hrec]; ring
        _ ≤ 4 * (2 * m + 1) * (2 * m + 3) * 4 ^ (2 * m) := Nat.mul_le_mul_left _ ih
        _ ≤ (m + 1) ^ 2 * 16 * 4 ^ (2 * m) :=
            Nat.mul_le_mul_right _ (by nlinarith)
        _ = (m + 1) ^ 2 * 4 ^ (2 * (m + 1)) := by
            rw [show 2 * (m + 1) = 2 * m + 2 by ring, pow_add]; norm_num; ring
    exact Nat.le_of_mul_le_mul_left hsq (Nat.pos_of_ne_zero (by positivity))

private lemma mul_choose_middle_sq_le_sharp (n : ℕ) :
    n * (Nat.choose n (n / 2)) ^ 2 ≤ 2 ^ (2 * n) := by
  have h4 : ∀ k : ℕ, 4 ^ k = 2 ^ (2 * k) := fun k ↦ by
    rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hhalf : (2 * m) / 2 = m := by omega
    rw [show m + m = 2 * m by ring, hhalf]
    calc
      2 * m * (Nat.choose (2 * m) m) ^ 2
          ≤ (2 * m + 1) * (Nat.choose (2 * m) m) ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ ≤ 4 ^ (2 * m) := mul_centralBinom_sq_le m
      _ = 2 ^ (2 * (2 * m)) := h4 (2 * m)
  · have hhalf : (2 * m + 1) / 2 = m := by omega
    rw [hhalf]
    have hpas : Nat.choose (2 * (m + 1)) (m + 1) = 2 * Nat.choose (2 * m + 1) m := by
      have hsymm : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
        have := Nat.choose_succ_right_eq (2 * m + 1) m
        have hsub : 2 * m + 1 - m = m + 1 := by omega
        rw [hsub] at this
        exact Nat.eq_of_mul_eq_mul_right (by omega) this
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, Nat.choose_succ_succ, hsymm, ← two_mul]
    have hmul : 4 * ((2 * m + 1) * (Nat.choose (2 * m + 1) m) ^ 2) ≤
        4 * 2 ^ (2 * (2 * m + 1)) := by
      calc
        4 * ((2 * m + 1) * (Nat.choose (2 * m + 1) m) ^ 2)
            = (2 * m + 1) * (2 * Nat.choose (2 * m + 1) m) ^ 2 := by ring
        _ = (2 * m + 1) * (Nat.choose (2 * (m + 1)) (m + 1)) ^ 2 := by rw [hpas]
        _ ≤ (2 * (m + 1) + 1) * (Nat.choose (2 * (m + 1)) (m + 1)) ^ 2 :=
            Nat.mul_le_mul_right _ (by omega)
        _ ≤ 4 ^ (2 * (m + 1)) := mul_centralBinom_sq_le (m + 1)
        _ = 2 ^ (2 * (2 * m + 2)) := by rw [h4]; ring_nf
        _ = 4 * 2 ^ (2 * (2 * m + 1)) := by
            rw [show 2 * (2 * m + 2) = 2 * (2 * m + 1) + 2 by ring, pow_add]; ring
    exact Nat.le_of_mul_le_mul_left hmul (by omega)

/-- Elementary middle binomial coefficient bound `n * (Nat.choose n (n / 2)) ^ 2 ≤ 4 * 2 ^ (2 * n)`
for all `n : ℕ`. -/
theorem mul_choose_middle_sq_le (n : ℕ) :
    n * (Nat.choose n (n / 2)) ^ 2 ≤ 4 * 2 ^ (2 * n) :=
  le_trans (mul_choose_middle_sq_le_sharp n) (Nat.le_mul_of_pos_left _ (by omega))

/-! ### Quantitative Finite-$n$ Lower Bound and $\mathsf{AC}^0$ Separation -/

/-- **Quantitative Finite-$n$ Parity Lower Bound**: No unbounded-fan-in circuit `C` over `Fin n`
with `16 * ((2 * ℓ) ^ C.altDepth + 1) ^ 2 ≤ n` and `4 * C.size < 3 ^ ℓ` (for `ℓ ≥ 1`) computes
`BooleanFunction.parity`. -/
theorem not_computes_parity_of_unboundedCircuit {n ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (C : UnboundedCircuit (Fin n))
    (hn : 16 * ((2 * ℓ) ^ C.altDepth + 1) ^ 2 ≤ n)
    (hsize : 4 * C.size < 3 ^ ℓ) :
    ¬ C.Computes (BooleanFunction.parity (ι := Fin n)) := by
  intro hcomp
  rw [UnboundedCircuit.computes_iff] at hcomp
  have hn2 : 2 ≤ n := by
    have hsq : 1 ≤ ((2 * ℓ) ^ C.altDepth + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
    omega
  rcases exists_mvPolynomial_zmod3_approx_unboundedCircuit n C hℓ with ⟨P, hdeg, herr⟩
  let Δ := (2 * ℓ) ^ C.altDepth
  let G := Finset.univ.filter (fun v : Fin n → Bool ↦
    MvPolynomial.eval (fun i ↦ boolToZMod3 (v i)) P =
      boolToZMod3 (BooleanFunction.parity v))
  let B := Finset.univ.filter (fun v : Fin n → Bool ↦
    MvPolynomial.eval (fun i ↦ boolToZMod3 (v i)) P ≠
      boolToZMod3 (C.eval v))
  have hGB : G.card + B.card = 2 ^ n := by
    have hdisj : Disjoint G B := by
      rw [Finset.disjoint_left]
      intro v hvG hvB
      simp only [G, B, Finset.mem_filter, Finset.mem_univ, true_and] at hvG hvB
      exact hvB (hvG.trans (by rw [hcomp v]))
    have hunion : G ∪ B = Finset.univ := by
      ext v
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, G, B,
        hcomp v]
      exact eq_or_ne _ _
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ,
      BooleanFunction.card_boolCube]
  have hG_binom : G.card ≤ 2 ^ (n - 1) + (Δ + 1) * Nat.choose n (n / 2) :=
    card_agree_parity_mvPolynomial_zmod3_le_binom n Δ P hdeg
  have hpow2 : 2 ^ n = 4 * 2 ^ (n - 2) := by
    have hsub : n = (n - 2) + 2 := by omega
    conv_lhs => rw [hsub, pow_add]
    ring
  have hmid_sq : ((Δ + 1) * Nat.choose n (n / 2)) ^ 2 * n ≤ (2 ^ (n - 2)) ^ 2 * n := by
    calc
      ((Δ + 1) * Nat.choose n (n / 2)) ^ 2 * n
          = (Δ + 1) ^ 2 * (n * (Nat.choose n (n / 2)) ^ 2) := by ring
      _ ≤ (Δ + 1) ^ 2 * 2 ^ (2 * n) :=
          Nat.mul_le_mul_left _ (mul_choose_middle_sq_le_sharp n)
      _ = 16 * (Δ + 1) ^ 2 * (2 ^ (n - 2)) ^ 2 := by
          have hpow : 2 ^ (2 * n) = 16 * (2 ^ (n - 2)) ^ 2 := by
            rw [mul_comm 2 n, pow_mul, hpow2, mul_pow]; ring
          rw [hpow]; ring
      _ ≤ n * (2 ^ (n - 2)) ^ 2 := Nat.mul_le_mul_right _ hn
      _ = (2 ^ (n - 2)) ^ 2 * n := by ring
  have hmid_le : (Δ + 1) * Nat.choose n (n / 2) ≤ 2 ^ (n - 2) :=
    (Nat.pow_le_pow_iff_left (by omega : 2 ≠ 0)).mp
      (Nat.le_of_mul_le_mul_right hmid_sq (by omega))
  have hG_le : G.card ≤ 3 * 2 ^ (n - 2) := by
    have hpow1 : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
      have hsub : n - 1 = (n - 2) + 1 := by omega
      conv_lhs => rw [hsub, pow_succ']
    omega
  have hB_ge : 2 ^ (n - 2) ≤ B.card := by omega
  have hfinal : 2 ^ (n - 2) * 3 ^ ℓ ≤ 2 ^ (n - 2) * (4 * C.size) := by
    calc
      2 ^ (n - 2) * 3 ^ ℓ ≤ B.card * 3 ^ ℓ := Nat.mul_le_mul_right _ hB_ge
      _ ≤ C.size * 2 ^ n := herr
      _ = 2 ^ (n - 2) * (4 * C.size) := by rw [hpow2]; ring
  have h3_le : 3 ^ ℓ ≤ 4 * C.size :=
    Nat.le_of_mul_le_mul_left hfinal (Nat.pow_pos (by omega))
  omega

private lemma sq_lt_two_pow_of_five_le {t : ℕ} (ht : 5 ≤ t) : t ^ 2 < 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hk2 : 2 * k + 1 < k ^ 2 := by nlinarith
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ']; ring
    nlinarith

private lemma exists_pow_three_gt_mul_pow (M E : ℕ) :
    ∃ ℓ : ℕ, 1 ≤ ℓ ∧ M * ℓ ^ E < 3 ^ ℓ := by
  let t := M + E + 5
  refine ⟨2 ^ t, Nat.one_le_two_pow, ?_⟩
  have hsq : t ^ 2 < 2 ^ t := sq_lt_two_pow_of_five_le (by omega)
  have hexp : M + E * t < 2 ^ t := by
    have h1 : M + E * t ≤ t + (t - 1) * t :=
      Nat.add_le_add (by omega) (Nat.mul_le_mul_right t (by omega))
    have h2 : t + (t - 1) * t = t ^ 2 := by
      cases t with | zero => omega | succ k => simp [sq]; ring
    omega
  calc
    M * (2 ^ t) ^ E
        < 2 ^ M * 2 ^ (E * t) := by
          rw [← pow_mul, mul_comm t E]
          exact Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.pow_pos (by omega))
    _ = 2 ^ (M + E * t) := (pow_add 2 M (E * t)).symm
    _ < 2 ^ (2 ^ t) := Nat.pow_lt_pow_right (by omega) hexp
    _ ≤ 3 ^ (2 ^ t) := Nat.pow_le_pow_left (by omega) _

/-- Global Boolean parity does not lie in non-uniform $\mathsf{AC}^0$. -/
theorem parity_not_in_ac0 :
    ¬ InAC0 (fun n ↦ BooleanFunction.parity (ι := Fin n)) := by
  rw [inAC0_iff]
  rintro ⟨d, C₀, k, hc⟩
  let M := 4 * C₀ * (65 * 4 ^ d) ^ k
  let E := 2 * d * k
  rcases exists_pow_three_gt_mul_pow M E with ⟨ℓ, hℓ, hlt⟩
  let n := 16 * ((2 * ℓ) ^ d + 1) ^ 2
  rcases hc n with ⟨c, hdepth, hsize, hcomp⟩
  have hn_alt : 16 * ((2 * ℓ) ^ c.altDepth + 1) ^ 2 ≤ n :=
    Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left
      (Nat.add_le_add_right (Nat.pow_le_pow_right (by omega)
        (le_trans c.altDepth_le_depth hdepth)) 1) 2)
  have hn_bound : n + 1 ≤ (65 * 4 ^ d) * ℓ ^ (2 * d) := by
    have h2l : (2 * ℓ) ^ d + 1 ≤ 2 * (2 * ℓ) ^ d := by
      have hpos : 1 ≤ (2 * ℓ) ^ d := Nat.one_le_pow _ _ (by omega); omega
    have hsq : ((2 * ℓ) ^ d + 1) ^ 2 ≤ (2 * (2 * ℓ) ^ d) ^ 2 := Nat.pow_le_pow_left h2l 2
    have hpow2 : (2 * (2 * ℓ) ^ d) ^ 2 = 4 * 4 ^ d * ℓ ^ (2 * d) := by
      have hd : (2 ^ d) ^ 2 = 4 ^ d := by
        rw [← pow_mul, mul_comm d 2, pow_mul]; norm_num
      have hl : (ℓ ^ d) ^ 2 = ℓ ^ (2 * d) := by rw [← pow_mul, mul_comm d 2]
      rw [mul_pow, mul_pow, mul_pow, hd, hl]; norm_num; ring
    have hpow_pos : 1 ≤ 4 ^ d * ℓ ^ (2 * d) :=
      Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos hℓ)
    calc
      n + 1 = 16 * ((2 * ℓ) ^ d + 1) ^ 2 + 1 := rfl
      _ ≤ 16 * (4 * 4 ^ d * ℓ ^ (2 * d)) + 1 := by
          rw [← hpow2]; exact Nat.add_le_add_right (Nat.mul_le_mul_left 16 hsq) 1
      _ ≤ (65 * 4 ^ d) * ℓ ^ (2 * d) := by linarith
  have hsize_lt : 4 * c.size < 3 ^ ℓ := by
    calc
      4 * c.size ≤ 4 * (C₀ * (n + 1) ^ k) := Nat.mul_le_mul_left 4 hsize
      _ ≤ 4 * (C₀ * ((65 * 4 ^ d) * ℓ ^ (2 * d)) ^ k) :=
          Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left C₀ (Nat.pow_le_pow_left hn_bound k))
      _ = M * ℓ ^ E := by rw [mul_pow, ← pow_mul]; dsimp [M, E]; ring
      _ < 3 ^ ℓ := hlt
  exact not_computes_parity_of_unboundedCircuit hℓ c hn_alt hsize_lt hcomp

/-- Non-uniform $\mathsf{NC}^1$ is not contained in non-uniform $\mathsf{AC}^0$, witnessed by
global Boolean parity. -/
theorem nc1_not_subset_ac0 :
    ∃ F : (n : ℕ) → (Fin n → Bool) → Bool, InNC1 F ∧ ¬ InAC0 F :=
  ⟨fun n ↦ BooleanFunction.parity (ι := Fin n), parity_in_nc1, parity_not_in_ac0⟩

end BooleanCircuit

end
