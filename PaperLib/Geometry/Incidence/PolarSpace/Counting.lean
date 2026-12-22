module

public import PaperLib.Geometry.Incidence.PolarSpace.Residue
public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Ring

/-!
# Combinatorial Counting in Finite Polar Spaces

This module develops the coordinate-free enumerative theory of finite projective polar spaces
`PolarSpace.IsFinitePolarSpace P L n s t` of rank $n \ge 2$ and order $(s, \dots, s, t)$: the
arithmetic rank-$r$ subspace counting function `PolarSpace.polarSubspaceCount`, finiteness and
point/neighborhood counts via induction on $n \ge 2$ using `PolarSpace.ResiduePoint`,
coordinate-free $q$-binomial subspace counting inside singular subspaces via covering-chain double
counting, and counts of maximal, fixed-rank, and prescribed-intersection subspaces.

## Main declarations

- `PolarSpace.polarSubspaceCount`, `PolarSpace.polarSubspaceCount_def`,
  `PolarSpace.polarSubspaceCount_zero`, `PolarSpace.polarSubspaceCount_one`,
  `PolarSpace.polarSubspaceCount_step`, `PolarSpace.polarSubspaceCount_mul_prod_eq`,
  `PolarSpace.polarSubspaceCount_eq_div`, `PolarSpace.polarSubspaceCount_pos`.
- `PolarSpace.finite_points`, `PolarSpace.finite_lines`,
  `PolarSpace.finite_singularSubspace`, `PolarSpace.natCard_not_collinear`,
  `PolarSpace.natCard_points`, `PolarSpace.natCard_collinear`,
  `PolarSpace.natCard_residuePoint`.
- `PolarSpace.natCard_singularSubspace_le_rank`, `PolarSpace.natCard_mem_singularSubspace`,
  `PolarSpace.natCard_singularSubspace_le_rank_ge`.
- `PolarSpace.natCard_le_and_isMax`, `PolarSpace.natCard_singularSubspace_covBy_count`,
  `PolarSpace.natCard_singularSubspace_rank`,
  `PolarSpace.natCard_disjoint_subspaces_in_singular`,
  `PolarSpace.natCard_subspaces_inter_eq_in_singular`,
  `PolarSpace.natCard_isMax_containing_supOfIsPerp`.

## References

* Antonio Pasini, *Computations regarding certain graphs associated to finite polar spaces*,
  arXiv:2105.12616 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PolarSpace

open Configuration

section ArithmeticCount

/-- Pure arithmetic formula for the number of rank-`r` singular subspaces in a finite polar space
of rank `n` and order `(s, ..., s, t)`:
$\bigl(\prod_{u=0}^{r-1} (s^{n-1-u} t + 1)\bigr) \binom{n}{r}_s$. -/
@[expose] def polarSubspaceCount (n s t r : ℕ) : ℕ :=
  (∏ u ∈ Finset.range r, (s ^ (n - 1 - u) * t + 1)) * qBinom s n r

/-- Definitional unfolding of `PolarSpace.polarSubspaceCount`. -/
theorem polarSubspaceCount_def (n s t r : ℕ) :
    polarSubspaceCount n s t r =
      (∏ u ∈ Finset.range r, (s ^ (n - 1 - u) * t + 1)) * qBinom s n r :=
  rfl

/-- At rank `r = 0`, `polarSubspaceCount n s t 0 = 1`. -/
@[simp, grind =] theorem polarSubspaceCount_zero (n s t : ℕ) :
    polarSubspaceCount n s t 0 = 1 := by
  simp [polarSubspaceCount]

/-- At rank `r = 1`, `polarSubspaceCount n s t 1 = (s ^ (n - 1) * t + 1) * qBinom s n 1`. -/
theorem polarSubspaceCount_one (n s t : ℕ) :
    polarSubspaceCount n s t 1 = (s ^ (n - 1) * t + 1) * qBinom s n 1 := by
  simp [polarSubspaceCount]

/-- Step identity relating `polarSubspaceCount n s t (r + 1)` and `polarSubspaceCount n s t r`. -/
theorem polarSubspaceCount_step {n s t r : ℕ} (hs : 2 ≤ s) (_hr : r < n) :
    polarSubspaceCount n s t (r + 1) * qBinom s (r + 1) 1 =
      polarSubspaceCount n s t r * ((s ^ (n - 1 - r) * t + 1) * qBinom s (n - r) 1) := by
  have hq : qBinom s n (r + 1) * qBinom s (r + 1) 1 = qBinom s n r * qBinom s (n - r) 1 :=
    Nat.mul_right_cancel (by omega : 0 < s - 1) (by
      calc
        qBinom s n (r + 1) * qBinom s (r + 1) 1 * (s - 1)
            = qBinom s n (r + 1) * (s ^ (r + 1) - 1) := by
              rw [mul_assoc, qBinom_one_right_mul_sub_one]
        _ = qBinom s n r * qBinom s (n - r) 1 * (s - 1) := by
              rw [qBinom_mul_pow_sub_one, ← qBinom_one_right_mul_sub_one, mul_assoc])
  rw [polarSubspaceCount_def, polarSubspaceCount_def, Finset.prod_range_succ, mul_assoc, hq]; ring

private lemma qBinom_mul_prod_sub_one (s n r : ℕ) :
    qBinom s n r * (∏ u ∈ Finset.range r, (s ^ (u + 1) - 1)) =
      ∏ u ∈ Finset.range r, (s ^ (n - u) - 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, ← ih]
    calc
      qBinom s n (r + 1) * ((∏ u ∈ Finset.range r, (s ^ (u + 1) - 1)) * (s ^ (r + 1) - 1))
          = qBinom s n (r + 1) * (s ^ (r + 1) - 1) * ∏ u ∈ Finset.range r, (s ^ (u + 1) - 1) := by
            ring
      _ = qBinom s n r * (∏ u ∈ Finset.range r, (s ^ (u + 1) - 1)) * (s ^ (n - r) - 1) := by
          rw [qBinom_mul_pow_sub_one]; ring

/-- Product identity clearing the denominator of `polarSubspaceCount n s t r`. -/
theorem polarSubspaceCount_mul_prod_eq {n s t r : ℕ} (hs : 2 ≤ s) (hr : r ≤ n) :
    polarSubspaceCount n s t r * (∏ u ∈ Finset.range r, (s ^ (u + 1) - 1)) =
      (∏ u ∈ Finset.range r, (s ^ (n - 1 - u) * t + 1)) *
        (∏ u ∈ Finset.range r, (s ^ (n - u) - 1)) := by
  have _ := hs; have _ := hr
  rw [polarSubspaceCount_def, mul_assoc, qBinom_mul_prod_sub_one]

/-- Quotient formula for `polarSubspaceCount n s t r`. -/
theorem polarSubspaceCount_eq_div {n s t r : ℕ} (hs : 2 ≤ s) (hr : r ≤ n) :
    polarSubspaceCount n s t r =
      ((∏ u ∈ Finset.range r, (s ^ (n - 1 - u) * t + 1)) *
          (∏ u ∈ Finset.range r, (s ^ (n - u) - 1))) /
        ∏ u ∈ Finset.range r, (s ^ (u + 1) - 1) := by
  have hpos : 0 < ∏ u ∈ Finset.range r, (s ^ (u + 1) - 1) := Finset.prod_pos fun u _ ↦ by
    have : 1 < s ^ (u + 1) := one_lt_pow₀ (by omega) (by omega); omega
  rw [← polarSubspaceCount_mul_prod_eq (t := t) hs hr, Nat.mul_div_cancel _ hpos]

/-- `polarSubspaceCount n s t r` is strictly positive whenever `2 ≤ s` and `r ≤ n`. -/
theorem polarSubspaceCount_pos {n s t r : ℕ} (hs : 2 ≤ s) (hr : r ≤ n) :
    0 < polarSubspaceCount n s t r := by
  have _ := hs
  rw [polarSubspaceCount_def]
  exact Nat.mul_pos (Finset.prod_pos fun _ _ ↦ Nat.succ_pos _) (Nat.qBinom_pos s hr)

end ArithmeticCount

section PointAndResidueCounting

open SingularSubspace

private lemma natCard_option (α : Type*) [Finite α] :
    Nat.card (Option α) = Nat.card α + 1 := by
  rw [Nat.card_congr (Equiv.optionEquivSumPUnit α), Nat.card_sum (α := α) (β := Unit),
    Nat.card_unique (α := Unit)]

private lemma natCard_sigma_const {α : Type*} {β : α → Type*} [Finite α] [∀ a, Finite (β a)]
    {d : ℕ} (h : ∀ a, Nat.card (β a) = d) :
    Nat.card (Sigma β) = d * Nat.card α := by
  have := Fintype.ofFinite α
  rw [Nat.card_sigma, Finset.sum_congr rfl (fun a _ ↦ h a), Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_comm, Nat.card_eq_fintype_card]

private lemma finite_on_line {P L : Type*} [Membership P L] {n s t : ℕ}
    [hFPS : IsFinitePolarSpace P L n s t] (l : L) : Finite {p : P // p ∈ l} :=
  Nat.finite_of_card_ne_zero (by rw [hFPS.line_card l]; exact Nat.succ_ne_zero s)

private def subtypeNeEquivOption {α : Type*} (P : α → Prop) (a : α) (ha : P a)
    [DecidablePred (· = a)] : Option {x : α // P x ∧ x ≠ a} ≃ {x : α // P x} where
  toFun | none => ⟨a, ha⟩ | some x => ⟨x.val, x.property.1⟩
  invFun x := if hx : x.val = a then none else some ⟨x.val, x.property, hx⟩
  left_inv | none => by simp | some x => by simp [x.property.2]
  right_inv x := by by_cases hx : x.val = a <;> simp [hx, Subtype.ext_iff]

private lemma natCard_subtype_erase {α : Type*} (P : α → Prop) (a : α) (ha : P a)
    [Finite {x : α // P x}] {k : ℕ} (hk : Nat.card {x : α // P x} = k + 1) :
    Finite {x : α // P x ∧ x ≠ a} ∧ Nat.card {x : α // P x ∧ x ≠ a} = k := by
  classical
  have hfin : Finite {x : α // P x ∧ x ≠ a} :=
    Finite.of_injective
      (fun x : {x : α // P x ∧ x ≠ a} ↦ (⟨x.val, x.property.1⟩ : {x : α // P x}))
      (fun _ _ h ↦ Subtype.ext (congrArg (fun z : {x : α // P x} ↦ z.val) h))
  have hcard := Nat.card_congr (subtypeNeEquivOption P a ha)
  rw [natCard_option, hk] at hcard; exact ⟨hfin, by omega⟩

private lemma natCard_on_line_ne {P L : Type*} [Membership P L] {n s t : ℕ}
    [hFPS : IsFinitePolarSpace P L n s t] {p : P} {l : L} (hpl : p ∈ l) :
    Finite {q : P // q ∈ l ∧ q ≠ p} ∧ Nat.card {q : P // q ∈ l ∧ q ≠ p} = s :=
  have := finite_on_line (P := P) l
  natCard_subtype_erase (· ∈ l) p hpl (hFPS.line_card l)

private noncomputable def lineOfRankTwo {P L : Type*} [Membership P L] {n : ℕ}
    [IsProjectivePolarSpace P L n] (X : SingularSubspace P L) (hX : X.rank = 2) : L :=
  (eq_lineSubspace_of_rank_two hX).choose

private lemma lineSubspace_lineOfRankTwo {P L : Type*} [Membership P L] {n : ℕ}
    [IsProjectivePolarSpace P L n] (X : SingularSubspace P L) (hX : X.rank = 2) :
    lineSubspace L (lineOfRankTwo X hX) = X :=
  (eq_lineSubspace_of_rank_two hX).choose_spec.symm

private noncomputable def residuePointEquivLineThrough {P L : Type*} [Membership P L] {n : ℕ}
    [IsProjectivePolarSpace P L n] (p : P) :
    {l : L // p ∈ l} ≃ ResiduePoint (pointSubspace L p) where
  toFun l := ⟨lineSubspace L l.val, covBy_iff_le_and_rank_succ.mpr
    ⟨pointSubspace_le_iff.mpr l.property, by rw [rank_pointSubspace, rank_lineSubspace]⟩⟩
  invFun X := ⟨lineOfRankTwo X.val (X.rank_val.trans (by rw [rank_pointSubspace])),
    (mem_lineSubspace_iff (L := L)).mp (by rw [lineSubspace_lineOfRankTwo]; exact X.le (by simp))⟩
  left_inv l := Subtype.ext (lineSubspace_injective
    (lineSubspace_lineOfRankTwo (lineSubspace L l.val) (rank_lineSubspace l.val)))
  right_inv X := ResiduePoint.ext
    (lineSubspace_lineOfRankTwo X.val (X.rank_val.trans (by rw [rank_pointSubspace])))

private lemma collinear_decomp {P L : Type*} [Membership P L] {n s t : ℕ}
    [hFPS : IsFinitePolarSpace P L n s t] (p : P) [Finite {l : L // p ∈ l}] :
    Finite {q : P // Collinear L p q} ∧
      Nat.card {q : P // Collinear L p q} = 1 + s * Nat.card {l : L // p ∈ l} := by
  classical
  let eOpt := subtypeNeEquivOption (Collinear L p) p (IsPolarSpace.collinear_refl p)
  let proj : {q : P // Collinear L p q ∧ q ≠ p} → {l : L // p ∈ l} := fun q ↦
    ⟨IsPolarSpace.lineThrough (Ne.symm q.property.2) q.property.1,
      IsPolarSpace.mem_left_lineThrough _ _⟩
  let fiberEquiv (l : {l : L // p ∈ l}) :
      {q : {q : P // Collinear L p q ∧ q ≠ p} // proj q = l} ≃ {q : P // q ∈ l.val ∧ q ≠ p} :=
    { toFun := fun q ↦ ⟨q.val.val, by
        rw [← congrArg (fun z : {l : L // p ∈ l} ↦ z.val) q.property]
        exact IsPolarSpace.mem_right_lineThrough (Ne.symm q.val.property.2) q.val.property.1,
        q.val.property.2⟩
      invFun := fun q ↦ ⟨⟨q.val, ⟨l.val, l.property, q.property.1⟩, q.property.2⟩, Subtype.ext
        (IsPolarSpace.lineThrough_unique (Ne.symm q.property.2)
          ⟨l.val, l.property, q.property.1⟩ l.property q.property.1).symm⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let eSig := (Equiv.sigmaCongrRight fiberEquiv).symm.trans (Equiv.sigmaFiberEquiv proj)
  have hfin_fib : ∀ l : {l : L // p ∈ l}, Finite {q : P // q ∈ l.val ∧ q ≠ p} :=
    fun l ↦ (natCard_on_line_ne l.property).1
  have hfin_ne : Finite {q : P // Collinear L p q ∧ q ≠ p} := Finite.of_equiv _ eSig
  refine ⟨Finite.of_equiv _ eOpt, ?_⟩
  rw [← Nat.card_congr eOpt, natCard_option, ← Nat.card_congr eSig,
    natCard_sigma_const (fun l ↦ (natCard_on_line_ne l.property).2)]; ring

private noncomputable def notCollinearDecomp {P L : Type*} [Membership P L] {n s t : ℕ}
    [hFPS : IsFinitePolarSpace P L n s t] {p : P} {l : L} (hpl : p ∈ l) :
    {q : P // ¬ Collinear L p q} ≃
      Σ r : {r : P // r ∈ l ∧ r ≠ p}, {q : P // ¬ Collinear L p q ∧ Collinear L r.val q} := by
  let hex (q : {q : P // ¬ Collinear L p q}) :=
    (hFPS.collinear_or_existsUnique q.val l).resolve_left fun hall ↦ q.property (hall p hpl).symm
  let projR : {q : P // ¬ Collinear L p q} → {r : P // r ∈ l ∧ r ≠ p} := fun q ↦
    ⟨(hex q).choose, (hex q).choose_spec.1.1, fun h ↦ by
      have hc : Collinear L (hex q).choose q.val := (hex q).choose_spec.1.2.symm
      rw [h] at hc; exact q.property hc⟩
  let fiberEquiv (r : {r : P // r ∈ l ∧ r ≠ p}) :
      {q : {q : P // ¬ Collinear L p q} // projR q = r} ≃
        {q : P // ¬ Collinear L p q ∧ Collinear L r.val q} :=
    { toFun := fun q ↦ ⟨q.val.val, q.val.property,
        (congrArg Subtype.val q.property : (hex q.val).choose = r.val) ▸
          (hex q.val).choose_spec.1.2.symm⟩
      invFun := fun q ↦ ⟨⟨q.val, q.property.1⟩, Subtype.ext
        ((hex ⟨q.val, q.property.1⟩).choose_spec.2 r.val
          ⟨r.property.1, q.property.2.symm⟩).symm⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  exact (Equiv.sigmaFiberEquiv projR).symm.trans (Equiv.sigmaCongrRight fiberEquiv)

private lemma base_n_eq_two {P L : Type*} [Membership P L] {s t : ℕ}
    [hFPS : IsFinitePolarSpace P L 2 s t] (p : P) :
    (Finite {q : P // Collinear L p q} ∧
        Nat.card {q : P // Collinear L p q} = 1 + s * (t + 1)) ∧
      (Finite {q : P // ¬ Collinear L p q} ∧
        Nat.card {q : P // ¬ Collinear L p q} = s ^ 2 * t) := by
  classical
  have linesThrough_card : ∀ x : P,
      Finite {l : L // x ∈ l} ∧ Nat.card {l : L // x ∈ l} = t + 1 := fun x ↦ by
    let e : {l : L // x ∈ l} ≃ {M : SingularSubspace P L // pointSubspace L x ≤ M ∧ IsMax M} :=
      { toFun := fun l ↦ ⟨lineSubspace L l.val, pointSubspace_le_iff.mpr l.property,
          isMax_iff_rank_eq.mpr (rank_lineSubspace l.val)⟩
        invFun := fun M ↦ ⟨lineOfRankTwo M.val (isMax_iff_rank_eq.mp M.property.2),
          (mem_lineSubspace_iff (L := L)).mp
            (by rw [lineSubspace_lineOfRankTwo]; exact M.property.1 (by simp))⟩
        left_inv := fun l ↦ Subtype.ext (lineSubspace_injective
          (lineSubspace_lineOfRankTwo (lineSubspace L l.val) (rank_lineSubspace l.val)))
        right_inv := fun M ↦ Subtype.ext
          (lineSubspace_lineOfRankTwo M.val (isMax_iff_rank_eq.mp M.property.2)) }
    have hcard : Nat.card {l : L // x ∈ l} = t + 1 := by
      rw [Nat.card_congr e]; exact hFPS.submax_max_card (pointSubspace L x) (by simp)
    exact ⟨Nat.finite_of_card_ne_zero (by rw [hcard]; exact Nat.succ_ne_zero t), hcard⟩
  have := (linesThrough_card p).1
  have hcol := collinear_decomp (P := P) (L := L) p
  obtain ⟨l, hpl⟩ := hFPS.one_le_linesThrough p
  have := (natCard_on_line_ne hpl).1
  have hfib : ∀ r : {r : P // r ∈ l ∧ r ≠ p},
      Finite {q : P // ¬ Collinear L p q ∧ Collinear L r.val q} ∧
        Nat.card {q : P // ¬ Collinear L p q ∧ Collinear L r.val q} = s * t := by
    rintro ⟨r, hrl, hrp⟩
    have := (linesThrough_card r).1
    obtain ⟨hfin_m, hcard_m⟩ :=
      natCard_subtype_erase (fun m : L ↦ r ∈ m) l hrl (linesThrough_card r).2
    let projM : {q : P // ¬ Collinear L p q ∧ Collinear L r q} → {m : L // r ∈ m ∧ m ≠ l} :=
      fun q ↦
        have hqr : q.val ≠ r := fun h ↦ q.property.1 (h.symm ▸ ⟨l, hpl, hrl⟩)
        ⟨IsPolarSpace.lineThrough hqr.symm q.property.2, IsPolarSpace.mem_left_lineThrough _ _,
          fun h ↦ q.property.1 ⟨l, hpl, h ▸ IsPolarSpace.mem_right_lineThrough _ _⟩⟩
    let fibM (m : {m : L // r ∈ m ∧ m ≠ l}) :
        {q : {q : P // ¬ Collinear L p q ∧ Collinear L r q} // projM q = m} ≃
          {q : P // q ∈ m.val ∧ q ≠ r} :=
      { toFun := fun q ↦
          have hqr : q.val.val ≠ r := fun h ↦ q.val.property.1 (h.symm ▸ ⟨l, hpl, hrl⟩)
          ⟨q.val.val, (congrArg (fun z : {m : L // r ∈ m ∧ m ≠ l} ↦ z.val) q.property) ▸
            IsPolarSpace.mem_right_lineThrough (Ne.symm hqr) q.val.property.2, hqr⟩
        invFun := fun q ↦
          have hnp : ¬ Collinear L p q.val := fun hpq ↦ by
            have hp_all :=
              IsPolarSpace.mem_of_collinear_two q.property.2.symm m.property.1 q.property.1
                ⟨l, hpl, hrl⟩ hpq
            have hpm : p ∈ m.val :=
              (setPerp_max_eq (isMax_iff_rank_eq.mpr (rank_lineSubspace m.val))).subset
                fun w hw ↦ (hp_all w hw).symm
            exact m.property.2 (PartialLinear.eq_of_ne_point hrp m.property.1 hpm hrl hpl)
          ⟨⟨q.val, hnp, m.val, m.property.1, q.property.1⟩, Subtype.ext
            (IsPolarSpace.lineThrough_unique (Ne.symm q.property.2)
              ⟨m.val, m.property.1, q.property.1⟩ m.property.1 q.property.1).symm⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    let eFib := (Equiv.sigmaCongrRight fibM).symm.trans (Equiv.sigmaFiberEquiv projM)
    have : ∀ m : {m : L // r ∈ m ∧ m ≠ l}, Finite {q : P // q ∈ m.val ∧ q ≠ r} :=
      fun m ↦ (natCard_on_line_ne m.property.1).1
    refine ⟨Finite.of_equiv _ eFib, ?_⟩
    rw [← Nat.card_congr eFib, natCard_sigma_const (fun m ↦ (natCard_on_line_ne m.property.1).2),
      hcard_m]
  have : ∀ r : {r : P // r ∈ l ∧ r ≠ p},
      Finite {q : P // ¬ Collinear L p q ∧ Collinear L r.val q} := fun r ↦ (hfib r).1
  refine ⟨⟨hcol.1, by rw [hcol.2, (linesThrough_card p).2]⟩,
    Finite.of_equiv _ (notCollinearDecomp hpl).symm, ?_⟩
  rw [Nat.card_congr (notCollinearDecomp hpl), natCard_sigma_const (fun r ↦ (hfib r).2),
    (natCard_on_line_ne hpl).2]; ring

private lemma step_succ.{u, v} {P : Type u} {L : Type v} [Membership P L] {m s t : ℕ}
    (hm : 2 ≤ m) [hFPS : IsFinitePolarSpace P L (m + 1) s t]
    (ih : ∀ {P' L' : Type u} [Membership P' L'] [IsFinitePolarSpace P' L' m s t],
      (Finite P' ∧ Nat.card P' = (s ^ (m - 1) * t + 1) * qBinom s m 1) ∧
        ∀ p' : P', Finite {q' : P' // ¬ Collinear L' p' q'} ∧
          Nat.card {q' : P' // ¬ Collinear L' p' q'} = s ^ (2 * m - 2) * t)
    (p : P) :
    (Finite {q : P // Collinear L p q} ∧
        Nat.card {q : P // Collinear L p q} = 1 + s * ((s ^ (m - 1) * t + 1) * qBinom s m 1)) ∧
      (Finite {q : P // ¬ Collinear L p q} ∧
        Nat.card {q : P // ¬ Collinear L p q} = s ^ (2 * m) * t) := by
  let K := pointSubspace L p
  have hKn : K.rank + 2 ≤ m + 1 := by rw [rank_pointSubspace]; omega
  have := isPolarSpace_residue K hKn; have hFPS_K := isFinitePolarSpace_residue K hKn
  rw [show m + 1 - K.rank = m by rw [rank_pointSubspace]; omega] at hFPS_K
  obtain ⟨⟨_, hcard_res⟩, _⟩ := ih (P' := ResiduePoint K) (L' := ResidueLine K)
  have : Finite {l : L // p ∈ l} := Finite.of_equiv _ (residuePointEquivLineThrough p).symm
  have hcol := collinear_decomp (P := P) (L := L) p
  have hcol_res : Finite {q : P // Collinear L p q} ∧
      Nat.card {q : P // Collinear L p q} = 1 + s * ((s ^ (m - 1) * t + 1) * qBinom s m 1) :=
    ⟨hcol.1, by rw [hcol.2, Nat.card_congr (residuePointEquivLineThrough p), hcard_res]⟩
  obtain ⟨l, hpl⟩ := hFPS.one_le_linesThrough p
  have := (natCard_on_line_ne hpl).1
  have hfib : ∀ r : {r : P // r ∈ l ∧ r ≠ p},
      Finite {q : P // ¬ Collinear L p q ∧ Collinear L r.val q} ∧
        Nat.card {q : P // ¬ Collinear L p q ∧ Collinear L r.val q} =
          s * (s ^ (2 * m - 2) * t) := by
    rintro ⟨r, hrl, hrp⟩
    let Kr := pointSubspace L r
    have hKrn : Kr.rank + 2 ≤ m + 1 := by rw [rank_pointSubspace]; omega
    have := isPolarSpace_residue Kr hKrn; have hFPS_Kr := isFinitePolarSpace_residue Kr hKrn
    rw [show m + 1 - Kr.rank = m by rw [rank_pointSubspace]; omega] at hFPS_Kr
    let Lpt : ResiduePoint Kr := residuePointEquivLineThrough r ⟨l, hrl⟩
    obtain ⟨_, hnon_Kr⟩ := ih (P' := ResiduePoint Kr) (L' := ResidueLine Kr)
    obtain ⟨hfin_Kr, hcard_Kr⟩ := hnon_Kr Lpt
    let projQ : {q : P // ¬ Collinear L p q ∧ Collinear L r q} →
        {Q : ResiduePoint Kr // ¬ Collinear (ResidueLine Kr) Lpt Q} := fun q ↦
      have hqr : q.val ≠ r := fun h ↦ q.property.1 (h.symm ▸ ⟨l, hpl, hrl⟩)
      ⟨residuePointEquivLineThrough r
        ⟨IsPolarSpace.lineThrough hqr.symm q.property.2, IsPolarSpace.mem_left_lineThrough _ _⟩, by
        rintro ⟨Z, hLZ, hQZ⟩
        exact q.property.1 (Z.val.collinear (hLZ ((mem_lineSubspace_iff (L := L)).mpr hpl))
          (hQZ ((mem_lineSubspace_iff (L := L)).mpr
            (IsPolarSpace.mem_right_lineThrough (Ne.symm hqr) q.property.2))))⟩
    let fibQ (Q : {Q : ResiduePoint Kr // ¬ Collinear (ResidueLine Kr) Lpt Q}) :
        {q : {q : P // ¬ Collinear L p q ∧ Collinear L r q} // projQ q = Q} ≃
          {q : P // q ∈ Q.val.val ∧ q ≠ r} :=
      { toFun := fun q ↦
          have hqr : q.val.val ≠ r := fun h ↦ q.val.property.1 (h.symm ▸ ⟨l, hpl, hrl⟩)
          ⟨q.val.val, by
            rw [← congrArg (fun X : {Q : ResiduePoint Kr // ¬ Collinear (ResidueLine Kr) Lpt Q} ↦
              X.val.val) q.property]
            exact (mem_lineSubspace_iff (L := L)).mpr
              (IsPolarSpace.mem_right_lineThrough (Ne.symm hqr) q.val.property.2), hqr⟩
        invFun := fun q ↦
          have hQrk : Q.val.val.rank = 2 := by rw [Q.val.rank_val, rank_pointSubspace]
          let mq := lineOfRankTwo Q.val.val hQrk
          have hmq_eq : lineSubspace L mq = Q.val.val := lineSubspace_lineOfRankTwo Q.val.val hQrk
          have hrmq : r ∈ mq := (mem_lineSubspace_iff (L := L)).mp
            (by rw [hmq_eq]; exact Q.val.le (mem_pointSubspace_iff.mpr rfl))
          have hqmq : q.val ∈ mq := (mem_lineSubspace_iff (L := L)).mp (hmq_eq.symm ▸ q.property.1)
          have hnp : ¬ Collinear L p q.val := fun hpq ↦ by
            have hp_all :=
              IsPolarSpace.mem_of_collinear_two q.property.2.symm hrmq hqmq ⟨l, hpl, hrl⟩ hpq
            have hLneQ : Lpt ≠ Q.val := fun heq ↦ Q.property (heq ▸ IsPolarSpace.collinear_refl Lpt)
            have hLQ_perp : Lpt.val.IsPerp Q.val.val := fun x hx y hy ↦
              (IsPolarSpace.mem_of_collinear_two hrp.symm hpl hrl
                (hp_all y ((mem_lineSubspace_iff (L := L)).mp (hmq_eq ▸ hy))).symm
                ⟨mq, (mem_lineSubspace_iff (L := L)).mp (hmq_eq ▸ hy), hrmq⟩ x
                ((mem_lineSubspace_iff (L := L)).mp hx)).symm
            have hinf : Lpt.val ⊓ Q.val.val = Kr := by
              by_contra hne
              exact Lpt.covBy.2 (lt_of_le_of_ne (le_inf Lpt.le Q.val.le) (Ne.symm hne))
                (lt_of_le_of_ne inf_le_left fun h ↦ hLneQ (ResiduePoint.ext
                  (eq_of_le_of_rank_eq (h ▸ inf_le_right)
                    (by rw [Lpt.rank_val, Q.val.rank_val]))))
            have hgr := rank_supOfIsPerp_add_rank_inf_eq hLQ_perp
            rw [hinf, Lpt.rank_val, Q.val.rank_val] at hgr
            exact Q.property ⟨⟨supOfIsPerp hLQ_perp, Lpt.le.trans (le_supOfIsPerp_left hLQ_perp),
              by omega⟩, le_supOfIsPerp_left hLQ_perp, le_supOfIsPerp_right hLQ_perp⟩
          ⟨⟨q.val, hnp, mq, hrmq, hqmq⟩, Subtype.ext (ResiduePoint.ext (by
            change lineSubspace L
              (IsPolarSpace.lineThrough (Ne.symm q.property.2) ⟨mq, hrmq, hqmq⟩) = Q.val.val
            rw [(IsPolarSpace.lineThrough_unique (Ne.symm q.property.2) ⟨mq, hrmq, hqmq⟩
              hrmq hqmq).symm, hmq_eq]))⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    let eFib := (Equiv.sigmaCongrRight fibQ).symm.trans (Equiv.sigmaFiberEquiv projQ)
    have hlineQ : ∀ Q : {Q : ResiduePoint Kr // ¬ Collinear (ResidueLine Kr) Lpt Q},
        Finite {q : P // q ∈ Q.val.val ∧ q ≠ r} ∧
          Nat.card {q : P // q ∈ Q.val.val ∧ q ≠ r} = s :=
      fun Q ↦ by
        obtain ⟨mq, hmq_eq⟩ :=
          eq_lineSubspace_of_rank_two (by rw [Q.val.rank_val, rank_pointSubspace])
        have hne := natCard_on_line_ne ((mem_lineSubspace_iff (L := L)).mp
          (by rw [← hmq_eq]; exact Q.val.le (mem_pointSubspace_iff.mpr rfl)))
        have := hne.1
        let he : {q : P // q ∈ Q.val.val ∧ q ≠ r} ≃ {q : P // q ∈ mq ∧ q ≠ r} :=
          Equiv.subtypeEquivRight fun _ ↦ by rw [hmq_eq, mem_lineSubspace_iff]
        exact ⟨Finite.of_equiv _ he.symm, by rw [Nat.card_congr he, hne.2]⟩
    have : ∀ Q : {Q : ResiduePoint Kr // ¬ Collinear (ResidueLine Kr) Lpt Q},
        Finite {q : P // q ∈ Q.val.val ∧ q ≠ r} := fun Q ↦ (hlineQ Q).1
    refine ⟨Finite.of_equiv _ eFib, ?_⟩
    rw [← Nat.card_congr eFib, natCard_sigma_const (fun Q ↦ (hlineQ Q).2), hcard_Kr]
  have : ∀ r : {r : P // r ∈ l ∧ r ≠ p},
      Finite {q : P // ¬ Collinear L p q ∧ Collinear L r.val q} := fun r ↦ (hfib r).1
  refine ⟨hcol_res, Finite.of_equiv _ (notCollinearDecomp hpl).symm, ?_⟩
  rw [Nat.card_congr (notCollinearDecomp hpl), natCard_sigma_const (fun r ↦ (hfib r).2),
    (natCard_on_line_ne hpl).2, show s ^ (2 * m) = s ^ (2 * m - 2) * s ^ 2 by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]]; ring

private lemma step_card_alg {m s t : ℕ} (hm : 2 ≤ m) :
    (1 + s * ((s ^ (m - 1) * t + 1) * qBinom s m 1)) + s ^ (2 * m) * t =
      (s ^ m * t + 1) * qBinom s (m + 1) 1 := by
  have hq1 : qBinom s (m + 1) 1 = s * qBinom s m 1 + 1 := by
    rw [qBinom_succ_succ, qBinom_zero_right, pow_one]
  have hq2 : qBinom s (m + 1) 1 = s ^ m + qBinom s m 1 := by
    rw [qBinom_succ_succ_dual, Nat.sub_zero, qBinom_zero_right, mul_one]
  rw [add_mul (s ^ m * t) 1 (qBinom s (m + 1) 1), one_mul]
  nth_rw 1 [hq2]; rw [hq1, add_mul, one_mul, mul_add]; simp only [← mul_assoc]
  rw [show s * s ^ (m - 1) = s ^ m by rw [← pow_succ', (by omega : m - 1 + 1 = m)],
    two_mul, pow_add]; ring

private lemma points_combine_two {P L : Type*} [Membership P L] {s t : ℕ} (p : P)
    (hcol : Finite {q : P // Collinear L p q} ∧
      Nat.card {q : P // Collinear L p q} = 1 + s * (t + 1))
    (hnon : Finite {q : P // ¬ Collinear L p q} ∧
      Nat.card {q : P // ¬ Collinear L p q} = s ^ 2 * t) :
    Finite P ∧ Nat.card P = (s ^ 1 * t + 1) * qBinom s 2 1 := by
  classical
  have := hcol.1; have := hnon.1
  have hq2 : qBinom s 2 1 = s + 1 := by
    rw [qBinom_succ_succ, qBinom_one_right]; simp [qBinom_zero_right]
  refine ⟨Finite.of_equiv _ (Equiv.sumCompl (Collinear L p)), ?_⟩
  rw [← Nat.card_congr (Equiv.sumCompl (Collinear L p)), Nat.card_sum, hcol.2, hnon.2, hq2]; ring

private lemma points_combine_card {P : Type*} (L : Type*) [Membership P L] {m s t : ℕ}
    (hm : 2 ≤ m) (p : P)
    (hcol : Finite {q : P // Collinear L p q} ∧
      Nat.card {q : P // Collinear L p q} = 1 + s * ((s ^ (m - 1) * t + 1) * qBinom s m 1))
    (hnon : Finite {q : P // ¬ Collinear L p q} ∧
      Nat.card {q : P // ¬ Collinear L p q} = s ^ (2 * m) * t) :
    Finite P ∧ Nat.card P = (s ^ m * t + 1) * qBinom s (m + 1) 1 := by
  classical
  have := hcol.1; have := hnon.1
  refine ⟨Finite.of_equiv _ (Equiv.sumCompl (Collinear L p)), ?_⟩
  rw [← Nat.card_congr (Equiv.sumCompl (Collinear L p)), Nat.card_sum, hcol.2, hnon.2,
    step_card_alg hm]

private lemma points_and_noncollinear_same_univ.{u} :
    ∀ (n s t : ℕ), 2 ≤ n →
      ∀ {P L : Type u} [Membership P L] [IsFinitePolarSpace P L n s t],
        (Finite P ∧ Nat.card P = (s ^ (n - 1) * t + 1) * qBinom s n 1) ∧
          ∀ p : P, Finite {q : P // ¬ Collinear L p q} ∧
            Nat.card {q : P // ¬ Collinear L p q} = s ^ (2 * n - 2) * t := by
  intro n s t hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro P L _ hFPS; obtain ⟨p⟩ := hFPS.nonempty_points
    obtain ⟨hcol, hnon⟩ := base_n_eq_two (P := P) (L := L) p
    exact ⟨points_combine_two p hcol hnon, fun q ↦ (base_n_eq_two (P := P) (L := L) q).2⟩
  | succ m hm ih =>
    intro P L _ hFPS; obtain ⟨p⟩ := hFPS.nonempty_points
    let hstep := fun x : P ↦ step_succ (P := P) (L := L) hm (fun {P' L' _ _} ↦ ih) x
    have hP := points_combine_card L hm p (hstep p).1 (hstep p).2
    exact ⟨⟨hP.1, by simpa using hP.2⟩, fun q ↦
      ⟨(hstep q).2.1, by rw [(hstep q).2.2, (by omega : 2 * (m + 1) - 2 = 2 * m)]⟩⟩

private lemma points_and_noncollinear {P L : Type*} [Membership P L] {n s t : ℕ}
    [hFPS : IsFinitePolarSpace P L n s t] :
    (Finite P ∧ Nat.card P = (s ^ (n - 1) * t + 1) * qBinom s n 1) ∧
      ∀ p : P, Finite {q : P // ¬ Collinear L p q} ∧
        Nat.card {q : P // ¬ Collinear L p q} = s ^ (2 * n - 2) * t := by
  have hn : 2 ≤ n := two_le_rank (P := P) (L := L)
  rcases Nat.eq_or_lt_of_le hn with h2 | hgt
  · subst h2; obtain ⟨p⟩ := hFPS.nonempty_points
    obtain ⟨hcol, hnon⟩ := base_n_eq_two (P := P) (L := L) p
    exact ⟨points_combine_two p hcol hnon, fun q ↦ (base_n_eq_two (P := P) (L := L) q).2⟩
  · obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    subst hm_eq
    have hm : 2 ≤ m := by omega
    obtain ⟨p⟩ := hFPS.nonempty_points
    let hstep := fun x : P ↦
      step_succ (P := P) (L := L) hm
        (fun {P' L' _ _} ↦ points_and_noncollinear_same_univ m s t hm) x
    have hP := points_combine_card L hm p (hstep p).1 (hstep p).2
    exact ⟨⟨hP.1, by simpa using hP.2⟩, fun q ↦
      ⟨(hstep q).2.1, by rw [(hstep q).2.2, (by omega : 2 * (m + 1) - 2 = 2 * m)]⟩⟩

section PublicPointAndResidue

variable {P L : Type*} [Membership P L] {n s t : ℕ} [hFPS : IsFinitePolarSpace P L n s t]

include hFPS in
/-- The point set of a finite polar space is finite. -/
theorem finite_points : Finite P :=
  (points_and_noncollinear (P := P) (L := L)).1.1

include hFPS in
/-- The line set of a finite polar space is finite. -/
theorem finite_lines : Finite L :=
  have := finite_points (P := P) (L := L)
  Finite.of_injective (fun l : L ↦ (lineSubspace L l : Set P))
    (SetLike.coe_injective.comp lineSubspace_injective)

include hFPS in
/-- The type of singular subspaces of a finite polar space is finite. -/
theorem finite_singularSubspace : Finite (SingularSubspace P L) :=
  have := finite_points (P := P) (L := L)
  Finite.of_injective (fun X : SingularSubspace P L ↦ (X : Set P)) SetLike.coe_injective

include hFPS in
/-- Number of points not collinear with a fixed point `p : P` in a finite polar space of rank `n`
and order `(s, ..., s, t)`: `s ^ (2 * n - 2) * t`. -/
theorem natCard_not_collinear (p : P) :
    Nat.card {q : P // ¬ Collinear L p q} = s ^ (2 * n - 2) * t :=
  ((points_and_noncollinear (P := P) (L := L)).2 p).2

include hFPS in
/-- Total number of points in a finite polar space of rank `n` and order `(s, ..., s, t)`:
`(s ^ (n - 1) * t + 1) * qBinom s n 1`. -/
theorem natCard_points :
    Nat.card P = (s ^ (n - 1) * t + 1) * qBinom s n 1 :=
  (points_and_noncollinear (P := P) (L := L)).1.2

include hFPS in
/-- Number of points collinear with a fixed point `p : P` in a finite polar space of rank `n` and
order `(s, ..., s, t)`: `1 + s * ((s ^ (n - 2) * t + 1) * qBinom s (n - 1) 1)`. -/
theorem natCard_collinear (p : P) :
    Nat.card {q : P // Collinear L p q} =
      1 + s * ((s ^ (n - 2) * t + 1) * qBinom s (n - 1) 1) := by
  classical
  have hn : 2 ≤ n := two_le_rank (P := P) (L := L)
  have := finite_points (P := P) (L := L)
  have hsum : Nat.card {q : P // Collinear L p q} + s ^ (2 * n - 2) * t =
      (s ^ (n - 1) * t + 1) * qBinom s n 1 := by
    rw [← natCard_not_collinear (P := P) (L := L) p, ← Nat.card_sum,
      Nat.card_congr (Equiv.sumCompl (Collinear L p)), natCard_points (P := P) (L := L)]
  rcases Nat.eq_or_lt_of_le hn with h2 | hgt
  · subst h2
    have hq2 : qBinom s 2 1 = s + 1 := by
      rw [qBinom_succ_succ, qBinom_one_right]; simp [qBinom_zero_right]
    rw [hq2, (by rfl : 2 * 2 - 2 = 2)] at hsum
    simp only [Nat.reduceSub, pow_zero, one_mul, pow_one, mul_one, qBinom_self] at hsum ⊢
    have : (1 + s * (t + 1)) + s ^ 2 * t = (s * t + 1) * (s + 1) := by ring
    omega
  · obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    subst hm_eq
    have halg := step_card_alg (s := s) (t := t) (by omega : 2 ≤ m)
    rw [(by omega : m.succ - 1 = m), (by omega : 2 * m.succ - 2 = 2 * m),
      Nat.succ_eq_add_one] at hsum
    rw [(by omega : m.succ - 2 = m - 1), (by omega : m.succ - 1 = m)]; omega

include hFPS in
/-- Number of points in the residue $\mathrm{Res}(K)$ (`K.rank + 2 ≤ n`):
`(s ^ (n - K.rank - 1) * t + 1) * qBinom s (n - K.rank) 1`. -/
theorem natCard_residuePoint {K : SingularSubspace P L} (hKn : K.rank + 2 ≤ n) :
    Nat.card (ResiduePoint K) =
      (s ^ (n - K.rank - 1) * t + 1) * qBinom s (n - K.rank) 1 :=
  have := isPolarSpace_residue K hKn; have := isFinitePolarSpace_residue K hKn
  natCard_points (P := ResiduePoint K) (L := ResidueLine K)

end PublicPointAndResidue

end PointAndResidueCounting

section SingularSubspaceCounting

open SingularSubspace

private lemma natCard_double_count {A B : Type*} [Finite A] [Finite B] (R : A → B → Prop)
    {dA dB : ℕ} (hA : ∀ a : A, Nat.card {b : B // R a b} = dA)
    (hB : ∀ b : B, Nat.card {a : A // R a b} = dB) :
    Nat.card A * dA = Nat.card B * dB := by
  let eA : (Σ a : A, {b : B // R a b}) ≃ {p : A × B // R p.1 p.2} :=
    { toFun := fun ⟨a, b⟩ ↦ ⟨(a, b.val), b.property⟩, invFun := fun ⟨⟨a, b⟩, h⟩ ↦ ⟨a, ⟨b, h⟩⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let eB : (Σ b : B, {a : A // R a b}) ≃ {p : A × B // R p.1 p.2} :=
    { toFun := fun ⟨b, a⟩ ↦ ⟨(a.val, b), a.property⟩, invFun := fun ⟨⟨a, b⟩, h⟩ ↦ ⟨b, ⟨a, h⟩⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hL : Nat.card {p : A × B // R p.1 p.2} = dA * Nat.card A := by
    rw [← Nat.card_congr eA, natCard_sigma_const hA]
  have hR : Nat.card {p : A × B // R p.1 p.2} = dB * Nat.card B := by
    rw [← Nat.card_congr eB, natCard_sigma_const hB]
  nlinarith

private lemma natCard_mem_singularSubspace_aux {P L : Type*} [Membership P L] {n s t : ℕ}
    [hFPS : IsFinitePolarSpace P L n s t] :
    ∀ (r : ℕ) (M : SingularSubspace P L), M.rank = r → Nat.card M = qBinom s r 1 := by
  intro r
  induction r with
  | zero =>
    intro M hMr
    have hbot : M = ⊥ :=
      (eq_of_le_of_rank_eq bot_le (by rw [SingularSubspace.rank_bot, hMr])).symm
    subst hbot
    have : IsEmpty (⊥ : SingularSubspace P L) := ⟨fun x ↦ mem_bot.mp x.property⟩
    simp
  | succ m ih =>
    intro M hMr
    classical
    obtain ⟨-, H, -, hHM⟩ := exists_covBy_of_lt
      (bot_lt_iff_ne_bot.mpr (rank_pos_iff_ne_bot.mp (by omega : 0 < M.rank)))
    have hHr : H.rank = m := by have := rank_succ_of_covBy hHM; omega
    obtain ⟨p, hpM, hpH⟩ : ∃ p ∈ M, p ∉ H := by
      by_contra hnone; push Not at hnone; exact hHM.lt.not_ge hnone
    have := finite_points (P := P) (L := L)
    have hline_meet : ∀ {x : P} (hxM : x ∈ M) (hxp : x ≠ p),
        ∃! q : P, q ∈ H ∧ q ∈ IsPolarSpace.lineThrough (Ne.symm hxp) (M.collinear hpM hxM) := by
      intro x hxM hxp
      let l := IsPolarSpace.lineThrough (Ne.symm hxp) (M.collinear hpM hxM)
      have hpl : p ∈ l := IsPolarSpace.mem_left_lineThrough _ _
      have hlM : lineSubspace L l ≤ M :=
        fun w hw ↦ M.mem_of_line hxp.symm hpM hxM hpl (IsPolarSpace.mem_right_lineThrough _ _) hw
      have hperp : H.IsPerp (lineSubspace L l) := M.self_isPerp.mono hHM.le hlM
      have hH_lt : H < supOfIsPerp hperp := lt_of_le_of_ne (le_supOfIsPerp_left hperp) fun heq ↦
        hpH (heq ▸ le_supOfIsPerp_right hperp hpl)
      have hsup_eq : supOfIsPerp hperp = M := by
        by_contra hne; exact hHM.2 hH_lt (lt_of_le_of_ne (supOfIsPerp_le hperp hHM.le hlM) hne)
      have hgr := rank_supOfIsPerp_add_rank_inf_eq hperp
      rw [hsup_eq, hMr, hHr, rank_lineSubspace] at hgr
      obtain ⟨q, hq_eq⟩ := eq_pointSubspace_of_rank_one (by omega : (H ⊓ lineSubspace L l).rank = 1)
      have hq_mem : q ∈ H ⊓ lineSubspace L l := hq_eq ▸ (mem_pointSubspace_iff (L := L)).mpr rfl
      exact ⟨q, hq_mem, fun q' hq' ↦ (mem_pointSubspace_iff (L := L)).mp (hq_eq ▸ hq')⟩
    let projH : {x : P // x ∈ M ∧ x ≠ p} → H := fun x ↦
      ⟨(hline_meet x.property.1 x.property.2).choose,
        (hline_meet x.property.1 x.property.2).choose_spec.1.1⟩
    let lineTo (q : H) : L :=
      IsPolarSpace.lineThrough (fun h : p = q.val ↦ hpH (h ▸ q.property))
        (M.collinear hpM (hHM.le q.property))
    let fibH (q : H) : {x : {x : P // x ∈ M ∧ x ≠ p} // projH x = q} ≃
        {x : P // x ∈ lineTo q ∧ x ≠ p} :=
      { toFun := fun x ↦
          have hql : q.val ∈
              IsPolarSpace.lineThrough (Ne.symm x.val.property.2)
                (M.collinear hpM x.val.property.1) :=
            (congrArg Subtype.val x.property) ▸
              (hline_meet x.val.property.1 x.val.property.2).choose_spec.1.2
          have hl_eq :
              IsPolarSpace.lineThrough (Ne.symm x.val.property.2)
                (M.collinear hpM x.val.property.1) = lineTo q :=
            IsPolarSpace.lineThrough_unique (fun h : p = q.val ↦ hpH (h ▸ q.property))
              (M.collinear hpM (hHM.le q.property)) (IsPolarSpace.mem_left_lineThrough _ _) hql
          ⟨x.val.val, hl_eq ▸ IsPolarSpace.mem_right_lineThrough _ _, x.val.property.2⟩
        invFun := fun x ↦
          have hqp : p ≠ q.val := fun h ↦ hpH (h ▸ q.property)
          have hxM : x.val ∈ M := M.mem_of_line hqp hpM (hHM.le q.property)
            (IsPolarSpace.mem_left_lineThrough _ _) (IsPolarSpace.mem_right_lineThrough _ _)
            x.property.1
          have hl_eq : IsPolarSpace.lineThrough (Ne.symm x.property.2) (M.collinear hpM hxM) =
              lineTo q :=
            (IsPolarSpace.lineThrough_unique (Ne.symm x.property.2) (M.collinear hpM hxM)
              (IsPolarSpace.mem_left_lineThrough _ _) x.property.1).symm
          ⟨⟨x.val, hxM, x.property.2⟩,
            Subtype.ext ((hline_meet hxM x.property.2).choose_spec.2 q.val
              ⟨q.property, hl_eq.symm ▸ IsPolarSpace.mem_right_lineThrough _ _⟩).symm⟩
        left_inv := fun _ ↦ by ext; rfl
        right_inv := fun _ ↦ by ext; rfl }
    let eSig := (Equiv.sigmaCongrRight fibH).symm.trans (Equiv.sigmaFiberEquiv projH)
    have hfin_q : ∀ q : H, Finite {x : P // x ∈ lineTo q ∧ x ≠ p} := fun q ↦
      (natCard_on_line_ne (IsPolarSpace.mem_left_lineThrough _ _)).1
    rw [← Nat.card_congr (subtypeNeEquivOption (· ∈ M) p hpM), natCard_option,
      ← Nat.card_congr eSig, natCard_sigma_const (fun q ↦
        (natCard_on_line_ne (IsPolarSpace.mem_left_lineThrough _ _)).2),
      ih H hHr, qBinom_succ_succ, qBinom_zero_right, pow_one]

private lemma residue_map_bot {P L : Type*} [Membership P L] {n : ℕ}
    [IsProjectivePolarSpace P L n] (K : SingularSubspace P L) (hKn : K.rank + 2 ≤ n) :
    have := isPolarSpace_residue K hKn
    residueSubspaceOrderIso K hKn (⊥ : SingularSubspace (ResiduePoint K) (ResidueLine K)) =
      ⟨K, le_rfl⟩ := by
  have := isPolarSpace_residue K hKn; let e := residueSubspaceOrderIso K hKn
  refine le_antisymm ?_ (e _).prop
  rw [← e.apply_symm_apply (⟨K, le_rfl⟩ : {Y : SingularSubspace P L // K ≤ Y})]
  exact e.monotone bot_le

private lemma rank_symm_residueSubspaceOrderIso {P L : Type*} [Membership P L] {n : ℕ}
    [IsProjectivePolarSpace P L n] (K : SingularSubspace P L) (hKn : K.rank + 2 ≤ n)
    {M : SingularSubspace P L} (hKM : K ≤ M) :
    have := isPolarSpace_residue K hKn
    have := isProjectivePolarSpace_residue K hKn
    ((residueSubspaceOrderIso K hKn).symm ⟨M, hKM⟩).rank = M.rank - K.rank := by
  have := isPolarSpace_residue K hKn; have := isProjectivePolarSpace_residue K hKn
  let e := residueSubspaceOrderIso K hKn; let M' := e.symm ⟨M, hKM⟩
  obtain ⟨c, hc_head, hc_last⟩ :=
    exists_compositionSeries_Icc (M := M') (A := ⊥) (B := ⊤) bot_le
  have hclen : c.length = M'.rank := by
    have hr := length_compositionSeries_eq c
    rw [hc_head, hc_last] at hr
    simpa [SingularSubspace.Sub.val_bot, SingularSubspace.Sub.val_top,
      SingularSubspace.rank_bot] using hr
  have hle_M : ∀ i : Fin (c.length + 1), (e (c i).val).val ≤ M := fun i ↦ by
    have h2 : e (c i).val ≤ ⟨M, hKM⟩ := by
      simpa [M', e.apply_symm_apply] using e.monotone (c i).le'
    exact h2
  have hcov_step : ∀ i : Fin c.length,
      (⟨(e (c i.castSucc).val).val, hle_M i.castSucc⟩ : SingularSubspace.Sub M) ⋖
        ⟨(e (c i.succ).val).val, hle_M i.succ⟩ := fun i ↦ by
    have hstep := SingularSubspace.Sub.covBy_iff_val_covBy.mp (c.step i)
    refine SingularSubspace.Sub.covBy_iff_val_covBy.mpr ⟨e.strictMono hstep.lt, fun Z h1 h2 ↦ ?_⟩
    have hKZ : K ≤ Z := (e (c i.castSucc).val).prop.trans h1.le
    have h1' : e (c i.castSucc).val < ⟨Z, hKZ⟩ := h1
    have h2' : ⟨Z, hKZ⟩ < e (c i.succ).val := h2
    exact hstep.2 (by simpa [e.symm_apply_apply] using e.symm.strictMono h1')
      (by simpa [e.symm_apply_apply] using e.symm.strictMono h2')
  let cM : CompositionSeries (SingularSubspace.Sub M) :=
    ⟨c.length, fun i ↦ ⟨(e (c i).val).val, hle_M i⟩, hcov_step⟩
  have hcM_head : cM.head.val = K := by
    change (e (c 0).val).val = K
    have h0 : (c 0).val = (⊥ : SingularSubspace (ResiduePoint K) (ResidueLine K)) :=
      congrArg SingularSubspace.Sub.val hc_head
    rw [h0, residue_map_bot K hKn]
  have hcM_last : cM.last.val = M := by
    change (e (c (Fin.last c.length)).val).val = M
    have hl : (c (Fin.last c.length)).val = M' := congrArg SingularSubspace.Sub.val hc_last
    rw [hl]; simp [M', e.apply_symm_apply]
  have hrM := length_compositionSeries_eq cM; rw [hcM_head, hcM_last] at hrM
  have := rank_mono hKM; change c.length + K.rank = M.rank at hrM; rw [hclen] at hrM
  dsimp only [M', e] at hrM; omega

private lemma natCard_singularSubspace_le_rank_one_ge {P L : Type*} [Membership P L] {n s t : ℕ}
    [hFPS : IsFinitePolarSpace P L n s t] {K M : SingularSubspace P L} (hKM : K ≤ M) :
    Nat.card {W : SingularSubspace P L // K ≤ W ∧ W ≤ M ∧ W.rank = K.rank + 1} =
      qBinom s (M.rank - K.rank) 1 := by
  have hKM_rk : K.rank ≤ M.rank := rank_mono hKM
  rcases Nat.lt_or_ge M.rank (K.rank + 2) with hlt | hge
  · rcases (by omega : M.rank = K.rank ∨ M.rank = K.rank + 1) with heq | heq1
    · have : IsEmpty {W : SingularSubspace P L // K ≤ W ∧ W ≤ M ∧ W.rank = K.rank + 1} :=
        ⟨fun W ↦ by have := rank_mono W.property.2.1; have := W.property.2.2; omega⟩
      simp [heq, qBinom_one_right]
    · have : Unique {W : SingularSubspace P L // K ≤ W ∧ W ≤ M ∧ W.rank = K.rank + 1} :=
        ⟨⟨M, hKM, le_rfl, heq1⟩,
          fun W ↦ Subtype.ext
            (eq_of_le_of_rank_eq W.property.2.1 (W.property.2.2.trans heq1.symm))⟩
      rw [Nat.card_unique, heq1, (by omega : K.rank + 1 - K.rank = 1)]; simp [qBinom_self]
  · have hKn : K.rank + 2 ≤ n := hge.trans (rank_le M)
    have := isPolarSpace_residue K hKn; have := isProjectivePolarSpace_residue K hKn
    have := isFinitePolarSpace_residue K hKn
    let e := residueSubspaceOrderIso K hKn; let M' := e.symm ⟨M, hKM⟩
    have hM'rk : M'.rank = M.rank - K.rank := rank_symm_residueSubspaceOrderIso K hKn hKM
    let ePt : {W : SingularSubspace P L // K ≤ W ∧ W ≤ M ∧ W.rank = K.rank + 1} ≃ M' :=
      { toFun := fun W ↦
          have hrk1 : (e.symm ⟨W.val, W.property.1⟩).rank = 1 := by
            dsimp only [e]
            rw [rank_symm_residueSubspaceOrderIso K hKn W.property.1, W.property.2.2]; omega
          have hXeq := (eq_pointSubspace_of_rank_one hrk1).choose_spec
          ⟨(eq_pointSubspace_of_rank_one hrk1).choose, by
            rw [← pointSubspace_le_iff (P := ResiduePoint K) (L := ResidueLine K), ← hXeq]
            exact e.symm.monotone
              (show (⟨W.val, W.property.1⟩ : {Y // K ≤ Y}) ≤ ⟨M, hKM⟩ from W.property.2.1)⟩
        invFun := fun X ↦
          let W := (e (pointSubspace (ResidueLine K) X.val)).val
          have hKW : K ≤ W := (e (pointSubspace (ResidueLine K) X.val)).prop
          have hWM : W ≤ M := show e (pointSubspace (ResidueLine K) X.val) ≤ ⟨M, hKM⟩ from by
            simpa [M', e.apply_symm_apply] using e.monotone (pointSubspace_le_iff.mpr X.property)
          have hWrk : W.rank = K.rank + 1 := by
            have hr := rank_symm_residueSubspaceOrderIso K hKn hKW
            rw [e.symm_apply_apply _, rank_pointSubspace] at hr; have := rank_mono hKW; omega
          ⟨W, hKW, hWM, hWrk⟩
        left_inv := fun W ↦ Subtype.ext (by
          have hrk1 : (e.symm ⟨W.val, W.property.1⟩).rank = 1 := by
            dsimp only [e]
            rw [rank_symm_residueSubspaceOrderIso K hKn W.property.1, W.property.2.2]; omega
          have h2 := congrArg (fun Y : {Y : SingularSubspace P L // K ≤ Y} ↦ Y.val)
            (congrArg e (eq_pointSubspace_of_rank_one hrk1).choose_spec)
          simpa [e.apply_symm_apply] using h2.symm)
        right_inv := fun X ↦ Subtype.ext (by
          dsimp only
          have hXeq : e.symm ⟨(e (pointSubspace (ResidueLine K) X.val)).val,
              (e (pointSubspace (ResidueLine K) X.val)).prop⟩ =
              pointSubspace (ResidueLine K) X.val :=
            e.symm_apply_apply _
          exact pointSubspace_injective (hXeq.symm.trans
            (eq_pointSubspace_of_rank_one (by rw [hXeq, rank_pointSubspace])).choose_spec).symm) }
    rw [Nat.card_congr ePt, natCard_mem_singularSubspace_aux M'.rank M' rfl, hM'rk]

private def CovChain {P L : Type*} [Membership P L] (K M : SingularSubspace P L) (d : ℕ) : Type _ :=
  { f : Fin (d + 1) → SingularSubspace P L //
    f 0 = K ∧ (∀ i : Fin d, f i.castSucc ⋖ f i.succ) ∧ f (Fin.last d) ≤ M }

private lemma covChain_le_rank {P L : Type*} [Membership P L] {n : ℕ}
    [IsProjectivePolarSpace P L n] {K M : SingularSubspace P L} {d : ℕ}
    (f : CovChain K M d) (i : Fin (d + 1)) :
    K ≤ f.val i ∧ (f.val i).rank = K.rank + i.val := by
  rcases i with ⟨i, hi⟩
  induction i with
  | zero =>
    change K ≤ f.val 0 ∧ (f.val 0).rank = K.rank + 0; rw [f.property.1]; exact ⟨le_rfl, rfl⟩
  | succ j ih =>
    have hj : j < d := by omega
    obtain ⟨hle, hrk⟩ := ih (by omega)
    have hcov := f.property.2.1 ⟨j, hj⟩
    have hsucc_rk := rank_succ_of_covBy hcov
    change (f.val ⟨j, by omega⟩).rank = K.rank + j at hrk
    change (f.val ⟨j, by omega⟩).rank + 1 = (f.val (⟨j, hj⟩ : Fin d).succ).rank at hsucc_rk
    change K ≤ f.val (⟨j, hj⟩ : Fin d).succ ∧
      (f.val (⟨j, hj⟩ : Fin d).succ).rank = K.rank + (j + 1)
    exact ⟨hle.trans hcov.le, by omega⟩

private noncomputable def covChainHeadEquiv {P L : Type*} [Membership P L] {n : ℕ}
    [IsProjectivePolarSpace P L n] (K M : SingularSubspace P L) (d : ℕ) :
    CovChain K M (d + 1) ≃
      Σ W : {W : SingularSubspace P L // K ≤ W ∧ W ≤ M ∧ W.rank = K.rank + 1},
        CovChain W.val M d := by
  let headProj : CovChain K M (d + 1) →
      {W : SingularSubspace P L // K ≤ W ∧ W ≤ M ∧ W.rank = K.rank + 1} := fun f ↦
    have hW := covChain_le_rank f ⟨1, by omega⟩
    have hmono : Monotone f.val := Fin.monotone_iff_le_succ.mpr fun i ↦ (f.property.2.1 i).le
    ⟨f.val ⟨1, by omega⟩, hW.1, (hmono (by simp [Fin.le_def])).trans f.property.2.2, hW.2⟩
  let fiber (W : {W : SingularSubspace P L // K ≤ W ∧ W ≤ M ∧ W.rank = K.rank + 1}) :
      {f : CovChain K M (d + 1) // headProj f = W} ≃ CovChain W.val M d :=
    { toFun := fun f ↦ ⟨fun i ↦ f.val.val i.succ, congrArg Subtype.val f.property,
        fun i ↦ f.val.property.2.1 i.succ, by simpa [Fin.succ_last] using f.val.property.2.2⟩
      invFun := fun g ↦
        ⟨⟨Fin.cons K g.val, rfl, fun i ↦ Fin.cases (by
            change K ⋖ g.val 0; rw [g.property.1]
            exact covBy_iff_le_and_rank_succ.mpr ⟨W.property.1, W.property.2.2.symm⟩)
          (fun j ↦ g.property.2.1 j) i, by simpa [Fin.succ_last] using g.property.2.2⟩,
         Subtype.ext (by change g.val 0 = W.val; exact g.property.1)⟩
      left_inv := fun f ↦ Subtype.ext (Subtype.ext (funext fun i ↦
        Fin.cases f.val.property.1.symm (fun _ ↦ rfl) i))
      right_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ rfl) }
  exact (Equiv.sigmaFiberEquiv headProj).symm.trans (Equiv.sigmaCongrRight fiber)

private noncomputable def covChainLastEquiv {P L : Type*} [Membership P L] {n : ℕ}
    [IsProjectivePolarSpace P L n] (K M : SingularSubspace P L) (d : ℕ) :
    CovChain K M d ≃
      Σ W : {W : SingularSubspace P L // K ≤ W ∧ W ≤ M ∧ W.rank = K.rank + d},
        CovChain K W.val d := by
  let lastProj : CovChain K M d →
      {W : SingularSubspace P L // K ≤ W ∧ W ≤ M ∧ W.rank = K.rank + d} := fun f ↦
    have hW := covChain_le_rank f (Fin.last d)
    ⟨f.val (Fin.last d), hW.1, f.property.2.2, by simpa using hW.2⟩
  let fiber (W : {W : SingularSubspace P L // K ≤ W ∧ W ≤ M ∧ W.rank = K.rank + d}) :
      {f : CovChain K M d // lastProj f = W} ≃ CovChain K W.val d :=
    { toFun := fun f ↦
        ⟨f.val.val, f.val.property.1, f.val.property.2.1,
          le_of_eq (congrArg Subtype.val f.property)⟩
      invFun := fun g ↦
        ⟨⟨g.val, g.property.1, g.property.2.1, g.property.2.2.trans W.property.2.1⟩, Subtype.ext (by
          change g.val (Fin.last d) = W.val
          have hr := (covChain_le_rank g (Fin.last d)).2
          have := W.property.2.2; rw [Fin.val_last] at hr
          exact eq_of_le_of_rank_eq g.property.2.2 (by omega))⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  exact (Equiv.sigmaFiberEquiv lastProj).symm.trans (Equiv.sigmaCongrRight fiber)

private lemma natCard_covChain {P L : Type*} [Membership P L] {n s t : ℕ}
    [hFPS : IsFinitePolarSpace P L n s t] :
    ∀ (d : ℕ) (K M : SingularSubspace P L), K ≤ M →
      Nat.card (CovChain K M d) = ∏ u ∈ Finset.range d, qBinom s (M.rank - K.rank - u) 1 := by
  intro d
  induction d with
  | zero =>
    intro K M hKM
    have : Unique (CovChain K M 0) :=
      ⟨⟨fun _ ↦ K, rfl, Fin.elim0, hKM⟩,
        fun f ↦ Subtype.ext (funext fun i ↦ by fin_cases i; exact f.property.1)⟩
    simp
  | succ d ih =>
    intro K M hKM
    have := finite_singularSubspace (P := P) (L := L)
    have hfinC : ∀ W : {W : SingularSubspace P L // K ≤ W ∧ W ≤ M ∧ W.rank = K.rank + 1},
        Finite (CovChain W.val M d) :=
      fun _ ↦ Finite.of_injective (fun f : CovChain _ _ d ↦ f.val) Subtype.val_injective
    have hfib : ∀ W : {W : SingularSubspace P L // K ≤ W ∧ W ≤ M ∧ W.rank = K.rank + 1},
        Nat.card (CovChain W.val M d) =
          ∏ u ∈ Finset.range d, qBinom s (M.rank - K.rank - (u + 1)) 1 := fun W ↦ by
      rw [ih W.val M W.property.2.1]
      exact Finset.prod_congr rfl fun u _ ↦ by
        rw [W.property.2.2, (by omega : M.rank - (K.rank + 1) - u = M.rank - K.rank - (u + 1))]
    rw [Nat.card_congr (covChainHeadEquiv K M d), natCard_sigma_const hfib,
      natCard_singularSubspace_le_rank_one_ge hKM, Finset.prod_range_succ', Nat.sub_zero, mul_comm]

section PublicSingularAndPolar

variable {P L : Type*} [Membership P L] {n s t : ℕ} [hFPS : IsFinitePolarSpace P L n s t]

include hFPS in
/-- Number of points contained in any singular subspace `M`: `qBinom s M.rank 1`. -/
theorem natCard_mem_singularSubspace (M : SingularSubspace P L) :
    Nat.card M = qBinom s M.rank 1 :=
  natCard_mem_singularSubspace_aux M.rank M rfl

include hFPS in
/-- Number of rank-`(K.rank + d)` singular subspaces in `[K, M]`: `qBinom s (M.rank - K.rank) d`. -/
theorem natCard_singularSubspace_le_rank_ge {K M : SingularSubspace P L} (hKM : K ≤ M) (d : ℕ) :
    Nat.card {W : SingularSubspace P L // K ≤ W ∧ W ≤ M ∧ W.rank = K.rank + d} =
      qBinom s (M.rank - K.rank) d := by
  have := finite_singularSubspace (P := P) (L := L)
  have : ∀ W : {W : SingularSubspace P L // K ≤ W ∧ W ≤ M ∧ W.rank = K.rank + d},
      Finite (CovChain K W.val d) :=
    fun _ ↦ Finite.of_injective (fun f : CovChain _ _ d ↦ f.val) Subtype.val_injective
  have hfib : ∀ W : {W : SingularSubspace P L // K ≤ W ∧ W ≤ M ∧ W.rank = K.rank + d},
      Nat.card (CovChain K W.val d) = ∏ u ∈ Finset.range d, qBinom s (d - u) 1 := fun W ↦ by
    rw [natCard_covChain d K W.val W.property.1]
    exact Finset.prod_congr rfl fun u _ ↦ by
      rw [W.property.2.2, (by omega : K.rank + d - K.rank - u = d - u)]
  have h1 : Nat.card (CovChain K M d) = (∏ u ∈ Finset.range d, qBinom s (d - u) 1) *
      Nat.card {W : SingularSubspace P L // K ≤ W ∧ W ≤ M ∧ W.rank = K.rank + d} := by
    rw [Nat.card_congr (covChainLastEquiv K M d), natCard_sigma_const hfib]
  have hmul (f : ℕ → ℕ) : (∏ u ∈ Finset.range d, qBinom s (f u) 1) * (s - 1) ^ d =
      ∏ u ∈ Finset.range d, (s ^ (f u) - 1) := by
    rw [show (s - 1) ^ d = ∏ _u ∈ Finset.range d, (s - 1) by simp, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun u _ ↦ qBinom_one_right_mul_sub_one s (f u)
  have hrev : ∏ u ∈ Finset.range d, (s ^ (d - u) - 1) =
      ∏ u ∈ Finset.range d, (s ^ (u + 1) - 1) := by
    rw [← Finset.prod_range_reflect (fun u ↦ s ^ (u + 1) - 1) d]
    exact Finset.prod_congr rfl fun u hu ↦ by
      rw [Finset.mem_range] at hu; rw [(by omega : d - 1 - u + 1 = d - u)]
  apply Nat.mul_left_cancel (n := ∏ u ∈ Finset.range d, (s ^ (u + 1) - 1)) (Finset.prod_pos
    fun u _ ↦ Nat.sub_pos_of_lt (one_lt_pow₀ (by have := hFPS.two_le_s; omega) (by omega)))
  calc
    (∏ u ∈ Finset.range d, (s ^ (u + 1) - 1)) *
        Nat.card {W : SingularSubspace P L // K ≤ W ∧ W ≤ M ∧ W.rank = K.rank + d}
        = (∏ u ∈ Finset.range d, qBinom s (d - u) 1) * (s - 1) ^ d *
            Nat.card {W : SingularSubspace P L // K ≤ W ∧ W ≤ M ∧ W.rank = K.rank + d} := by
          rw [hmul (fun u ↦ d - u), hrev]
    _ = Nat.card (CovChain K M d) * (s - 1) ^ d := by rw [h1]; ring
    _ = ∏ u ∈ Finset.range d, (s ^ (M.rank - K.rank - u) - 1) := by
          rw [natCard_covChain d K M hKM, hmul]
    _ = (∏ u ∈ Finset.range d, (s ^ (u + 1) - 1)) * qBinom s (M.rank - K.rank) d := by
          rw [← qBinom_mul_prod_sub_one s (M.rank - K.rank) d]; ring

include hFPS in
/-- Number of rank-`k` singular subspaces contained in any singular subspace `M`:
`qBinom s M.rank k`. -/
theorem natCard_singularSubspace_le_rank (M : SingularSubspace P L) (k : ℕ) :
    Nat.card {W : SingularSubspace P L // W ≤ M ∧ W.rank = k} = qBinom s M.rank k := by
  have heq : {W : SingularSubspace P L // W ≤ M ∧ W.rank = k} ≃
      {W : SingularSubspace P L // ⊥ ≤ W ∧ W ≤ M ∧ W.rank = (⊥ : SingularSubspace P L).rank + k} :=
    Equiv.subtypeEquivRight fun W ↦ by simp
  rw [Nat.card_congr heq, natCard_singularSubspace_le_rank_ge bot_le k,
    SingularSubspace.rank_bot, Nat.sub_zero]

include hFPS in
/-- Number of singular subspaces `X` covering a fixed rank-`r` singular subspace `K` (`r < n`):
`(s ^ (n - r - 1) * t + 1) * qBinom s (n - r) 1`. -/
theorem natCard_singularSubspace_covBy_count {K : SingularSubspace P L} {r : ℕ}
    (hKr : K.rank = r) (hr : r < n) :
    Nat.card {X : SingularSubspace P L // K ⋖ X} =
      (s ^ (n - r - 1) * t + 1) * qBinom s (n - r) 1 := by
  by_cases h1 : r + 1 = n
  · have he : {X : SingularSubspace P L // K ⋖ X} ≃
        {M : SingularSubspace P L // K ≤ M ∧ IsMax M} := Equiv.subtypeEquivRight fun X ↦ by
      rw [covBy_iff_le_and_rank_succ, isMax_iff_rank_eq, hKr, h1, eq_comm]
    rw [Nat.card_congr he, hFPS.submax_max_card K (by omega),
      (by omega : n - r = 1), (by omega : 1 - 1 = 0), pow_zero, one_mul, qBinom_self, mul_one]
  · let e : {X : SingularSubspace P L // K ⋖ X} ≃ ResiduePoint K :=
      { toFun := fun X ↦ ⟨X.val, X.property⟩, invFun := fun X ↦ ⟨X.val, X.covBy⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e, natCard_residuePoint (by omega : K.rank + 2 ≤ n), hKr]

include hFPS in
private lemma natCard_le_and_isMax_aux :
    ∀ (d : ℕ) (K : SingularSubspace P L), n - K.rank = d → K.rank ≤ n →
      Nat.card {M : SingularSubspace P L // K ≤ M ∧ IsMax M} =
        ∏ u ∈ Finset.range d, (s ^ u * t + 1) := by
  intro d
  induction d with
  | zero =>
    intro K hd hK
    have hKeq : K.rank = n := by omega
    have : Unique {M : SingularSubspace P L // K ≤ M ∧ IsMax M} :=
      ⟨⟨K, le_rfl, isMax_iff_rank_eq.mpr hKeq⟩, fun M ↦ Subtype.ext
        (eq_of_le_of_rank_eq M.property.1 (by rw [isMax_iff_rank_eq.mp M.property.2, hKeq])).symm⟩
    simp
  | succ d ih =>
    intro K hd hK
    have := finite_singularSubspace (P := P) (L := L)
    let A := {X : SingularSubspace P L // K ⋖ X}
    let B := {M : SingularSubspace P L // K ≤ M ∧ IsMax M}
    have hA_card : Nat.card A = (s ^ d * t + 1) * qBinom s (d + 1) 1 := by
      rw [natCard_singularSubspace_covBy_count rfl (by omega : K.rank < n),
        (by omega : n - K.rank = d + 1), (by omega : d + 1 - 1 = d)]
    have hdA : ∀ X : A,
        Nat.card {M : B // X.val ≤ M.val} = ∏ u ∈ Finset.range d, (s ^ u * t + 1) :=
      fun X ↦ by
        have hXrk : X.val.rank = K.rank + 1 := (rank_succ_of_covBy X.property).symm
        let he : {M : B // X.val ≤ M.val} ≃
            {M : SingularSubspace P L // X.val ≤ M ∧ IsMax M} :=
          { toFun := fun M ↦ ⟨M.val.val, M.property, M.val.property.2⟩
            invFun := fun M ↦
              ⟨⟨M.val, X.property.le.trans M.property.1, M.property.2⟩, M.property.1⟩
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
        rw [Nat.card_congr he, ih X.val (by omega) (rank_le X.val)]
    have hdB : ∀ M : B, Nat.card {X : A // X.val ≤ M.val} = qBinom s (d + 1) 1 := fun M ↦ by
      let he : {X : A // X.val ≤ M.val} ≃
          {X : SingularSubspace P L // K ≤ X ∧ X ≤ M.val ∧ X.rank = K.rank + 1} :=
        { toFun := fun X ↦
            ⟨X.val.val, X.val.property.le, X.property, (rank_succ_of_covBy X.val.property).symm⟩
          invFun := fun X ↦
            ⟨⟨X.val, covBy_iff_le_and_rank_succ.mpr ⟨X.property.1, X.property.2.2.symm⟩⟩,
              X.property.2.1⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      rw [Nat.card_congr he, natCard_singularSubspace_le_rank_ge M.property.1 1,
        isMax_iff_rank_eq.mp M.property.2, hd]
    have hdc := natCard_double_count (fun (X : A) (M : B) ↦ X.val ≤ M.val) hdA hdB
    rw [hA_card] at hdc
    exact Nat.mul_right_cancel (Nat.qBinom_pos s (by omega : 1 ≤ d + 1))
      (by rw [Finset.prod_range_succ]; nlinarith)

include hFPS in
/-- Number of maximal singular subspaces containing `K`:
`∏ u ∈ Finset.range (n - K.rank), (s ^ u * t + 1)`. -/
theorem natCard_le_and_isMax {K : SingularSubspace P L} (hK : K.rank ≤ n) :
    Nat.card {M : SingularSubspace P L // K ≤ M ∧ IsMax M} =
      ∏ u ∈ Finset.range (n - K.rank), (s ^ u * t + 1) :=
  natCard_le_and_isMax_aux (n - K.rank) K rfl hK

include hFPS in
/-- Number of rank-`r` singular subspaces in a finite polar space (`r ≤ n`):
`polarSubspaceCount n s t r`. -/
theorem natCard_singularSubspace_rank {r : ℕ} (hr : r ≤ n) :
    Nat.card {K : SingularSubspace P L // K.rank = r} = polarSubspaceCount n s t r := by
  induction r with
  | zero =>
    have : Unique {K : SingularSubspace P L // K.rank = 0} :=
      ⟨⟨⊥, SingularSubspace.rank_bot⟩, fun K ↦ Subtype.ext
        (eq_of_le_of_rank_eq bot_le (by rw [SingularSubspace.rank_bot, K.property])).symm⟩
    simp
  | succ r ih =>
    have := finite_singularSubspace (P := P) (L := L)
    let A := {K : SingularSubspace P L // K.rank = r}
    let B := {X : SingularSubspace P L // X.rank = r + 1}
    have hdA : ∀ K : A,
        Nat.card {X : B // K.val ≤ X.val} =
          (s ^ (n - r - 1) * t + 1) * qBinom s (n - r) 1 := fun K ↦ by
      let he : {X : B // K.val ≤ X.val} ≃ {X : SingularSubspace P L // K.val ⋖ X} :=
        { toFun := fun X ↦
            ⟨X.val.val, covBy_iff_le_and_rank_succ.mpr
              ⟨X.property, by rw [K.property, X.val.property]⟩⟩
          invFun := fun X ↦
            ⟨⟨X.val, by rw [← rank_succ_of_covBy X.property, K.property]⟩, X.property.le⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      rw [Nat.card_congr he, natCard_singularSubspace_covBy_count K.property (by omega)]
    have hdB : ∀ X : B, Nat.card {K : A // K.val ≤ X.val} = qBinom s (r + 1) 1 := fun X ↦ by
      let he : {K : A // K.val ≤ X.val} ≃
          {K : SingularSubspace P L // K ≤ X.val ∧ K.rank = r} :=
        { toFun := fun K ↦ ⟨K.val.val, K.property, K.val.property⟩
          invFun := fun K ↦ ⟨⟨K.val, K.property.2⟩, K.property.1⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      rw [Nat.card_congr he, natCard_singularSubspace_le_rank X.val r, X.property]
      have hsym := qBinom_symm s (by omega : 1 ≤ r + 1)
      rwa [(by omega : r + 1 - 1 = r)] at hsym
    have hdc := natCard_double_count (fun (K : A) (X : B) ↦ K.val ≤ X.val) hdA hdB
    rw [ih (by omega), Nat.sub_right_comm n r 1,
      ← polarSubspaceCount_step (t := t) hFPS.two_le_s (by omega : r < n)] at hdc
    exact Nat.mul_right_cancel (Nat.qBinom_pos s (by omega : 1 ≤ r + 1)) hdc.symm

include hFPS in
private lemma natCard_subspaces_inter_eq_of_le {M I K : SingularSubspace P L}
    (hKI : K ≤ I) (hIM : I ≤ M) (d : ℕ) :
    Nat.card {J : SingularSubspace P L // J ≤ M ∧ J.rank = K.rank + d ∧ I ⊓ J = K} =
      qBinom s (M.rank - I.rank) d * s ^ ((I.rank - K.rank) * d) := by
  induction d with
  | zero =>
    have : Unique {J : SingularSubspace P L // J ≤ M ∧ J.rank = K.rank + 0 ∧ I ⊓ J = K} :=
      ⟨⟨K, hKI.trans hIM, rfl, inf_of_le_right hKI⟩, fun J ↦ Subtype.ext (eq_of_le_of_rank_eq
        ((le_of_eq J.property.2.2.symm).trans inf_le_right)
        (by have := J.property.2.1; omega)).symm⟩
    simp
  | succ d ih =>
    rcases lt_or_ge M.rank (I.rank + (d + 1)) with hlt | hle
    · have : IsEmpty {J : SingularSubspace P L // J ≤ M ∧ J.rank = K.rank + (d + 1) ∧ I ⊓ J = K} :=
        ⟨fun J ↦ by
          have hIJ := M.self_isPerp.mono hIM J.property.1
          have hgr := rank_supOfIsPerp_add_rank_inf_eq hIJ
          have := rank_mono (supOfIsPerp_le hIJ hIM J.property.1)
          rw [J.property.2.2, J.property.2.1] at hgr; omega⟩
      have h0 : Nat.card {J : SingularSubspace P L //
          J ≤ M ∧ J.rank = K.rank + (d + 1) ∧ I ⊓ J = K} = 0 := Nat.card_of_isEmpty
      rw [h0, qBinom_eq_zero_of_lt s (by omega), zero_mul]
    · have := finite_singularSubspace (P := P) (L := L)
      let A := {U : SingularSubspace P L // U ≤ M ∧ U.rank = K.rank + d ∧ I ⊓ U = K}
      let B := {W : SingularSubspace P L // W ≤ M ∧ W.rank = K.rank + (d + 1) ∧ I ⊓ W = K}
      have hdB : ∀ W : B, Nat.card {U : A // U.val ≤ W.val} = qBinom s (d + 1) d := fun W ↦ by
        have hKW : K ≤ W.val := (le_of_eq W.property.2.2.symm).trans inf_le_right
        let he : {U : A // U.val ≤ W.val} ≃
            {U : SingularSubspace P L // K ≤ U ∧ U ≤ W.val ∧ U.rank = K.rank + d} :=
          { toFun := fun U ↦
              ⟨U.val.val, (le_of_eq U.val.property.2.2.symm).trans inf_le_right,
                U.property, U.val.property.2.1⟩
            invFun := fun U ↦ ⟨⟨U.val, U.property.2.1.trans W.property.1, U.property.2.2,
              le_antisymm ((inf_le_inf_left I U.property.2.1).trans_eq W.property.2.2)
                (le_inf hKI U.property.1)⟩, U.property.2.1⟩
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
        rw [Nat.card_congr he, natCard_singularSubspace_le_rank_ge hKW d, W.property.2.1,
          (by omega : K.rank + (d + 1) - K.rank = d + 1)]
      let dA_val : ℕ := qBinom s (M.rank - (K.rank + d)) 1 - qBinom s (I.rank - K.rank) 1
      have hdA : ∀ U : A, Nat.card {W : B // U.val ≤ W.val} = dA_val := fun U ↦ by
        have hIU : I.IsPerp U.val := M.self_isPerp.mono hIM U.property.1
        let S := supOfIsPerp hIU
        have hSM : S ≤ M := supOfIsPerp_le hIU hIM U.property.1
        have hUS : U.val ≤ S := le_supOfIsPerp_right hIU
        have hSrk : S.rank = I.rank + d := by
          have hgr := rank_supOfIsPerp_add_rank_inf_eq hIU
          change S.rank + (I ⊓ U.val).rank = I.rank + U.val.rank at hgr
          rw [U.property.2.2, U.property.2.1] at hgr; have := rank_mono hKI; omega
        let AllW := {W : SingularSubspace P L // U.val ≤ W ∧ W ≤ M ∧ W.rank = U.val.rank + 1}
        have hiff : ∀ W : AllW, I ⊓ W.val = K ↔ ¬ W.val ≤ S := fun W ↦ by
          have hUW_cov : U.val ⋖ W.val :=
            covBy_iff_le_and_rank_succ.mpr ⟨W.property.1, W.property.2.2.symm⟩
          refine ⟨fun hIW hWS ↦ ?_, fun hnWS ↦ ?_⟩
          · let I₀ : SingularSubspace.Sub M := ⟨I, hIM⟩
            let U₀ : SingularSubspace.Sub M := ⟨U.val, U.property.1⟩
            let W₀ : SingularSubspace.Sub M := ⟨W.val, W.property.2.1⟩
            have hmod := sup_inf_assoc_of_le I₀ (show U₀ ≤ W₀ from W.property.1)
            have hS₀ : U₀ ⊔ I₀ = ⟨S, hSM⟩ := SingularSubspace.Sub.val_injective
              (by rw [SingularSubspace.Sub.val_sup, supOfIsPerp_comm])
            have hinf_le : I₀ ⊓ W₀ ≤ U₀ := by
              change I ⊓ W.val ≤ U.val; rw [hIW]
              exact (le_of_eq U.property.2.2.symm).trans inf_le_right
            rw [inf_eq_right.mpr (hS₀ ▸ hWS), sup_eq_left.mpr hinf_le] at hmod
            have h1 : W.val.rank ≤ U.val.rank := rank_mono hmod.le
            have := W.property.2.2; omega
          · have hSW_eq : S ⊓ W.val = U.val := by
              by_contra hne
              exact hUW_cov.2 (lt_of_le_of_ne (le_inf hUS W.property.1) (Ne.symm hne))
                (lt_of_le_of_ne inf_le_right fun heq ↦ hnWS (heq ▸ inf_le_left))
            have hKU : K ≤ U.val := (le_of_eq U.property.2.2.symm).trans inf_le_right
            exact le_antisymm ((le_inf inf_le_left ((inf_le_inf_right W.val
              (le_supOfIsPerp_left hIU)).trans_eq hSW_eq)).trans_eq U.property.2.2)
              (le_inf hKI (hKU.trans W.property.1))
        let heB : {W : B // U.val ≤ W.val} ≃ {W : AllW // ¬ W.val ≤ S} :=
          { toFun := fun W ↦ ⟨⟨W.val.val, W.property, W.val.property.1,
              by have := W.val.property.2.1; have := U.property.2.1; omega⟩,
              (hiff _).mp W.val.property.2.2⟩
            invFun := fun W ↦ ⟨⟨W.val.val, W.val.property.2.1,
              by have := W.val.property.2.2; have := U.property.2.1; omega,
              (hiff W.val).mpr W.property⟩, W.val.property.1⟩
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
        let heS : {W : AllW // W.val ≤ S} ≃
            {W : SingularSubspace P L // U.val ≤ W ∧ W ≤ S ∧ W.rank = U.val.rank + 1} :=
          { toFun := fun W ↦ ⟨W.val.val, W.val.property.1, W.property, W.val.property.2.2⟩
            invFun := fun W ↦
              ⟨⟨W.val, W.property.1, W.property.2.1.trans hSM, W.property.2.2⟩, W.property.2.1⟩
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
        classical
        have hsum : Nat.card {W : AllW // W.val ≤ S} + Nat.card {W : AllW // ¬ W.val ≤ S} =
            Nat.card AllW := by
          rw [← Nat.card_sum, Nat.card_congr (Equiv.sumCompl (fun W : AllW ↦ W.val ≤ S))]
        have hAll : Nat.card AllW = qBinom s (M.rank - (K.rank + d)) 1 := by
          rw [natCard_singularSubspace_le_rank_ge U.property.1 1, U.property.2.1]
        have hSubS : Nat.card {W : AllW // W.val ≤ S} = qBinom s (I.rank - K.rank) 1 := by
          rw [Nat.card_congr heS, natCard_singularSubspace_le_rank_ge hUS 1, hSrk, U.property.2.1,
            (by omega : I.rank + d - (K.rank + d) = I.rank - K.rank)]
        rw [Nat.card_congr heB]; dsimp only [dA_val]; omega
      have hdc := natCard_double_count (fun (U : A) (W : B) ↦ U.val ≤ W.val) hdA hdB
      have hKM_rk : K.rank ≤ I.rank := rank_mono hKI
      have hpos : 0 < qBinom s (d + 1) d * (s ^ (K.rank + d + 1) - s ^ (K.rank + d)) :=
        Nat.mul_pos (Nat.qBinom_pos s (by omega)) (Nat.sub_pos_of_lt
          (Nat.pow_lt_pow_right (by have := hFPS.two_le_s; omega) (Nat.lt_succ_self _)))
      have hdA_mul : dA_val * (s ^ (K.rank + d) * (s - 1)) = s ^ M.rank - s ^ (I.rank + d) := by
        dsimp only [dA_val]
        rw [Nat.mul_comm (s ^ (K.rank + d)) (s - 1), ← Nat.mul_assoc, Nat.sub_mul,
          qBinom_one_right_mul_sub_one, qBinom_one_right_mul_sub_one, Nat.sub_mul,
          Nat.sub_mul, one_mul, Nat.sub_mul, one_mul, ← pow_add, ← pow_add,
          (by omega : M.rank - (K.rank + d) + (K.rank + d) = M.rank),
          (by omega : I.rank - K.rank + (K.rank + d) = I.rank + d)]
        have := Nat.pow_le_pow_right (by have := hFPS.two_le_s; omega : 1 ≤ s)
          (by omega : K.rank + d ≤ I.rank + d)
        have := Nat.pow_le_pow_right (by have := hFPS.two_le_s; omega : 1 ≤ s)
          (by omega : I.rank + d ≤ M.rank)
        omega
      have hs_pow : s ^ (K.rank + d + 1) - s ^ (K.rank + d) = s ^ (K.rank + d) * (s - 1) := by
        rw [pow_succ, Nat.mul_sub_left_distrib, mul_one]
      apply Nat.mul_right_cancel hpos
      calc
        Nat.card B * (qBinom s (d + 1) d * (s ^ (K.rank + d + 1) - s ^ (K.rank + d)))
            = (Nat.card B * qBinom s (d + 1) d) * (s ^ (K.rank + d) * (s - 1)) := by
              rw [hs_pow]; ring
        _ = Nat.card A * (dA_val * (s ^ (K.rank + d) * (s - 1))) := by rw [← hdc]; ring
        _ = qBinom s (M.rank - I.rank) d * s ^ ((I.rank - K.rank) * d) *
              (s ^ M.rank - s ^ (I.rank + d)) := by rw [ih, hdA_mul]
        _ = qBinom s (M.rank - I.rank) (d + 1) * s ^ ((I.rank - K.rank) * (d + 1)) *
              (qBinom s (d + 1) d * (s ^ (K.rank + d + 1) - s ^ (K.rank + d))) :=
              (qBinom_subspace_step_eq (q := s) (n := M.rank) (m := I.rank) (h := K.rank)
                (d := d) hKM_rk (by omega)).symm

include hFPS in
/-- Number of rank-`d` singular subspaces `J ≤ M` disjoint from `I ≤ M`:
`qBinom s (M.rank - I.rank) d * s ^ (I.rank * d)`. -/
theorem natCard_disjoint_subspaces_in_singular {M I : SingularSubspace P L} (hIM : I ≤ M) (d : ℕ) :
    Nat.card {J : SingularSubspace P L // J ≤ M ∧ J.rank = d ∧ I ⊓ J = ⊥} =
      qBinom s (M.rank - I.rank) d * s ^ (I.rank * d) := by
  have he : {J : SingularSubspace P L // J ≤ M ∧ J.rank = d ∧ I ⊓ J = ⊥} ≃
      {J : SingularSubspace P L //
        J ≤ M ∧ J.rank = (⊥ : SingularSubspace P L).rank + d ∧ I ⊓ J = ⊥} :=
    Equiv.subtypeEquivRight fun J ↦ by simp
  rw [Nat.card_congr he, natCard_subspaces_inter_eq_of_le bot_le hIM d,
    SingularSubspace.rank_bot, Nat.sub_zero]

include hFPS in
/-- Number of singular subspaces `I' ≤ M` of the same rank as `I` intersecting `I` in `K`:
`qBinom s (M.rank - I.rank) (I.rank - K.rank) * s ^ ((I.rank - K.rank) ^ 2)`. -/
theorem natCard_subspaces_inter_eq_in_singular {M I K : SingularSubspace P L}
    (hKI : K ≤ I) (hIM : I ≤ M) :
    Nat.card {I' : SingularSubspace P L // I' ≤ M ∧ I'.rank = I.rank ∧ I ⊓ I' = K} =
      qBinom s (M.rank - I.rank) (I.rank - K.rank) * s ^ ((I.rank - K.rank) ^ 2) := by
  have he : {I' : SingularSubspace P L // I' ≤ M ∧ I'.rank = I.rank ∧ I ⊓ I' = K} ≃
      {I' : SingularSubspace P L // I' ≤ M ∧ I'.rank = K.rank + (I.rank - K.rank) ∧ I ⊓ I' = K} :=
    Equiv.subtypeEquivRight fun I' ↦ by rw [Nat.add_sub_of_le (rank_mono hKI)]
  rw [Nat.card_congr he, natCard_subspaces_inter_eq_of_le hKI hIM (I.rank - K.rank), sq]

include hFPS in
/-- Number of maximal singular subspaces containing two perpendicular singular subspaces `I` and
`I'`: `∏ u ∈ Finset.range (n - (SingularSubspace.supOfIsPerp hperp).rank), (s ^ u * t + 1)`. -/
theorem natCard_isMax_containing_supOfIsPerp {I I' : SingularSubspace P L} (hperp : I.IsPerp I') :
    Nat.card {M : SingularSubspace P L // I ≤ M ∧ I' ≤ M ∧ IsMax M} =
      ∏ u ∈ Finset.range (n - (SingularSubspace.supOfIsPerp hperp).rank), (s ^ u * t + 1) := by
  have he : {M : SingularSubspace P L // I ≤ M ∧ I' ≤ M ∧ IsMax M} ≃
      {M : SingularSubspace P L // SingularSubspace.supOfIsPerp hperp ≤ M ∧ IsMax M} :=
    Equiv.subtypeEquivRight fun M ↦ ⟨fun ⟨hI, hI', hM⟩ ↦ ⟨supOfIsPerp_le hperp hI hI', hM⟩,
      fun ⟨hS, hM⟩ ↦ ⟨(le_supOfIsPerp_left hperp).trans hS,
        (le_supOfIsPerp_right hperp).trans hS, hM⟩⟩
  rw [Nat.card_congr he, natCard_le_and_isMax (rank_le _)]

end PublicSingularAndPolar

end SingularSubspaceCounting

end PolarSpace
