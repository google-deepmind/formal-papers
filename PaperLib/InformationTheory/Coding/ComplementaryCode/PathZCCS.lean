module

public import PaperLib.InformationTheory.Coding.ComplementaryCode.PathConstruction

/-!
# Disjoint-Path Type-II ZCCS and Complete Complementary Code Constructions

Building on `PaperLib.InformationTheory.Coding.ComplementaryCode.PathConstruction`, this module
proves the main type-II ZCCS and CCC theorems for the multi-path matrix code family
$\mathbf{C} = \{C_0, \dots, C_{p^{k+r} - 1}\}$ from $k$ vertex-disjoint Hamiltonian paths and
$r$ isolated Walsh vertices over $\mathbb{Z}/q\mathbb{Z}$ ($p, q \ge 2$, $p \mid q$):

* `PaperLib.InformationTheory.val_eq_radixSplitEquiv_add`,
  `PaperLib.InformationTheory.val_radixSplitEquiv_symm`,
  `PaperLib.InformationTheory.multiPathBaseMVF_sub_eq`: radix value identities and multi-path base
  MVF difference decomposition.
* `PaperLib.InformationTheory.codeCrossCorr_multiPathCode_eq_zero_of_top_ne`: vanishing of all
  correlated index pairs $(I, J)$ with $I - J = \tau$ and $I_{\mathrm{top}} \neq J_{\mathrm{top}}$
  via path-endpoint $\beta$-averaging and deterministic largest-difference path-shift orbits.
* `PaperLib.InformationTheory.isTypeIIZCCS_multiPathCode`: proof that $\mathbf{C}$ is a type-II
  $(p^{k+r}, p^k, p^{n+r} - p^r + 1, p^{n+r})$-ZCCS.
* `PaperLib.InformationTheory.isCompleteComplementaryCode_multiPathCode_zero`,
  `PaperLib.InformationTheory.isCompleteComplementaryCode_multiPathCode_kernel`: specialization at
  $r = 0$ to a $(p^k, p^k, p^n)$-Complete Complementary Code and at $k = 1$, $n_0 = 1$, $r = 0$
  to a $(p, p, p)$-CCC kernel for every integer $p \ge 2$.

## References

* Rajen Kumar, Prashant Kumar Srivastava, Sudhan Majhi, *A Construction of Arbitrarily Large
  Type-II $Z$ Complementary Code Set*, arXiv:2305.01290 (2023) (source licensed under CC BY
  4.0).
-/

public section

open scoped BigOperators

namespace PaperLib.InformationTheory

/-! ### Radix Value, Base-MVF Difference, and Path-Pivot Helpers -/

section RadixAndPathHelpers

/-- Positional reconstruction $I = I_{\mathrm{top}} p^r + I_{\mathrm{bot}}$ under
`PaperLib.InformationTheory.radixSplitEquiv`. -/
theorem val_eq_radixSplitEquiv_add {p n r : ℕ} (hp : 0 < p) (I : Fin (p ^ (n + r))) :
    I.val = (radixSplitEquiv p n r hp I).1.val * p ^ r + (radixSplitEquiv p n r hp I).2.val := by
  have hI := sum_pow_mul_bigEndianDigit p (n + r) hp I
  have hI₁ := sum_pow_mul_bigEndianDigit p n hp (radixSplitEquiv p n r hp I).1
  have hI₂ := sum_pow_mul_bigEndianDigit p r hp (radixSplitEquiv p n r hp I).2
  rw [Fin.sum_univ_add] at hI
  have htop :
      (∑ i : Fin n, p ^ ((n + r) - 1 - (Fin.castAdd r i).val) *
        (bigEndianDigit p (n + r) hp I (Fin.castAdd r i)).val) =
      (radixSplitEquiv p n r hp I).1.val * p ^ r := by
    rw [← hI₁, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : i.val < n := i.isLt
    have hexp : (n + r) - 1 - (Fin.castAdd r i).val = (n - 1 - i.val) + r := by
      simp only [Fin.val_castAdd]
      omega
    rw [bigEndianDigit_radixSplitEquiv_fst hp I i, hexp, pow_add]
    ring
  have hbot :
      (∑ j : Fin r, p ^ ((n + r) - 1 - (Fin.natAdd n j).val) *
        (bigEndianDigit p (n + r) hp I (Fin.natAdd n j)).val) =
      (radixSplitEquiv p n r hp I).2.val := by
    rw [← hI₂]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : j.val < r := j.isLt
    have hexp : (n + r) - 1 - (Fin.natAdd n j).val = r - 1 - j.val := by
      simp only [Fin.val_natAdd]
      omega
    rw [bigEndianDigit_radixSplitEquiv_snd hp I j, hexp]
  rw [htop, hbot] at hI
  exact hI.symm

/-- Positional value of `(radixSplitEquiv p n r hp).symm (I₁, I₂)`. -/
@[grind =]
theorem val_radixSplitEquiv_symm {p n r : ℕ} (hp : 0 < p)
    (I₁ : Fin (p ^ n)) (I₂ : Fin (p ^ r)) :
    ((radixSplitEquiv p n r hp).symm (I₁, I₂)).val = I₁.val * p ^ r + I₂.val := by
  have h := val_eq_radixSplitEquiv_add hp ((radixSplitEquiv p n r hp).symm (I₁, I₂))
  simpa only [Equiv.apply_symm_apply] using h

/-- Non-divisibility $p \nmid (a - b)$ for distinct $a \neq b \in \mathrm{Fin}\,p$. -/
theorem not_dvd_sub_fin_val {p : ℕ} {a b : Fin p} (hab : a ≠ b) :
    ¬ ((p : ℤ) ∣ ((a.val : ℤ) - (b.val : ℤ))) := by
  rintro ⟨m, hm⟩
  have ha : a.val < p := a.isLt
  have hb : b.val < p := b.isLt
  have hne : a.val ≠ b.val := fun heq ↦ hab (Fin.ext heq)
  have hm0 : m = 0 := by nlinarith
  subst hm0
  omega

/-- Cancellation of row phase offsets $g(\boldsymbol{\beta})$ in $(C_s)_{\beta, I}
\overline{(C_t)_{\beta, J}}$. -/
theorem multiPathCode_mul_star_zero_offset {p q k r : ℕ} (hp : 0 < p) (hq : 0 < q)
    (sz : Fin k → ℕ) (hsz : ∀ i, 1 ≤ sz i)
    (π : (Σ i : Fin k, Fin (sz i)) ≃ Fin (∑ i : Fin k, sz i))
    (γ : Fin (∑ i : Fin k, sz i) → ZMod q) (θ : Fin k → ZMod q)
    (g : (Fin k → Fin p) → ZMod q) (s t : Fin (p ^ (k + r))) (β : Fin (p ^ k))
    (I J : Fin (p ^ ((∑ i : Fin k, sz i) + r))) :
    multiPathCode p q k r hp hq sz hsz π γ θ g s β I *
        star (multiPathCode p q k r hp hq sz hsz π γ θ g t β J) =
      multiPathCode p q k r hp hq sz hsz π γ θ 0 s β I *
        star (multiPathCode p q k r hp hq sz hsz π γ θ 0 t β J) := by
  simp only [multiPathCode_apply, mvfChar_apply, rootOfUnity_mul_star hq, multiPathMVF_apply,
    Pi.zero_apply]
  congr 1
  ring

/-- Additive decomposition of $f_{\beta_s}^{\alpha_s}(\mathbf{x}) -
f_{\beta_t}^{\alpha_t}(\mathbf{y})$ into path-MVF differences and endpoint boundary terms. -/
theorem multiPathBaseMVF_sub_eq {p q k : ℕ} (hp : 0 < p) (sz : Fin k → ℕ) (hsz : ∀ i, 1 ≤ sz i)
    (π : (Σ i : Fin k, Fin (sz i)) ≃ Fin (∑ i : Fin k, sz i))
    (γ : Fin (∑ i : Fin k, sz i) → ZMod q) (θ : Fin k → ZMod q)
    (αs αt βs βt : Fin (p ^ k)) (x y : Fin (∑ i : Fin k, sz i) → Fin p) :
    multiPathBaseMVF p q k hp sz hsz π γ θ αs βs x -
        multiPathBaseMVF p q k hp sz hsz π γ θ αt βt y =
      (∑ i : Fin k,
        (pathMVF p q (sz i) (Equiv.refl (Fin (sz i))) (fun j ↦ γ (π ⟨i, j⟩)) (θ i)
            (fun j ↦ x (π ⟨i, j⟩)) -
          pathMVF p q (sz i) (Equiv.refl (Fin (sz i))) (fun j ↦ γ (π ⟨i, j⟩)) (θ i)
            (fun j ↦ y (π ⟨i, j⟩)))) +
      ((q / p : ℕ) : ZMod q) * ∑ i : Fin k,
        (((bigEndianDigit p k hp αs i).val : ZMod q) * ((x (π ⟨i, ⟨0, hsz i⟩⟩)).val : ZMod q) -
          ((bigEndianDigit p k hp αt i).val : ZMod q) * ((y (π ⟨i, ⟨0, hsz i⟩⟩)).val : ZMod q) +
          (((bigEndianDigit p k hp βs i).val : ZMod q) *
              ((x (π ⟨i, ⟨sz i - 1, Nat.sub_lt (hsz i) zero_lt_one⟩⟩)).val : ZMod q) -
            ((bigEndianDigit p k hp βt i).val : ZMod q) *
              ((y (π ⟨i, ⟨sz i - 1, Nat.sub_lt (hsz i) zero_lt_one⟩⟩)).val : ZMod q))) := by
  rw [multiPathBaseMVF_def, multiPathBaseMVF_def, ← Finset.sum_sub_distrib, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma finset_min'_eq_of_eq {α : Type*} [LinearOrder α] {s t : Finset α}
    (hs : s.Nonempty) (ht : t.Nonempty) (hst : s = t) : s.min' hs = t.min' ht := by
  subst hst
  rfl

private lemma fin_max'_val_eq_of_eq {m n : ℕ} (hm : m = n)
    {s : Finset (Fin m)} {t : Finset (Fin n)} (hs : s.Nonempty) (ht : t.Nonempty)
    (hst : ∀ (a : Fin m) (b : Fin n), a.val = b.val → (a ∈ s ↔ b ∈ t)) :
    (s.max' hs).val = (t.max' ht).val := by
  subst hm
  have heq : s = t := by
    ext j
    exact hst j j rfl
  subst heq
  rfl

private noncomputable def topDiffPaths {p k : ℕ} (hp : 0 < p) (sz : Fin k → ℕ)
    (π : (Σ i : Fin k, Fin (sz i)) ≃ Fin (∑ i : Fin k, sz i))
    (u v : Fin (p ^ (∑ i : Fin k, sz i))) : Finset (Fin k) :=
  Finset.univ.filter fun i : Fin k ↦
    ∃ j : Fin (sz i),
      bigEndianDigit p (∑ a : Fin k, sz a) hp u (π ⟨i, j⟩) ≠
        bigEndianDigit p (∑ a : Fin k, sz a) hp v (π ⟨i, j⟩)

private lemma topDiffPaths_mem_iff {p k r : ℕ} (hp : 0 < p) (sz : Fin k → ℕ)
    (π : (Σ i : Fin k, Fin (sz i)) ≃ Fin (∑ i : Fin k, sz i))
    (I J : Fin (p ^ ((∑ i : Fin k, sz i) + r))) (i : Fin k) :
    i ∈ topDiffPaths hp sz π
      (radixSplitEquiv p (∑ a : Fin k, sz a) r hp I).1
      (radixSplitEquiv p (∑ a : Fin k, sz a) r hp J).1 ↔
    ∃ j : Fin (sz i),
      bigEndianDigit p ((∑ a : Fin k, sz a) + r) hp I (Fin.castAdd r (π ⟨i, j⟩)) ≠
        bigEndianDigit p ((∑ a : Fin k, sz a) + r) hp J (Fin.castAdd r (π ⟨i, j⟩)) := by
  simp only [topDiffPaths, Finset.mem_filter, Finset.mem_univ, true_and,
    bigEndianDigit_radixSplitEquiv_fst]

private lemma topDiffPaths_nonempty {p k : ℕ} (hp : 0 < p) (sz : Fin k → ℕ)
    (π : (Σ i : Fin k, Fin (sz i)) ≃ Fin (∑ i : Fin k, sz i))
    {u v : Fin (p ^ (∑ i : Fin k, sz i))} (huv : u ≠ v) :
    (topDiffPaths hp sz π u v).Nonempty := by
  by_contra hEmpty
  rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
  apply huv
  refine eq_of_bigEndianDigit_eq hp fun m ↦ ?_
  let ij := π.symm m
  have hijNot : ij.1 ∉ topDiffPaths hp sz π u v := by
    rw [hEmpty]
    exact Finset.notMem_empty ij.1
  simp only [topDiffPaths, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
    not_not] at hijNot
  have hm : π ⟨ij.1, ij.2⟩ = m := Equiv.apply_symm_apply π m
  have hspec := hijNot ij.2
  rw [hm] at hspec
  exact hspec

private noncomputable def pathDiffCoords {p n : ℕ} (hp : 0 < p) (m : ℕ)
    (e : Fin m → Fin n) (u v : Fin (p ^ n)) : Finset (Fin (m - 1)) :=
  Finset.univ.filter fun j : Fin (m - 1) ↦
    bigEndianDigit p n hp u (e ⟨j.val, Nat.lt_of_lt_pred j.isLt⟩) ≠
      bigEndianDigit p n hp v (e ⟨j.val, Nat.lt_of_lt_pred j.isLt⟩)

private lemma pathDiffCoords_nonempty {p n m : ℕ} (hp : 0 < p) (hm : 1 ≤ m)
    (e : Fin m → Fin n) {u v : Fin (p ^ n)}
    (hex : ∃ j : Fin m, bigEndianDigit p n hp u (e j) ≠ bigEndianDigit p n hp v (e j))
    (hend : bigEndianDigit p n hp u (e ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩) =
      bigEndianDigit p n hp v (e ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩)) :
    (pathDiffCoords hp m e u v).Nonempty := by
  by_contra hEmpty
  rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
  rcases hex with ⟨j, hj⟩
  by_cases hjlast : j.val = m - 1
  · have hjEq : j = ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := Fin.ext hjlast
    rw [hjEq] at hj
    exact hj hend
  · have hjlt : j.val < m - 1 := by omega
    let jFin : Fin (m - 1) := ⟨j.val, hjlt⟩
    have hjNot : jFin ∉ pathDiffCoords hp m e u v := by
      rw [hEmpty]
      exact Finset.notMem_empty jFin
    simp only [pathDiffCoords, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hjNot
    have hjEq : (⟨jFin.val, Nat.lt_of_lt_pred jFin.isLt⟩ : Fin m) = j := Fin.ext rfl
    rw [hjEq] at hjNot
    exact hj hjNot

private lemma pathMVF_shift_diff_eq {p q m : ℕ} (hp : 2 ≤ p) (hpq : p ∣ q)
    (γ : Fin m → ZMod q) (θ : ZMod q)
    {u v : Fin m → Fin p} (jStar : Fin (m - 1))
    (hupper : ∀ j : Fin m, jStar.val < j.val → u j = v j) (shiftM : Fin p) :
    let hpPos : 0 < p := by omega
    let c : Fin m := ⟨jStar.val + 1, Nat.add_lt_of_lt_sub jStar.isLt⟩
    let u' : Fin m → Fin p := fun j ↦ if j = c then finDigitShift p hpPos shiftM (u c) else u j
    let v' : Fin m → Fin p := fun j ↦ if j = c then finDigitShift p hpPos shiftM (v c) else v j
    (pathMVF p q m (Equiv.refl (Fin m)) γ θ u' -
      pathMVF p q m (Equiv.refl (Fin m)) γ θ v') -
    (pathMVF p q m (Equiv.refl (Fin m)) γ θ u -
      pathMVF p q m (Equiv.refl (Fin m)) γ θ v) =
    -(((q / p : ℕ) : ZMod q) *
      ((((u ⟨jStar.val, Nat.lt_of_lt_pred jStar.isLt⟩).val : ℤ) -
        ((v ⟨jStar.val, Nat.lt_of_lt_pred jStar.isLt⟩).val : ℤ) : ℤ) : ZMod q) *
      ((shiftM.val : ℕ) : ZMod q)) := by
  intro hpPos c u' v'
  have hcEq : u c = v c := hupper c (Nat.lt_succ_self jStar.val)
  let d := u c
  let δ : ZMod q := (((finDigitShift p hpPos shiftM d).val : ℕ) : ZMod q) - ((d.val : ℕ) : ZMod q)
  have hu' : ∀ j : Fin m, ((u' j).val : ZMod q) =
      Function.update (fun i ↦ ((u i).val : ZMod q)) c (((u c).val : ZMod q) + δ) j := by
    intro j
    simp only [u']
    by_cases hjc : j = c
    · subst hjc
      rw [ite_eq_left rfl, Function.update_self]
      simp only [d, δ]
      ring
    · rw [ite_eq_right hjc, Function.update_of_ne hjc]
  have hv' : ∀ j : Fin m, ((v' j).val : ZMod q) =
      Function.update (fun i ↦ ((v i).val : ZMod q)) c (((v c).val : ZMod q) + δ) j := by
    intro j
    simp only [v']
    by_cases hjc : j = c
    · subst hjc
      rw [ite_eq_left rfl, Function.update_self]
      simp only [d, δ, hcEq]
      ring
    · rw [ite_eq_right hjc, Function.update_of_ne hjc]
  simp only [pathMVF_apply]
  have hu'Fun : (fun j : Fin m ↦ ((u' j).val : ZMod q)) =
      Function.update (fun i ↦ ((u i).val : ZMod q)) c (((u c).val : ZMod q) + δ) :=
    funext hu'
  have hv'Fun : (fun j : Fin m ↦ ((v' j).val : ZMod q)) =
      Function.update (fun i ↦ ((v i).val : ZMod q)) c (((v c).val : ZMod q) + δ) :=
    funext hv'
  have hu'Sum : (∑ j : Fin m, γ j * ((u' j).val : ZMod q)) =
      ∑ j : Fin m, γ j * Function.update (fun i ↦ ((u i).val : ZMod q)) c
        (((u c).val : ZMod q) + δ) j :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hu' j]
  have hv'Sum : (∑ j : Fin m, γ j * ((v' j).val : ZMod q)) =
      ∑ j : Fin m, γ j * Function.update (fun i ↦ ((v i).val : ZMod q)) c
        (((v c).val : ZMod q) + δ) j :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hv' j]
  rw [hu'Fun, hv'Fun, hu'Sum, hv'Sum]
  have hlin : (∑ j : Fin m, γ j * Function.update (fun i ↦ ((u i).val : ZMod q)) c
        (((u c).val : ZMod q) + δ) j -
      ∑ j : Fin m, γ j * Function.update (fun i ↦ ((v i).val : ZMod q)) c
        (((v c).val : ZMod q) + δ) j) -
      (∑ j : Fin m, γ j * ((u j).val : ZMod q) - ∑ j : Fin m, γ j * ((v j).val : ZMod q)) = 0 := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hjc : j = c
    · subst hjc
      rw [Function.update_self, Function.update_self]
      ring
    · rw [Function.update_of_ne hjc, Function.update_of_ne hjc]
      ring
  have hquad :
      (pathQuadForm p q m (Equiv.refl (Fin m))
          (Function.update (fun i ↦ ((u i).val : ZMod q)) c (((u c).val : ZMod q) + δ)) -
        pathQuadForm p q m (Equiv.refl (Fin m))
          (Function.update (fun i ↦ ((v i).val : ZMod q)) c (((v c).val : ZMod q) + δ))) -
      (pathQuadForm p q m (Equiv.refl (Fin m)) (fun i ↦ ((u i).val : ZMod q)) -
        pathQuadForm p q m (Equiv.refl (Fin m)) (fun i ↦ ((v i).val : ZMod q))) =
      ((q / p : ℕ) : ZMod q) *
        (((u ⟨jStar.val, Nat.lt_of_lt_pred jStar.isLt⟩).val : ZMod q) -
          ((v ⟨jStar.val, Nat.lt_of_lt_pred jStar.isLt⟩).val : ZMod q)) * δ := by
    simp only [pathQuadForm_def, Equiv.refl_apply, ← mul_sub, ← Finset.sum_sub_distrib]
    have hterm : ∀ i : Fin (m - 1),
        (Function.update (fun r ↦ ((u r).val : ZMod q)) c (((u c).val : ZMod q) + δ)
            ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ *
          Function.update (fun r ↦ ((u r).val : ZMod q)) c (((u c).val : ZMod q) + δ)
            ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ -
          Function.update (fun r ↦ ((v r).val : ZMod q)) c (((v c).val : ZMod q) + δ)
            ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ *
          Function.update (fun r ↦ ((v r).val : ZMod q)) c (((v c).val : ZMod q) + δ)
            ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩) -
        (((u ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩).val : ZMod q) *
          ((u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩).val : ZMod q) -
          ((v ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩).val : ZMod q) *
          ((v ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩).val : ZMod q)) =
        if i = jStar then
          (((u ⟨jStar.val, Nat.lt_of_lt_pred jStar.isLt⟩).val : ZMod q) -
            ((v ⟨jStar.val, Nat.lt_of_lt_pred jStar.isLt⟩).val : ZMod q)) * δ
        else 0 := by
      intro i
      by_cases hij : i = jStar
      · subst hij
        have hne0 : (⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ : Fin m) ≠ c := by
          intro h
          have hval := congrArg Fin.val h
          simp only [c] at hval
          omega
        have heq1 : (⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ : Fin m) = c := Fin.ext rfl
        rw [ite_eq_left rfl, Function.update_of_ne hne0, Function.update_of_ne hne0,
          heq1, Function.update_self, Function.update_self]
        ring
      · rw [ite_eq_right hij]
        have hne1 : (⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ : Fin m) ≠ c := by
          intro h
          apply hij
          ext
          exact Nat.succ_inj.mp (congrArg Fin.val h)
        by_cases heq0 : (⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ : Fin m) = c
        · have hup : jStar.val < (⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ : Fin m).val := by
            have hval := congrArg Fin.val heq0
            simp only [c] at hval
            simp only
            omega
          have huvNext : u ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ =
              v ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ :=
            hupper ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ hup
          rw [heq0, Function.update_self, Function.update_self,
            Function.update_of_ne hne1, Function.update_of_ne hne1, huvNext]
          ring
        · rw [Function.update_of_ne heq0, Function.update_of_ne heq0,
            Function.update_of_ne hne1, Function.update_of_ne hne1]
          ring
    rw [Finset.sum_congr rfl (fun i _ ↦ hterm i), Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_univ jStar)]
    ring
  have hsubTotal :
      (pathQuadForm p q m (Equiv.refl (Fin m))
          (Function.update (fun i ↦ ((u i).val : ZMod q)) c (((u c).val : ZMod q) + δ)) +
        ∑ j : Fin m, γ j * Function.update (fun i ↦ ((u i).val : ZMod q)) c
          (((u c).val : ZMod q) + δ) j + θ -
        (pathQuadForm p q m (Equiv.refl (Fin m))
          (Function.update (fun i ↦ ((v i).val : ZMod q)) c (((v c).val : ZMod q) + δ)) +
        ∑ j : Fin m, γ j * Function.update (fun i ↦ ((v i).val : ZMod q)) c
          (((v c).val : ZMod q) + δ) j + θ)) -
      (pathQuadForm p q m (Equiv.refl (Fin m)) (fun i ↦ ((u i).val : ZMod q)) +
        ∑ j : Fin m, γ j * ((u j).val : ZMod q) + θ -
        (pathQuadForm p q m (Equiv.refl (Fin m)) (fun i ↦ ((v i).val : ZMod q)) +
        ∑ j : Fin m, γ j * ((v j).val : ZMod q) + θ)) =
      ((pathQuadForm p q m (Equiv.refl (Fin m))
          (Function.update (fun i ↦ ((u i).val : ZMod q)) c (((u c).val : ZMod q) + δ)) -
        pathQuadForm p q m (Equiv.refl (Fin m))
          (Function.update (fun i ↦ ((v i).val : ZMod q)) c (((v c).val : ZMod q) + δ))) -
      (pathQuadForm p q m (Equiv.refl (Fin m)) (fun i ↦ ((u i).val : ZMod q)) -
        pathQuadForm p q m (Equiv.refl (Fin m)) (fun i ↦ ((v i).val : ZMod q)))) +
      ((∑ j : Fin m, γ j * Function.update (fun i ↦ ((u i).val : ZMod q)) c
          (((u c).val : ZMod q) + δ) j -
        ∑ j : Fin m, γ j * Function.update (fun i ↦ ((v i).val : ZMod q)) c
          (((v c).val : ZMod q) + δ) j) -
        (∑ j : Fin m, γ j * ((u j).val : ZMod q) - ∑ j : Fin m, γ j * ((v j).val : ZMod q))) := by
    ring
  rw [hsubTotal, hquad, hlin, add_zero]
  have hmul := mul_div_zmod_sub_shiftDigit hpPos hpq d shiftM
  calc ((q / p : ℕ) : ZMod q) *
        (((u ⟨jStar.val, Nat.lt_of_lt_pred jStar.isLt⟩).val : ZMod q) -
          ((v ⟨jStar.val, Nat.lt_of_lt_pred jStar.isLt⟩).val : ZMod q)) * δ
      = (((u ⟨jStar.val, Nat.lt_of_lt_pred jStar.isLt⟩).val : ZMod q) -
          ((v ⟨jStar.val, Nat.lt_of_lt_pred jStar.isLt⟩).val : ZMod q)) *
          (((q / p : ℕ) : ZMod q) * δ) := by ring
    _ = (((u ⟨jStar.val, Nat.lt_of_lt_pred jStar.isLt⟩).val : ZMod q) -
          ((v ⟨jStar.val, Nat.lt_of_lt_pred jStar.isLt⟩).val : ZMod q)) *
          (-(((q / p : ℕ) : ZMod q) * ((shiftM.val : ℕ) : ZMod q))) := by rw [hmul]
    _ = -(((q / p : ℕ) : ZMod q) *
          ((((u ⟨jStar.val, Nat.lt_of_lt_pred jStar.isLt⟩).val : ℤ) -
            ((v ⟨jStar.val, Nat.lt_of_lt_pred jStar.isLt⟩).val : ℤ) : ℤ) : ZMod q) *
          ((shiftM.val : ℕ) : ZMod q)) := by
        push_cast
        ring

private noncomputable def midPivotCoord {p k r : ℕ} (hp : 0 < p) (sz : Fin k → ℕ)
    (hsz : ∀ i, 1 ≤ sz i)
    (π : (Σ i : Fin k, Fin (sz i)) ≃ Fin (∑ i : Fin k, sz i))
    (IJ : Fin (p ^ ((∑ i : Fin k, sz i) + r)) × Fin (p ^ ((∑ i : Fin k, sz i) + r)))
    (htop : (radixSplitEquiv p (∑ i : Fin k, sz i) r hp IJ.1).1 ≠
      (radixSplitEquiv p (∑ i : Fin k, sz i) r hp IJ.2).1)
    (hnoEnd : ¬ ∃ i : Fin k,
      bigEndianDigit p ((∑ a : Fin k, sz a) + r) hp IJ.1
          (Fin.castAdd r (π ⟨i, ⟨sz i - 1, Nat.sub_lt (hsz i) zero_lt_one⟩⟩)) ≠
        bigEndianDigit p ((∑ a : Fin k, sz a) + r) hp IJ.2
          (Fin.castAdd r (π ⟨i, ⟨sz i - 1, Nat.sub_lt (hsz i) zero_lt_one⟩⟩))) :
    Fin ((∑ i : Fin k, sz i) + r) :=
  let hP := topDiffPaths_nonempty hp sz π htop
  let iStar : Fin k := (topDiffPaths hp sz π
    (radixSplitEquiv p (∑ i : Fin k, sz i) r hp IJ.1).1
    (radixSplitEquiv p (∑ i : Fin k, sz i) r hp IJ.2).1).min' hP
  have hiSpec : ∃ j : Fin (sz iStar),
      bigEndianDigit p ((∑ i : Fin k, sz i) + r) hp IJ.1 (Fin.castAdd r (π ⟨iStar, j⟩)) ≠
        bigEndianDigit p ((∑ i : Fin k, sz i) + r) hp IJ.2 (Fin.castAdd r (π ⟨iStar, j⟩)) :=
    (topDiffPaths_mem_iff hp sz π IJ.1 IJ.2 iStar).mp (Finset.min'_mem _ hP)
  have hend : bigEndianDigit p ((∑ i : Fin k, sz i) + r) hp IJ.1
        (Fin.castAdd r (π ⟨iStar, ⟨sz iStar - 1, Nat.sub_lt (hsz iStar) zero_lt_one⟩⟩)) =
      bigEndianDigit p ((∑ i : Fin k, sz i) + r) hp IJ.2
        (Fin.castAdd r (π ⟨iStar, ⟨sz iStar - 1, Nat.sub_lt (hsz iStar) zero_lt_one⟩⟩)) := by
    by_contra hne
    exact hnoEnd ⟨iStar, hne⟩
  let hC := pathDiffCoords_nonempty hp (hsz iStar)
    (fun j : Fin (sz iStar) ↦ Fin.castAdd r (π ⟨iStar, j⟩)) hiSpec hend
  let jStar : Fin (sz iStar - 1) := (pathDiffCoords hp (sz iStar)
    (fun j : Fin (sz iStar) ↦ Fin.castAdd r (π ⟨iStar, j⟩)) IJ.1 IJ.2).max' hC
  Fin.castAdd r (π ⟨iStar, ⟨jStar.val + 1, Nat.add_lt_of_lt_sub jStar.isLt⟩⟩)

private lemma bigEndianDigit_shift_block {p k r : ℕ} (hp : 0 < p) (sz : Fin k → ℕ)
    (π : (Σ i : Fin k, Fin (sz i)) ≃ Fin (∑ i : Fin k, sz i))
    (I : Fin (p ^ ((∑ i : Fin k, sz i) + r))) (iStar : Fin k) (j1 : Fin (sz iStar))
    (m : Fin p) :
    (fun j : Fin (sz iStar) ↦
      bigEndianDigit p ((∑ a : Fin k, sz a) + r) hp
        (shiftDigitEquiv p ((∑ a : Fin k, sz a) + r) hp (Fin.castAdd r (π ⟨iStar, j1⟩)) m I)
        (Fin.castAdd r (π ⟨iStar, j⟩))) =
    fun j : Fin (sz iStar) ↦
      if j = j1 then
        finDigitShift p hp m
          (bigEndianDigit p ((∑ a : Fin k, sz a) + r) hp I (Fin.castAdd r (π ⟨iStar, j1⟩)))
      else
        bigEndianDigit p ((∑ a : Fin k, sz a) + r) hp I (Fin.castAdd r (π ⟨iStar, j⟩)) := by
  ext j
  rw [bigEndianDigit_shiftDigitEquiv]
  by_cases hjj : j = j1
  · subst hjj
    rw [ite_eq_left rfl, ite_eq_left rfl]
  · have hne : Fin.castAdd r (π ⟨iStar, j⟩) ≠ Fin.castAdd r (π ⟨iStar, j1⟩) := by
      intro heq
      have hpi := Fin.castAdd_inj.mp heq
      have hsig : (⟨iStar, j⟩ : Σ a : Fin k, Fin (sz a)) = ⟨iStar, j1⟩ := π.injective hpi
      exact hjj (eq_of_heq (Sigma.ext_iff.mp hsig).2)
    rw [ite_eq_right hne, ite_eq_right hjj]

private lemma bigEndianDigit_shift_other_block {p k r : ℕ} (hp : 0 < p) (sz : Fin k → ℕ)
    (π : (Σ i : Fin k, Fin (sz i)) ≃ Fin (∑ i : Fin k, sz i))
    (I : Fin (p ^ ((∑ i : Fin k, sz i) + r))) {i iStar : Fin k} (hii : i ≠ iStar)
    (j1 : Fin (sz iStar)) (m : Fin p) :
    (fun j : Fin (sz i) ↦
      bigEndianDigit p ((∑ a : Fin k, sz a) + r) hp
        (shiftDigitEquiv p ((∑ a : Fin k, sz a) + r) hp (Fin.castAdd r (π ⟨iStar, j1⟩)) m I)
        (Fin.castAdd r (π ⟨i, j⟩))) =
    fun j : Fin (sz i) ↦
      bigEndianDigit p ((∑ a : Fin k, sz a) + r) hp I (Fin.castAdd r (π ⟨i, j⟩)) := by
  ext j
  rw [bigEndianDigit_shiftDigitEquiv]
  have hne : Fin.castAdd r (π ⟨i, j⟩) ≠ Fin.castAdd r (π ⟨iStar, j1⟩) := by
    intro heq
    have hpi := Fin.castAdd_inj.mp heq
    have hsig : (⟨i, j⟩ : Σ a : Fin k, Fin (sz a)) = ⟨iStar, j1⟩ := π.injective hpi
    exact hii (Sigma.ext_iff.mp hsig).1
  rw [ite_eq_right hne]

private lemma pathMVF_shift_term_eq {p q k r : ℕ} (hp : 2 ≤ p) (hpq : p ∣ q)
    (sz : Fin k → ℕ)
    (π : (Σ i : Fin k, Fin (sz i)) ≃ Fin (∑ i : Fin k, sz i))
    (γ : Fin (∑ i : Fin k, sz i) → ZMod q) (θ : Fin k → ZMod q)
    (I J : Fin (p ^ ((∑ i : Fin k, sz i) + r)))
    (iStar : Fin k) (jStar : Fin (sz iStar - 1))
    (hupper : ∀ j : Fin (sz iStar), jStar.val < j.val →
      bigEndianDigit p ((∑ a : Fin k, sz a) + r) (by omega) I (Fin.castAdd r (π ⟨iStar, j⟩)) =
        bigEndianDigit p ((∑ a : Fin k, sz a) + r) (by omega) J (Fin.castAdd r (π ⟨iStar, j⟩)))
    (m : Fin p) (i : Fin k) :
    let hpPos : 0 < p := by omega
    let j0 : Fin (sz iStar) := ⟨jStar.val, Nat.lt_of_lt_pred jStar.isLt⟩
    let j1 : Fin (sz iStar) := ⟨jStar.val + 1, Nat.add_lt_of_lt_sub jStar.isLt⟩
    let c : Fin ((∑ a : Fin k, sz a) + r) := Fin.castAdd r (π ⟨iStar, j1⟩)
    let kZ : ℤ :=
      ((bigEndianDigit p ((∑ a : Fin k, sz a) + r) hpPos I
          (Fin.castAdd r (π ⟨iStar, j0⟩))).val : ℤ) -
        ((bigEndianDigit p ((∑ a : Fin k, sz a) + r) hpPos J
          (Fin.castAdd r (π ⟨iStar, j0⟩))).val : ℤ)
    (pathMVF p q (sz i) (Equiv.refl (Fin (sz i))) (fun j ↦ γ (π ⟨i, j⟩)) (θ i)
        (fun j ↦ bigEndianDigit p ((∑ a : Fin k, sz a) + r) hpPos
          (shiftDigitEquiv p ((∑ a : Fin k, sz a) + r) hpPos c m I)
          (Fin.castAdd r (π ⟨i, j⟩))) -
      pathMVF p q (sz i) (Equiv.refl (Fin (sz i))) (fun j ↦ γ (π ⟨i, j⟩)) (θ i)
        (fun j ↦ bigEndianDigit p ((∑ a : Fin k, sz a) + r) hpPos
          (shiftDigitEquiv p ((∑ a : Fin k, sz a) + r) hpPos c m J)
          (Fin.castAdd r (π ⟨i, j⟩)))) -
    (pathMVF p q (sz i) (Equiv.refl (Fin (sz i))) (fun j ↦ γ (π ⟨i, j⟩)) (θ i)
        (fun j ↦ bigEndianDigit p ((∑ a : Fin k, sz a) + r) hpPos I
          (Fin.castAdd r (π ⟨i, j⟩))) -
      pathMVF p q (sz i) (Equiv.refl (Fin (sz i))) (fun j ↦ γ (π ⟨i, j⟩)) (θ i)
        (fun j ↦ bigEndianDigit p ((∑ a : Fin k, sz a) + r) hpPos J
          (Fin.castAdd r (π ⟨i, j⟩)))) =
    if i = iStar then
      -(((q / p : ℕ) : ZMod q) * ((kZ : ZMod q) * ((m.val : ℕ) : ZMod q)))
    else 0 := by
  intro hpPos j0 j1 c kZ
  by_cases hii : i = iStar
  · subst hii
    rw [ite_eq_left rfl, bigEndianDigit_shift_block hpPos sz π I i j1 m,
      bigEndianDigit_shift_block hpPos sz π J i j1 m]
    have hstep := pathMVF_shift_diff_eq hp hpq
      (fun j ↦ γ (π ⟨i, j⟩)) (θ i) jStar hupper m
    simpa only [j1, j0, kZ, mul_assoc] using hstep
  · rw [ite_eq_right hii,
      bigEndianDigit_shift_other_block hpPos sz π I hii j1 m,
      bigEndianDigit_shift_other_block hpPos sz π J hii j1 m, sub_self]

private lemma sum_endDiff_orbit_eq_zero {p q k r : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : p ∣ q)
    (sz : Fin k → ℕ) (hsz : ∀ i, 1 ≤ sz i)
    (π : (Σ i : Fin k, Fin (sz i)) ≃ Fin (∑ i : Fin k, sz i))
    (γ : Fin (∑ i : Fin k, sz i) → ZMod q) (θ : Fin k → ZMod q)
    (s t : Fin (p ^ (k + r)))
    (S_end : Finset (Fin (p ^ ((∑ i : Fin k, sz i) + r)) × Fin (p ^ ((∑ i : Fin k, sz i) + r))))
    (hS : ∀ IJ ∈ S_end, ∃ i : Fin k,
      bigEndianDigit p ((∑ a : Fin k, sz a) + r) (by omega) IJ.1
          (Fin.castAdd r (π ⟨i, ⟨sz i - 1, Nat.sub_lt (hsz i) zero_lt_one⟩⟩)) ≠
        bigEndianDigit p ((∑ a : Fin k, sz a) + r) (by omega) IJ.2
          (Fin.castAdd r (π ⟨i, ⟨sz i - 1, Nat.sub_lt (hsz i) zero_lt_one⟩⟩))) :
    let hpPos : 0 < p := by omega
    let hqPos : 0 < q := by omega
    (∑ β : Fin (p ^ k), ∑ IJ ∈ S_end,
      multiPathCode p q k r hpPos hqPos sz hsz π γ θ 0 s β IJ.1 *
        star (multiPathCode p q k r hpPos hqPos sz hsz π γ θ 0 t β IJ.2)) = 0 := by
  intro hpPos hqPos
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun IJ hIJ ↦ ?_
  rcases hS IJ hIJ with ⟨i₀, hi₀⟩
  let vEnd : Fin ((∑ i : Fin k, sz i) + r) :=
    Fin.castAdd r (π ⟨i₀, ⟨sz i₀ - 1, Nat.sub_lt (hsz i₀) zero_lt_one⟩⟩)
  refine sum_eq_zero_of_fin_orbit hpPos Finset.univ
    (fun β : Fin (p ^ k) ↦
      multiPathCode p q k r hpPos hqPos sz hsz π γ θ 0 s β IJ.1 *
        star (multiPathCode p q k r hpPos hqPos sz hsz π γ θ 0 t β IJ.2))
    (fun m β ↦ shiftDigitEquiv p k hpPos i₀ m β)
    (fun _ _ _ ↦ Finset.mem_univ _)
    (fun m _ _ _ _ hEq ↦ (shiftDigitEquiv p k hpPos i₀ m).injective hEq)
    (fun β _ ↦ ?_)
  have hterm : ∀ m : Fin p,
      multiPathCode p q k r hpPos hqPos sz hsz π γ θ 0 s
          (shiftDigitEquiv p k hpPos i₀ m β) IJ.1 *
        star (multiPathCode p q k r hpPos hqPos sz hsz π γ θ 0 t
          (shiftDigitEquiv p k hpPos i₀ m β) IJ.2) =
      rootOfUnity q hqPos
        (multiPathMVF p q k r hpPos sz hsz π γ θ 0 s (shiftDigitEquiv p k hpPos i₀ m β)
          (bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos IJ.1) -
        multiPathMVF p q k r hpPos sz hsz π γ θ 0 t (shiftDigitEquiv p k hpPos i₀ m β)
          (bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos IJ.2)) := by
    intro m
    rw [multiPathCode_apply, multiPathCode_apply, mvfChar_apply, mvfChar_apply,
      rootOfUnity_mul_star hqPos]
  rw [Finset.sum_congr rfl (fun m _ ↦ hterm m)]
  set baseDiff : ZMod q :=
    multiPathMVF p q k r hpPos sz hsz π γ θ 0 s β
        (bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos IJ.1) -
      multiPathMVF p q k r hpPos sz hsz π γ θ 0 t β
        (bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos IJ.2)
  let kZ : ℤ :=
    ((bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos IJ.1 vEnd).val : ℤ) -
      ((bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos IJ.2 vEnd).val : ℤ)
  have hkNotDvd : ¬ ((p : ℤ) ∣ kZ) := not_dvd_sub_fin_val hi₀
  refine sum_rootOfUnity_sub_mul_div_eq_zero hp hq hpq baseDiff hkNotDvd fun m ↦ ?_
  let d := bigEndianDigit p k hpPos β i₀
  let δ : ZMod q := (((finDigitShift p hpPos m d).val : ℕ) : ZMod q) - ((d.val : ℕ) : ZMod q)
  have hstep :
      (multiPathMVF p q k r hpPos sz hsz π γ θ 0 s (shiftDigitEquiv p k hpPos i₀ m β)
          (bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos IJ.1) -
        multiPathMVF p q k r hpPos sz hsz π γ θ 0 t (shiftDigitEquiv p k hpPos i₀ m β)
          (bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos IJ.2)) - baseDiff =
      ((q / p : ℕ) : ZMod q) *
        (((bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos IJ.1 vEnd).val : ZMod q) -
          ((bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos IJ.2 vEnd).val : ZMod q)) * δ := by
    simp only [baseDiff, multiPathMVF_apply, mvfDirectSum_apply, Pi.zero_apply, add_zero]
    rw [add_sub_add_comm, add_sub_add_comm, multiPathBaseMVF_sub_eq, multiPathBaseMVF_sub_eq]
    have htermB : ∀ i : Fin k,
        (((bigEndianDigit p k hpPos (shiftDigitEquiv p k hpPos i₀ m β) i).val : ZMod q) -
          ((bigEndianDigit p k hpPos β i).val : ZMod q)) *
        (((bigEndianDigit p ((∑ a : Fin k, sz a) + r) hpPos IJ.1
            (Fin.castAdd r (π ⟨i, ⟨sz i - 1, Nat.sub_lt (hsz i) zero_lt_one⟩⟩))).val : ZMod q) -
          ((bigEndianDigit p ((∑ a : Fin k, sz a) + r) hpPos IJ.2
            (Fin.castAdd r (π ⟨i, ⟨sz i - 1, Nat.sub_lt (hsz i) zero_lt_one⟩⟩))).val : ZMod q)) =
        if i = i₀ then
          δ * (((bigEndianDigit p ((∑ a : Fin k, sz a) + r) hpPos IJ.1 vEnd).val : ZMod q) -
            ((bigEndianDigit p ((∑ a : Fin k, sz a) + r) hpPos IJ.2 vEnd).val : ZMod q))
        else 0 := by
      intro i
      rw [bigEndianDigit_shiftDigitEquiv]
      by_cases hii₀ : i = i₀
      · subst hii₀
        rw [ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right hii₀, ite_eq_right hii₀, sub_self, zero_mul]
    have hsumB :
        (∑ i : Fin k,
          (((bigEndianDigit p k hpPos (shiftDigitEquiv p k hpPos i₀ m β) i).val : ZMod q) -
            ((bigEndianDigit p k hpPos β i).val : ZMod q)) *
          (((bigEndianDigit p ((∑ a : Fin k, sz a) + r) hpPos IJ.1
              (Fin.castAdd r (π ⟨i, ⟨sz i - 1,
                Nat.sub_lt (hsz i) zero_lt_one⟩⟩))).val : ZMod q) -
            ((bigEndianDigit p ((∑ a : Fin k, sz a) + r) hpPos IJ.2
              (Fin.castAdd r (π ⟨i, ⟨sz i - 1,
                Nat.sub_lt (hsz i) zero_lt_one⟩⟩))).val : ZMod q))) =
        δ * (((bigEndianDigit p ((∑ a : Fin k, sz a) + r) hpPos IJ.1 vEnd).val : ZMod q) -
          ((bigEndianDigit p ((∑ a : Fin k, sz a) + r) hpPos IJ.2 vEnd).val : ZMod q)) := by
      rw [Finset.sum_congr rfl (fun i _ ↦ htermB i), Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_univ i₀)]
    set L1 : ZMod q := ∑ i : Fin k,
      (((bigEndianDigit p k hpPos ((radixSplitEquiv p k r hpPos s).1) i).val : ZMod q) *
          ((bigEndianDigit p ((∑ a : Fin k, sz a) + r) hpPos IJ.1
            (Fin.castAdd r (π ⟨i, ⟨0, hsz i⟩⟩))).val : ZMod q) -
        ((bigEndianDigit p k hpPos ((radixSplitEquiv p k r hpPos t).1) i).val : ZMod q) *
          ((bigEndianDigit p ((∑ a : Fin k, sz a) + r) hpPos IJ.2
            (Fin.castAdd r (π ⟨i, ⟨0, hsz i⟩⟩))).val : ZMod q) +
        (((bigEndianDigit p k hpPos
            (shiftDigitEquiv p k hpPos i₀ m β) i).val : ZMod q) *
            ((bigEndianDigit p ((∑ a : Fin k, sz a) + r) hpPos IJ.1
              (Fin.castAdd r (π ⟨i, ⟨sz i - 1,
                Nat.sub_lt (hsz i) zero_lt_one⟩⟩))).val : ZMod q) -
          ((bigEndianDigit p k hpPos
            (shiftDigitEquiv p k hpPos i₀ m β) i).val : ZMod q) *
            ((bigEndianDigit p ((∑ a : Fin k, sz a) + r) hpPos IJ.2
              (Fin.castAdd r (π ⟨i, ⟨sz i - 1,
                Nat.sub_lt (hsz i) zero_lt_one⟩⟩))).val : ZMod q)))
    set L2 : ZMod q := ∑ i : Fin k,
      (((bigEndianDigit p k hpPos ((radixSplitEquiv p k r hpPos s).1) i).val : ZMod q) *
          ((bigEndianDigit p ((∑ a : Fin k, sz a) + r) hpPos IJ.1
            (Fin.castAdd r (π ⟨i, ⟨0, hsz i⟩⟩))).val : ZMod q) -
        ((bigEndianDigit p k hpPos ((radixSplitEquiv p k r hpPos t).1) i).val : ZMod q) *
          ((bigEndianDigit p ((∑ a : Fin k, sz a) + r) hpPos IJ.2
            (Fin.castAdd r (π ⟨i, ⟨0, hsz i⟩⟩))).val : ZMod q) +
        (((bigEndianDigit p k hpPos β i).val : ZMod q) *
            ((bigEndianDigit p ((∑ a : Fin k, sz a) + r) hpPos IJ.1
              (Fin.castAdd r (π ⟨i, ⟨sz i - 1,
                Nat.sub_lt (hsz i) zero_lt_one⟩⟩))).val : ZMod q) -
          ((bigEndianDigit p k hpPos β i).val : ZMod q) *
            ((bigEndianDigit p ((∑ a : Fin k, sz a) + r) hpPos IJ.2
              (Fin.castAdd r (π ⟨i, ⟨sz i - 1,
                Nat.sub_lt (hsz i) zero_lt_one⟩⟩))).val : ZMod q)))
    have hdiffSub : L1 - L2 =
        δ * (((bigEndianDigit p ((∑ a : Fin k, sz a) + r) hpPos IJ.1 vEnd).val : ZMod q) -
          ((bigEndianDigit p ((∑ a : Fin k, sz a) + r) hpPos IJ.2 vEnd).val : ZMod q)) := by
      rw [← Finset.sum_sub_distrib, ← hsumB]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    set P1 := ∑ i : Fin k,
      (pathMVF p q (sz i) (Equiv.refl (Fin (sz i))) (fun j ↦ γ (π ⟨i, j⟩)) (θ i)
          (fun j ↦ bigEndianDigit p ((∑ a : Fin k, sz a) + r) hpPos IJ.1
            (Fin.castAdd r (π ⟨i, j⟩))) -
        pathMVF p q (sz i) (Equiv.refl (Fin (sz i))) (fun j ↦ γ (π ⟨i, j⟩)) (θ i)
          (fun j ↦ bigEndianDigit p ((∑ a : Fin k, sz a) + r) hpPos IJ.2
            (Fin.castAdd r (π ⟨i, j⟩))))
    set W1 := walshMVF p q r hpPos (radixSplitEquiv p k r hpPos s).2
        (fun j ↦ bigEndianDigit p ((∑ a : Fin k, sz a) + r) hpPos IJ.1
          (Fin.natAdd (∑ a : Fin k, sz a) j)) -
      walshMVF p q r hpPos (radixSplitEquiv p k r hpPos t).2
        (fun j ↦ bigEndianDigit p ((∑ a : Fin k, sz a) + r) hpPos IJ.2
          (Fin.natAdd (∑ a : Fin k, sz a) j))
    have hlinEq :
        (P1 + ((q / p : ℕ) : ZMod q) * L1 + W1) -
          (P1 + ((q / p : ℕ) : ZMod q) * L2 + W1) =
        ((q / p : ℕ) : ZMod q) * (L1 - L2) := by
      ring
    rw [hlinEq, hdiffSub]
    ring
  have hmul := mul_div_zmod_sub_shiftDigit hpPos hpq d m
  have hscaled :
      ((q / p : ℕ) : ZMod q) *
        (((bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos IJ.1 vEnd).val : ZMod q) -
          ((bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos IJ.2 vEnd).val : ZMod q)) * δ =
      -(((q / p : ℕ) : ZMod q) * ((kZ : ZMod q) * ((m.val : ℕ) : ZMod q))) := by
    calc ((q / p : ℕ) : ZMod q) *
          (((bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos IJ.1 vEnd).val : ZMod q) -
            ((bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos IJ.2 vEnd).val : ZMod q)) * δ
        = (((bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos IJ.1 vEnd).val : ZMod q) -
            ((bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos IJ.2 vEnd).val : ZMod q)) *
            (((q / p : ℕ) : ZMod q) * δ) := by ring
      _ = (((bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos IJ.1 vEnd).val : ZMod q) -
            ((bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos IJ.2 vEnd).val : ZMod q)) *
            (-(((q / p : ℕ) : ZMod q) * ((m.val : ℕ) : ZMod q))) := by rw [hmul]
      _ = -(((q / p : ℕ) : ZMod q) * ((kZ : ZMod q) * ((m.val : ℕ) : ZMod q))) := by
          simp only [kZ]
          push_cast
          ring
  rw [← sub_add_cancel
    (multiPathMVF p q k r hpPos sz hsz π γ θ 0 s (shiftDigitEquiv p k hpPos i₀ m β)
        (bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos IJ.1) -
      multiPathMVF p q k r hpPos sz hsz π γ θ 0 t (shiftDigitEquiv p k hpPos i₀ m β)
        (bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos IJ.2)) baseDiff,
    hstep, hscaled]
  ring

end RadixAndPathHelpers

/-! ### Multi-Path Type-II ZCCS and Complete Complementary Code Theorems -/

section ZCCSAndCCCTheorems

/-- Vanishing of the correlation sum over all pairs $(I, J)$ with $I - J = \tau$ and distinct
upper-$n$ path blocks $I_{\mathrm{top}} \neq J_{\mathrm{top}}$ for
`PaperLib.InformationTheory.multiPathCode`. -/
theorem codeCrossCorr_multiPathCode_eq_zero_of_top_ne {p q k r : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : p ∣ q)
    (sz : Fin k → ℕ) (hsz : ∀ i, 1 ≤ sz i)
    (π : (Σ i : Fin k, Fin (sz i)) ≃ Fin (∑ i : Fin k, sz i))
    (γ : Fin (∑ i : Fin k, sz i) → ZMod q) (θ : Fin k → ZMod q)
    (g : (Fin k → Fin p) → ZMod q) (s t : Fin (p ^ (k + r))) (τ : ℤ) :
    let hpPos : 0 < p := by omega
    let hqPos : 0 < q := by omega
    (∑ β : Fin (p ^ k),
      ∑ IJ ∈ Finset.univ.filter
          (fun IJ : Fin (p ^ ((∑ i : Fin k, sz i) + r)) ×
              Fin (p ^ ((∑ i : Fin k, sz i) + r)) ↦
            (IJ.1 : ℤ) - (IJ.2 : ℤ) = τ ∧
              (radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos IJ.1).1 ≠
                (radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos IJ.2).1),
        multiPathCode p q k r hpPos hqPos sz hsz π γ θ g s β IJ.1 *
          star (multiPathCode p q k r hpPos hqPos sz hsz π γ θ g t β IJ.2)) = 0 := by
  classical
  intro hpPos hqPos
  have hzeroOff :
      (∑ β : Fin (p ^ k),
        ∑ IJ ∈ Finset.univ.filter
            (fun IJ : Fin (p ^ ((∑ i : Fin k, sz i) + r)) ×
                Fin (p ^ ((∑ i : Fin k, sz i) + r)) ↦
              (IJ.1 : ℤ) - (IJ.2 : ℤ) = τ ∧
                (radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos IJ.1).1 ≠
                  (radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos IJ.2).1),
          multiPathCode p q k r hpPos hqPos sz hsz π γ θ g s β IJ.1 *
            star (multiPathCode p q k r hpPos hqPos sz hsz π γ θ g t β IJ.2)) =
      ∑ β : Fin (p ^ k),
        ∑ IJ ∈ Finset.univ.filter
            (fun IJ : Fin (p ^ ((∑ i : Fin k, sz i) + r)) ×
                Fin (p ^ ((∑ i : Fin k, sz i) + r)) ↦
              (IJ.1 : ℤ) - (IJ.2 : ℤ) = τ ∧
                (radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos IJ.1).1 ≠
                  (radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos IJ.2).1),
          multiPathCode p q k r hpPos hqPos sz hsz π γ θ 0 s β IJ.1 *
            star (multiPathCode p q k r hpPos hqPos sz hsz π γ θ 0 t β IJ.2) := by
    refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun IJ _ ↦ ?_
    exact multiPathCode_mul_star_zero_offset hpPos hqPos sz hsz π γ θ g s t β IJ.1 IJ.2
  rw [hzeroOff]
  let S : Finset (Fin (p ^ ((∑ i : Fin k, sz i) + r)) ×
      Fin (p ^ ((∑ i : Fin k, sz i) + r))) :=
    Finset.univ.filter
      (fun IJ : Fin (p ^ ((∑ i : Fin k, sz i) + r)) ×
          Fin (p ^ ((∑ i : Fin k, sz i) + r)) ↦
        (IJ.1 : ℤ) - (IJ.2 : ℤ) = τ ∧
          (radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos IJ.1).1 ≠
            (radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos IJ.2).1)
  let hasEnd : Fin (p ^ ((∑ i : Fin k, sz i) + r)) ×
      Fin (p ^ ((∑ i : Fin k, sz i) + r)) → Prop := fun IJ ↦
    ∃ i : Fin k,
      bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos IJ.1
          (Fin.castAdd r (π ⟨i, ⟨sz i - 1, Nat.sub_lt (hsz i) zero_lt_one⟩⟩)) ≠
        bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos IJ.2
          (Fin.castAdd r (π ⟨i, ⟨sz i - 1, Nat.sub_lt (hsz i) zero_lt_one⟩⟩))
  let S_end := S.filter hasEnd
  let S_mid := S.filter (fun IJ ↦ ¬ hasEnd IJ)
  have hdisj : Disjoint S_end S_mid :=
    Finset.disjoint_left.mpr fun IJ h1 h2 ↦
      (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hsplitS :
      (∑ β : Fin (p ^ k), ∑ IJ ∈ S,
        multiPathCode p q k r hpPos hqPos sz hsz π γ θ 0 s β IJ.1 *
          star (multiPathCode p q k r hpPos hqPos sz hsz π γ θ 0 t β IJ.2)) =
      (∑ β : Fin (p ^ k), ∑ IJ ∈ S_end,
        multiPathCode p q k r hpPos hqPos sz hsz π γ θ 0 s β IJ.1 *
          star (multiPathCode p q k r hpPos hqPos sz hsz π γ θ 0 t β IJ.2)) +
      (∑ β : Fin (p ^ k), ∑ IJ ∈ S_mid,
        multiPathCode p q k r hpPos hqPos sz hsz π γ θ 0 s β IJ.1 *
          star (multiPathCode p q k r hpPos hqPos sz hsz π γ θ 0 t β IJ.2)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    have hunion : S_end ∪ S_mid = S := by
      ext IJ
      simp only [S_end, S_mid, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [← Finset.sum_union hdisj, hunion]
  have hEndZero :
      (∑ β : Fin (p ^ k), ∑ IJ ∈ S_end,
        multiPathCode p q k r hpPos hqPos sz hsz π γ θ 0 s β IJ.1 *
          star (multiPathCode p q k r hpPos hqPos sz hsz π γ θ 0 t β IJ.2)) = 0 :=
    sum_endDiff_orbit_eq_zero hp hq hpq sz hsz π γ θ s t S_end
      (fun _ hIJ ↦ (Finset.mem_filter.mp hIJ).2)
  have hMidZero :
      (∑ β : Fin (p ^ k), ∑ IJ ∈ S_mid,
        multiPathCode p q k r hpPos hqPos sz hsz π γ θ 0 s β IJ.1 *
          star (multiPathCode p q k r hpPos hqPos sz hsz π γ θ 0 t β IJ.2)) = 0 := by
    refine Finset.sum_eq_zero fun β _ ↦ ?_
    let act : Fin p →
        Fin (p ^ ((∑ i : Fin k, sz i) + r)) × Fin (p ^ ((∑ i : Fin k, sz i) + r)) →
        Fin (p ^ ((∑ i : Fin k, sz i) + r)) × Fin (p ^ ((∑ i : Fin k, sz i) + r)) :=
      fun m IJ ↦
        if h : IJ ∈ S_mid then
          let hS := (Finset.mem_filter.mp h).1
          let hnoEnd := (Finset.mem_filter.mp h).2
          let htop := (Finset.mem_filter.mp hS).2.2
          let c := midPivotCoord hpPos sz hsz π IJ htop hnoEnd
          (shiftDigitEquiv p ((∑ i : Fin k, sz i) + r) hpPos c m IJ.1,
            shiftDigitEquiv p ((∑ i : Fin k, sz i) + r) hpPos c m IJ.2)
        else IJ
    have hact_eq : ∀ (m : Fin p)
        (IJ : Fin (p ^ ((∑ i : Fin k, sz i) + r)) × Fin (p ^ ((∑ i : Fin k, sz i) + r)))
        (h : IJ ∈ S_mid),
        let hS := (Finset.mem_filter.mp h).1
        let hnoEnd := (Finset.mem_filter.mp h).2
        let htop := (Finset.mem_filter.mp hS).2.2
        let c := midPivotCoord hpPos sz hsz π IJ htop hnoEnd
        act m IJ =
          (shiftDigitEquiv p ((∑ i : Fin k, sz i) + r) hpPos c m IJ.1,
            shiftDigitEquiv p ((∑ i : Fin k, sz i) + r) hpPos c m IJ.2) :=
      fun _ _ h ↦ dite_eq_left h
    have hpivot_eq : ∀
        (IJ : Fin (p ^ ((∑ i : Fin k, sz i) + r)) × Fin (p ^ ((∑ i : Fin k, sz i) + r)))
        (h : IJ ∈ S_mid),
        let hS := (Finset.mem_filter.mp h).1
        let hnoEnd := (Finset.mem_filter.mp h).2
        let htop := (Finset.mem_filter.mp hS).2.2
        let c := midPivotCoord hpPos sz hsz π IJ htop hnoEnd
        bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos IJ.1 c =
          bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos IJ.2 c := by
      intro IJ h
      set hS := (Finset.mem_filter.mp h).1
      set hnoEnd := (Finset.mem_filter.mp h).2
      set htop := (Finset.mem_filter.mp hS).2.2
      set hP := topDiffPaths_nonempty hpPos sz π htop
      set iStar := (topDiffPaths hpPos sz π
        (radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos IJ.1).1
        (radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos IJ.2).1).min' hP
      have hiSpec : ∃ j : Fin (sz iStar),
          bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos IJ.1 (Fin.castAdd r (π ⟨iStar, j⟩)) ≠
            bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos IJ.2 (Fin.castAdd r (π ⟨iStar, j⟩)) :=
        (topDiffPaths_mem_iff hpPos sz π IJ.1 IJ.2 iStar).mp (Finset.min'_mem _ hP)
      have hend : bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos IJ.1
            (Fin.castAdd r (π ⟨iStar, ⟨sz iStar - 1, Nat.sub_lt (hsz iStar) zero_lt_one⟩⟩)) =
          bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos IJ.2
            (Fin.castAdd r (π ⟨iStar, ⟨sz iStar - 1, Nat.sub_lt (hsz iStar) zero_lt_one⟩⟩)) := by
        by_contra hne
        exact hnoEnd ⟨iStar, hne⟩
      set hC := pathDiffCoords_nonempty hpPos (hsz iStar)
        (fun j : Fin (sz iStar) ↦ Fin.castAdd r (π ⟨iStar, j⟩)) hiSpec hend
      set jStar := (pathDiffCoords hpPos (sz iStar)
        (fun j : Fin (sz iStar) ↦ Fin.castAdd r (π ⟨iStar, j⟩)) IJ.1 IJ.2).max' hC
      change bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos IJ.1
          (Fin.castAdd r (π ⟨iStar, ⟨jStar.val + 1, Nat.add_lt_of_lt_sub jStar.isLt⟩⟩)) =
        bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos IJ.2
          (Fin.castAdd r (π ⟨iStar, ⟨jStar.val + 1, Nat.add_lt_of_lt_sub jStar.isLt⟩⟩))
      by_cases hlast : jStar.val + 1 = sz iStar - 1
      · have hfin : (⟨jStar.val + 1, Nat.add_lt_of_lt_sub jStar.isLt⟩ : Fin (sz iStar)) =
            ⟨sz iStar - 1, Nat.sub_lt (hsz iStar) zero_lt_one⟩ := Fin.ext hlast
        rw [hfin, hend]
      · have hjlt : jStar.val + 1 < sz iStar - 1 := by omega
        let jNext : Fin (sz iStar - 1) := ⟨jStar.val + 1, hjlt⟩
        have hjNot : jNext ∉ pathDiffCoords hpPos (sz iStar)
            (fun j : Fin (sz iStar) ↦ Fin.castAdd r (π ⟨iStar, j⟩)) IJ.1 IJ.2 := by
          intro hmem
          have hle := Finset.le_max' _ jNext hmem
          have hval : jNext.val ≤ jStar.val := hle
          simp only [jNext] at hval
          omega
        simp only [pathDiffCoords, Finset.mem_filter, Finset.mem_univ, true_and,
          not_not] at hjNot
        exact hjNot
    have hdigit_iff : ∀ (m : Fin p)
        (IJ : Fin (p ^ ((∑ i : Fin k, sz i) + r)) × Fin (p ^ ((∑ i : Fin k, sz i) + r)))
        (h : IJ ∈ S_mid) (x : Fin ((∑ i : Fin k, sz i) + r)),
        (bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos (act m IJ).1 x =
          bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos (act m IJ).2 x) ↔
        (bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos IJ.1 x =
          bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos IJ.2 x) := by
      intro m IJ h x
      set hS := (Finset.mem_filter.mp h).1
      set hnoEnd := (Finset.mem_filter.mp h).2
      set htop := (Finset.mem_filter.mp hS).2.2
      set c := midPivotCoord hpPos sz hsz π IJ htop hnoEnd
      rw [hact_eq m IJ h]
      dsimp only
      rw [bigEndianDigit_shiftDigitEquiv, bigEndianDigit_shiftDigitEquiv]
      by_cases hxc : x = c
      · subst hxc
        rw [ite_eq_left rfl, ite_eq_left rfl]
        constructor
        · intro _
          exact hpivot_eq IJ h
        · intro heq
          rw [heq]
      · rw [ite_eq_right hxc, ite_eq_right hxc]
    have hmem : ∀ (m : Fin p)
        (IJ : Fin (p ^ ((∑ i : Fin k, sz i) + r)) × Fin (p ^ ((∑ i : Fin k, sz i) + r))),
        IJ ∈ S_mid → act m IJ ∈ S_mid := by
      intro m IJ h
      set hS := (Finset.mem_filter.mp h).1
      set hnoEnd := (Finset.mem_filter.mp h).2
      set hτ := (Finset.mem_filter.mp hS).2.1
      set htop := (Finset.mem_filter.mp hS).2.2
      set c := midPivotCoord hpPos sz hsz π IJ htop hnoEnd
      have hcEq := hpivot_eq IJ h
      have hactVal := hact_eq m IJ h
      have hsubTau : ((act m IJ).1 : ℤ) - ((act m IJ).2 : ℤ) = τ := by
        rw [hactVal]
        dsimp only
        rw [intCast_shiftDigitEquiv_sub_eq hpPos c m hcEq, hτ]
      have htopAct : (radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos (act m IJ).1).1 ≠
          (radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos (act m IJ).2).1 := by
        intro heq
        apply htop
        refine eq_of_bigEndianDigit_eq hpPos fun j ↦ ?_
        rw [bigEndianDigit_radixSplitEquiv_fst, bigEndianDigit_radixSplitEquiv_fst]
        rw [← hdigit_iff m IJ h (Fin.castAdd r j),
          ← bigEndianDigit_radixSplitEquiv_fst, ← bigEndianDigit_radixSplitEquiv_fst, heq]
      have hnoEndAct : ¬ hasEnd (act m IJ) := by
        rintro ⟨i, hi⟩
        apply hnoEnd
        refine ⟨i, fun heq ↦ hi ?_⟩
        exact (hdigit_iff m IJ h _).mpr heq
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsubTau, htopAct⟩,
        hnoEndAct⟩
    have hpivot_act : ∀ (m : Fin p)
        (IJ : Fin (p ^ ((∑ i : Fin k, sz i) + r)) × Fin (p ^ ((∑ i : Fin k, sz i) + r)))
        (h : IJ ∈ S_mid),
        let h' := hmem m IJ h
        midPivotCoord hpPos sz hsz π (act m IJ)
          (Finset.mem_filter.mp (Finset.mem_filter.mp h').1).2.2 (Finset.mem_filter.mp h').2 =
        midPivotCoord hpPos sz hsz π IJ
          (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2.2 (Finset.mem_filter.mp h).2 := by
      intro m IJ h
      set h' := hmem m IJ h
      set hS := (Finset.mem_filter.mp h).1
      set hnoEnd := (Finset.mem_filter.mp h).2
      set htop := (Finset.mem_filter.mp hS).2.2
      set hS' := (Finset.mem_filter.mp h').1
      set hnoEnd' := (Finset.mem_filter.mp h').2
      set htop' := (Finset.mem_filter.mp hS').2.2
      have hP_eq :
          topDiffPaths hpPos sz π
            (radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos (act m IJ).1).1
            (radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos (act m IJ).2).1 =
          topDiffPaths hpPos sz π
            (radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos IJ.1).1
            (radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos IJ.2).1 := by
        ext i
        rw [topDiffPaths_mem_iff, topDiffPaths_mem_iff]
        exact exists_congr fun j ↦ not_congr (hdigit_iff m IJ h (Fin.castAdd r (π ⟨i, j⟩)))
      set hP := topDiffPaths_nonempty hpPos sz π htop
      set hP' := topDiffPaths_nonempty hpPos sz π htop'
      set iStar := (topDiffPaths hpPos sz π
        (radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos IJ.1).1
        (radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos IJ.2).1).min' hP
      set iStar' := (topDiffPaths hpPos sz π
        (radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos (act m IJ).1).1
        (radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos (act m IJ).2).1).min' hP'
      have hiStar : iStar' = iStar := finset_min'_eq_of_eq hP' hP hP_eq
      have hiSpec : ∃ j : Fin (sz iStar),
          bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos IJ.1 (Fin.castAdd r (π ⟨iStar, j⟩)) ≠
            bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos IJ.2 (Fin.castAdd r (π ⟨iStar, j⟩)) :=
        (topDiffPaths_mem_iff hpPos sz π IJ.1 IJ.2 iStar).mp (Finset.min'_mem _ hP)
      have hiSpec' : ∃ j : Fin (sz iStar'),
          bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos (act m IJ).1
              (Fin.castAdd r (π ⟨iStar', j⟩)) ≠
            bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos (act m IJ).2
              (Fin.castAdd r (π ⟨iStar', j⟩)) :=
        (topDiffPaths_mem_iff hpPos sz π (act m IJ).1 (act m IJ).2 iStar').mp
          (Finset.min'_mem _ hP')
      have hend : bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos IJ.1
            (Fin.castAdd r (π ⟨iStar, ⟨sz iStar - 1, Nat.sub_lt (hsz iStar) zero_lt_one⟩⟩)) =
          bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos IJ.2
            (Fin.castAdd r (π ⟨iStar, ⟨sz iStar - 1, Nat.sub_lt (hsz iStar) zero_lt_one⟩⟩)) := by
        by_contra hne
        exact hnoEnd ⟨iStar, hne⟩
      have hend' : bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos (act m IJ).1
            (Fin.castAdd r (π ⟨iStar', ⟨sz iStar' - 1, Nat.sub_lt (hsz iStar') zero_lt_one⟩⟩)) =
          bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos (act m IJ).2
            (Fin.castAdd r (π ⟨iStar', ⟨sz iStar' - 1, Nat.sub_lt (hsz iStar') zero_lt_one⟩⟩)) := by
        by_contra hne
        exact hnoEnd' ⟨iStar', hne⟩
      set hC := pathDiffCoords_nonempty hpPos (hsz iStar)
        (fun j : Fin (sz iStar) ↦ Fin.castAdd r (π ⟨iStar, j⟩)) hiSpec hend
      set hC' := pathDiffCoords_nonempty hpPos (hsz iStar')
        (fun j : Fin (sz iStar') ↦ Fin.castAdd r (π ⟨iStar', j⟩)) hiSpec' hend'
      set jStar := (pathDiffCoords hpPos (sz iStar)
        (fun j : Fin (sz iStar) ↦ Fin.castAdd r (π ⟨iStar, j⟩)) IJ.1 IJ.2).max' hC
      set jStar' := (pathDiffCoords hpPos (sz iStar')
        (fun j : Fin (sz iStar') ↦ Fin.castAdd r (π ⟨iStar', j⟩))
        (act m IJ).1 (act m IJ).2).max' hC'
      have hjStar : jStar'.val = jStar.val := by
        refine fin_max'_val_eq_of_eq (congrArg (· - 1) (congrArg sz hiStar)) hC' hC fun a b hab ↦ ?_
        simp only [pathDiffCoords, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
        have hcoord :
            Fin.castAdd r (π ⟨iStar', ⟨a.val, Nat.lt_of_lt_pred a.isLt⟩⟩) =
              Fin.castAdd r (π ⟨iStar, ⟨b.val, Nat.lt_of_lt_pred b.isLt⟩⟩) := by
          congr 2
          exact Sigma.ext hiStar ((Fin.heq_ext_iff (congrArg sz hiStar)).mpr hab)
        rw [hcoord, hdigit_iff m IJ h]
      change Fin.castAdd r
          (π ⟨iStar', ⟨jStar'.val + 1, Nat.add_lt_of_lt_sub jStar'.isLt⟩⟩) =
        Fin.castAdd r
          (π ⟨iStar, ⟨jStar.val + 1, Nat.add_lt_of_lt_sub jStar.isLt⟩⟩)
      congr 2
      exact Sigma.ext hiStar
        ((Fin.heq_ext_iff (congrArg sz hiStar)).mpr (congrArg (· + 1) hjStar))
    refine sum_eq_zero_of_fin_orbit hpPos S_mid
      (fun IJ ↦
        multiPathCode p q k r hpPos hqPos sz hsz π γ θ 0 s β IJ.1 *
          star (multiPathCode p q k r hpPos hqPos sz hsz π γ θ 0 t β IJ.2))
      act hmem (fun m IJ₁ h₁ IJ₂ h₂ hEq ↦ ?_) (fun IJ h ↦ ?_)
    · have h1' := hmem m IJ₁ h₁
      have h2' := hmem m IJ₂ h₂
      have hp1 := hpivot_act m IJ₁ h₁
      have hp2 := hpivot_act m IJ₂ h₂
      set c₁ := midPivotCoord hpPos sz hsz π IJ₁
        (Finset.mem_filter.mp (Finset.mem_filter.mp h₁).1).2.2 (Finset.mem_filter.mp h₁).2
      set c₂ := midPivotCoord hpPos sz hsz π IJ₂
        (Finset.mem_filter.mp (Finset.mem_filter.mp h₂).1).2.2 (Finset.mem_filter.mp h₂).2
      have hcEq : c₁ = c₂ := by
        calc c₁
            = midPivotCoord hpPos sz hsz π (act m IJ₁)
                (Finset.mem_filter.mp (Finset.mem_filter.mp h1').1).2.2
                (Finset.mem_filter.mp h1').2 := hp1.symm
          _ = midPivotCoord hpPos sz hsz π (act m IJ₂)
                (Finset.mem_filter.mp (Finset.mem_filter.mp h2').1).2.2
                (Finset.mem_filter.mp h2').2 := by
              congr 1
          _ = c₂ := hp2
      rw [hact_eq m IJ₁ h₁, hact_eq m IJ₂ h₂] at hEq
      have hEq' :
          (shiftDigitEquiv p ((∑ i : Fin k, sz i) + r) hpPos c₁ m IJ₁.1,
            shiftDigitEquiv p ((∑ i : Fin k, sz i) + r) hpPos c₁ m IJ₁.2) =
          (shiftDigitEquiv p ((∑ i : Fin k, sz i) + r) hpPos c₂ m IJ₂.1,
            shiftDigitEquiv p ((∑ i : Fin k, sz i) + r) hpPos c₂ m IJ₂.2) := hEq
      rw [hcEq] at hEq'
      rcases Prod.mk.inj hEq' with ⟨hFst, hSnd⟩
      exact Prod.ext
        ((shiftDigitEquiv p ((∑ i : Fin k, sz i) + r) hpPos c₂ m).injective hFst)
        ((shiftDigitEquiv p ((∑ i : Fin k, sz i) + r) hpPos c₂ m).injective hSnd)
    · have hterm : ∀ m : Fin p,
          multiPathCode p q k r hpPos hqPos sz hsz π γ θ 0 s β (act m IJ).1 *
            star (multiPathCode p q k r hpPos hqPos sz hsz π γ θ 0 t β (act m IJ).2) =
          rootOfUnity q hqPos
            (multiPathMVF p q k r hpPos sz hsz π γ θ 0 s β
                (bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos (act m IJ).1) -
              multiPathMVF p q k r hpPos sz hsz π γ θ 0 t β
                (bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos (act m IJ).2)) := by
        intro m
        rw [multiPathCode_apply, multiPathCode_apply, mvfChar_apply, mvfChar_apply,
          rootOfUnity_mul_star hqPos]
      rw [Finset.sum_congr rfl (fun m _ ↦ hterm m)]
      set hS := (Finset.mem_filter.mp h).1
      set hnoEnd := (Finset.mem_filter.mp h).2
      set htop := (Finset.mem_filter.mp hS).2.2
      set hP := topDiffPaths_nonempty hpPos sz π htop
      set iStar := (topDiffPaths hpPos sz π
        (radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos IJ.1).1
        (radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos IJ.2).1).min' hP
      have hiSpec : ∃ j : Fin (sz iStar),
          bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos IJ.1 (Fin.castAdd r (π ⟨iStar, j⟩)) ≠
            bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos IJ.2 (Fin.castAdd r (π ⟨iStar, j⟩)) :=
        (topDiffPaths_mem_iff hpPos sz π IJ.1 IJ.2 iStar).mp (Finset.min'_mem _ hP)
      have hend : bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos IJ.1
            (Fin.castAdd r (π ⟨iStar, ⟨sz iStar - 1, Nat.sub_lt (hsz iStar) zero_lt_one⟩⟩)) =
          bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos IJ.2
            (Fin.castAdd r (π ⟨iStar, ⟨sz iStar - 1, Nat.sub_lt (hsz iStar) zero_lt_one⟩⟩)) := by
        by_contra hne
        exact hnoEnd ⟨iStar, hne⟩
      set hC := pathDiffCoords_nonempty hpPos (hsz iStar)
        (fun j : Fin (sz iStar) ↦ Fin.castAdd r (π ⟨iStar, j⟩)) hiSpec hend
      set jStar := (pathDiffCoords hpPos (sz iStar)
        (fun j : Fin (sz iStar) ↦ Fin.castAdd r (π ⟨iStar, j⟩)) IJ.1 IJ.2).max' hC
      have hjMem := Finset.max'_mem _ hC
      simp only [pathDiffCoords, Finset.mem_filter, Finset.mem_univ, true_and] at hjMem
      let j0 : Fin (sz iStar) := ⟨jStar.val, Nat.lt_of_lt_pred jStar.isLt⟩
      let j1 : Fin (sz iStar) := ⟨jStar.val + 1, Nat.add_lt_of_lt_sub jStar.isLt⟩
      let c : Fin ((∑ i : Fin k, sz i) + r) := Fin.castAdd r (π ⟨iStar, j1⟩)
      have hcDef : midPivotCoord hpPos sz hsz π IJ htop hnoEnd = c := rfl
      set baseDiff : ZMod q :=
        multiPathMVF p q k r hpPos sz hsz π γ θ 0 s β
            (bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos IJ.1) -
          multiPathMVF p q k r hpPos sz hsz π γ θ 0 t β
            (bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos IJ.2)
      let kZ : ℤ :=
        ((bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos IJ.1
            (Fin.castAdd r (π ⟨iStar, j0⟩))).val : ℤ) -
          ((bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos IJ.2
            (Fin.castAdd r (π ⟨iStar, j0⟩))).val : ℤ)
      have hkNotDvd : ¬ ((p : ℤ) ∣ kZ) := not_dvd_sub_fin_val hjMem
      refine sum_rootOfUnity_sub_mul_div_eq_zero hp hq hpq baseDiff hkNotDvd fun m ↦ ?_
      have hactC : act m IJ =
          (shiftDigitEquiv p ((∑ i : Fin k, sz i) + r) hpPos c m IJ.1,
            shiftDigitEquiv p ((∑ i : Fin k, sz i) + r) hpPos c m IJ.2) := by
        rw [hact_eq m IJ h, hcDef]
      have hcEq : bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos IJ.1 c =
          bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos IJ.2 c := by
        rw [← hcDef]
        exact hpivot_eq IJ h
      have hupper : ∀ j : Fin (sz iStar), jStar.val < j.val →
          bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos IJ.1 (Fin.castAdd r (π ⟨iStar, j⟩)) =
            bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos IJ.2
              (Fin.castAdd r (π ⟨iStar, j⟩)) := by
        intro j hj
        by_cases hjlast : j.val = sz iStar - 1
        · have hjEq : j = ⟨sz iStar - 1, Nat.sub_lt (hsz iStar) zero_lt_one⟩ := Fin.ext hjlast
          rw [hjEq, hend]
        · have hjlt : j.val < sz iStar - 1 := by omega
          let jFin : Fin (sz iStar - 1) := ⟨j.val, hjlt⟩
          have hjNot : jFin ∉ pathDiffCoords hpPos (sz iStar)
              (fun r' : Fin (sz iStar) ↦ Fin.castAdd r (π ⟨iStar, r'⟩)) IJ.1 IJ.2 := by
            intro hmemC
            have hle := Finset.le_max' _ jFin hmemC
            exact Nat.not_lt_of_ge hle hj
          simp only [pathDiffCoords, Finset.mem_filter, Finset.mem_univ, true_and,
            not_not] at hjNot
          exact hjNot
      have hpathStep := pathMVF_shift_diff_eq hp hpq
        (fun j ↦ γ (π ⟨iStar, j⟩)) (θ iStar) jStar hupper m
      have hstep :
          (multiPathMVF p q k r hpPos sz hsz π γ θ 0 s β
              (bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos (act m IJ).1) -
            multiPathMVF p q k r hpPos sz hsz π γ θ 0 t β
              (bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos (act m IJ).2)) - baseDiff =
          -(((q / p : ℕ) : ZMod q) * ((kZ : ZMod q) * ((m.val : ℕ) : ZMod q))) := by
        rw [hactC]
        dsimp only
        simp only [baseDiff, multiPathMVF_apply, mvfDirectSum_apply, Pi.zero_apply, add_zero]
        rw [add_sub_add_comm, add_sub_add_comm, multiPathBaseMVF_sub_eq, multiPathBaseMVF_sub_eq]
        have hwalsh1 :
            (fun j : Fin r ↦ bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos
              (shiftDigitEquiv p ((∑ i : Fin k, sz i) + r) hpPos c m IJ.1)
              (Fin.natAdd (∑ i : Fin k, sz i) j)) =
            fun j : Fin r ↦ bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos IJ.1
              (Fin.natAdd (∑ i : Fin k, sz i) j) := by
          ext j
          rw [bigEndianDigit_shiftDigitEquiv]
          have hne : Fin.natAdd (∑ i : Fin k, sz i) j ≠ c := by
            intro heq
            have hval := congrArg Fin.val heq
            simp only [Fin.val_natAdd, c, Fin.val_castAdd] at hval
            omega
          rw [ite_eq_right hne]
        have hwalsh2 :
            (fun j : Fin r ↦ bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos
              (shiftDigitEquiv p ((∑ i : Fin k, sz i) + r) hpPos c m IJ.2)
              (Fin.natAdd (∑ i : Fin k, sz i) j)) =
            fun j : Fin r ↦ bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos IJ.2
              (Fin.natAdd (∑ i : Fin k, sz i) j) := by
          ext j
          rw [bigEndianDigit_shiftDigitEquiv]
          have hne : Fin.natAdd (∑ i : Fin k, sz i) j ≠ c := by
            intro heq
            have hval := congrArg Fin.val heq
            simp only [Fin.val_natAdd, c, Fin.val_castAdd] at hval
            omega
          rw [ite_eq_right hne]
        have hstart1 : ∀ i : Fin k,
            bigEndianDigit p ((∑ a : Fin k, sz a) + r) hpPos
              (shiftDigitEquiv p ((∑ a : Fin k, sz a) + r) hpPos c m IJ.1)
              (Fin.castAdd r (π ⟨i, ⟨0, hsz i⟩⟩)) =
            bigEndianDigit p ((∑ a : Fin k, sz a) + r) hpPos IJ.1
              (Fin.castAdd r (π ⟨i, ⟨0, hsz i⟩⟩)) := by
          intro i
          rw [bigEndianDigit_shiftDigitEquiv]
          have hne : Fin.castAdd r (π ⟨i, ⟨0, hsz i⟩⟩) ≠ c := by
            intro heq
            have hpi := Fin.castAdd_inj.mp heq
            have hsig : (⟨i, ⟨0, hsz i⟩⟩ : Σ a : Fin k, Fin (sz a)) = ⟨iStar, j1⟩ :=
              π.injective hpi
            have hval : (0 : ℕ) = jStar.val + 1 :=
              congrArg (fun x : Σ a : Fin k, Fin (sz a) ↦ x.2.val) hsig
            omega
          rw [ite_eq_right hne]
        have hstart2 : ∀ i : Fin k,
            bigEndianDigit p ((∑ a : Fin k, sz a) + r) hpPos
              (shiftDigitEquiv p ((∑ a : Fin k, sz a) + r) hpPos c m IJ.2)
              (Fin.castAdd r (π ⟨i, ⟨0, hsz i⟩⟩)) =
            bigEndianDigit p ((∑ a : Fin k, sz a) + r) hpPos IJ.2
              (Fin.castAdd r (π ⟨i, ⟨0, hsz i⟩⟩)) := by
          intro i
          rw [bigEndianDigit_shiftDigitEquiv]
          have hne : Fin.castAdd r (π ⟨i, ⟨0, hsz i⟩⟩) ≠ c := by
            intro heq
            have hpi := Fin.castAdd_inj.mp heq
            have hsig : (⟨i, ⟨0, hsz i⟩⟩ : Σ a : Fin k, Fin (sz a)) = ⟨iStar, j1⟩ :=
              π.injective hpi
            have hval : (0 : ℕ) = jStar.val + 1 :=
              congrArg (fun x : Σ a : Fin k, Fin (sz a) ↦ x.2.val) hsig
            omega
          rw [ite_eq_right hne]
        have hendDiff : ∀ i : Fin k,
            ((bigEndianDigit p ((∑ a : Fin k, sz a) + r) hpPos
                (shiftDigitEquiv p ((∑ a : Fin k, sz a) + r) hpPos c m IJ.1)
                (Fin.castAdd r (π ⟨i, ⟨sz i - 1, Nat.sub_lt (hsz i) zero_lt_one⟩⟩))).val : ZMod q) -
              ((bigEndianDigit p ((∑ a : Fin k, sz a) + r) hpPos
                (shiftDigitEquiv p ((∑ a : Fin k, sz a) + r) hpPos c m IJ.2)
                (Fin.castAdd r (π ⟨i, ⟨sz i - 1,
                  Nat.sub_lt (hsz i) zero_lt_one⟩⟩))).val : ZMod q) =
            ((bigEndianDigit p ((∑ a : Fin k, sz a) + r) hpPos IJ.1
                (Fin.castAdd r (π ⟨i, ⟨sz i - 1, Nat.sub_lt (hsz i) zero_lt_one⟩⟩))).val : ZMod q) -
              ((bigEndianDigit p ((∑ a : Fin k, sz a) + r) hpPos IJ.2
                (Fin.castAdd r (π ⟨i, ⟨sz i - 1,
                  Nat.sub_lt (hsz i) zero_lt_one⟩⟩))).val : ZMod q) := by
          intro i
          rw [bigEndianDigit_shiftDigitEquiv, bigEndianDigit_shiftDigitEquiv]
          by_cases hec : Fin.castAdd r (π ⟨i, ⟨sz i - 1, Nat.sub_lt (hsz i) zero_lt_one⟩⟩) = c
          · rw [ite_eq_left hec, ite_eq_left hec, hec, hcEq, sub_self, sub_self]
          · rw [ite_eq_right hec, ite_eq_right hec]
        have hpathSum :
            (∑ i : Fin k,
              (pathMVF p q (sz i) (Equiv.refl (Fin (sz i))) (fun j ↦ γ (π ⟨i, j⟩)) (θ i)
                  (fun j ↦ bigEndianDigit p ((∑ a : Fin k, sz a) + r) hpPos
                    (shiftDigitEquiv p ((∑ a : Fin k, sz a) + r) hpPos c m IJ.1)
                    (Fin.castAdd r (π ⟨i, j⟩))) -
                pathMVF p q (sz i) (Equiv.refl (Fin (sz i))) (fun j ↦ γ (π ⟨i, j⟩)) (θ i)
                  (fun j ↦ bigEndianDigit p ((∑ a : Fin k, sz a) + r) hpPos
                    (shiftDigitEquiv p ((∑ a : Fin k, sz a) + r) hpPos c m IJ.2)
                    (Fin.castAdd r (π ⟨i, j⟩))))) -
            (∑ i : Fin k,
              (pathMVF p q (sz i) (Equiv.refl (Fin (sz i))) (fun j ↦ γ (π ⟨i, j⟩)) (θ i)
                  (fun j ↦ bigEndianDigit p ((∑ a : Fin k, sz a) + r) hpPos IJ.1
                    (Fin.castAdd r (π ⟨i, j⟩))) -
                pathMVF p q (sz i) (Equiv.refl (Fin (sz i))) (fun j ↦ γ (π ⟨i, j⟩)) (θ i)
                  (fun j ↦ bigEndianDigit p ((∑ a : Fin k, sz a) + r) hpPos IJ.2
                    (Fin.castAdd r (π ⟨i, j⟩))))) =
            -(((q / p : ℕ) : ZMod q) * ((kZ : ZMod q) * ((m.val : ℕ) : ZMod q))) := by
          rw [← Finset.sum_sub_distrib]
          have htermP : ∀ i : Fin k,
              (pathMVF p q (sz i) (Equiv.refl (Fin (sz i))) (fun j ↦ γ (π ⟨i, j⟩)) (θ i)
                  (fun j ↦ bigEndianDigit p ((∑ a : Fin k, sz a) + r) hpPos
                    (shiftDigitEquiv p ((∑ a : Fin k, sz a) + r) hpPos c m IJ.1)
                    (Fin.castAdd r (π ⟨i, j⟩))) -
                pathMVF p q (sz i) (Equiv.refl (Fin (sz i))) (fun j ↦ γ (π ⟨i, j⟩)) (θ i)
                  (fun j ↦ bigEndianDigit p ((∑ a : Fin k, sz a) + r) hpPos
                    (shiftDigitEquiv p ((∑ a : Fin k, sz a) + r) hpPos c m IJ.2)
                    (Fin.castAdd r (π ⟨i, j⟩)))) -
              (pathMVF p q (sz i) (Equiv.refl (Fin (sz i))) (fun j ↦ γ (π ⟨i, j⟩)) (θ i)
                  (fun j ↦ bigEndianDigit p ((∑ a : Fin k, sz a) + r) hpPos IJ.1
                    (Fin.castAdd r (π ⟨i, j⟩))) -
                pathMVF p q (sz i) (Equiv.refl (Fin (sz i))) (fun j ↦ γ (π ⟨i, j⟩)) (θ i)
                  (fun j ↦ bigEndianDigit p ((∑ a : Fin k, sz a) + r) hpPos IJ.2
                    (Fin.castAdd r (π ⟨i, j⟩)))) =
              if i = iStar then
                -(((q / p : ℕ) : ZMod q) * ((kZ : ZMod q) * ((m.val : ℕ) : ZMod q)))
              else 0 :=
            pathMVF_shift_term_eq hp hpq sz π γ θ IJ.1 IJ.2 iStar jStar hupper m
          rw [Finset.sum_congr rfl (fun i _ ↦ htermP i), Finset.sum_ite_eq',
            ite_eq_left (Finset.mem_univ iStar)]
        have hlinDiff :
            (∑ i : Fin k,
              (((bigEndianDigit p k hpPos ((radixSplitEquiv p k r hpPos s).1) i).val : ZMod q) *
                  ((bigEndianDigit p ((∑ a : Fin k, sz a) + r) hpPos
                    (shiftDigitEquiv p ((∑ a : Fin k, sz a) + r) hpPos c m IJ.1)
                    (Fin.castAdd r (π ⟨i, ⟨0, hsz i⟩⟩))).val : ZMod q) -
                ((bigEndianDigit p k hpPos ((radixSplitEquiv p k r hpPos t).1) i).val : ZMod q) *
                  ((bigEndianDigit p ((∑ a : Fin k, sz a) + r) hpPos
                    (shiftDigitEquiv p ((∑ a : Fin k, sz a) + r) hpPos c m IJ.2)
                    (Fin.castAdd r (π ⟨i, ⟨0, hsz i⟩⟩))).val : ZMod q) +
                (((bigEndianDigit p k hpPos β i).val : ZMod q) *
                    ((bigEndianDigit p ((∑ a : Fin k, sz a) + r) hpPos
                      (shiftDigitEquiv p ((∑ a : Fin k, sz a) + r) hpPos c m IJ.1)
                      (Fin.castAdd r (π ⟨i, ⟨sz i - 1,
                        Nat.sub_lt (hsz i) zero_lt_one⟩⟩))).val : ZMod q) -
                  ((bigEndianDigit p k hpPos β i).val : ZMod q) *
                    ((bigEndianDigit p ((∑ a : Fin k, sz a) + r) hpPos
                      (shiftDigitEquiv p ((∑ a : Fin k, sz a) + r) hpPos c m IJ.2)
                      (Fin.castAdd r (π ⟨i, ⟨sz i - 1,
                        Nat.sub_lt (hsz i) zero_lt_one⟩⟩))).val : ZMod q)))) =
            ∑ i : Fin k,
              (((bigEndianDigit p k hpPos ((radixSplitEquiv p k r hpPos s).1) i).val : ZMod q) *
                  ((bigEndianDigit p ((∑ a : Fin k, sz a) + r) hpPos IJ.1
                    (Fin.castAdd r (π ⟨i, ⟨0, hsz i⟩⟩))).val : ZMod q) -
                ((bigEndianDigit p k hpPos ((radixSplitEquiv p k r hpPos t).1) i).val : ZMod q) *
                  ((bigEndianDigit p ((∑ a : Fin k, sz a) + r) hpPos IJ.2
                    (Fin.castAdd r (π ⟨i, ⟨0, hsz i⟩⟩))).val : ZMod q) +
                (((bigEndianDigit p k hpPos β i).val : ZMod q) *
                    ((bigEndianDigit p ((∑ a : Fin k, sz a) + r) hpPos IJ.1
                      (Fin.castAdd r (π ⟨i, ⟨sz i - 1,
                        Nat.sub_lt (hsz i) zero_lt_one⟩⟩))).val : ZMod q) -
                  ((bigEndianDigit p k hpPos β i).val : ZMod q) *
                    ((bigEndianDigit p ((∑ a : Fin k, sz a) + r) hpPos IJ.2
                      (Fin.castAdd r (π ⟨i, ⟨sz i - 1,
                        Nat.sub_lt (hsz i) zero_lt_one⟩⟩))).val : ZMod q))) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hstart1 i, hstart2 i, ← mul_sub, ← mul_sub, hendDiff i]
        rw [hwalsh1, hwalsh2, hlinDiff]
        calc (((∑ i : Fin k, _) + _) + _) - (((∑ i : Fin k, _) + _) + _)
            = (∑ i : Fin k, _) - (∑ i : Fin k, _) := by ring
          _ = -(((q / p : ℕ) : ZMod q) * ((kZ : ZMod q) * ((m.val : ℕ) : ZMod q))) := hpathSum
      calc multiPathMVF p q k r hpPos sz hsz π γ θ 0 s β
            (bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos (act m IJ).1) -
          multiPathMVF p q k r hpPos sz hsz π γ θ 0 t β
            (bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos (act m IJ).2)
          = baseDiff + ((multiPathMVF p q k r hpPos sz hsz π γ θ 0 s β
                (bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos (act m IJ).1) -
              multiPathMVF p q k r hpPos sz hsz π γ θ 0 t β
                (bigEndianDigit p ((∑ i : Fin k, sz i) + r) hpPos (act m IJ).2)) - baseDiff) := by
              ring
        _ = baseDiff - ((q / p : ℕ) : ZMod q) * ((kZ : ZMod q) * ((m.val : ℕ) : ZMod q)) := by
            rw [hstep, sub_eq_add_neg]
  rw [hsplitS, hEndZero, hMidZero, add_zero]

/-- Disjoint-path construction of type-II $(p^{k+r}, p^k, p^{n+r} - p^r + 1, p^{n+r})$-ZCCSs
from $k$ vertex-disjoint Hamiltonian paths of lengths $n_0, \dots, n_{k-1} \ge 1$ and $r$ isolated
Walsh vertices over $\mathbb{Z}/q\mathbb{Z}$ ($p, q \ge 2$, $p \mid q$). -/
theorem isTypeIIZCCS_multiPathCode {p q k r : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : p ∣ q)
    (sz : Fin k → ℕ) (hsz : ∀ i, 1 ≤ sz i)
    (π : (Σ i : Fin k, Fin (sz i)) ≃ Fin (∑ i : Fin k, sz i))
    (γ : Fin (∑ i : Fin k, sz i) → ZMod q) (θ : Fin k → ZMod q)
    (g : (Fin k → Fin p) → ZMod q) :
    IsTypeIIZCCS (p ^ (k + r)) (p ^ k) (p ^ ((∑ i : Fin k, sz i) + r) - p ^ r + 1)
      (p ^ ((∑ i : Fin k, sz i) + r))
      (multiPathCode p q k r (by omega) (by omega) sz hsz π γ θ g) := by
  have hpPos : 0 < p := by omega
  have hqPos : 0 < q := by omega
  set A : ℕ := p ^ ((∑ i : Fin k, sz i) + r)
  set B : ℕ := p ^ r
  have hpr1 : 1 ≤ B := Nat.one_le_pow r p hpPos
  have hprLe : B ≤ A := Nat.pow_le_pow_right hpPos (Nat.le_add_left r (∑ i : Fin k, sz i))
  have hZN : A - B + 1 ≤ A := by omega
  refine isTypeIIZCCS_of_pos hZN
    (codeCrossCorr_multiPathCode_zero_eq hp hq hpq sz hsz π γ θ g) fun s t τ hτPos hlow _ ↦ ?_
  have hprLeTau : (B : ℤ) ≤ τ := by omega
  rw [codeCrossCorr_apply]
  have hfilter :
      Finset.univ.filter
          (fun IJ : Fin (p ^ ((∑ i : Fin k, sz i) + r)) ×
              Fin (p ^ ((∑ i : Fin k, sz i) + r)) ↦
            (IJ.1 : ℤ) - (IJ.2 : ℤ) = τ) =
      Finset.univ.filter
          (fun IJ : Fin (p ^ ((∑ i : Fin k, sz i) + r)) ×
              Fin (p ^ ((∑ i : Fin k, sz i) + r)) ↦
            (IJ.1 : ℤ) - (IJ.2 : ℤ) = τ ∧
              (radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos IJ.1).1 ≠
                (radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos IJ.2).1) := by
    ext IJ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hIJ ↦ ⟨hIJ, fun heq ↦ ?_⟩, fun h ↦ h.1⟩
    have h1 := val_eq_radixSplitEquiv_add hpPos IJ.1
    have h2 := val_eq_radixSplitEquiv_add hpPos IJ.2
    have hr1 : (radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos IJ.1).2.val < B :=
      (radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos IJ.1).2.isLt
    have hr2 : (radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos IJ.2).2.val < B :=
      (radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos IJ.2).2.isLt
    rw [heq] at h1
    omega
  have hsumEq :
      (∑ β : Fin (p ^ k),
        aperiodicCrossCorr (multiPathCode p q k r hpPos hqPos sz hsz π γ θ g s β)
          (multiPathCode p q k r hpPos hqPos sz hsz π γ θ g t β) τ) =
      ∑ β : Fin (p ^ k),
        ∑ IJ ∈ Finset.univ.filter
            (fun IJ : Fin (p ^ ((∑ i : Fin k, sz i) + r)) ×
                Fin (p ^ ((∑ i : Fin k, sz i) + r)) ↦
              (IJ.1 : ℤ) - (IJ.2 : ℤ) = τ ∧
                (radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos IJ.1).1 ≠
                  (radixSplitEquiv p (∑ i : Fin k, sz i) r hpPos IJ.2).1),
          multiPathCode p q k r hpPos hqPos sz hsz π γ θ g s β IJ.1 *
            star (multiPathCode p q k r hpPos hqPos sz hsz π γ θ g t β IJ.2) := by
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [aperiodicCrossCorr_eq_sum_diffPairs, hfilter]
  rw [hsumEq]
  exact codeCrossCorr_multiPathCode_eq_zero_of_top_ne hp hq hpq sz hsz π γ θ g s t τ

/-- Complete Complementary Code specialization ($r = 0$):
`PaperLib.InformationTheory.multiPathCode` at $r = 0$ yields a $(p^k, p^k, p^n)$-Complete
Complementary Code for all $p, q \ge 2$ with $p \mid q$ and $n_0, \dots, n_{k-1} \ge 1$. -/
theorem isCompleteComplementaryCode_multiPathCode_zero {p q k : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : p ∣ q)
    (sz : Fin k → ℕ) (hsz : ∀ i, 1 ≤ sz i)
    (π : (Σ i : Fin k, Fin (sz i)) ≃ Fin (∑ i : Fin k, sz i))
    (γ : Fin (∑ i : Fin k, sz i) → ZMod q) (θ : Fin k → ZMod q)
    (g : (Fin k → Fin p) → ZMod q) :
    IsCompleteComplementaryCode (p ^ k) (p ^ k) (p ^ (∑ i : Fin k, sz i))
      (fun s : Fin (p ^ k) ↦
        multiPathCode p q k 0 (by omega) (by omega) sz hsz π γ θ g
          ⟨s.val, by simpa only [add_zero] using s.isLt⟩) := by
  have hpPos : 0 < p := by omega
  have hqPos : 0 < q := by omega
  set A : ℕ := p ^ (∑ i : Fin k, sz i)
  have h1 : 1 ≤ A := Nat.one_le_pow (∑ i : Fin k, sz i) p hpPos
  have hZ : p ^ ((∑ i : Fin k, sz i) + 0) - p ^ 0 + 1 = A := by
    rw [add_zero, pow_zero]
    omega
  have hzccs := isTypeIIZCCS_multiPathCode (r := 0) hp hq hpq sz hsz π γ θ g
  have hcongr :
      IsTypeIIZCCS (p ^ k) (p ^ k) A A
        (fun s : Fin (p ^ k) ↦
          multiPathCode p q k 0 hpPos hqPos sz hsz π γ θ g
            ⟨s.val, by simpa only [add_zero] using s.isLt⟩) :=
    (isTypeIIZCCS_congr (congrArg (p ^ ·) (add_zero k)) rfl hZ
      (congrArg (p ^ ·) (add_zero (∑ i : Fin k, sz i)))
      (fun _ _ _ ↦ rfl)).mp hzccs
  exact (isCompleteComplementaryCode_iff_isTypeIIZCCS (p ^ k) A _).mpr hcongr

/-- Canonical equivalence `(Σ _ : Fin 1, Fin 1) ≃ Fin 1` for single-vertex single-path codes. -/
def singleKernelBlockEquiv : (Σ _ : Fin 1, Fin 1) ≃ Fin 1 where
  toFun _ := ⟨0, zero_lt_one⟩
  invFun _ := ⟨⟨0, zero_lt_one⟩, ⟨0, zero_lt_one⟩⟩
  left_inv := fun ⟨a, b⟩ ↦
    Sigma.ext (Fin.ext (Nat.lt_one_iff.mp a.isLt).symm)
      ((Fin.heq_ext_iff rfl).mpr (Nat.lt_one_iff.mp b.isLt).symm)
  right_inv a := Fin.ext (Nat.lt_one_iff.mp a.isLt).symm

/-- Forward evaluation of `PaperLib.InformationTheory.singleKernelBlockEquiv`. -/
@[simp, grind =]
theorem singleKernelBlockEquiv_apply (x : Σ _ : Fin 1, Fin 1) :
    singleKernelBlockEquiv x = ⟨0, zero_lt_one⟩ := by
  rw [singleKernelBlockEquiv]; rfl

/-- Inverse evaluation of `PaperLib.InformationTheory.singleKernelBlockEquiv`. -/
@[simp, grind =]
theorem singleKernelBlockEquiv_symm_apply (a : Fin 1) :
    singleKernelBlockEquiv.symm a = ⟨⟨0, zero_lt_one⟩, ⟨0, zero_lt_one⟩⟩ := by
  rw [singleKernelBlockEquiv]; rfl

/-- Complete Complementary Code kernel specialization ($k = 1$, $n_0 = 1$, $r = 0$):
`PaperLib.InformationTheory.multiPathCode` yields a $(p, p, p)$-CCC kernel for every integer
$p \ge 2$. -/
theorem isCompleteComplementaryCode_multiPathCode_kernel {p q : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : p ∣ q)
    (γ : Fin 1 → ZMod q) (θ : Fin 1 → ZMod q) (g : (Fin 1 → Fin p) → ZMod q) :
    IsCompleteComplementaryCode p p p
      (fun s : Fin p ↦
        Matrix.of fun (β : Fin p) (i : Fin p) ↦
          multiPathCode p q 1 0 (by omega) (by omega) (fun _ ↦ 1) (fun _ ↦ le_rfl)
            singleKernelBlockEquiv γ θ g ⟨s.val, by simp [s.isLt]⟩
            ⟨β.val, by simp [β.isLt]⟩
            ⟨i.val, by simp [i.isLt]⟩) := by
  have hpPos : 0 < p := by omega
  have hqPos : 0 < q := by omega
  have hccc := isCompleteComplementaryCode_multiPathCode_zero hp hq hpq
    (fun _ : Fin 1 ↦ 1) (fun _ ↦ le_rfl) singleKernelBlockEquiv γ θ g
  have hsum : (∑ _i : Fin 1, (1 : ℕ)) = 1 := Finset.sum_const_nat (fun _ _ ↦ rfl)
  have hK : p ^ 1 = p := pow_one p
  have hN : p ^ (∑ _i : Fin 1, (1 : ℕ)) = p := by rw [hsum, pow_one]
  refine (isCompleteComplementaryCode_congr hK hK hN fun s β i ↦ ?_).mp hccc
  rfl

end ZCCSAndCCCTheorems

end PaperLib.InformationTheory
