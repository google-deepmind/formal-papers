module

public import PaperLib.Combinatorics.DoubleSchubert.CauchyMolevSagan
public import PaperLib.Combinatorics.DoubleSchubert.DividedDiff
public import PaperLib.Combinatorics.DoubleSchubert.DominantPerm

import PaperLib.AlgebraicGeometry.EquivariantCohomology.FlagSchubert

/-!
# Double Schubert Polynomials, Structure Constants, Chevalley Rule, and Factorial Elementary Sums

Constructs double Schubert polynomials $\mathfrak{S}_u(x; y) \in R[x; y]$ ($u \in S_\infty$) over a
commutative ring $R$, proves stability in $n$, divided-difference action, diagonal vanishing
$\mathfrak{S}_u(y; y) = \delta_{1, u}$ via `AlgebraicGeometry.EquivariantFlag`, the free
$R[y]$-basis theorem and uniqueness criterion, trivariate structure constants $c_{u, v}^w(y; z)$
and the positivity conjecture, Macdonald's dominant formula, the single-variable Chevalley rule,
factorial Schur polynomials, and the Cauchy and Molev–Sagan formulas for $E_{p, k}(x; y)$.

## Main declarations

* `topDoubleSchubert`, `doubleSchubert`, `doubleSchubert_eq_of_mem_symmSubgroup`,
  `doubleSchubert_one`, `doubleSchubert_longestPerm`, `doubleSchubert_simpleReflection`,
  `map_doubleSchubert`, `divDiff_doubleSchubert`, `divDiff_simpleReflection_doubleSchubert`,
  `divDiff_doubleSchubert_of_length_le`, `evalDiag_doubleSchubert`,
  `evalDiag_divDiff_doubleSchubert`, `evalDiag_divDiff_doubleSchubert_mul`.
* `eq_zero_of_evalDiag_eq_zero_of_forall_adjNatDivDiff_eq_zero`,
  `eq_zero_of_forall_evalDiag_divDiff_eq_zero`, `doubleSchubert_linearIndependent`,
  `doubleSchubertBasis`, `eq_sum_evalDiag_divDiff_mul_doubleSchubert`, `doubleSchubertCoeff`,
  `finite_support_doubleSchubertCoeff`, `doubleSchubert_mul_doubleSchubert_eq_sum`,
  `HasDiffNonnegStructureConstant`, `DoubleSchubertPositivityConjecture`.
* `factorialSchur`, `doubleSchubert_of_isDominant`, `doubleSchubert_domApprox`, `chevalleyCovers`,
  `X_sub_C_mul_doubleSchubert`, `factElemSymm`, `factElemSymm_eq_cauchyElemSum`,
  `factElemSymm_eq_molevSaganElemSum`.

## References

* Matthew J. Samuel, *A Molev-Sagan type formula for double Schubert polynomials*,
  arXiv:2401.11060 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Combinatorics.DoubleSchubert

open TauCeti

section BaseChangeHelpers

private lemma map_adjDividedDiff_aux {S₁ S₂ : Type*} [CommRing S₁] [CommRing S₂] {n : ℕ}
    (ψ : S₁ →+* S₂) (r : Fin (n - 1)) (f : MvPolynomial (Fin n) S₁) :
    MvPolynomial.map ψ (PaperLib.MvPolynomial.adjDividedDiff S₁ r f) =
      PaperLib.MvPolynomial.adjDividedDiff S₂ r (MvPolynomial.map ψ f) := by
  symm; rw [PaperLib.MvPolynomial.adjDividedDiff_eq_iff]
  simpa only [map_mul, map_sub, MvPolynomial.map_X, MvPolynomial.map_rename] using
    congrArg (MvPolynomial.map ψ) (PaperLib.MvPolynomial.mul_adjDividedDiff (R := S₁) r f)

private lemma map_permDividedDiff_aux {S₁ S₂ : Type*} [CommRing S₁] [CommRing S₂] {n : ℕ}
    (ψ : S₁ →+* S₂) (w : Equiv.Perm (Fin n)) (f : MvPolynomial (Fin n) S₁) :
    MvPolynomial.map ψ (PaperLib.MvPolynomial.permDividedDiff S₁ w f) =
      PaperLib.MvPolynomial.permDividedDiff S₂ w (MvPolynomial.map ψ f) := by
  obtain ⟨ω, hω, rfl⟩ := (TauCeti.permCoxeterSystem n).exists_isReduced w
  rw [PaperLib.MvPolynomial.permDividedDiff_wordProd hω,
    PaperLib.MvPolynomial.permDividedDiff_wordProd hω]
  clear hω; induction ω generalizing f with
  | nil => simp
  | cons _ _ ih =>
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp]; rw [map_adjDividedDiff_aux, ih]

end BaseChangeHelpers

section TopAndStability

variable {R : Type*} [CommRing R]

private lemma rename_swap_prod_xPoly_sub_yPoly {S : Finset (ℕ × ℕ)} {r : ℕ}
    (hS : ∀ a b, (a, b) ∈ S ↔ (Equiv.swap r (r + 1) a, b) ∈ S) :
    MvPolynomial.rename (Equiv.swap r (r + 1))
        (∏ p ∈ S, (xPoly p.1 - yPoly p.2 : DoublePoly R)) =
      ∏ p ∈ S, (xPoly p.1 - yPoly p.2) := by
  rw [map_prod]
  refine Finset.prod_bij (fun p _ ↦ (Equiv.swap r (r + 1) p.1, p.2))
    (fun ⟨a, b⟩ hp ↦ (hS a b).mp hp)
    (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by
      rw [Prod.mk.injEq] at h; exact Prod.ext ((Equiv.swap r (r + 1)).injective h.1) h.2)
    (fun ⟨a, b⟩ hq ↦ ⟨(Equiv.swap r (r + 1) a, b),
      (hS _ b).mpr (by rwa [Equiv.swap_apply_self]),
      Prod.ext (Equiv.swap_apply_self r (r + 1) a) rfl⟩)
    (fun _ _ ↦ by simp [map_sub])

variable (R) in
/-- The top double Schubert polynomial $\Delta_n(x; y) = \prod_{i + j < n} (x_i - y_j)$ in
$R[x; y]$. -/
noncomputable def topDoubleSchubert (n : ℕ) : DoublePoly R :=
  ∏ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p ↦ p.1 + p.2 < n),
    (xPoly p.1 - yPoly p.2)

variable (R) in
lemma topDoubleSchubert_def (n : ℕ) :
    topDoubleSchubert R n =
      ∏ p ∈ (Finset.range n ×ˢ Finset.range n).filter (fun p ↦ p.1 + p.2 < n),
        (xPoly p.1 - yPoly p.2) := rfl

@[simp] theorem topDoubleSchubert_zero : topDoubleSchubert R 0 = 1 := by
  simp [topDoubleSchubert_def]

/-- Evaluation of the first top double Schubert polynomial: $\Delta_1(x; y) = x_0 - y_0$. -/
theorem topDoubleSchubert_one : topDoubleSchubert R 1 = xPoly 0 - yPoly 0 := by
  rw [topDoubleSchubert_def, show ((Finset.range 1 ×ˢ Finset.range 1).filter
      (fun p ↦ p.1 + p.2 < 1)) = {(0, 0)} by ext ⟨a, b⟩; simp, Finset.prod_singleton]

/-- The code diagram of `longestPerm n` is $\{(i, j) \in \mathbb{N}_0^2 \mid i + j < n\}$. -/
theorem codeDiagram_longestPerm (n : ℕ) :
    codeDiagram (longestPerm n) =
      (Finset.range n ×ˢ Finset.range n).filter (fun p ↦ p.1 + p.2 < n) := by
  ext ⟨i, j⟩
  simp only [mem_codeDiagram_iff, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  by_cases hi : i ≤ n
  · rw [lehmerCode_longestPerm_of_le hi]; omega
  · rw [lehmerCode_longestPerm_of_gt (by omega)]; omega

/-- The top double Schubert polynomial as a product over the code diagram of `longestPerm n`. -/
theorem topDoubleSchubert_eq_prod_codeDiagram (n : ℕ) :
    topDoubleSchubert R n = ∏ p ∈ codeDiagram (longestPerm n), (xPoly p.1 - yPoly p.2) := by
  rw [topDoubleSchubert_def, codeDiagram_longestPerm]

/-- Base change of `topDoubleSchubert` under any ring homomorphism $\varphi : R \to S$. -/
theorem map_topDoubleSchubert {S : Type*} [CommRing S] (φ : R →+* S) (n : ℕ) :
    MvPolynomial.map (MvPolynomial.map φ) (topDoubleSchubert R n) = topDoubleSchubert S n := by
  simp [topDoubleSchubert_def, xPoly_def, yPoly_def, map_prod]

private noncomputable def stabFinset (n r : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
    fun p ↦ p.1 + p.2 < n ∨ (r ≤ p.1 ∧ p.1 + p.2 = n)

variable (R) in
private noncomputable def stabProd (n r : ℕ) : DoublePoly R :=
  ∏ p ∈ stabFinset n r, (xPoly p.1 - yPoly p.2)

private lemma adjNatDivDiff_stabProd {n r : ℕ} (hr : r ≤ n) :
    adjNatDivDiff (MvPolynomial ℕ R) r (stabProd R n r) = stabProd R n (r + 1) := by
  have hnotmem : (r, n - r) ∉ stabFinset n (r + 1) := by simp [stabFinset]; omega
  have hinsert : stabFinset n r = insert (r, n - r) (stabFinset n (r + 1)) := by
    ext ⟨i, j⟩; simp [stabFinset]; omega
  have hsymm : MvPolynomial.rename (Equiv.swap r (r + 1)) (stabProd R n (r + 1)) =
      stabProd R n (r + 1) := rename_swap_prod_xPoly_sub_yPoly fun a b ↦ by
    simp only [stabFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Equiv.swap_apply_def]; split_ifs <;> omega
  rw [stabProd, hinsert, Finset.prod_insert hnotmem, ← stabProd, mul_comm,
    adjNatDivDiff_mul_of_swap_eq r hsymm, map_sub, xPoly_def, yPoly_def,
    adjNatDivDiff_X_self, adjNatDivDiff_C, sub_zero, mul_one]

private lemma choose_two_succ (n : ℕ) :
    (n + 1 + 1).choose 2 = (n + 1).choose 2 + (n + 1) := by
  rw [Nat.choose_succ_succ (n + 1) 1, Nat.choose_one_right, add_comm]

private lemma coxeterLength_longestPerm_mul_longestPerm_succ (n : ℕ) :
    coxeterLength (longestPerm n * longestPerm (n + 1)) = n + 1 := by
  have hadd := coxeterLength_inv_mul_longestPerm_add
    (symmSubgroup_mono (Nat.le_succ (n + 1)) (longestPerm_mem_symmSubgroup n))
  rw [longestPerm_inv, coxeterLength_longestPerm, choose_two_succ] at hadd; omega

/-- Stability step for top double Schubert polynomials:
$\partial^{w_0(n) w_0(n+1)}(\Delta_{n+1}(x; y)) = \Delta_n(x; y)$. -/
theorem divDiff_longestPerm_mul_succ_topDoubleSchubert (n : ℕ) :
    divDiff (MvPolynomial ℕ R) (longestPerm n * longestPerm (n + 1))
      (topDoubleSchubert R (n + 1)) = topDoubleSchubert R n := by
  have hstep : ∀ k ≤ n + 1,
      (((List.range k).reverse.map (adjNatDivDiff (MvPolynomial ℕ R))).prod) (stabProd R n 0) =
        stabProd R n k := fun k hk ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.map_cons, List.prod_cons, mul_apply_eq_comp, ih (by omega)]
      exact adjNatDivDiff_stabProd (by omega)
  have h0 : stabProd R n 0 = topDoubleSchubert R (n + 1) := by
    rw [stabProd, topDoubleSchubert_def]; congr 1; ext ⟨i, j⟩; simp [stabFinset]; omega
  have h1 : stabProd R n (n + 1) = topDoubleSchubert R n := by
    rw [stabProd, topDoubleSchubert_def]; congr 1; ext ⟨i, j⟩; simp [stabFinset]; omega
  rw [divDiff_eq_prod_of_reduced (longestPerm_mul_longestPerm_succ n).symm
    (by simp [coxeterLength_longestPerm_mul_longestPerm_succ]), ← h0, hstep (n + 1) le_rfl, h1]

private lemma divDiff_topDoubleSchubert_of_le {m n : ℕ} (hmn : m ≤ n) {u : SymmInf}
    (hu : u ∈ symmSubgroup (m + 1)) :
    divDiff (MvPolynomial ℕ R) (u⁻¹ * longestPerm n) (topDoubleSchubert R n) =
      divDiff (MvPolynomial ℕ R) (u⁻¹ * longestPerm m) (topDoubleSchubert R m) := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ k hmk ih =>
    have huk : u ∈ symmSubgroup (k + 1) := symmSubgroup_mono (by omega) hu
    have hfac : u⁻¹ * longestPerm (k + 1) =
        (u⁻¹ * longestPerm k) * (longestPerm k * longestPerm (k + 1)) := by
      rw [mul_assoc, ← mul_assoc (longestPerm k), longestPerm_mul_self, one_mul]
    have h1 := coxeterLength_inv_mul_longestPerm_add huk
    have h2 := coxeterLength_inv_mul_longestPerm_add (symmSubgroup_mono (Nat.le_succ (k + 1)) huk)
    have h3 := coxeterLength_longestPerm_mul_longestPerm_succ k
    have h4 := choose_two_succ k
    rw [hfac, ← divDiff_mul_of_length_add_apply (by rw [← hfac]; omega),
      divDiff_longestPerm_mul_succ_topDoubleSchubert, ih]

private noncomputable def schubertBound (u : SymmInf) : ℕ :=
  @Nat.find (fun n ↦ u ∈ symmSubgroup (n + 1)) (Classical.decPred _) <|
    let ⟨n, hn⟩ := exists_mem_symmSubgroup u; ⟨n, symmSubgroup_mono (Nat.le_succ n) hn⟩

private theorem mem_symmSubgroup_schubertBound (u : SymmInf) :
    u ∈ symmSubgroup (schubertBound u + 1) :=
  @Nat.find_spec (fun n ↦ u ∈ symmSubgroup (n + 1)) (Classical.decPred _) _

variable (R) in
/-- The double Schubert polynomial $\mathfrak{S}_u(x; y) \in R[x; y]$ for $u \in S_\infty$,
defined by $\partial^{u^{-1} w_0(n)}(\Delta_n(x; y))$ for any $n$ with $u \in S_{n+1}$. -/
@[no_expose] noncomputable def doubleSchubert (u : SymmInf) : DoublePoly R :=
  divDiff (MvPolynomial ℕ R) (u⁻¹ * longestPerm (schubertBound u))
    (topDoubleSchubert R (schubertBound u))

/-- **Stability**: for every $n \in \mathbb{N}_0$ with $u \in S_{n+1}$,
$\mathfrak{S}_u(x; y) = \partial^{u^{-1} w_0(n)}(\Delta_n(x; y))$. -/
theorem doubleSchubert_eq_of_mem_symmSubgroup {n : ℕ} {u : SymmInf}
    (hu : u ∈ symmSubgroup (n + 1)) :
    doubleSchubert R u =
      divDiff (MvPolynomial ℕ R) (u⁻¹ * longestPerm n) (topDoubleSchubert R n) := by
  rw [doubleSchubert]
  exact (divDiff_topDoubleSchubert_of_le (R := R) (le_max_left (schubertBound u) n)
      (mem_symmSubgroup_schubertBound u)).symm.trans
    (divDiff_topDoubleSchubert_of_le (R := R) (le_max_right (schubertBound u) n) hu)

/-- Normalization at the identity: $\mathfrak{S}_1(x; y) = 1$. -/
@[simp] theorem doubleSchubert_one : doubleSchubert R 1 = 1 := by
  rw [doubleSchubert_eq_of_mem_symmSubgroup (n := 0) (one_mem (symmSubgroup 1)),
    inv_one, one_mul, longestPerm_zero, topDoubleSchubert_zero, divDiff_one, one_apply_eq_self]

/-- Top double Schubert polynomial identity: $\mathfrak{S}_{w_0(n)}(x; y) = \Delta_n(x; y)$. -/
@[simp] theorem doubleSchubert_longestPerm (n : ℕ) :
    doubleSchubert R (longestPerm n) = topDoubleSchubert R n := by
  rw [doubleSchubert_eq_of_mem_symmSubgroup (longestPerm_mem_symmSubgroup n),
    inv_mul_cancel, divDiff_one, one_apply_eq_self]

/-- Base change of `doubleSchubert` under any ring homomorphism $\varphi : R \to S$. -/
theorem map_doubleSchubert {S : Type*} [CommRing S] (φ : R →+* S) (u : SymmInf) :
    MvPolynomial.map (MvPolynomial.map φ) (doubleSchubert R u) = doubleSchubert S u := by
  have hu := mem_symmSubgroup_schubertBound u
  rw [doubleSchubert_eq_of_mem_symmSubgroup hu, doubleSchubert_eq_of_mem_symmSubgroup hu,
    map_divDiff, map_topDoubleSchubert]

end TopAndStability

section DivDiffActionAndVanishing

variable {R : Type*} [CommRing R]

/-- General divided-difference action on double Schubert polynomials:
$\partial^w(\mathfrak{S}_u(x; y)) = \mathfrak{S}_{u w^{-1}}(x; y)$ if
$\ell(u w^{-1}) + \ell(w) = \ell(u)$, and $0$ otherwise. -/
theorem divDiff_doubleSchubert (u w : SymmInf) :
    divDiff (MvPolynomial ℕ R) w (doubleSchubert R u) =
      if coxeterLength (u * w⁻¹) + coxeterLength w = coxeterLength u then
        doubleSchubert R (u * w⁻¹)
      else 0 := by
  obtain ⟨n₁, hu₁⟩ := exists_mem_symmSubgroup u; obtain ⟨n₂, hw₂⟩ := exists_mem_symmSubgroup w
  set n := max n₁ n₂
  have hu : u ∈ symmSubgroup (n + 1) := symmSubgroup_mono (by omega) hu₁
  have hw : w ∈ symmSubgroup (n + 1) := symmSubgroup_mono (by omega) hw₂
  have huw : u * w⁻¹ ∈ symmSubgroup (n + 1) := mul_mem hu (inv_mem hw)
  have hprod : w * (u⁻¹ * longestPerm n) = (u * w⁻¹)⁻¹ * longestPerm n := by simp [mul_assoc]
  have h1 := coxeterLength_inv_mul_longestPerm_add hu
  have h2 := coxeterLength_inv_mul_longestPerm_add huw
  have hle := coxeterLength_mul_le w (u⁻¹ * longestPerm n)
  rw [doubleSchubert_eq_of_mem_symmSubgroup hu, doubleSchubert_eq_of_mem_symmSubgroup huw]
  split_ifs with hlen
  · rw [divDiff_mul_of_length_add_apply (by rw [hprod]; omega), hprod]
  · exact divDiff_mul_eq_zero_of_length_lt_apply (by rw [hprod] at hle ⊢; omega) _

/-- Simple divided-difference action:
$\partial^{s_i}(\mathfrak{S}_u(x; y)) = \mathfrak{S}_{u s_i}(x; y)$ when $\ell(u s_i) < \ell(u)$
and $0$ otherwise. -/
theorem divDiff_simpleReflection_doubleSchubert (u : SymmInf) (i : ℕ) :
    divDiff (MvPolynomial ℕ R) (simpleReflection i) (doubleSchubert R u) =
      if coxeterLength (u * simpleReflection i) < coxeterLength u then
        doubleSchubert R (u * simpleReflection i)
      else 0 := by
  rw [divDiff_doubleSchubert, simpleReflection_inv, coxeterLength_simpleReflection]
  by_cases hlt : coxeterLength (u * simpleReflection i) < coxeterLength u
  · rw [ite_eq_left hlt, ite_eq_left (coxeterLength_mul_simpleReflection_add_one_of_gt
      (coxeterLength_mul_simpleReflection_lt_iff.mp hlt))]
  · rw [ite_eq_right hlt, ite_eq_right (by omega)]

/-- Adjacent divided-difference action on double Schubert polynomials. -/
theorem adjNatDivDiff_doubleSchubert (u : SymmInf) (i : ℕ) :
    adjNatDivDiff (MvPolynomial ℕ R) i (doubleSchubert R u) =
      if coxeterLength (u * simpleReflection i) < coxeterLength u then
        doubleSchubert R (u * simpleReflection i)
      else 0 := by rw [← divDiff_simpleReflection, divDiff_simpleReflection_doubleSchubert]

/-- When $\ell(u) \le \ell(w)$, $\partial^w(\mathfrak{S}_u(x; y)) = \delta_{u, w}$. -/
theorem divDiff_doubleSchubert_of_length_le {u w : SymmInf} [Decidable (u = w)]
    (h : coxeterLength u ≤ coxeterLength w) :
    divDiff (MvPolynomial ℕ R) w (doubleSchubert R u) = if u = w then 1 else 0 := by
  rw [divDiff_doubleSchubert]; by_cases huw : u = w
  · subst huw; simp
  · have hne : coxeterLength (u * w⁻¹) ≠ 0 :=
      fun h0 ↦ huw (mul_inv_eq_one.mp (coxeterLength_eq_zero_iff.mp h0))
    rw [ite_eq_right (by omega), ite_eq_right huw]

/-- **Diagonal vanishing**: specializing $x_i \mapsto y_i$ sends $\mathfrak{S}_u(x; y)$ to
$\delta_{1, u}$. -/
theorem evalDiag_doubleSchubert (u : SymmInf) [Decidable (u = 1)] :
    evalDiag R (doubleSchubert R u) = if u = 1 then 1 else 0 := by
  by_cases hu1 : u = 1
  · subst hu1; simp
  · rw [ite_eq_right hu1]
    have hu := mem_symmSubgroup_schubertBound u; set n := schubertBound u
    set σ := symmSubgroupEquivPermFin (n + 1) ⟨u, hu⟩
    have hσ : σ ≠ 1 := fun h1 ↦ hu1 <| by
      have h : ofPermFin (n + 1) σ = u := ofPermFin_symmSubgroupEquivPermFin (n + 1) ⟨u, hu⟩
      rw [h1, map_one] at h; exact h.symm
    have hflag0 : AlgebraicGeometry.EquivariantFlag.equivSchubertClass R σ 1 = 0 :=
      AlgebraicGeometry.EquivariantFlag.equivSchubertClass_eq_zero_of_not_bruhatLE fun hle ↦ by
        have h0 := hle.length_le
        rw [CoxeterSystem.length_one, Nat.le_zero, CoxeterSystem.length_eq_zero_iff] at h0
        exact hσ h0
    let θ : MvPolynomial (Fin (n + 1)) R →+* MvPolynomial ℕ R :=
      (MvPolynomial.aeval (fun k : Fin (n + 1) ↦
        -(MvPolynomial.X k.rev.val : MvPolynomial ℕ R))).toRingHom
    let φ : MvPolynomial (Fin (n + 1)) R →+*
        MvPolynomial {k : ℕ // n + 1 ≤ k} (MvPolynomial ℕ R) := MvPolynomial.C.comp θ
    let ev : MvPolynomial (Fin (n + 1))
        (MvPolynomial {k : ℕ // n + 1 ≤ k} (MvPolynomial ℕ R)) →+* MvPolynomial ℕ R :=
      MvPolynomial.eval₂Hom
        (MvPolynomial.eval₂Hom (RingHom.id (MvPolynomial ℕ R)) (fun k ↦ MvPolynomial.X k.val))
        (fun i : Fin (n + 1) ↦ MvPolynomial.X i.val)
    have hsplit : splitFinAlgEquiv (MvPolynomial ℕ R) (n + 1) (doubleSchubert R u) =
        MvPolynomial.map φ (AlgebraicGeometry.EquivariantFlag.doubleSchubertPoly R σ) := by
      have hrev : symmSubgroupEquivPermFin (n + 1)
          ⟨longestPerm n, longestPerm_mem_symmSubgroup n⟩ = Fin.revPerm :=
        ofPermFin_injective (n + 1) (by simp [longestPerm_def])
      have hmul : symmSubgroupEquivPermFin (n + 1)
          ⟨u⁻¹ * longestPerm n, mul_mem (inv_mem hu) (longestPerm_mem_symmSubgroup n)⟩ =
          σ⁻¹ * Fin.revPerm := by rw [← hrev, ← map_inv, ← map_mul]; rfl
      rw [doubleSchubert_eq_of_mem_symmSubgroup hu,
        splitFinAlgEquiv_divDiff (mul_mem (inv_mem hu) (longestPerm_mem_symmSubgroup n)), hmul,
        AlgebraicGeometry.EquivariantFlag.doubleSchubertPoly_def, map_permDividedDiff_aux]
      congr 1; rw [AlgebraicGeometry.EquivariantFlag.doubleStaircase_def, topDoubleSchubert_def,
        map_prod]; simp_rw [map_prod]
      rw [Finset.prod_sigma' Finset.univ
        (fun i : Fin (n + 1) ↦ Finset.univ.filter (fun j : Fin (n + 1) ↦ i.val + j.val + 1 < n + 1))
        (fun i j ↦ MvPolynomial.map φ (MvPolynomial.X i + MvPolynomial.C (MvPolynomial.X j.rev)))]
      refine Finset.prod_bij (fun p hp ↦
          ⟨⟨p.1, by have := (Finset.mem_filter.mp hp).2; omega⟩,
           ⟨p.2, by have := (Finset.mem_filter.mp hp).2; omega⟩⟩)
        (fun p hp ↦ Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hp).2; dsimp only; omega⟩⟩)
        (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by
          simp only [Sigma.mk.injEq, heq_eq_eq, Fin.ext_iff] at h; exact Prod.ext h.1 h.2)
        (fun q hq ↦ by
          rcases q with ⟨⟨i, _⟩, ⟨j, _⟩⟩
          have hlt : i + j + 1 < n + 1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).2).2
          exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega⟩, rfl⟩)
        (fun p hp ↦ by
          have hlt : p.1 + p.2 < n := (Finset.mem_filter.mp hp).2
          rw [map_sub, xPoly_def, yPoly_def, splitFinAlgEquiv_X_of_lt _ (by omega),
            splitFinAlgEquiv_C]
          simp only [map_add, MvPolynomial.map_X, MvPolynomial.map_C, φ, RingHom.comp_apply, θ,
            AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X, Fin.rev_rev, map_neg,
            sub_eq_add_neg])
    have hev_split : ∀ P : DoublePoly R,
        ev (splitFinAlgEquiv (MvPolynomial ℕ R) (n + 1) P) = evalDiag R P := fun P ↦ by
      induction P using MvPolynomial.induction_on with
      | C _ => simp [ev]
      | add _ _ hp hq => simp [map_add, hp, hq]
      | mul_X _ i hp =>
        rw [map_mul, map_mul, map_mul, hp]; congr 1; by_cases hi : i < n + 1
        · rw [splitFinAlgEquiv_X_of_lt _ hi]; simp [ev, evalDiag_def]
        · rw [splitFinAlgEquiv_X_of_ge _ (Nat.le_of_not_lt hi)]; simp [ev, evalDiag_def]
    have hev_map : ∀ Q : MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin (n + 1)) R),
        ev (MvPolynomial.map φ Q) = θ (AlgebraicGeometry.EquivariantFlag.evalAtPerm R 1 Q) := by
      intro Q; induction Q using MvPolynomial.induction_on with
      | C _ => simp [ev, φ]
      | add _ _ hp hq => simp [map_add, hp, hq]
      | mul_X _ _ hp =>
        rw [map_mul, map_mul, map_mul, map_mul, hp]; congr 1
        simp only [MvPolynomial.map_X, ev, MvPolynomial.eval₂Hom_X',
          AlgebraicGeometry.EquivariantFlag.evalAtPerm_X, Equiv.Perm.one_apply, map_neg, θ,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X, Fin.rev_rev, neg_neg]
    rw [← hev_split, hsplit, hev_map, ← AlgebraicGeometry.EquivariantFlag.equivSchubertClass_def,
      hflag0, map_zero]

/-- Diagonal evaluation of divided differences of double Schubert polynomials:
$(\partial^w \mathfrak{S}_u(x; y))|_{x = y} = \delta_{u, w}$. -/
theorem evalDiag_divDiff_doubleSchubert (u w : SymmInf) [Decidable (u = w)] :
    evalDiag R (divDiff (MvPolynomial ℕ R) w (doubleSchubert R u)) = if u = w then 1 else 0 := by
  classical
  rw [divDiff_doubleSchubert]; by_cases huw : u = w
  · subst huw; simp
  · rw [ite_eq_right huw]; split_ifs
    · rw [evalDiag_doubleSchubert, ite_eq_right (fun h ↦ huw (mul_inv_eq_one.mp h))]
    · exact map_zero _

/-- Diagonal evaluation of divided differences on products:
$(\partial^w(\mathfrak{S}_u(x; y) P))|_{x = y} = (\partial_u^w P)|_{x = y}$. -/
theorem evalDiag_divDiff_doubleSchubert_mul (u w : SymmInf) (P : DoublePoly R) :
    evalDiag R (divDiff (MvPolynomial ℕ R) w (doubleSchubert R u * P)) =
      evalDiag R (skewDivDiff (MvPolynomial ℕ R) u w P) := by
  classical
  obtain ⟨n₁, hu₁⟩ := exists_mem_symmSubgroup u; obtain ⟨n₂, hw₂⟩ := exists_mem_symmSubgroup w
  set n := max n₁ n₂
  have hu : u ∈ symmSubgroup n := symmSubgroup_mono (le_max_left _ _) hu₁
  have hw : w ∈ symmSubgroup n := symmSubgroup_mono (le_max_right _ _) hw₂
  rw [divDiff_mul_eq_sum hw, map_sum, Finset.sum_eq_single ⟨u, hu⟩]
  · simp [map_mul, evalDiag_divDiff_doubleSchubert]
  · intro a _ hne
    rw [map_mul, evalDiag_divDiff_doubleSchubert, ite_eq_right fun h ↦ hne (Subtype.ext h.symm),
      zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

end DivDiffActionAndVanishing

section BasisAndStructureConstants

variable {R : Type*} [CommRing R]

private lemma vars_adjNatDivDiff_lt {S : Type*} [CommRing S] {m j : ℕ} {P : MvPolynomial ℕ S}
    (hP : ∀ x ∈ P.vars, x < m) : ∀ x ∈ (adjNatDivDiff S j P).vars, x < m + 1 := by
  by_cases hjm : m ≤ j
  · rw [adjNatDivDiff_eq_zero_of_notMem_vars
      (fun h ↦ by have := hP j h; omega) (fun h ↦ by have := hP (j + 1) h; omega),
      MvPolynomial.vars_0]
    exact fun x hx ↦ False.elim (Finset.notMem_empty x hx)
  · let ι : S →+* MvPolynomial {k : ℕ // m + 1 ≤ k} S := MvPolynomial.C
    let π : MvPolynomial ℕ S →+* MvPolynomial (Fin (m + 1)) S :=
      MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i : ℕ ↦ if hi : i < m + 1 then MvPolynomial.X ⟨i, hi⟩ else 0)
    have hsplitP : splitFinAlgEquiv S (m + 1) P = MvPolynomial.map ι (π P) :=
      MvPolynomial.hom_congr_vars (f₁ := (splitFinAlgEquiv S (m + 1)).toRingHom)
        (f₂ := (MvPolynomial.map ι).comp π) (RingHom.ext fun _ ↦ by simp [ι, π])
        (fun i hi _ ↦ by
          have him : i < m + 1 := Nat.lt_succ_of_lt (hP i hi)
          change splitFinAlgEquiv S (m + 1) (MvPolynomial.X i) = MvPolynomial.map ι (π _)
          rw [splitFinAlgEquiv_X_of_lt S him]; simp only [ι, π, MvPolynomial.eval₂Hom_X',
            dite_eq_left him, MvPolynomial.map_X]) rfl
    set r : Fin ((m + 1) - 1) := ⟨j, by omega⟩
    have hQeq : adjNatDivDiff S j P =
        MvPolynomial.rename Fin.val (PaperLib.MvPolynomial.adjDividedDiff S r (π P)) := by
      apply (splitFinAlgEquiv S (m + 1)).injective
      rw [splitFinAlgEquiv_adjNatDivDiff (S := S) (n := m + 1) r P, hsplitP,
        ← map_adjDividedDiff_aux ι r (π P)]
      induction PaperLib.MvPolynomial.adjDividedDiff S r (π P) using
        MvPolynomial.induction_on with
      | C _ => simp [ι]
      | add _ _ hp hq => simp [map_add, hp, hq]
      | mul_X _ i hp => simp [map_mul, hp, splitFinAlgEquiv_X_of_lt S i.isLt]
    rw [hQeq]; intro x hx
    obtain ⟨i, -, rfl⟩ := MvPolynomial.mem_vars_rename Fin.val _ hx; exact i.isLt

private lemma vars_prod_adjNatDivDiff_lt {S : Type*} [CommRing S] (L : List ℕ) :
    ∀ {m : ℕ} {P : MvPolynomial ℕ S}, (∀ x ∈ P.vars, x < m) →
      ∀ x ∈ (((L.map (adjNatDivDiff S)).prod) P).vars, x < m + L.length := by
  induction L using List.reverseRecOn with
  | nil => intro m P hP x hx; simpa using hP x hx
  | append_singleton L j ih =>
    intro m P hP x hx
    rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
      mul_apply_eq_comp] at hx
    have := ih (vars_adjNatDivDiff_lt hP) x hx; simp only [List.length_append, List.length_cons,
      List.length_nil]; omega

/-- Support finiteness for `divDiff`: if all variables of `P` are `< m` and
$w \notin S_{m + \deg(P)}$, then $\partial^w(P) = 0$. -/
theorem divDiff_eq_zero_of_not_mem_symmSubgroup_add_totalDegree {S : Type*} [CommRing S]
    {m : ℕ} {P : MvPolynomial ℕ S} (hP : ∀ x ∈ P.vars, x < m) {w : SymmInf}
    (hw : w ∉ symmSubgroup (m + P.totalDegree)) : divDiff S w P = 0 := by
  by_cases hdeg : P.totalDegree < coxeterLength w
  · exact divDiff_eq_zero_of_totalDegree_lt hdeg
  · obtain ⟨L, hprod, hlen⟩ := exists_reduced_word w
    obtain ⟨r, hrL, hrge⟩ : ∃ r ∈ L, ¬ r + 1 < m + P.totalDegree := by
      by_contra hnot; push Not at hnot; exact hw (hprod ▸ wordProd_mem_symmSubgroup hnot)
    obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hrL
    rw [divDiff_eq_prod_of_reduced hprod hlen, List.map_append, List.prod_append,
      List.map_cons, List.prod_cons, mul_apply_eq_comp, mul_apply_eq_comp]
    have hL₂_le : m + L₂.length ≤ r := by rw [List.length_append, List.length_cons] at hlen; omega
    rw [adjNatDivDiff_eq_zero_of_notMem_vars
      (fun hx ↦ by have := vars_prod_adjNatDivDiff_lt L₂ hP r hx; omega)
      (fun hx ↦ by have := vars_prod_adjNatDivDiff_lt L₂ hP (r + 1) hx; omega), map_zero]

/-- **Uniqueness criterion**: if $D \in R[x; y]$ satisfies $D|_{x = y} = 0$ and
$\partial^{s_i}(D) = 0$ for all $i \in \mathbb{N}_0$, then $D = 0$. -/
theorem eq_zero_of_evalDiag_eq_zero_of_forall_adjNatDivDiff_eq_zero {D : DoublePoly R}
    (hdiag : evalDiag R D = 0)
    (hdiff : ∀ i : ℕ, adjNatDivDiff (MvPolynomial ℕ R) i D = 0) : D = 0 := by
  have hvars : D.vars = ∅ := by
    by_contra hne
    have hnonempty : D.vars.Nonempty := Finset.ne_empty_iff_nonempty.mp hne
    set k := D.vars.max' hnonempty
    have hswap : MvPolynomial.rename (Equiv.swap k (k + 1)) D = D :=
      (adjNatDivDiff_eq_zero_iff k).mp (hdiff k)
    obtain ⟨m, hm_supp, hmk⟩ := (MvPolynomial.mem_vars_iff_mem_support k).mp
      (Finset.max'_mem D.vars hnonempty)
    have hm'_supp : m.mapDomain (Equiv.swap k (k + 1)) ∈ D.support := by
      rw [MvPolynomial.mem_support_iff, ← hswap,
        MvPolynomial.coeff_rename_mapDomain _ (Equiv.swap k (k + 1)).injective]
      exact MvPolynomial.mem_support_iff.mp hm_supp
    have hm'k1 : k + 1 ∈ (m.mapDomain (Equiv.swap k (k + 1))).support := by
      have h := Finsupp.mapDomain_apply_of_injective (Equiv.swap k (k + 1)).injective m k
      rw [Equiv.swap_apply_left] at h; rw [Finsupp.mem_support_iff, h]
      exact Finsupp.mem_support_iff.mp hmk
    have := Finset.le_max' D.vars (k + 1)
      ((MvPolynomial.mem_vars_iff_mem_support (k + 1)).mpr ⟨_, hm'_supp, hm'k1⟩)
    omega
  have hC := MvPolynomial.vars_eq_empty_iff_eq_C.mp hvars
  rw [hC, evalDiag_C] at hdiag; rw [hC, hdiag, map_zero]

/-- If $(\partial^w D)|_{x = y} = 0$ for every $w \in S_\infty$, then $D = 0$. -/
theorem eq_zero_of_forall_evalDiag_divDiff_eq_zero {D : DoublePoly R}
    (h : ∀ w : SymmInf, evalDiag R (divDiff (MvPolynomial ℕ R) w D) = 0) : D = 0 := by
  classical
  by_contra hD; set m := D.vars.sup id + 1
  have hDm : ∀ x ∈ D.vars, x < m := fun _ hx ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)
  set N := m + D.totalDegree
  obtain ⟨u, huS, humax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun w : symmSubgroup N ↦ divDiff (MvPolynomial ℕ R) w.val D ≠ 0)
    (fun w ↦ coxeterLength w.val) ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa⟩⟩
  apply (Finset.mem_filter.mp huS).2
  refine eq_zero_of_evalDiag_eq_zero_of_forall_adjNatDivDiff_eq_zero (h u.val) fun i ↦ ?_
  rw [← divDiff_simpleReflection]
  rcases eq_or_lt_of_le (coxeterLength_mul_le (simpleReflection i) u.val) with heq | hlt
  · rw [divDiff_mul_of_length_add_apply heq]
    by_cases hmem : simpleReflection i * u.val ∈ symmSubgroup N
    · by_contra hne0
      have hle_max := humax ⟨simpleReflection i * u.val, hmem⟩
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne0⟩)
      rw [heq, coxeterLength_simpleReflection] at hle_max; omega
    · exact divDiff_eq_zero_of_not_mem_symmSubgroup_add_totalDegree hDm hmem
  · exact divDiff_mul_eq_zero_of_length_lt_apply hlt D

/-- The double Schubert polynomials $\{\mathfrak{S}_w(x; y) \mid w \in S_\infty\}$ are
$R[y]$-linearly independent in $R[x; y]$. -/
theorem doubleSchubert_linearIndependent :
    LinearIndependent (MvPolynomial ℕ R) (doubleSchubert R) := by
  classical
  rw [linearIndependent_iff']; intro s g hg v hv
  have hev := congrArg (fun P ↦ evalDiag R (divDiff (MvPolynomial ℕ R) v P)) hg
  simpa [map_sum, LinearMap.map_smul, AlgHom.map_smul_of_tower, evalDiag_divDiff_doubleSchubert,
    hv] using hev

/-- Finite-sum double Schubert expansion over $S_N$ whenever $\partial^w(F) = 0$ for all
$w \notin S_N$. -/
theorem eq_sum_evalDiag_divDiff_mul_doubleSchubert_of_bound {N : ℕ} {F : DoublePoly R}
    (hF : ∀ w : SymmInf, w ∉ symmSubgroup N → divDiff (MvPolynomial ℕ R) w F = 0) :
    F = ∑ w : symmSubgroup N,
      MvPolynomial.C (evalDiag R (divDiff
          (MvPolynomial ℕ R) w.val F)) * doubleSchubert R w.val := by
  classical
  rw [← sub_eq_zero]; refine eq_zero_of_forall_evalDiag_divDiff_eq_zero fun v ↦ ?_
  rw [map_sub, map_sub, map_sum, map_sum]
  simp_rw [← MvPolynomial.smul_eq_C_mul, LinearMap.map_smul, AlgHom.map_smul_of_tower, smul_eq_mul,
    evalDiag_divDiff_doubleSchubert]
  by_cases hv : v ∈ symmSubgroup N
  · rw [Finset.sum_eq_single ⟨v, hv⟩
      (fun w _ hne ↦ by rw [ite_eq_right fun h ↦ hne (Subtype.ext h), mul_zero])
      (fun h ↦ absurd (Finset.mem_univ _) h), ite_eq_left rfl, mul_one, sub_self]
  · rw [hF v hv, map_zero, Finset.sum_eq_zero fun w _ ↦ by
      rw [ite_eq_right fun (h : w.val = v) ↦ hv (h ▸ w.property), mul_zero], sub_self]

variable (R) in
/-- The free $R[y]$-module basis $\{\mathfrak{S}_w(x; y) \mid w \in S_\infty\}$ of $R[x; y]$. -/
noncomputable def doubleSchubertBasis :
    Module.Basis SymmInf (MvPolynomial ℕ R) (DoublePoly R) :=
  Module.Basis.mk doubleSchubert_linearIndependent fun F _ ↦ by
    set m := F.vars.sup id + 1
    have hFm : ∀ x ∈ F.vars, x < m := fun _ hx ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)
    rw [eq_sum_evalDiag_divDiff_mul_doubleSchubert_of_bound (N := m + F.totalDegree)
      (fun _ hw ↦ divDiff_eq_zero_of_not_mem_symmSubgroup_add_totalDegree hFm hw)]
    exact Submodule.sum_mem _ fun w _ ↦ by
      rw [← MvPolynomial.smul_eq_C_mul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨w.val, rfl⟩)

@[simp, grind =] theorem doubleSchubertBasis_apply (w : SymmInf) :
    doubleSchubertBasis R w = doubleSchubert R w := by simp [doubleSchubertBasis]

/-- Coordinate extraction in `doubleSchubertBasis R`: the $w$-th coefficient of $F$ is
$(\partial^w F)|_{x = y}$. -/
@[simp, grind =] theorem doubleSchubertBasis_repr_apply (F : DoublePoly R) (w : SymmInf) :
    (doubleSchubertBasis R).repr F w = evalDiag R (divDiff (MvPolynomial ℕ R) w F) := by
  classical
  have hF := ((doubleSchubertBasis R).linearCombination_repr F).symm
  rw [Finsupp.linearCombination_apply] at hF
  have hev := congrArg (fun P ↦ evalDiag R (divDiff (MvPolynomial ℕ R) w P)) hF
  simp only [Finsupp.sum, map_sum, LinearMap.map_smul, AlgHom.map_smul_of_tower, smul_eq_mul,
    doubleSchubertBasis_apply, evalDiag_divDiff_doubleSchubert, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq'] at hev
  rw [hev]; split_ifs with hw; · rfl
  · exact Finsupp.notMem_support_iff.mp hw

/-- Canonical finite-support expansion of any $F \in R[x; y]$ in the double Schubert basis. -/
theorem eq_sum_evalDiag_divDiff_mul_doubleSchubert (F : DoublePoly R) :
    F = ∑ w ∈ ((doubleSchubertBasis R).repr F).support,
      MvPolynomial.C (evalDiag R (divDiff (MvPolynomial ℕ R) w F)) * doubleSchubert R w := by
  conv_lhs => rw [← (doubleSchubertBasis R).linearCombination_repr F]
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [doubleSchubertBasis_repr_apply, doubleSchubertBasis_apply, MvPolynomial.smul_eq_C_mul]

variable (R) in
/-- The double Schubert structure constant
$c_{u, v}^w(y; z) = \partial_u^w(\mathfrak{S}_v(y; z)) \in R[y; z]$. -/
noncomputable def doubleSchubertCoeff (u v w : SymmInf) : DoublePoly R :=
  skewDivDiff (MvPolynomial ℕ R) u w (doubleSchubert R v)

variable (R) in
lemma doubleSchubertCoeff_def (u v w : SymmInf) :
    doubleSchubertCoeff R u v w = skewDivDiff (MvPolynomial ℕ R) u w (doubleSchubert R v) := rfl

/-- Vanishing of double Schubert structure constants when $\ell(w) < \ell(u)$. -/
theorem doubleSchubertCoeff_eq_zero_of_length_lt {u v w : SymmInf}
    (h : coxeterLength w < coxeterLength u) : doubleSchubertCoeff R u v w = 0 := by
  rw [doubleSchubertCoeff_def, skewDivDiff_eq_zero_of_length_lt h, LinearMap.zero_apply]

private lemma evalDiag_map_C_doublePoly (P : DoublePoly R) :
    evalDiag (MvPolynomial ℕ R) (MvPolynomial.map MvPolynomial.C P) = P := by
  induction P using MvPolynomial.induction_on with
  | C _ => simp
  | add _ _ hp hq => simp [map_add, hp, hq]
  | mul_X _ _ hp =>
    rw [map_mul, map_mul, MvPolynomial.map_X, hp, evalDiag_def, MvPolynomial.aeval_X]

/-- Extracting $c_{u, v}^w(y; z)$ as the $w$-th double Schubert coordinate of the trivariate
product $\mathfrak{S}_u(x; y) \mathfrak{S}_v(x; z)$ in `DoublePoly (MvPolynomial ℕ R)`. -/
theorem evalDiag_divDiff_doubleSchubert_mul_map_C (u v w : SymmInf) :
    evalDiag (MvPolynomial ℕ R) (divDiff (DoublePoly R) w
        (doubleSchubert (MvPolynomial ℕ R) u *
          MvPolynomial.map MvPolynomial.C (doubleSchubert R v))) =
      doubleSchubertCoeff R u v w := by
  rw [evalDiag_divDiff_doubleSchubert_mul, ← map_skewDivDiff, evalDiag_map_C_doublePoly,
    doubleSchubertCoeff_def]

/-- Support finiteness: for fixed $u, v \in S_\infty$, $c_{u, v}^w(y; z) = 0$ for all but finitely
many $w \in S_\infty$. -/
theorem finite_support_doubleSchubertCoeff (u v : SymmInf) :
    {w : SymmInf | doubleSchubertCoeff R u v w ≠ 0}.Finite := by
  set F : DoublePoly (MvPolynomial ℕ R) :=
    doubleSchubert (MvPolynomial ℕ R) u * MvPolynomial.map MvPolynomial.C (doubleSchubert R v)
  refine (((doubleSchubertBasis (MvPolynomial ℕ R)).repr F).support : Set SymmInf).toFinite.subset
    fun w hw ↦ ?_
  rw [Finset.mem_coe, Finsupp.mem_support_iff, doubleSchubertBasis_repr_apply,
    evalDiag_divDiff_doubleSchubert_mul_map_C]; exact hw

/-- **Trivariate structure-constant expansion**: in $R[x; y; z] = (R[z])[y][x]$,
$\mathfrak{S}_u(x; y) \mathfrak{S}_v(x; z) =
\sum_w c_{u, v}^w(y; z) \mathfrak{S}_w(x; y)$. -/
theorem doubleSchubert_mul_doubleSchubert_eq_sum (u v : SymmInf) :
    doubleSchubert (MvPolynomial ℕ R) u * MvPolynomial.map MvPolynomial.C (doubleSchubert R v) =
      ∑ w ∈ ((doubleSchubertBasis (MvPolynomial ℕ R)).repr
          (doubleSchubert (MvPolynomial ℕ R) u *
            MvPolynomial.map MvPolynomial.C (doubleSchubert R v))).support,
        MvPolynomial.C (doubleSchubertCoeff R u v w) * doubleSchubert (MvPolynomial ℕ R) w := by
  refine (eq_sum_evalDiag_divDiff_mul_doubleSchubert (R := MvPolynomial ℕ R) _).trans
    (Finset.sum_congr rfl fun _ _ ↦ ?_)
  rw [evalDiag_divDiff_doubleSchubert_mul_map_C]

/-- The double Schubert structure constant $c_{u, v}^w(y; z)$ over $\mathbb{Z}$ lies in the
linear-difference positivity subsemiring $\mathcal{C}^+(y; z)$. -/
def HasDiffNonnegStructureConstant (u v w : SymmInf) : Prop :=
  doubleSchubertCoeff ℤ u v w ∈ diffSubsemiring

@[simp, grind =] theorem hasDiffNonnegStructureConstant_iff (u v w : SymmInf) :
    HasDiffNonnegStructureConstant u v w ↔ doubleSchubertCoeff ℤ u v w ∈ diffSubsemiring :=
  Iff.rfl

/-- The **double Schubert positivity conjecture**: every double Schubert structure constant
$c_{u, v}^w(y; z) \in \mathbb{Z}[y; z]$ belongs to the subsemiring $\mathcal{C}^+(y; z)$
generated by $\{y_i - z_j \mid i, j \in \mathbb{N}_0\}$. -/
def DoubleSchubertPositivityConjecture : Prop :=
  ∀ u v w : SymmInf, HasDiffNonnegStructureConstant u v w

theorem doubleSchubertPositivityConjecture_def :
    DoubleSchubertPositivityConjecture ↔
      ∀ u v w : SymmInf, HasDiffNonnegStructureConstant u v w := Iff.rfl

end BasisAndStructureConstants

section DominantChevalleyAndFactorial

variable {R : Type*} [CommRing R]

variable (R) in
/-- The factorial Schur polynomial $s_\mu(x_0, \dots, x_{m-1}; y) \in R[x; y]$, equal to
$\mathfrak{S}_{w_{\mu; m}}(x; y)$ when $\mu'_0 \le m$ and $0$ otherwise. -/
noncomputable def factorialSchur (μ : YoungDiagram) (m : ℕ) : DoublePoly R :=
  if μ.colLen 0 ≤ m then doubleSchubert R (grassmannianPerm μ m) else 0

variable (R) in
lemma factorialSchur_def (μ : YoungDiagram) (m : ℕ) :
    factorialSchur R μ m =
      if μ.colLen 0 ≤ m then doubleSchubert R (grassmannianPerm μ m) else 0 := rfl

/-- When $\mu'_0 \le m$, `factorialSchur R μ m` equals $\mathfrak{S}_{w_{\mu; m}}(x; y)$. -/
theorem factorialSchur_of_le {μ : YoungDiagram} {m : ℕ} (hm : μ.colLen 0 ≤ m) :
    factorialSchur R μ m = doubleSchubert R (grassmannianPerm μ m) := by
  rw [factorialSchur_def, ite_eq_left hm]

/-- When $m < \mu'_0$, `factorialSchur R μ m` vanishes by definition. -/
theorem factorialSchur_of_lt {μ : YoungDiagram} {m : ℕ} (hm : m < μ.colLen 0) :
    factorialSchur R μ m = 0 := by rw [factorialSchur_def, ite_eq_right (not_le.mpr hm)]

/-- **Macdonald's dominant formula**: for every dominant permutation $\mu \in S_\infty$,
$\mathfrak{S}_\mu(x; y) = \prod_{(i, j) \in Y(\mu)} (x_i - y_j)$. -/
theorem doubleSchubert_of_isDominant {μ : SymmInf} (hμ : IsDominant μ) :
    doubleSchubert R μ = ∏ p ∈ codeDiagram μ, (xPoly p.1 - yPoly p.2) := by
  have hμS := mem_symmSubgroup_schubertBound μ; set n := schubertBound μ
  suffices ∀ d : ℕ, ∀ ν : SymmInf, ν ∈ symmSubgroup (n + 1) → IsDominant ν →
      (n + 1).choose 2 - coxeterLength ν = d →
      doubleSchubert R ν = ∏ p ∈ codeDiagram ν, (xPoly p.1 - yPoly p.2) from
    this _ μ hμS hμ rfl
  intro d; induction d with
  | zero =>
    intro ν hνS _ hd; have hadd := coxeterLength_inv_mul_longestPerm_add hνS
    have hν : ν = longestPerm n := by
      have h1 := coxeterLength_eq_zero_iff.mp (by omega : coxeterLength (ν⁻¹ * longestPerm n) = 0)
      simpa [mul_assoc] using (congrArg (ν * ·) h1).symm
    subst hν; rw [doubleSchubert_longestPerm, topDoubleSchubert_eq_prod_codeDiagram]
  | succ d ih =>
    intro ν hνS hνdom hd
    have hne : ν ≠ longestPerm n := fun heq ↦ by
      subst heq; rw [coxeterLength_longestPerm, Nat.sub_self] at hd; omega
    obtain ⟨r, _, hcode, hν'S, hν'dom, hν'len, hnotmem, hdiag⟩ :=
      exists_dominant_step_of_ne_longestPerm hνS hνdom hne
    have hadd := coxeterLength_inv_mul_longestPerm_add hν'S
    have hsymm : MvPolynomial.rename (Equiv.swap r (r + 1))
        (∏ p ∈ codeDiagram ν, (xPoly p.1 - yPoly p.2 : DoublePoly R)) =
        ∏ p ∈ codeDiagram ν, (xPoly p.1 - yPoly p.2) :=
      rename_swap_prod_xPoly_sub_yPoly fun a b ↦ by
        simp only [mem_codeDiagram_iff, Equiv.swap_apply_def]; split_ifs with h1 h2
        · subst h1; rw [hcode]
        · subst h2; rw [hcode]
        · rfl
    have hdiff := congrArg (adjNatDivDiff (MvPolynomial ℕ R) r)
      (ih (ν * simpleReflection r) hν'S hν'dom (by omega))
    have hlt : coxeterLength (ν * simpleReflection r * simpleReflection r) <
        coxeterLength (ν * simpleReflection r) := by
      simp only [mul_assoc, simpleReflection_mul_self, mul_one]; omega
    rw [adjNatDivDiff_doubleSchubert, ite_eq_left hlt, mul_assoc, simpleReflection_mul_self,
      mul_one, hdiag, Finset.prod_insert hnotmem, mul_comm, adjNatDivDiff_mul_of_swap_eq r hsymm,
      map_sub, xPoly_def, yPoly_def, adjNatDivDiff_X_self, adjNatDivDiff_C, sub_zero,
      mul_one] at hdiff
    exact hdiff

/-- Column-product form of the dominant approximation Schubert polynomial:
$\mathfrak{S}_{\mu_v}(x; y) = \prod_{q = 0}^{\mathfrak{c}(\mu_v)_0 - 1} E_{\lambda_q(v)}(x; y_q)$.
-/
theorem doubleSchubert_domApprox (v : SymmInf) :
    doubleSchubert R (domApprox v) =
      ∏ q ∈ Finset.range (lehmerCode (domApprox v) 0),
        linearFactElem R ((domPartition v).rowLen q) q := by
  rw [doubleSchubert_of_isDominant (isDominant_domApprox v)]
  simp only [linearFactElem_def]
  rw [Finset.prod_sigma' (Finset.range (lehmerCode (domApprox v) 0))
    (fun q ↦ Finset.range ((domPartition v).rowLen q)) (fun q i ↦ xPoly i - yPoly q)]
  refine Finset.prod_bij (fun p _ ↦ ⟨p.2, p.1⟩)
    (fun ⟨i, q⟩ hp ↦ by
      have hq : q < lehmerCode (domApprox v) i := mem_codeDiagram_iff.mp hp
      refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr
        (lt_of_lt_of_le hq (isDominant_domApprox v (Nat.zero_le i))), Finset.mem_range.mpr ?_⟩
      rwa [domPartition_def, YoungDiagram.rowLen_transpose, ← YoungDiagram.mem_iff_lt_colLen,
        mem_dominantDiagram_iff])
    (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by
      simp only [Sigma.mk.injEq, heq_eq_eq] at h; exact Prod.ext h.2 h.1)
    (fun ⟨q, i⟩ hmem ↦ by
      have hi := (Finset.mem_sigma.mp hmem).2
      rw [Finset.mem_range, domPartition_def, YoungDiagram.rowLen_transpose,
        ← YoungDiagram.mem_iff_lt_colLen, mem_dominantDiagram_iff] at hi
      exact ⟨(i, q), mem_codeDiagram_iff.mpr hi, rfl⟩)
    (fun _ _ ↦ rfl)

/-- The finite set of indices $q \neq i$ such that $\ell(u t_{i, q}) = \ell(u) + 1$. -/
@[no_expose] noncomputable def chevalleyCovers (u : SymmInf) (i : ℕ) : Finset ℕ :=
  (Finset.range (max (schubertBound u + 1) (i + 1) + 1)).filter fun q ↦
    q ≠ i ∧ coxeterLength (u * swapPerm i q) = coxeterLength u + 1

@[simp, grind =] theorem mem_chevalleyCovers_iff {u : SymmInf} {i q : ℕ} :
    q ∈ chevalleyCovers u i ↔ q ≠ i ∧ coxeterLength (u * swapPerm i q) = coxeterLength u + 1 := by
  simp only [chevalleyCovers, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  intro ⟨_, hlen⟩; set M := max (schubertBound u + 1) (i + 1)
  have huM : u ∈ symmSubgroup M :=
    symmSubgroup_mono (le_max_left _ _) (mem_symmSubgroup_schubertBound u)
  have hiM : i < M := by omega
  by_contra hnot; have hMq : M < q := by omega
  have hcover := (coxeterLength_mul_swapPerm_eq_add_one_iff (by omega : i < q) u).mp hlen
  have hui : (u : Equiv.Perm ℕ) i < M := apply_lt_of_mem_symmSubgroup huM hiM
  have huM_fix : (u : Equiv.Perm ℕ) M = M := huM M le_rfl
  have huq_fix : (u : Equiv.Perm ℕ) q = q := huM q hMq.le
  exact hcover.2 M hiM hMq ⟨by omega, by omega⟩

/-- **Single-variable Chevalley multiplication formula** over any scalar $c \in R[y]$:
$(x_i - c) \mathfrak{S}_u(x; y) = (y_{u(i)} - c) \mathfrak{S}_u(x; y) +
\sum_{q \in \mathrm{chevalleyCovers}(u, i)} \mathrm{sgn}(q - i) \mathfrak{S}_{u t_{i, q}}(x; y)$.
-/
theorem X_sub_C_mul_doubleSchubert (u : SymmInf) (i : ℕ) (c : MvPolynomial ℕ R) :
    (xPoly i - MvPolynomial.C c) * doubleSchubert R u =
      (yPoly ((u : Equiv.Perm ℕ) i) - MvPolynomial.C c) * doubleSchubert R u +
        ∑ q ∈ chevalleyCovers u i,
          (if i < q then (1 : DoublePoly R) else -1) * doubleSchubert R (u * swapPerm i q) := by
  classical
  rw [← sub_eq_zero]; refine eq_zero_of_forall_evalDiag_divDiff_eq_zero fun w ↦ ?_
  rw [map_sub, map_sub, sub_eq_zero, mul_comm (xPoly i - MvPolynomial.C c),
    evalDiag_divDiff_doubleSchubert_mul, xPoly_def, map_add, map_add, map_sum, map_sum,
    yPoly_def, ← map_sub, ← MvPolynomial.smul_eq_C_mul, LinearMap.map_smul,
    AlgHom.map_smul_of_tower, smul_eq_mul, evalDiag_divDiff_doubleSchubert]
  have hsum : ∑ q ∈ chevalleyCovers u i, evalDiag R (divDiff (MvPolynomial ℕ R) w
        ((if i < q then (1 : DoublePoly R) else -1) * doubleSchubert R (u * swapPerm i q))) =
      ∑ q ∈ chevalleyCovers u i,
        if u * swapPerm i q = w then (if i < q then (1 : MvPolynomial ℕ R) else -1) else 0 :=
    Finset.sum_congr rfl fun q _ ↦ by
      split_ifs with hlt heq heq <;> simp [evalDiag_divDiff_doubleSchubert, heq]
  rw [hsum]; by_cases hwu : w = u
  · subst hwu
    rw [skewDivDiff_self, map_sub, permAlgHom_X, permAlgHom_C, map_sub, evalDiag_def,
      MvPolynomial.aeval_X, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
      ite_eq_left rfl, mul_one, Finset.sum_eq_zero, add_zero]
    intro q hq; refine ite_eq_right fun heq ↦ (mem_chevalleyCovers_iff.mp hq).1 ?_
    have h1 : swapPerm i q = 1 := mul_left_cancel (show w * swapPerm i q = w * 1 by simpa using heq)
    simpa [swapPerm_apply_left] using congrArg (fun x : SymmInf ↦ (x : Equiv.Perm ℕ) i) h1
  · rw [ite_eq_right (Ne.symm hwu), mul_zero, zero_add]
    by_cases hex : ∃ q ∈ chevalleyCovers u i, u * swapPerm i q = w
    · obtain ⟨q₀, hq₀, rfl⟩ := hex; obtain ⟨hq₀i, hlen⟩ := mem_chevalleyCovers_iff.mp hq₀
      rw [skewDivDiff_mul_swapPerm_apply_X_sub_C hq₀i hlen, Finset.sum_eq_single q₀]
      · rw [ite_eq_left rfl]; split_ifs <;> simp
      · intro q _ hqq₀; refine ite_eq_right fun heq ↦ hqq₀ ?_
        have hsw : swapPerm i q = swapPerm i q₀ := mul_left_cancel heq
        simpa [swapPerm_apply_left] using congrArg (fun x : SymmInf ↦ (x : Equiv.Perm ℕ) i) hsw
      · intro h; exact absurd hq₀ h
    · push Not at hex
      rw [skewDivDiff_apply_X_sub_C_eq_zero c hwu fun q hqi hlen heq ↦
          hex q (mem_chevalleyCovers_iff.mpr ⟨hqi, by rwa [← heq]⟩) heq.symm,
        map_zero, Finset.sum_eq_zero fun q hq ↦ ite_eq_right (hex q hq)]

/-- Trivariate single-variable Chevalley formula in $R[x; y; z]$:
$(x_i - z_j) \mathfrak{S}_u(x; y) = (y_{u(i)} - z_j) \mathfrak{S}_u(x; y) +
\sum_{q \in \mathrm{chevalleyCovers}(u, i)} \mathrm{sgn}(q - i) \mathfrak{S}_{u t_{i, q}}(x; y)$.
-/
theorem X_sub_zPoly_mul_doubleSchubert (u : SymmInf) (i j : ℕ) :
    (xPoly i - MvPolynomial.C (yPoly j : DoublePoly R)) * doubleSchubert (MvPolynomial ℕ R) u =
      (yPoly ((u : Equiv.Perm ℕ) i) - MvPolynomial.C (yPoly j : DoublePoly R)) *
          doubleSchubert (MvPolynomial ℕ R) u +
        ∑ q ∈ chevalleyCovers u i,
          (if i < q then (1 : DoublePoly (MvPolynomial ℕ R)) else -1) *
            doubleSchubert (MvPolynomial ℕ R) (u * swapPerm i q) :=
  X_sub_C_mul_doubleSchubert (R := MvPolynomial ℕ R) u i (yPoly j)

variable (R) in
/-- The factorial elementary symmetric polynomial $E_{p, k}(x; y) \in R[x; y]$, equal to
$\mathfrak{S}_{c_{p, k}}(x; y)$ when $0 \le p \le k$ and $0$ otherwise. -/
noncomputable def factElemSymm (p : ℤ) (k : ℕ) : DoublePoly R :=
  if 0 ≤ p ∧ p ≤ k then doubleSchubert R (elemCyclePerm p.toNat k) else 0

variable (R) in
lemma factElemSymm_def (p : ℤ) (k : ℕ) :
    factElemSymm R p k =
      if 0 ≤ p ∧ p ≤ k then doubleSchubert R (elemCyclePerm p.toNat k) else 0 := rfl

/-- Vanishing of $E_{p, k}(x; y)$ for $p < 0$. -/
theorem factElemSymm_of_neg {p : ℤ} {k : ℕ} (hp : p < 0) : factElemSymm R p k = 0 := by
  rw [factElemSymm_def, ite_eq_right (fun h ↦ by omega)]

/-- Vanishing of $E_{p, k}(x; y)$ for $p > k$. -/
theorem factElemSymm_of_gt {p : ℤ} {k : ℕ} (hpk : (k : ℤ) < p) : factElemSymm R p k = 0 := by
  rw [factElemSymm_def, ite_eq_right (fun h ↦ by omega)]

/-- For $0 \le p \le k$, $E_{p, k}(x; y) = \mathfrak{S}_{c_{p, k}}(x; y)$. -/
theorem factElemSymm_of_le {p k : ℕ} (hpk : p ≤ k) :
    factElemSymm R (p : ℤ) k = doubleSchubert R (elemCyclePerm p k) := by
  rw [factElemSymm_def, ite_eq_left ⟨Int.natCast_nonneg p, Int.ofNat_le.mpr hpk⟩, Int.toNat_natCast]

@[simp] theorem factElemSymm_zero_left (k : ℕ) : factElemSymm R 0 k = 1 := by
  simpa using factElemSymm_of_le (R := R) (Nat.zero_le k)

/-- **Cauchy expansion of factorial elementary symmetric polynomials**: for $0 \le p \le k$,
$E_{p, k}(x; y) = C_{p, k}(x; y)$. -/
theorem factElemSymm_eq_cauchyElemSum {p k : ℕ} (hpk : p ≤ k) :
    factElemSymm R (p : ℤ) k = cauchyElemSum R p k := by
  induction p generalizing k with
  | zero => simp
  | succ p ih =>
    rw [factElemSymm_of_le hpk, ← sub_eq_zero]
    refine eq_zero_of_evalDiag_eq_zero_of_forall_adjNatDivDiff_eq_zero ?_ fun i ↦ ?_
    · classical
      have hne : elemCyclePerm (p + 1) k ≠ 1 := fun h1 ↦ by
        have := coxeterLength_elemCyclePerm hpk; rw [h1, coxeterLength_one] at this; omega
      rw [map_sub, evalDiag_doubleSchubert, ite_eq_right hne, evalDiag_cauchyElemSum R hpk,
        ite_eq_right (Nat.succ_ne_zero p), sub_self]
    · rw [map_sub, adjNatDivDiff_doubleSchubert,
        adjNatDivDiff_cauchyElemSum R (Nat.succ_pos p) hpk, Nat.succ_sub_one]
      have hiff := coxeterLength_elemCyclePerm_mul_simpleReflection_lt_iff
        (i := i) (Nat.succ_pos p) hpk
      by_cases hik : i = k - 1
      · subst hik; rw [ite_eq_left (hiff.mpr rfl), ite_eq_left rfl,
          elemCyclePerm_succ_right (Nat.succ_pos p) hpk, Nat.succ_sub_one,
          ← factElemSymm_of_le (by omega : p ≤ k - 1), ih (by omega), sub_self]
      · rw [ite_eq_right (mt hiff.mp hik), ite_eq_right hik, sub_self]

/-- **Molev–Sagan column formula for factorial elementary symmetric polynomials**: for
$0 \le p \le k$, $E_{p, k}(x; y) = M_{p, k}(x; y)$. -/
theorem factElemSymm_eq_molevSaganElemSum {p k : ℕ} (hpk : p ≤ k) :
    factElemSymm R (p : ℤ) k = molevSaganElemSum R p k :=
  (factElemSymm_eq_cauchyElemSum hpk).trans (cauchyElemSum_eq_molevSaganElemSum R p k)

/-- Top factorial elementary symmetric polynomial: $E_{k, k}(x; y) = E_k(x; y_0)$. -/
theorem factElemSymm_self (k : ℕ) : factElemSymm R (k : ℤ) k = linearFactElem R k 0 :=
  (factElemSymm_eq_cauchyElemSum le_rfl).trans (cauchyElemSum_self k)

/-- Simple reflection Schubert polynomial:
$\mathfrak{S}_{s_i}(x; y) = \sum_{r = 0}^i (x_r - y_r)$. -/
theorem doubleSchubert_simpleReflection (i : ℕ) :
    doubleSchubert R (simpleReflection i) = ∑ r ∈ Finset.range (i + 1), (xPoly r - yPoly r) := by
  have h1 : 1 ≤ i + 1 := Nat.succ_le_succ (Nat.zero_le i)
  have helem : simpleReflection i = elemCyclePerm 1 (i + 1) := by
    rw [elemCyclePerm_of_le h1, Nat.succ_sub_one, List.Ico.succ_top le_rfl,
      List.Ico.self_empty, List.nil_append, wordProd_singleton]
  rw [helem, ← factElemSymm_of_le h1, factElemSymm_eq_molevSaganElemSum h1,
    molevSaganElemSum_def, ite_eq_left h1, Nat.succ_sub_one,
    Finset.filter_true_of_mem fun a _ x y _ ↦ le_of_eq (congrArg a (Subsingleton.elim x y)),
    ← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin (i + 1))) _ _ fun _ ↦ by simp

/-- Identification of $E_{p, k}(x; y)$ with the single-column factorial Schur polynomial
$s_{(1^p)}(x_0, \dots, x_{k-1}; y)$ for $p \le k$. -/
theorem factElemSymm_eq_factorialSchur {p k : ℕ} (hpk : p ≤ k) :
    factElemSymm R (p : ℤ) k = factorialSchur R (colOneDiagram p) k := by
  have hcol : (colOneDiagram p).colLen 0 = p := by
    rw [YoungDiagram.colLen, Nat.find_eq_iff]; refine ⟨fun hmem ↦ ?_, fun j hj ↦ ?_⟩
    · have hlt := YoungDiagram.mem_iff_lt_rowLen.mp hmem
      rw [rowLen_colOneDiagram, ite_eq_right (lt_irrefl p)] at hlt; omega
    · push Not; rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, rowLen_colOneDiagram,
        ite_eq_left hj]; exact Nat.one_pos
  rw [factElemSymm_of_le hpk, factorialSchur_of_le (hcol.symm ▸ hpk),
    elemCyclePerm_eq_grassmannianPerm hpk]

/-- Positivity in $\mathcal{C}^+(y; z)$ under sorted variable substitution for $|A| \ge k$. -/
theorem substSubvars_factElemSymm_mem_diffSubsemiring {p k : ℕ} (hpk : p ≤ k) (A : Finset ℕ)
    (hA : k ≤ A.card) : substSubvars ℤ A (factElemSymm ℤ (p : ℤ) k) ∈ diffSubsemiring :=
  factElemSymm_eq_molevSaganElemSum (R := ℤ) hpk ▸
    substSubvars_molevSaganElemSum_mem_diffSubsemiring A hA

/-- Graham positivity in $\mathcal{G}^+(y)$ under sorted substitution and diagonal specialization
for $|A| \ge k$. -/
theorem evalDiag_substSubvars_factElemSymm_mem_grahamSubsemiring {p k : ℕ} (hpk : p ≤ k)
    (A : Finset ℕ) (hA : k ≤ A.card) :
    evalDiag ℤ (substSubvars ℤ A (factElemSymm ℤ (p : ℤ) k)) ∈ grahamSubsemiring :=
  factElemSymm_eq_molevSaganElemSum (R := ℤ) hpk ▸
    evalDiag_substSubvars_molevSaganElemSum_mem_grahamSubsemiring A hA

end DominantChevalleyAndFactorial

section Witnesses
variable {R : Type*} [CommRing R]

/-- Concrete witness: $\mathfrak{S}_{s_0}(x; y) = x_0 - y_0$. -/
theorem doubleSchubert_simpleReflection_zero :
    doubleSchubert R (simpleReflection 0) = xPoly 0 - yPoly 0 := by
  rw [doubleSchubert_simpleReflection, Finset.sum_range_one]

/-- Concrete non-vanishing witness over `ℤ`: $\mathfrak{S}_{s_0}(x; y) \neq 0$. -/
theorem doubleSchubert_int_simpleReflection_zero_ne_zero :
    doubleSchubert ℤ (simpleReflection 0) ≠ 0 := by
  rw [doubleSchubert_simpleReflection_zero]; intro h0
  have h1 := congrArg (fun P ↦ MvPolynomial.eval (fun _ ↦ (1 : ℤ)) (evalCoeffZero ℤ P)) h0
  simp at h1

/-- Concrete witness for $E_{1, 2}(x; y) = (x_0 - y_0) + (x_1 - y_1)$. -/
theorem factElemSymm_one_two :
    factElemSymm R 1 2 = (xPoly 0 - yPoly 0) + (xPoly 1 - yPoly 1) := by
  rw [show (1 : ℤ) = (1 : ℕ) from rfl, factElemSymm_eq_cauchyElemSum (by omega),
    cauchyElemSum_one_two]

/-- Non-vacuity witness for `HasDiffNonnegStructureConstant`:
$c_{1, s_0}^1(y; z) = y_0 - z_0 \in \mathcal{C}^+(y; z)$. -/
theorem hasDiffNonnegStructureConstant_one_simpleReflection_zero_one :
    HasDiffNonnegStructureConstant 1 (simpleReflection 0) 1 := by
  rw [hasDiffNonnegStructureConstant_iff, doubleSchubertCoeff_def, skewDivDiff_one_one,
    one_apply_eq_self, doubleSchubert_simpleReflection_zero]
  exact xPoly_sub_yPoly_mem_diffSubsemiring 0 0

end Witnesses

end Combinatorics.DoubleSchubert
