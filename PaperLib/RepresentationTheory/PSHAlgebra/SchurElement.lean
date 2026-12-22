module

public import PaperLib.RepresentationTheory.PSHAlgebra.JacobiTrudi
public import PaperLib.RepresentationTheory.PSHAlgebra.SinglePrimitive

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cauchy Matrix Pairing, Schur Elements, and Basis Positivity

Cauchy $0$-$1$ matrix inner product, Jacobi–Trudi Schur elements, Hall orthonormality, and basis
positivity for a single primitive $\rho$ of a positive self-adjoint Hopf (PSH) algebra under
standard Lean axioms:
- The Cauchy $0$-$1$ matrix inner product formula
  $\langle \prod_i e_{\alpha_i}(\rho), \prod_j h_{\beta_j}(\rho) \rangle = M(\alpha, \beta)$
  (`inner_prod_elemGen_compGen`).
- Single-primitive Schur elements $w_{\rho, d} \coloneqq J_d(h(\rho))$ (`schurElem`), their
  transpose duality $w_{\rho, d} = J_{d^{\mathsf{T}}}(e(\rho))$, orientation swap, Hall
  orthonormality (`inner_schurElem`), and single-row and single-column evaluations
  (`schurElem_of_colLen_le_one`, `schurElem_of_rowLen_le_one`).
- Positivity realizing every $w_{\rho, d}$ as a genuine pure-$\rho$ basis element (`schurBasis`,
  `ofBasis_schurBasis`, `isPos_schurElem`).

## Main declarations

- `RepresentationTheory.PSHAlgebra.inner_prod_elemGen_compGen`: Cauchy $0$-$1$ matrix inner
  product formula for products of elementary and complete generators.
- `RepresentationTheory.PSHAlgebra.schurElem`,
  `RepresentationTheory.PSHAlgebra.schurElem_eq_jacobiTrudi_elemGen_transpose`,
  `RepresentationTheory.PSHAlgebra.schurElem_swap`,
  `RepresentationTheory.PSHAlgebra.inner_schurElem`,
  `RepresentationTheory.PSHAlgebra.schurElem_bot`,
  `RepresentationTheory.PSHAlgebra.schurElem_of_colLen_le_one`,
  `RepresentationTheory.PSHAlgebra.schurElem_of_rowLen_le_one`: Schur elements, transpose duality,
  orientation swap, Hall orthonormality, and single-row/column evaluations.
- `RepresentationTheory.PSHAlgebra.exists_isPurePrim_ofBasis_eq_schurElem`,
  `RepresentationTheory.PSHAlgebra.schurBasis`,
  `RepresentationTheory.PSHAlgebra.isPurePrim_schurBasis`,
  `RepresentationTheory.PSHAlgebra.ofBasis_schurBasis`,
  `RepresentationTheory.PSHAlgebra.eq_schurBasis_of_ofBasis_eq`,
  `RepresentationTheory.PSHAlgebra.isPos_schurElem`: positivity of Schur elements in the graded
  pure-$\rho$ basis.

## References

* Ehud Meir, *The Image of Functor Morphing*, arXiv:2603.26368 (2026) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

namespace RepresentationTheory.PSHAlgebra

/-! ### Cauchy zero-one matrix inner product formula -/

section CauchyPairing

variable {P : PSHAlgebra} {ρ : P.Primitive}

private lemma adj_compGen_prod_elemGen (s : P.PrimSplit ρ) {r : ℕ} (α : Fin r → ℕ) (k : ℕ) :
    P.adj (compGen s k) (∏ i : Fin r, elemGen s (α i)) =
      ∑ v : Fin r → Bool,
        if (Finset.univ.filter fun i ↦ v i = true).card = k ∧ ∀ i, v i = true → 1 ≤ α i then
          ∏ i : Fin r, elemGen s (if v i = true then α i - 1 else α i)
        else 0 := by
  classical
  induction r generalizing k with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Finset.filter_empty, Finset.card_empty,
      Fintype.sum_unique, IsEmpty.forall_iff, and_true]
    rcases k with _ | k
    · simp
    · simp only [show (0 : ℕ) ≠ k + 1 by omega, ↓reduceIte, compGen_def]
      exact P.adj_ofBasis_unit (by dsimp; nlinarith [ρ.property.1])
  | succ r ih =>
    rw [Fin.prod_univ_castSucc, adj_compGen_mul]
    have hlast : ∀ j ∈ Finset.range (k + 1),
        P.adj (compGen s j) (∏ i : Fin r, elemGen s (α (Fin.castSucc i))) *
          P.adj (compGen s (k - j)) (elemGen s (α (Fin.last r))) =
        (if j = k then P.adj (compGen s k) (∏ i : Fin r, elemGen s (α (Fin.castSucc i))) *
            elemGen s (α (Fin.last r)) else 0) +
        (if j + 1 = k ∧ 1 ≤ α (Fin.last r) then
          P.adj (compGen s (k - 1)) (∏ i : Fin r, elemGen s (α (Fin.castSucc i))) *
            elemGen s (α (Fin.last r) - 1) else 0) := by
      intro j hj; rw [Finset.mem_range] at hj; rw [adj_compGen_elemGen]
      by_cases hkj : k - j = 0
      · have hjeq : j = k := by omega
        subst hjeq; simp
      · by_cases hkj1 : k - j = 1 ∧ 1 ≤ α (Fin.last r)
        · rw [ite_eq_right hkj, ite_eq_left hkj1, ite_eq_right (by omega : j ≠ k), zero_add,
            ite_eq_left ⟨by omega, hkj1.2⟩, show j = k - 1 by omega]
        · rw [ite_eq_right hkj, ite_eq_right hkj1, mul_zero, ite_eq_right (by omega : j ≠ k),
            ite_eq_right (by omega : ¬ (j + 1 = k ∧ 1 ≤ α (Fin.last r))), add_zero]
    rw [Finset.sum_congr rfl hlast, Finset.sum_add_distrib]
    have hsA : ∑ j ∈ Finset.range (k + 1), (if j = k then P.adj (compGen s k)
        (∏ i : Fin r, elemGen s (α (Fin.castSucc i))) * elemGen s (α (Fin.last r)) else 0) =
        P.adj (compGen s k) (∏ i : Fin r, elemGen s (α (Fin.castSucc i))) *
          elemGen s (α (Fin.last r)) := by
      rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_self k))]
    have hsB : ∑ j ∈ Finset.range (k + 1), (if j + 1 = k ∧ 1 ≤ α (Fin.last r) then
          P.adj (compGen s (k - 1)) (∏ i : Fin r, elemGen s (α (Fin.castSucc i))) *
            elemGen s (α (Fin.last r) - 1) else 0) =
        if 1 ≤ k ∧ 1 ≤ α (Fin.last r) then P.adj (compGen s (k - 1))
          (∏ i : Fin r, elemGen s (α (Fin.castSucc i))) * elemGen s (α (Fin.last r) - 1)
        else 0 := by
      by_cases h : 1 ≤ k ∧ 1 ≤ α (Fin.last r)
      · rw [ite_eq_left h, Finset.sum_eq_single (k - 1)
          (fun _ _ hne ↦ ite_eq_right fun h' ↦ hne (by omega))
          (fun hmem ↦ absurd (Finset.mem_range.mpr (by omega)) hmem), ite_eq_left ⟨by omega, h.2⟩]
      · rw [ite_eq_right h]
        exact Finset.sum_eq_zero fun _ _ ↦ ite_eq_right fun h' ↦ h ⟨by omega, h'.2⟩
    rw [hsA, hsB, ih (fun i ↦ α (Fin.castSucc i)) k]; symm
    rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (r + 1) ↦ Bool)), Fintype.sum_prod_type,
      Fintype.sum_bool, add_comm]
    have hcard_f : ∀ (b : Bool) (u : Fin r → Bool),
        (Finset.univ.filter fun i : Fin (r + 1) ↦
          Fin.snocEquiv (fun _ ↦ Bool) (b, u) i = true).card =
        (Finset.univ.filter fun i : Fin r ↦ u i = true).card + if b = true then 1 else 0 :=
      fun b u ↦ by
        rw [Finset.card_filter, Fin.sum_univ_castSucc, ← Finset.card_filter]
        simp [Fin.snocEquiv_apply]
    congr 1
    · rw [Finset.sum_mul]; refine Fintype.sum_congr _ _ fun u ↦ ?_
      have hiff : ((Finset.univ.filter fun i : Fin (r + 1) ↦
            Fin.snocEquiv (fun _ ↦ Bool) (false, u) i = true).card = k ∧
            ∀ i : Fin (r + 1), Fin.snocEquiv (fun _ ↦ Bool) (false, u) i = true → 1 ≤ α i) ↔
          ((Finset.univ.filter fun i : Fin r ↦ u i = true).card = k ∧
            ∀ i : Fin r, u i = true → 1 ≤ α (Fin.castSucc i)) := by
        rw [hcard_f]; simp [Fin.forall_fin_succ', Fin.snocEquiv_apply]
      by_cases hc : (Finset.univ.filter fun i ↦ u i = true).card = k ∧
          ∀ i, u i = true → 1 ≤ α (Fin.castSucc i)
      · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc, Fin.prod_univ_castSucc]
        simp [Fin.snocEquiv_apply]
      · rw [ite_eq_right (mt hiff.mp hc), ite_eq_right hc, zero_mul]
    · by_cases hk0 : 1 ≤ k ∧ 1 ≤ α (Fin.last r)
      · rw [ite_eq_left hk0, ih (fun i ↦ α (Fin.castSucc i)) (k - 1), Finset.sum_mul]
        refine Fintype.sum_congr _ _ fun u ↦ ?_
        have hiff : ((Finset.univ.filter fun i : Fin (r + 1) ↦
              Fin.snocEquiv (fun _ ↦ Bool) (true, u) i = true).card = k ∧
              ∀ i : Fin (r + 1), Fin.snocEquiv (fun _ ↦ Bool) (true, u) i = true → 1 ≤ α i) ↔
            ((Finset.univ.filter fun i : Fin r ↦ u i = true).card = k - 1 ∧
              ∀ i : Fin r, u i = true → 1 ≤ α (Fin.castSucc i)) := by
          rw [hcard_f, ite_eq_left rfl, Fin.forall_fin_succ']
          simp only [Fin.snocEquiv_apply, Fin.snoc_castSucc, Fin.snoc_last, hk0.2, true_implies,
            and_true]
          have hk1 : 1 ≤ k := hk0.1; exact and_congr_left' (by omega)
        by_cases hc : (Finset.univ.filter fun i ↦ u i = true).card = k - 1 ∧
            ∀ i, u i = true → 1 ≤ α (Fin.castSucc i)
        · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc, Fin.prod_univ_castSucc]
          simp [Fin.snocEquiv_apply]
        · rw [ite_eq_right (mt hiff.mp hc), ite_eq_right hc, zero_mul]
      · rw [ite_eq_right hk0]
        refine Finset.sum_eq_zero fun u _ ↦ ite_eq_right fun hc ↦ hk0 ⟨?_, ?_⟩
        · have h1 := hc.1; rw [hcard_f, ite_eq_left rfl] at h1; omega
        · exact hc.2 (Fin.last r) (by simp [Fin.snocEquiv_apply])

private lemma mem_support_prod_elemGen (s : P.PrimSplit ρ) {r : ℕ} (α : Fin r → ℕ)
    {ω : Σ n, P.Ω n} (hω : ω ∈ (∏ i : Fin r, elemGen s (α i)).support) :
    P.IsPurePrim ρ ω ∧ ω.1 = (∑ i : Fin r, α i) * ρ.val.1 := by
  induction r generalizing ω with
  | zero =>
    rw [Finset.prod_eq_one (fun i _ ↦ Fin.elim0 i), ← ofBasis_unit, support_ofBasis,
      Finset.mem_singleton] at hω; subst hω; exact ⟨P.isPurePrim_unit ρ, by simp⟩
  | succ r ihr =>
    rw [Fin.prod_univ_castSucc] at hω
    have hex : ∃ η ∈ (∏ i : Fin r, elemGen s (α (Fin.castSucc i))).support,
        ω ∈ (P.ofBasis η * elemGen s (α (Fin.last r))).support := by
      by_contra hnone; push Not at hnone; apply Finsupp.mem_support_iff.mp hω; rw [mul_apply]
      refine Finset.sum_eq_zero fun η hη ↦ Finset.sum_eq_zero fun ζ hζ ↦ ?_
      rw [elemGen_def, support_ofBasis, Finset.mem_singleton] at hζ; subst hζ
      have h0 := Finsupp.notMem_support_iff.mp (hnone η hη)
      rw [elemGen_def, ofBasis_mul_apply] at h0; rw [h0, mul_zero]
    obtain ⟨η, hη, hωη⟩ := hex; rw [elemGen_def] at hωη
    obtain ⟨hη_pure, hη_deg⟩ := ihr (fun i ↦ α (Fin.castSucc i)) hη
    have hω_pure := (P.isPurePrim_def ρ _).mpr <| P.isSupportedOn_of_mem_support_mul
      ((P.isPurePrim_def ρ _).mp hη_pure)
      ((P.isPurePrim_def ρ _).mp (isPurePrim_elemBasis s _)) hωη
    have hω_deg := deg_eq_add_of_mem_support_mul hωη; dsimp only at hω_deg
    rw [hω_deg, hη_deg, Fin.sum_univ_castSucc, add_mul]; exact ⟨hω_pure, rfl⟩

private lemma inner_prod_elemGen_one (s : P.PrimSplit ρ) {r : ℕ} (α : Fin r → ℕ) :
    P.inner (∏ i : Fin r, elemGen s (α i)) 1 = if ∀ i, α i = 0 then 1 else 0 := by
  by_cases hall : ∀ i, α i = 0
  · rw [ite_eq_left hall, Finset.prod_eq_one fun i _ ↦ by rw [hall i, elemGen_zero],
      ← ofBasis_unit, inner_ofBasis_ofBasis, ite_eq_left rfl]
  · rw [ite_eq_right hall, ← ofBasis_unit, inner_ofBasis_right]; by_contra hne
    obtain ⟨_, hdeg⟩ := mem_support_prod_elemGen s α (Finsupp.mem_support_iff.mpr hne)
    push Not at hall; obtain ⟨i₀, _⟩ := hall
    have hsum_pos : 1 ≤ ∑ i : Fin r, α i := by
      have := Finset.single_le_sum (f := α) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀); omega
    dsimp only at hdeg; nlinarith [ρ.property.1]

/-- Cauchy $0$-$1$ matrix inner product formula for products of elementary and complete generators
of $\rho$:
$\langle \prod_{i=0}^{r-1} e_{\alpha_i}(\rho), \prod_{j=0}^{m-1} h_{\beta_j}(\rho) \rangle =
\mathrm{zeroOneMatrixCount}(\alpha, \beta)$. -/
theorem inner_prod_elemGen_compGen (s : P.PrimSplit ρ) {r m : ℕ}
    (α : Fin r → ℕ) (β : Fin m → ℕ) :
    P.inner (∏ i : Fin r, elemGen s (α i)) (∏ j : Fin m, compGen s (β j)) =
      (zeroOneMatrixCount α β : ℤ) := by
  classical
  induction m generalizing α with
  | zero =>
    rw [Finset.prod_eq_one (fun j _ ↦ Fin.elim0 j), inner_prod_elemGen_one,
      zeroOneMatrixCount_comm, zeroOneMatrixCount_zero_left]; split_ifs <;> simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc, mul_comm, ← inner_adj, adj_compGen_prod_elemGen, inner_sum_left]
    set P_v : (Fin r → Bool) → Prop := fun v ↦
      (Finset.univ.filter fun i ↦ v i = true).card = β (Fin.last m) ∧ ∀ i, v i = true → 1 ≤ α i
    have hstep : ∑ v : Fin r → Bool,
        P.inner
          (if P_v v then ∏ i : Fin r, elemGen s (if v i = true then α i - 1 else α i) else 0)
          (∏ j : Fin m, compGen s (β (Fin.castSucc j))) =
        ∑ v ∈ Finset.univ.filter P_v,
          (zeroOneMatrixCount (fun i ↦ if v i = true then α i - 1 else α i)
            (fun j ↦ β (Fin.castSucc j)) : ℤ) := by
      rw [Finset.sum_filter]; refine Fintype.sum_congr _ _ fun v ↦ ?_
      by_cases h : P_v v
      · rw [ite_eq_left h, ite_eq_left h, ih]
      · rw [ite_eq_right h, ite_eq_right h, map_zero, AddMonoidHom.zero_apply]
    rw [hstep, ← Nat.cast_sum]; congr 1
    rw [zeroOneMatrixCount_def]; simp_rw [zeroOneMatrixCount_def]
    let Fib (v : Fin r → Bool) :=
      {N : Matrix (Fin r) (Fin m) Bool //
        (∀ i, (Finset.univ.filter fun j ↦ N i j = true).card =
          if v i = true then α i - 1 else α i) ∧
        (∀ j, (Finset.univ.filter fun i ↦ N i j = true).card = β (Fin.castSucc j))}
    have hcard_sigma : Fintype.card (Σ v : Finset.univ.filter P_v, Fib v.val) =
        ∑ v ∈ Finset.univ.filter P_v, Fintype.card (Fib v) := by
      rw [Fintype.card_sigma, Finset.univ_eq_attach,
        Finset.sum_attach (Finset.univ.filter P_v) (fun v ↦ Fintype.card (Fib v))]
    rw [← hcard_sigma]; symm
    refine Fintype.card_congr
      { toFun := fun ⟨M, hrow, hcol⟩ ↦
          let v : Fin r → Bool := fun i ↦ M i (Fin.last m)
          have hv : v ∈ Finset.univ.filter P_v := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hcol (Fin.last m), fun i hi ↦ by
              rw [← hrow i]
              exact Finset.card_pos.mpr
                ⟨Fin.last m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩⟩
          ⟨⟨v, hv⟩, ⟨Matrix.of fun i j ↦ M i (Fin.castSucc j),
            fun i ↦ by
              have hsplit := hrow i
              rw [Finset.card_filter, Fin.sum_univ_castSucc, ← Finset.card_filter] at hsplit
              simp only [Matrix.of_apply]
              by_cases hit : v i = true
              · rw [ite_eq_left hit] at hsplit ⊢; exact (Nat.sub_eq_of_eq_add hsplit.symm).symm
              · rw [ite_eq_right hit, add_zero] at hsplit; rw [ite_eq_right hit]; exact hsplit,
            fun j ↦ by simp only [Matrix.of_apply]; exact hcol (Fin.castSucc j)⟩⟩
        invFun := fun ⟨⟨v, hv⟩, ⟨N, hrow, hcol⟩⟩ ↦
          ⟨Matrix.of fun i j ↦ Fin.lastCases (v i) (fun j' ↦ N i j') j,
            fun i ↦ by
              rw [Finset.card_filter, Fin.sum_univ_castSucc]
              simp only [Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last]
              have h1 := hrow i; rw [Finset.card_filter] at h1; rw [h1]
              by_cases hit : v i = true
              · have := (Finset.mem_filter.mp hv).2.2 i hit
                rw [ite_eq_left hit, ite_eq_left hit]; omega
              · rw [ite_eq_right hit, ite_eq_right hit, add_zero],
            fun j ↦ Fin.lastCases (by
                simp only [Matrix.of_apply, Fin.lastCases_last]
                exact (Finset.mem_filter.mp hv).2.1)
              (fun j' ↦ by simpa only [Matrix.of_apply, Fin.lastCases_castSucc] using hcol j') j⟩
        left_inv := fun ⟨M, _, _⟩ ↦ Subtype.ext <| Matrix.ext fun i j ↦
          Fin.lastCases (by simp) (fun _ ↦ by simp) j
        right_inv := fun ⟨⟨v, hv⟩, ⟨N, hrow, hcol⟩⟩ ↦ by
          dsimp only
          have h1 : (⟨fun i ↦ Fin.lastCases (v i) (N i) (Fin.last m), by
              simpa only [Fin.lastCases_last] using hv⟩ : ↥(Finset.univ.filter P_v)) = ⟨v, hv⟩ :=
            Subtype.ext (funext fun i ↦ by simp)
          refine Sigma.ext h1 ?_
          have h2 : Matrix.of (fun i (j : Fin m) ↦ Fin.lastCases (v i) (N i) j.castSucc) = N :=
            Matrix.ext fun i j ↦ by simp
          rw [Subtype.heq_iff_coe_eq (fun _ ↦ by simp only [Matrix.of_apply, Fin.lastCases_last])]
          exact h2 }

end CauchyPairing

/-! ### Schur elements, transpose duality, Hall orthonormality, and positivity -/

section SchurElements

variable {P : PSHAlgebra} {ρ : P.Primitive}

private lemma sum_alternating_elemGen_mul_compGen_ring (s : P.PrimSplit ρ) {k : ℕ} (hk : 1 ≤ k) :
    ∑ i ∈ Finset.range (k + 1),
      (-1 : P.Carrier) ^ i * elemGen s i * compGen s (k - i) = 0 := by
  have h := sum_alternating_elemGen_mul_compGen s k
  rw [ite_eq_right (by omega : k ≠ 0)] at h; convert h using 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_assoc, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]

/-- The Schur element $w_{\rho, d} \coloneqq J_d(h(\rho)) \in P.\mathrm{Carrier}$ associated to an
ordered primitive splitting $s$ of $\rho$ and a Young diagram $d$. -/
noncomputable def schurElem (s : P.PrimSplit ρ) (d : YoungDiagram) : P.Carrier :=
  jacobiTrudi (compGen s) d

lemma schurElem_def (s : P.PrimSplit ρ) (d : YoungDiagram) :
    schurElem s d = jacobiTrudi (compGen s) d := rfl

/-- Transpose duality of Schur elements: $w_{\rho, d} = J_{d^{\mathsf{T}}}(e(\rho))$ for every
Young diagram $d$. -/
theorem schurElem_eq_jacobiTrudi_elemGen_transpose (s : P.PrimSplit ρ) (d : YoungDiagram) :
    schurElem s d = jacobiTrudi (elemGen s) d.transpose :=
  (jacobiTrudi_dual (elemGen_zero s) (compGen_zero s)
    (fun _ hk ↦ sum_alternating_elemGen_mul_compGen_ring s hk) d).symm

/-- Reversing the orientation $(\alpha, \beta) \mapsto (\beta, \alpha)$ transposes the Young
diagram indexing Schur elements. -/
@[simp, grind =]
theorem schurElem_swap (s : P.PrimSplit ρ) (d : YoungDiagram) :
    schurElem s.swap d = schurElem s d.transpose := by
  rw [schurElem_def, show compGen s.swap = elemGen s from funext (compGen_swap s),
    schurElem_eq_jacobiTrudi_elemGen_transpose, d.transpose_transpose]

/-- Hall orthonormality of Schur elements: $\langle w_{\rho, d_1}, w_{\rho, d_2} \rangle =
\delta_{d_1, d_2}$. -/
theorem inner_schurElem (s : P.PrimSplit ρ) (d₁ d₂ : YoungDiagram) [Decidable (d₁ = d₂)] :
    P.inner (schurElem s d₁) (schurElem s d₂) = if d₁ = d₂ then 1 else 0 :=
  inner_jacobiTrudi_eq_delta (elemGen_zero s) (compGen_zero s)
    (fun _ hk ↦ sum_alternating_elemGen_mul_compGen_ring s hk)
    P.inner (fun α β ↦ inner_prod_elemGen_compGen s α β) d₁ d₂

/-- Evaluation of the Schur element on the empty Young diagram: $w_{\rho, \bot} = 1$. -/
@[simp, grind =]
theorem schurElem_bot (s : P.PrimSplit ρ) : schurElem s ⊥ = 1 := by
  rw [schurElem_def, jacobiTrudi_bot]

/-- Single-row evaluation of Schur elements: if $d$ has at most one row ($d.\mathrm{colLen}\;0 \le
1$), then $w_{\rho, d} = h_{d_0}(\rho)$. -/
theorem schurElem_of_colLen_le_one (s : P.PrimSplit ρ) {d : YoungDiagram} (hd : d.colLen 0 ≤ 1) :
    schurElem s d = compGen s (d.rowLen 0) := by
  rw [schurElem_def, jacobiTrudi_of_colLen_le_one (compGen_zero s) hd]

/-- Single-column evaluation of Schur elements: if $d$ has at most one column
($d.\mathrm{rowLen}\;0 \le 1$), then $w_{\rho, d} = e_{d.\mathrm{colLen}\;0}(\rho)$. -/
theorem schurElem_of_rowLen_le_one (s : P.PrimSplit ρ) {d : YoungDiagram} (hd : d.rowLen 0 ≤ 1) :
    schurElem s d = elemGen s (d.colLen 0) := by
  rw [schurElem_eq_jacobiTrudi_elemGen_transpose,
    jacobiTrudi_of_colLen_le_one (elemGen_zero s) (by rwa [d.colLen_transpose]),
    d.rowLen_transpose]

private lemma card_filter_lt_fin {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ i.val < k).card = k := by
  have hbi : (Finset.univ.filter fun i : Fin n ↦ i.val < k) = (Finset.range k).attach.map
      ⟨fun i ↦ ⟨i.val, lt_of_lt_of_le (Finset.mem_range.mp i.property) hk⟩,
       fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_attach]
    exact ⟨fun hi ↦ ⟨⟨i.val, Finset.mem_range.mpr hi⟩, rfl⟩,
      fun ⟨⟨i', hi'⟩, h⟩ ↦ by cases h; exact Finset.mem_range.mp hi'⟩
  rw [hbi, Finset.card_map, Finset.card_attach, Finset.card_range]

private lemma sum_rowLen_prefix_eq_sum_min (d : YoungDiagram) (k : ℕ) :
    ∑ i ∈ Finset.range k, d.rowLen i = ∑ j : Fin (d.rowLen 0), min k (d.colLen j.val) := by
  have hrow : ∀ i : ℕ, d.rowLen i =
      ∑ j : Fin (d.rowLen 0), if i < d.colLen j.val then 1 else 0 := fun i ↦ by
    rw [← card_filter_lt_fin (d.rowLen_anti 0 i (Nat.zero_le _)), Finset.card_filter]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [← d.mem_iff_lt_rowLen, ← d.mem_iff_lt_colLen]
  simp_rw [hrow]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.card_filter,
    show (Finset.range k).filter (fun i ↦ i < d.colLen j.val) =
      Finset.range (min k (d.colLen j.val)) from by
        ext i; simp [Finset.mem_filter, Finset.mem_range, lt_min_iff],
    Finset.card_range]

private lemma sum_rowLen_eq_card (d : YoungDiagram) :
    ∑ i : Fin (d.colLen 0), d.rowLen i.val = d.card := by
  rw [← d.sum_rowLens_eq_card, ← List.sum_ofFn]; congr 1
  exact List.ext_get (by simp [d.length_rowLens]) fun i _ _ ↦ by simp [d.get_rowLens]

private lemma prefix_rowSum_eq_sum_col {r c : ℕ} (M : Matrix (Fin r) (Fin c) Bool)
    (α : Fin r → ℕ) (hrow : ∀ i, (Finset.univ.filter fun j ↦ M i j = true).card = α i) (k : ℕ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ i.val < k), α i =
      ∑ j : Fin c, (Finset.univ.filter fun i : Fin r ↦ i.val < k ∧ M i j = true).card := by
  calc ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ i.val < k), α i
      = ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ i.val < k),
          (Finset.univ.filter fun j : Fin c ↦ M i j = true).card :=
        Finset.sum_congr rfl fun i _ ↦ (hrow i).symm
    _ = ∑ j : Fin c, (Finset.univ.filter fun i : Fin r ↦ i.val < k ∧ M i j = true).card := by
        simp_rw [Finset.card_filter, Finset.sum_filter]
        simp_rw [show ∀ i : Fin r,
            (if i.val < k then ∑ j : Fin c, if M i j = true then 1 else 0 else 0) =
              ∑ j : Fin c, if i.val < k ∧ M i j = true then 1 else 0 from fun i ↦ by
          by_cases hi : i.val < k <;> simp [hi]]
        exact Finset.sum_comm

private lemma card_col_lt_le_min {r c : ℕ} (d : YoungDiagram) (M : Matrix (Fin r) (Fin c) Bool)
    (hcol : ∀ j : Fin c, (Finset.univ.filter fun i ↦ M i j = true).card = d.colLen j.val)
    {k : ℕ} (hk : k ≤ r) (j : Fin c) :
    (Finset.univ.filter fun i : Fin r ↦ i.val < k ∧ M i j = true).card ≤ min k (d.colLen j.val) :=
  le_min ((Finset.card_le_card fun _ hi ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.1⟩).trans_eq
    (card_filter_lt_fin hk))
    (by rw [← hcol j]; exact Finset.card_le_card fun _ hi ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.2⟩)

private lemma zeroOneMatrixCount_rowLen_colLen (d : YoungDiagram) :
    zeroOneMatrixCount (fun i : Fin (d.colLen 0) ↦ d.rowLen i.val)
      (fun j : Fin (d.rowLen 0) ↦ d.colLen j.val) = 1 := by
  classical
  rw [zeroOneMatrixCount_def]
  let M₀ : Matrix (Fin (d.colLen 0)) (Fin (d.rowLen 0)) Bool :=
    Matrix.of fun i j ↦ decide ((i.val, j.val) ∈ d)
  have hM₀_row : ∀ i : Fin (d.colLen 0),
      (Finset.univ.filter fun j : Fin (d.rowLen 0) ↦ M₀ i j = true).card = d.rowLen i.val :=
    fun i ↦ by
      simp only [M₀, Matrix.of_apply, decide_eq_true_eq, d.mem_iff_lt_rowLen]
      exact card_filter_lt_fin (d.rowLen_anti 0 i.val (Nat.zero_le _))
  have hM₀_col : ∀ j : Fin (d.rowLen 0),
      (Finset.univ.filter fun i : Fin (d.colLen 0) ↦ M₀ i j = true).card = d.colLen j.val :=
    fun j ↦ by
      simp only [M₀, Matrix.of_apply, decide_eq_true_eq, d.mem_iff_lt_colLen]
      exact card_filter_lt_fin (d.colLen_anti 0 j.val (Nat.zero_le _))
  refine Fintype.card_eq_one_iff.mpr
    ⟨⟨M₀, hM₀_row, hM₀_col⟩, fun ⟨M, hrow, hcol⟩ ↦ Subtype.ext ?_⟩
  have hpref : ∀ (k : ℕ) (_ : k ≤ d.colLen 0) (j : Fin (d.rowLen 0)),
      (Finset.univ.filter fun i : Fin (d.colLen 0) ↦ i.val < k ∧ M i j = true).card =
        min k (d.colLen j.val) := by
    intro k hk; have hle := card_col_lt_le_min d M hcol hk
    have hsum_eq : ∑ j : Fin (d.rowLen 0),
        (Finset.univ.filter fun i : Fin (d.colLen 0) ↦ i.val < k ∧ M i j = true).card =
        ∑ j : Fin (d.rowLen 0), min k (d.colLen j.val) := by
      have h1 : ∑ j : Fin (d.rowLen 0), min k (d.colLen j.val) ≤ ∑ j : Fin (d.rowLen 0),
          (Finset.univ.filter fun i : Fin (d.colLen 0) ↦ i.val < k ∧ M i j = true).card := by
        rw [← sum_rowLen_prefix_eq_sum_min d k]
        have hLHS_eq : ∑ i ∈ Finset.range k, d.rowLen i =
            ∑ i ∈ Finset.univ.filter (fun i : Fin (d.colLen 0) ↦ i.val < k), d.rowLen i.val :=
          (Finset.sum_bij (fun i _ ↦ i.val)
            (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
            (fun _ _ _ _ h ↦ Fin.ext h)
            (fun i hi ↦ ⟨⟨i, lt_of_lt_of_le (Finset.mem_range.mp hi) hk⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hi⟩, rfl⟩)
            (fun _ _ ↦ rfl)).symm
        rw [hLHS_eq, prefix_rowSum_eq_sum_col M _ hrow k]
      exact le_antisymm (Finset.sum_le_sum fun j _ ↦ hle j) h1
    intro j; by_contra hne
    have hstrict := Finset.sum_lt_sum (fun j' _ ↦ hle j')
      ⟨j, Finset.mem_univ j, lt_of_le_of_ne (hle j) hne⟩
    omega
  refine Matrix.ext fun i j ↦ ?_
  have hdiff : (Finset.univ.filter fun i' : Fin (d.colLen 0) ↦ i'.val < i.val + 1 ∧ M i' j = true) =
      (Finset.univ.filter fun i' : Fin (d.colLen 0) ↦ i'.val < i.val ∧ M i' j = true) ∪
        (if M i j = true then {i} else ∅) := by
    ext i'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    by_cases hm : M i j = true
    · rw [ite_eq_left hm, Finset.mem_singleton]
      exact ⟨fun ⟨hlt, hmi'⟩ ↦ (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt)).imp
          (fun hlt' ↦ ⟨hlt', hmi'⟩) Fin.ext,
        fun h ↦ h.elim (fun ⟨hlt', hmi'⟩ ↦ ⟨Nat.lt_succ_of_lt hlt', hmi'⟩)
          (fun heq ↦ ⟨heq ▸ Nat.lt_succ_self _, heq ▸ hm⟩)⟩
    · rw [ite_eq_right hm]; simp only [Finset.notMem_empty, or_false]
      refine ⟨fun ⟨hlt, hmi'⟩ ↦ ?_, fun ⟨hlt', hmi'⟩ ↦ ⟨Nat.lt_succ_of_lt hlt', hmi'⟩⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | heq
      · exact ⟨hlt', hmi'⟩
      · exact absurd (Fin.ext heq ▸ hmi') hm
  have hdisj :
      Disjoint (Finset.univ.filter fun i' : Fin (d.colLen 0) ↦ i'.val < i.val ∧ M i' j = true)
        (if M i j = true then {i} else ∅) := Finset.disjoint_left.mpr fun i' h1 h2 ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1
    by_cases hm : M i j = true
    · rw [ite_eq_left hm, Finset.mem_singleton] at h2; subst h2; omega
    · rw [ite_eq_right hm] at h2; exact Finset.notMem_empty _ h2
  have hcard := congrArg Finset.card hdiff
  rw [Finset.card_union_of_disjoint hdisj, hpref (i.val + 1) i.isLt j,
    hpref i.val i.isLt.le j] at hcard
  simp only [M₀, Matrix.of_apply, d.mem_iff_lt_colLen]
  by_cases hm : M i j = true
  · rw [ite_eq_left hm, Finset.card_singleton] at hcard
    rw [hm, decide_eq_true (by omega : i.val < d.colLen j.val)]
  · rw [ite_eq_right hm, Finset.card_empty, add_zero] at hcard
    cases hval : M i j
    · rw [decide_eq_false (by omega : ¬ i.val < d.colLen j.val)]
    · exact absurd hval hm

private lemma inner_jacobiTrudi_elemGen_prod_compGen_colLen (s : P.PrimSplit ρ)
    (d : YoungDiagram) :
    P.inner (jacobiTrudi (elemGen s) d)
      (∏ j : Fin (d.rowLen 0), compGen s (d.colLen j.val)) = 1 := by
  classical
  set r := d.colLen 0; set c := d.rowLen 0
  rw [jacobiTrudi_def, ← Matrix.det_transpose, Matrix.det_apply, inner_sum_left,
    Finset.sum_eq_single (1 : Equiv.Perm (Fin r))]
  · simp only [map_one, one_smul, Equiv.Perm.one_apply, Matrix.transpose_apply, Matrix.of_apply]
    have hprod : (∏ i : Fin r, if (0 : ℤ) ≤ (d.rowLen i.val : ℤ) - (i.val : ℤ) + (i.val : ℤ) then
          elemGen s ((d.rowLen i.val : ℤ) - (i.val : ℤ) + (i.val : ℤ)).toNat else 0) =
        ∏ i : Fin r, elemGen s (d.rowLen i.val) := Finset.prod_congr rfl fun i _ ↦ by
      rw [ite_eq_left (by omega : (0 : ℤ) ≤ (d.rowLen i.val : ℤ) - (i.val : ℤ) + (i.val : ℤ)),
        show ((d.rowLen i.val : ℤ) - (i.val : ℤ) + (i.val : ℤ)).toNat = d.rowLen i.val by omega]
    rw [hprod, inner_prod_elemGen_compGen, zeroOneMatrixCount_rowLen_colLen, Nat.cast_one]
  · intro σ _ hσ
    simp only [Units.smul_def, inner_zsmul_left, Matrix.transpose_apply, Matrix.of_apply]
    have hzero : P.inner (∏ i : Fin r,
          if (0 : ℤ) ≤ (d.rowLen i.val : ℤ) - (i.val : ℤ) + ((σ i).val : ℤ) then
            elemGen s ((d.rowLen i.val : ℤ) - (i.val : ℤ) + ((σ i).val : ℤ)).toNat else 0)
        (∏ j : Fin c, compGen s (d.colLen j.val)) = 0 := by
      by_cases hα : ∀ i : Fin r, (0 : ℤ) ≤ (d.rowLen i.val : ℤ) - (i.val : ℤ) + ((σ i).val : ℤ)
      · let α : Fin r → ℕ := fun i ↦ ((d.rowLen i.val : ℤ) - (i.val : ℤ) + ((σ i).val : ℤ)).toNat
        have hprod : (∏ i : Fin r,
              if (0 : ℤ) ≤ (d.rowLen i.val : ℤ) - (i.val : ℤ) + ((σ i).val : ℤ) then
                elemGen s ((d.rowLen i.val : ℤ) - (i.val : ℤ) + ((σ i).val : ℤ)).toNat else 0) =
            ∏ i : Fin r, elemGen s (α i) := Finset.prod_congr rfl fun i _ ↦ ite_eq_left (hα i)
        rw [hprod, inner_prod_elemGen_compGen, zeroOneMatrixCount_def]
        have hemp : IsEmpty {M : Matrix (Fin r) (Fin c) Bool //
            (∀ i, (Finset.univ.filter fun j ↦ M i j = true).card = α i) ∧
            (∀ j, (Finset.univ.filter fun i ↦ M i j = true).card = d.colLen j.val)} := by
          refine ⟨fun ⟨M, hrow, hcol⟩ ↦ ?_⟩
          have hex_ne : ∃ i : Fin r, σ i ≠ i := by
            by_contra hall; push Not at hall; exact hσ (Equiv.ext hall)
          let S : Finset ℕ := (Finset.univ.filter fun i : Fin r ↦ σ i ≠ i).image Fin.val
          have hSne : S.Nonempty := by
            obtain ⟨i, hi⟩ := hex_ne
            exact ⟨i.val,
              Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩⟩
          set i₀ := S.min' hSne
          obtain ⟨i₀', hi₀'_filt, hi₀'_eq⟩ := Finset.mem_image.mp (Finset.min'_mem S hSne)
          have hi₀_ne : σ i₀' ≠ i₀' := (Finset.mem_filter.mp hi₀'_filt).2
          have hlt_fix : ∀ i : Fin r, i.val < i₀ → σ i = i := fun i hi ↦ by
            by_contra hne
            have := Finset.min'_le S i.val
              (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩)
            omega
          have hσ_gt : i₀ < (σ i₀').val := by
            by_contra hle; push Not at hle; rcases lt_or_eq_of_le hle with hlt | heq
            · exact hi₀_ne (σ.injective (hlt_fix (σ i₀') hlt))
            · exact hi₀_ne (Fin.ext (heq.trans hi₀'_eq.symm))
          have hσ_i0_gt : i₀'.val < (σ i₀').val := hi₀'_eq ▸ hσ_gt
          set k := i₀ + 1; have hk : k ≤ r := by have := i₀'.isLt; omega
          have hsum_α_gt : ∑ i ∈ Finset.range k, d.rowLen i <
              ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ i.val < k), α i := by
            have hLHS_eq : ∑ i ∈ Finset.range k, d.rowLen i =
                ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ i.val < k), d.rowLen i.val :=
              (Finset.sum_bij (fun i _ ↦ i.val)
                (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
                (fun _ _ _ _ h ↦ Fin.ext h)
                (fun i hi ↦ ⟨⟨i, lt_of_lt_of_le (Finset.mem_range.mp hi) hk⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hi⟩, rfl⟩)
                (fun _ _ ↦ rfl)).symm
            rw [hLHS_eq]; refine Finset.sum_lt_sum (fun i hi ↦ ?_)
              ⟨i₀', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, ?_⟩
            · have hi' : i.val < k := (Finset.mem_filter.mp hi).2
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi') with hlt | heq
              · simp only [α, hlt_fix i hlt]; omega
              · rw [Fin.ext (heq.trans hi₀'_eq.symm)]; simp only [α]; have := hα i₀'; omega
            · simp only [α]; have := hα i₀'; omega
          have hsum_α_le : ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ i.val < k), α i ≤
              ∑ j : Fin c, min k (d.colLen j.val) := by
            rw [prefix_rowSum_eq_sum_col M α hrow k]
            exact Finset.sum_le_sum fun j _ ↦ card_col_lt_le_min d M hcol hk j
          have hgt_nat := lt_of_lt_of_le hsum_α_gt hsum_α_le
          rw [sum_rowLen_prefix_eq_sum_min d k] at hgt_nat; exact (lt_irrefl _) hgt_nat
        rw [Fintype.card_eq_zero, Nat.cast_zero]
      · push Not at hα; obtain ⟨i₀, hi₀⟩ := hα
        rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right (not_le.mpr hi₀)), map_zero,
          AddMonoidHom.zero_apply]
    change (Equiv.Perm.sign σ : ℤ) * _ = 0; rw [hzero, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma exists_purePrim_ofBasis_eq_jacobiTrudi_elemGen (s : P.PrimSplit ρ)
    (d : YoungDiagram) :
    ∃ ω : P.Ω (d.card * ρ.val.1),
      P.IsPurePrim ρ ⟨d.card * ρ.val.1, ω⟩ ∧
        P.ofBasis ⟨d.card * ρ.val.1, ω⟩ = jacobiTrudi (elemGen s) d := by
  classical
  have hnorm : P.inner (jacobiTrudi (elemGen s) d) (jacobiTrudi (elemGen s) d) = 1 := by
    have hdt : jacobiTrudi (elemGen s) d = schurElem s d.transpose := by
      rw [schurElem_eq_jacobiTrudi_elemGen_transpose, d.transpose_transpose]
    rw [hdt, inner_schurElem, ite_eq_left rfl]
  obtain ⟨ω', hpos | hneg⟩ := (inner_self_eq_one_iff (jacobiTrudi (elemGen s) d)).mp hnorm
  · have hmem : ω' ∈ (jacobiTrudi (elemGen s) d).support := by
      rw [hpos, support_ofBasis]; exact Finset.mem_singleton_self ω'
    rw [jacobiTrudi_def, ← Matrix.det_transpose, Matrix.det_apply] at hmem
    have hex_σ : ∃ σ : Equiv.Perm (Fin (d.colLen 0)), ω' ∈ (∏ i : Fin (d.colLen 0),
          if (0 : ℤ) ≤ (d.rowLen i.val : ℤ) - (i.val : ℤ) + ((σ i).val : ℤ) then
            elemGen s ((d.rowLen i.val : ℤ) - (i.val : ℤ) + ((σ i).val : ℤ)).toNat
          else 0).support := by
      by_contra hnone; push Not at hnone; apply Finsupp.mem_support_iff.mp hmem
      rw [← inner_ofBasis_right, inner_sum_left]; refine Finset.sum_eq_zero fun σ _ ↦ ?_
      rw [Units.smul_def, inner_zsmul_left, inner_ofBasis_right]
      have h0 := Finsupp.notMem_support_iff.mp (hnone σ)
      simp only [Matrix.transpose_apply, Matrix.of_apply]
      change (Equiv.Perm.sign σ : ℤ) * _ = 0; rw [h0, mul_zero]
    obtain ⟨σ, hσ⟩ := hex_σ
    have hα : ∀ i : Fin (d.colLen 0),
        (0 : ℤ) ≤ (d.rowLen i.val : ℤ) - (i.val : ℤ) + ((σ i).val : ℤ) := fun i ↦ by
      by_contra hlt; push Not at hlt
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right (not_le.mpr hlt))] at hσ
      exact Finsupp.notMem_support_iff.mpr rfl hσ
    let α : Fin (d.colLen 0) → ℕ :=
      fun i ↦ ((d.rowLen i.val : ℤ) - (i.val : ℤ) + ((σ i).val : ℤ)).toNat
    have hprod : (∏ i : Fin (d.colLen 0),
          if (0 : ℤ) ≤ (d.rowLen i.val : ℤ) - (i.val : ℤ) + ((σ i).val : ℤ) then
            elemGen s ((d.rowLen i.val : ℤ) - (i.val : ℤ) + ((σ i).val : ℤ)).toNat else 0) =
        ∏ i : Fin (d.colLen 0), elemGen s (α i) :=
      Finset.prod_congr rfl fun i _ ↦ ite_eq_left (hα i)
    rw [hprod] at hσ; obtain ⟨hpure, hdeg⟩ := mem_support_prod_elemGen s α hσ
    have hsum_α : ∑ i : Fin (d.colLen 0), α i = d.card := by
      have hz : (∑ i : Fin (d.colLen 0), (α i : ℤ)) = (d.card : ℤ) := by
        simp_rw [show ∀ i : Fin (d.colLen 0),
            (α i : ℤ) = (d.rowLen i.val : ℤ) - (i.val : ℤ) + ((σ i).val : ℤ) from
          fun i ↦ by simp only [α]; have := hα i; omega,
          Finset.sum_add_distrib, Finset.sum_sub_distrib]
        rw [Equiv.sum_comp σ (fun i : Fin (d.colLen 0) ↦ (i.val : ℤ)), sub_add_cancel]
        exact_mod_cast sum_rowLen_eq_card d
      exact_mod_cast hz
    rw [hsum_α] at hdeg; have hcast := P.sigma_castΩ_eq ω' hdeg.symm
    exact ⟨P.castΩ hdeg ω'.2, hcast.symm ▸ hpure, hcast.symm ▸ hpos.symm⟩
  · exfalso; have h1 := inner_jacobiTrudi_elemGen_prod_compGen_colLen s d
    rw [hneg, map_neg, AddMonoidHom.neg_apply, inner_comm, inner_ofBasis_right] at h1
    have hge := (isPos_prod fun _ _ ↦ P.isPos_ofBasis _ :
      IsPos (∏ j : Fin (d.rowLen 0), compGen s (d.colLen j.val))) ω'
    omega

/-- Positivity of Schur elements: for every Young diagram $d$, there exists a pure-$\rho$ basis
element $\omega \in \Omega_{|d| \deg(\rho)}$ such that $e_\omega = w_{\rho, d}$. -/
theorem exists_isPurePrim_ofBasis_eq_schurElem (s : P.PrimSplit ρ) (d : YoungDiagram) :
    ∃ ω : P.Ω (d.card * ρ.val.1),
      P.IsPurePrim ρ ⟨d.card * ρ.val.1, ω⟩ ∧
        P.ofBasis ⟨d.card * ρ.val.1, ω⟩ = schurElem s d := by
  obtain ⟨ω', hp, heq⟩ := exists_purePrim_ofBasis_eq_jacobiTrudi_elemGen s d.transpose
  have hdeg : d.card * ρ.val.1 = d.transpose.card * ρ.val.1 := by rw [d.card_transpose]
  have hcast := P.sigma_castΩ_eq ⟨d.transpose.card * ρ.val.1, ω'⟩ hdeg
  refine ⟨P.castΩ hdeg.symm ω', hcast.symm ▸ hp, ?_⟩
  rw [hcast, heq, ← schurElem_eq_jacobiTrudi_elemGen_transpose]

/-- The unique pure-$\rho$ basis element $\omega_{\rho, d} \in \Omega_{|d| \deg(\rho)}$
representing the Schur element $w_{\rho, d}$. -/
noncomputable def schurBasis (s : P.PrimSplit ρ) (d : YoungDiagram) : P.Ω (d.card * ρ.val.1) :=
  (exists_isPurePrim_ofBasis_eq_schurElem s d).choose

lemma schurBasis_def (s : P.PrimSplit ρ) (d : YoungDiagram) :
    schurBasis s d = (exists_isPurePrim_ofBasis_eq_schurElem s d).choose := rfl

/-- The Schur basis element $\omega_{\rho, d}$ is pure-$\rho$. -/
theorem isPurePrim_schurBasis (s : P.PrimSplit ρ) (d : YoungDiagram) :
    P.IsPurePrim ρ ⟨d.card * ρ.val.1, schurBasis s d⟩ :=
  (exists_isPurePrim_ofBasis_eq_schurElem s d).choose_spec.1

/-- Embedding the Schur basis element $\omega_{\rho, d}$ into `P.Carrier` recovers
$w_{\rho, d}$. -/
@[simp, grind =] theorem ofBasis_schurBasis (s : P.PrimSplit ρ) (d : YoungDiagram) :
    P.ofBasis ⟨d.card * ρ.val.1, schurBasis s d⟩ = schurElem s d :=
  (exists_isPurePrim_ofBasis_eq_schurElem s d).choose_spec.2

/-- Uniqueness of the Schur basis element $\omega_{\rho, d}$ in $\Omega_{|d| \deg(\rho)}$. -/
theorem eq_schurBasis_of_ofBasis_eq (s : P.PrimSplit ρ) {d : YoungDiagram}
    {ω : P.Ω (d.card * ρ.val.1)} (h : P.ofBasis ⟨d.card * ρ.val.1, ω⟩ = schurElem s d) :
    ω = schurBasis s d := by
  rw [← ofBasis_schurBasis] at h; exact eq_of_heq (Sigma.mk.inj (P.ofBasis_injective h)).2

/-- On the empty Young diagram, the Schur basis element coincides with the degree-$0$ unit. -/
@[simp, grind =] theorem sigma_schurBasis_bot (s : P.PrimSplit ρ) :
    (⟨(⊥ : YoungDiagram).card * ρ.val.1, schurBasis s ⊥⟩ : Σ n, P.Ω n) = ⟨0, P.unit⟩ :=
  P.ofBasis_injective (by rw [ofBasis_schurBasis, schurElem_bot, ofBasis_unit])

/-- Every Schur element $w_{\rho, d}$ belongs to the positive cone of `P.Carrier`. -/
theorem isPos_schurElem (s : P.PrimSplit ρ) (d : YoungDiagram) : IsPos (schurElem s d) := by
  rw [← ofBasis_schurBasis]; exact P.isPos_ofBasis _

end SchurElements

end RepresentationTheory.PSHAlgebra
