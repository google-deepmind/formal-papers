module

public import PaperLib.Combinatorics.SetFamily.SkewBollobas.Defs

import PaperLib.LinearAlgebra.LinearIndependent.GeneralPosition
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Basis

/-!
# Alon's Partitioned Skew Bollobás Theorem

This module proves Alon's (1985) partitioned skew Bollobás set-pairs theorem at full universe
generality under standard Lean axioms, together with its inequality-bound and `Fintype`
generalizations and a concrete `[Nontrivial]` sharpness construction:

1. **Graded exterior-algebra block products**: reindexing products of `r` block multivectors
   `ExteriorAlgebra.ιMulti` along `Σ k : Fin r, Fin (d k)`, unit-sign blockwise shuffling
   `U i * W j = ε • ∏ k, (u_{i, k} * v_{j, k})`, and `r`-fold multilinear span containment.
2. **Alon's Partitioned Skew Bollobás Theorem**:
   - `Finset.card_le_prod_choose_of_isOrderedSkewBollobas_sigma`: fiberwise exact-cardinality
     product bound `m ≤ ∏ k : Fin r, (a k + b k).choose (a k)` on `Σ k : Fin r, β k` (requiring
     neither finiteness nor decidable equality on `β k`), proved via Vandermonde moment-curve
     embeddings over `ℚ`.
   - `Finset.card_le_prod_choose_of_isOrderedSkewBollobas`: partitioned ground-set bound for
     pairwise disjoint blocks `X : Fin r → Finset α` with `#(A i ∩ X k) = a k` and
     `#(B i ∩ X k) = b k`.
   - `Finset.card_le_prod_choose_of_isOrderedSkewBollobas_of_le` and
     `Finset.fintypeCard_le_prod_choose_of_isOrderedSkewBollobas`: inequality-bound and general
     finite `LinearOrder` extensions.
3. **Sharpness construction**:
   - `Finset.exists_isOrderedSkewBollobas_card_eq_prod_choose_fin_five`: `[Nontrivial]` extremal
     family on `Fin 5 = {0, 1} ⊔ {2, 3, 4}` achieving
     `6 = (1 + 1).choose 1 * (2 + 1).choose 2 < (3 + 2).choose 3 = 10`.

## Main declarations

- `Finset.card_le_prod_choose_of_isOrderedSkewBollobas_sigma`,
  `Finset.card_le_prod_choose_of_isOrderedSkewBollobas`,
  `Finset.card_le_prod_choose_of_isOrderedSkewBollobas_of_le`,
  `Finset.fintypeCard_le_prod_choose_of_isOrderedSkewBollobas`: Alon's partitioned skew Bollobás
  theorem and generalizations.
- `Finset.exists_isOrderedSkewBollobas_card_eq_prod_choose_fin_five`: `[Nontrivial]` sharpness
  witness.

## References

* Erfei Yue, Benjian Lv, Péter Sziklai, Kaishun Wang, *A Bollob\'ass-type theorem on singular
  linear spaces*, arXiv:2408.05630 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace Finset

section AlonHelpers

private def finSigmaSuccEquiv {r : ℕ} (d : Fin (r + 1) → ℕ) :
    Fin (d 0) ⊕ (Σ k : Fin r, Fin (d k.succ)) ≃ Σ k : Fin (r + 1), Fin (d k) where
  toFun
    | Sum.inl t => ⟨0, t⟩
    | Sum.inr ⟨k, t⟩ => ⟨k.succ, t⟩
  invFun p := Fin.cases (motive := fun k ↦ Fin (d k) → Fin (d 0) ⊕ (Σ j : Fin r, Fin (d j.succ)))
    (fun t ↦ Sum.inl t) (fun k t ↦ Sum.inr ⟨k, t⟩) p.1 p.2
  left_inv x := by
    rcases x with t | ⟨k, t⟩ <;> simp
  right_inv p := by
    rcases p with ⟨k, t⟩
    revert t
    exact Fin.cases (fun _ ↦ rfl) (fun _ _ ↦ rfl) k

private lemma listProd_ιMulti_eq_ιMulti_sigma
    (R : Type*) {M : Type*} [CommRing R] [AddCommGroup M] [Module R M] :
    ∀ {r : ℕ} (d : Fin r → ℕ) (f : ∀ k, Fin (d k) → M),
      ∃ (N : ℕ) (e : Fin N ≃ Σ k : Fin r, Fin (d k)),
        (List.ofFn fun k ↦ ExteriorAlgebra.ιMulti R (d k) (f k)).prod =
          ExteriorAlgebra.ιMulti R N (fun i ↦ f (e i).1 (e i).2)
  | 0, d, _ =>
    ⟨0, Equiv.equivOfIsEmpty (Fin 0) (Σ k : Fin 0, Fin (d k)), by
      simp [ExteriorAlgebra.ιMulti_zero_apply]⟩
  | r + 1, d, f => by
    obtain ⟨N', e', ih⟩ :=
      listProd_ιMulti_eq_ιMulti_sigma R (fun i ↦ d i.succ) (fun k ↦ f k.succ)
    let e : Fin (d 0 + N') ≃ Σ k : Fin (r + 1), Fin (d k) :=
      finSumFinEquiv.symm.trans ((Equiv.sumCongr (Equiv.refl (Fin (d 0))) e').trans
        (finSigmaSuccEquiv d))
    refine ⟨d 0 + N', e, ?_⟩
    rw [List.ofFn_succ, List.prod_cons, ih, ExteriorAlgebra.ιMulti_mul_ιMulti]
    congr 1
    ext i
    refine Fin.addCases (fun t ↦ ?_) (fun j ↦ ?_) i
    · have hl : finSumFinEquiv.symm (Fin.castAdd N' t) = Sum.inl t :=
        finSumFinEquiv.symm_apply_eq.2 rfl
      have he_left : e (Fin.castAdd N' t) = ⟨0, t⟩ := by
        dsimp [e]
        rw [hl]
        rfl
      rw [Fin.append_left, he_left]
    · have hr : finSumFinEquiv.symm (Fin.natAdd (d 0) j) = Sum.inr j :=
        finSumFinEquiv.symm_apply_eq.2 rfl
      have he_right : e (Fin.natAdd (d 0) j) = ⟨(e' j).1.succ, (e' j).2⟩ := by
        dsimp [e]
        rw [hr, Equiv.sumCongr_apply, Sum.map_inr]
        rcases e' j with ⟨k, s⟩
        rfl
      rw [Fin.append_right, he_right]

private lemma exists_units_smul_listProd_mul
    (R : Type*) {M : Type*} [CommRing R] [AddCommGroup M] [Module R M] :
    ∀ {r : ℕ} (da db : Fin r → ℕ) (fa : ∀ k, Fin (da k) → M) (fb : ∀ k, Fin (db k) → M),
      ∃ ε : Rˣ,
        ((List.ofFn fun k ↦ ExteriorAlgebra.ιMulti R (da k) (fa k)).prod) *
            ((List.ofFn fun k ↦ ExteriorAlgebra.ιMulti R (db k) (fb k)).prod) =
          (ε : R) • (List.ofFn fun k ↦
            ExteriorAlgebra.ιMulti R (da k) (fa k) *
              ExteriorAlgebra.ιMulti R (db k) (fb k)).prod
  | 0, _, _, _, _ => ⟨1, by simp⟩
  | r + 1, da, db, fa, fb => by
    obtain ⟨ε', ih⟩ := exists_units_smul_listProd_mul R
      (fun i ↦ da i.succ) (fun i ↦ db i.succ) (fun k ↦ fa k.succ) (fun k ↦ fb k.succ)
    obtain ⟨N', _, hX'⟩ :=
      listProd_ιMulti_eq_ιMulti_sigma R (fun i ↦ da i.succ) (fun k ↦ fa k.succ)
    let sgn : Rˣ := (-1 : Rˣ) ^ (db 0 * N')
    have hcomm :
        (List.ofFn fun k : Fin r ↦ ExteriorAlgebra.ιMulti R (da k.succ) (fa k.succ)).prod *
            ExteriorAlgebra.ιMulti R (db 0) (fb 0) =
          (sgn : R) • (ExteriorAlgebra.ιMulti R (db 0) (fb 0) *
            (List.ofFn fun k : Fin r ↦
              ExteriorAlgebra.ιMulti R (da k.succ) (fa k.succ)).prod) := by
      rw [hX', TauCeti.ExteriorAlgebra.ιMulti_mul_ιMulti_eq_neg_one_pow_smul]
      simp [sgn]
    refine ⟨sgn * ε', ?_⟩
    simp only [List.ofFn_succ, List.prod_cons]
    set u0 := ExteriorAlgebra.ιMulti R (da 0) (fa 0)
    set U' := (List.ofFn fun k : Fin r ↦ ExteriorAlgebra.ιMulti R (da k.succ) (fa k.succ)).prod
    set v0 := ExteriorAlgebra.ιMulti R (db 0) (fb 0)
    set V' := (List.ofFn fun k : Fin r ↦ ExteriorAlgebra.ιMulti R (db k.succ) (fb k.succ)).prod
    calc
      (u0 * U') * (v0 * V') = u0 * ((U' * v0) * V') := by simp [mul_assoc]
      _ = u0 * (((sgn : R) • (v0 * U')) * V') := by rw [hcomm]
      _ = (sgn : R) • ((u0 * v0) * (U' * V')) := by
          simp [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_assoc]
      _ = (sgn : R) • ((u0 * v0) *
            ((ε' : R) • (List.ofFn fun k : Fin r ↦
              ExteriorAlgebra.ιMulti R (da k.succ) (fa k.succ) *
                ExteriorAlgebra.ιMulti R (db k.succ) (fb k.succ)).prod)) := by rw [ih]
      _ = ((sgn * ε' : Rˣ) : R) • ((u0 * v0) *
            (List.ofFn fun k : Fin r ↦
              ExteriorAlgebra.ιMulti R (da k.succ) (fa k.succ) *
                ExteriorAlgebra.ιMulti R (db k.succ) (fb k.succ)).prod) := by
          simp [Algebra.mul_smul_comm, smul_smul, Units.val_mul]

private lemma listProd_smul {R E : Type*} [CommRing R] [Ring E] [Algebra R E] :
    ∀ {r : ℕ} (c : Fin r → R) (z : Fin r → E),
      (List.ofFn fun k ↦ c k • z k).prod = (∏ k : Fin r, c k) • (List.ofFn z).prod
  | 0, _, _ => by simp
  | r + 1, c, z => by
    rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, List.ofFn_succ, List.prod_cons,
      listProd_smul (fun i ↦ c i.succ) (fun i ↦ z i.succ), Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, smul_smul]

private lemma listProd_eq_zero_of_eq_zero {E : Type*} [Semiring E] :
    ∀ {r : ℕ} (z : Fin r → E) (k₀ : Fin r), z k₀ = 0 → (List.ofFn z).prod = 0
  | 0, _, k₀, _ => Fin.elim0 k₀
  | r + 1, z, k₀, hz => by
    rw [List.ofFn_succ, List.prod_cons]
    refine Fin.cases (motive := fun k ↦ z k = 0 → z 0 * (List.ofFn (z ∘ Fin.succ)).prod = 0)
      (fun h0 ↦ by rw [h0, zero_mul])
      (fun k hk ↦ by rw [listProd_eq_zero_of_eq_zero (z ∘ Fin.succ) k hk, mul_zero]) k₀ hz

private lemma listProd_mem_span_pi {R E : Type*} [CommRing R] [Ring E] [Algebra R E] :
    ∀ {r : ℕ} {S : Fin r → Type*} (g : ∀ k, S k → E) (u : Fin r → E),
      (∀ k, u k ∈ Submodule.span R (Set.range (g k))) →
      (List.ofFn u).prod ∈
        Submodule.span R (Set.range fun s : (∀ k, S k) ↦ (List.ofFn fun k ↦ g k (s k)).prod)
  | 0, _, g, u, _ => by
    simp only [List.ofFn_zero, List.prod_nil]
    exact Submodule.subset_span ⟨fun k ↦ Fin.elim0 k, by simp⟩
  | r + 1, S, g, u, hu => by
    rw [List.ofFn_succ, List.prod_cons]
    have hU' := listProd_mem_span_pi (fun k : Fin r ↦ g k.succ) (u ∘ Fin.succ)
      (fun k ↦ hu k.succ)
    set T := Submodule.span R
      (Set.range fun s : (∀ k : Fin (r + 1), S k) ↦ (List.ofFn fun k ↦ g k (s k)).prod)
    have hmul : ∀ x ∈ Submodule.span R (Set.range (g 0)),
        ∀ y ∈ Submodule.span R
          (Set.range fun s' : (∀ k : Fin r, S k.succ) ↦
            (List.ofFn fun k ↦ g k.succ (s' k)).prod),
        x * y ∈ T := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem _ hx0 =>
        rcases hx0 with ⟨s0, rfl⟩
        intro y hy
        induction hy using Submodule.span_induction with
        | mem _ hy0 =>
          rcases hy0 with ⟨s', rfl⟩
          exact Submodule.subset_span ⟨Fin.cons s0 s', by simp [List.ofFn_succ]⟩
        | zero => simp [T.zero_mem]
        | add _ _ _ _ ih1 ih2 => rw [mul_add]; exact T.add_mem ih1 ih2
        | smul c _ _ ih => rw [Algebra.mul_smul_comm]; exact T.smul_mem c ih
      | zero => intro _ _; simp [T.zero_mem]
      | add _ _ _ _ ih1 ih2 => intro y hy; rw [add_mul]; exact T.add_mem (ih1 y hy) (ih2 y hy)
      | smul c _ _ ih => intro y hy; rw [Algebra.smul_mul_assoc]; exact T.smul_mem c (ih y hy)
    exact hmul (u 0) (hu 0) _ hU'

private lemma det_vandermonde_append_ne_zero
    {α : Type*} {a b : ℕ} {A B : Finset α} (hdisj : Disjoint A B)
    {U : Finset α} (hAU : A ⊆ U) (hBU : B ⊆ U)
    {tU : ↥U → ℚ} (htU : Function.Injective tU)
    (eA : Fin a ≃ ↥A) (eB : Fin b ≃ ↥B) :
    (Pi.basisFun ℚ (Fin (a + b))).det
      (Fin.append
        (fun t ↦ TauCeti.vandermondeVec (a + b) (tU ⟨(eA t).val, hAU (eA t).property⟩))
        (fun t ↦ TauCeti.vandermondeVec (a + b) (tU ⟨(eB t).val, hBU (eB t).property⟩))) ≠ 0 := by
  let sTuple : Fin (a + b) → ℚ := Fin.append
    (fun t ↦ tU ⟨(eA t).val, hAU (eA t).property⟩)
    (fun t ↦ tU ⟨(eB t).val, hBU (eB t).property⟩)
  have hs_inj : Function.Injective sTuple := by
    intro t₁ t₂ ht
    revert ht
    refine Fin.addCases (fun r₁ ↦ ?_) (fun r₁ ↦ ?_) t₁ <;>
      refine Fin.addCases (fun r₂ ↦ ?_) (fun r₂ ↦ ?_) t₂ <;> intro ht
    · simp only [sTuple, Fin.append_left] at ht
      have hval : (eA r₁ : α) = (eA r₂ : α) := congrArg (Subtype.val : ↥U → α) (htU ht)
      exact congrArg (Fin.castAdd b) (eA.injective (Subtype.ext hval))
    · simp only [sTuple, Fin.append_left, Fin.append_right] at ht
      have hval : (eA r₁ : α) = (eB r₂ : α) := congrArg (Subtype.val : ↥U → α) (htU ht)
      exact False.elim (Finset.disjoint_left.1 hdisj (eA r₁).property (hval ▸ (eB r₂).property))
    · simp only [sTuple, Fin.append_left, Fin.append_right] at ht
      have hval : (eB r₁ : α) = (eA r₂ : α) := congrArg (Subtype.val : ↥U → α) (htU ht)
      exact False.elim (Finset.disjoint_left.1 hdisj (eA r₂).property (hval.symm ▸
          (eB r₁).property))
    · simp only [sTuple, Fin.append_right] at ht
      have hval : (eB r₁ : α) = (eB r₂ : α) := congrArg (Subtype.val : ↥U → α) (htU ht)
      exact congrArg (Fin.natAdd a) (eB.injective (Subtype.ext hval))
  have hvand_eq : (fun t ↦ TauCeti.vandermondeVec (a + b) (sTuple t)) =
      Fin.append
        (fun t ↦ TauCeti.vandermondeVec (a + b) (tU ⟨(eA t).val, hAU (eA t).property⟩))
        (fun t ↦ TauCeti.vandermondeVec (a + b) (tU ⟨(eB t).val, hBU (eB t).property⟩)) := by
    ext t
    exact Fin.addCases (fun _ ↦ by simp [sTuple]) (fun _ ↦ by simp [sTuple]) t
  have hli := hvand_eq ▸ TauCeti.linearIndependent_vandermondeVec hs_inj
  have hι_ne := (exteriorPower.ιMulti_ne_zero_iff _).2 hli
  rw [(Pi.basisFun ℚ (Fin (a + b))).exteriorPower_ιMulti_eq_det_smul] at hι_ne
  intro h0
  rw [h0, zero_smul] at hι_ne
  exact hι_ne rfl

private lemma listProd_ιMulti_std_ne_zero {r : ℕ} (N : Fin r → ℕ) :
    (List.ofFn fun k : Fin r ↦
      ExteriorAlgebra.ιMulti ℚ (N k)
        (fun t ↦ LinearMap.single ℚ (fun k' ↦ Fin (N k') → ℚ) k (Pi.single t 1))).prod ≠ 0 := by
  let stdVec : ∀ k : Fin r, Fin (N k) → ∀ k', Fin (N k') → ℚ :=
    fun k t ↦ LinearMap.single ℚ (fun k' ↦ Fin (N k') → ℚ) k (Pi.single t 1)
  have hstd_li : LinearIndependent ℚ (fun p : Σ k : Fin r, Fin (N k) ↦ stdVec p.1 p.2) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc ⟨k₀, t₀⟩
    have hval := congr_fun (congr_fun hc k₀) t₀
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hval
    rw [Finset.sum_eq_single ⟨k₀, t₀⟩] at hval
    · simpa [stdVec, LinearMap.single_apply] using hval
    · rintro ⟨k, t⟩ _ hne
      by_cases hk : k = k₀
      · subst hk
        have ht : t ≠ t₀ := fun h ↦ hne (congrArg (Sigma.mk k) h)
        simp [stdVec, LinearMap.single_apply, Pi.single_eq_of_ne ht.symm]
      · refine mul_eq_zero_of_right _ ?_
        dsimp only [stdVec]
        rw [LinearMap.single_apply, Pi.single_eq_of_ne (Ne.symm hk), Pi.zero_apply]
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  obtain ⟨Ntot, eTot, hprod⟩ := listProd_ιMulti_eq_ιMulti_sigma ℚ N stdVec
  rw [hprod, ← exteriorPower.ιMulti_apply_coe, Ne, ZeroMemClass.coe_eq_zero, ← Ne,
    exteriorPower.ιMulti_ne_zero_iff]
  exact hstd_li.comp eTot eTot.injective

end AlonHelpers

section AlonTheorem

/-- **Alon's Partitioned Skew Bollobás Theorem (`Sigma` disjoint-union form)**: for an `r`-indexed
family of types `β : Fin r → Type*` (without finiteness or decidable equality on `β k`), if
`(A, B)` is an ordered skew Bollobás system of finite subsets of `Σ k : Fin r, β k` whose `k`-th
fibers satisfy `#({p ∈ A i | p.1 = k}) = a k` and `#({p ∈ B i | p.1 = k}) = b k`, then
`m ≤ ∏ k : Fin r, (a k + b k).choose (a k)`. -/
theorem card_le_prod_choose_of_isOrderedSkewBollobas_sigma
    {r m : ℕ} {β : Fin r → Type*} {A B : Fin m → Finset (Σ k : Fin r, β k)}
    (hskew : IsOrderedSkewBollobas A B) {a b : Fin r → ℕ}
    (hA : ∀ i k, #((A i).filter fun p ↦ p.1 = k) = a k)
    (hB : ∀ i k, #((B i).filter fun p ↦ p.1 = k) = b k) :
    m ≤ ∏ k : Fin r, (a k + b k).choose (a k) := by
  classical
  let Ablk (i : Fin m) (k : Fin r) := (A i).filter fun p ↦ p.1 = k
  let Bblk (i : Fin m) (k : Fin r) := (B i).filter fun p ↦ p.1 = k
  let Uk (k : Fin r) := Finset.univ.biUnion fun i ↦ Ablk i k ∪ Bblk i k
  have hsubA : ∀ i k, Ablk i k ⊆ Uk k := fun i k p hp ↦
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_union_left _ hp⟩
  have hsubB : ∀ i k, Bblk i k ⊆ Uk k := fun i k p hp ↦
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_union_right _ hp⟩
  let tk : ∀ k, ↥(Uk k) → ℚ := fun k x ↦ (((Uk k).equivFin x : ℕ) : ℚ)
  have htk_inj : ∀ k, Function.Injective (tk k) := fun k _ _ hxy ↦
    (Uk k).equivFin.injective (Fin.ext (Nat.cast_injective hxy))
  let N : Fin r → ℕ := fun k ↦ a k + b k
  let V := ∀ k : Fin r, Fin (N k) → ℚ
  let ιk : ∀ k : Fin r, (Fin (N k) → ℚ) →ₗ[ℚ] V :=
    fun k ↦ LinearMap.single ℚ (fun k' ↦ Fin (N k') → ℚ) k
  let enumA : ∀ i k, Fin (a k) ≃ ↥(Ablk i k) :=
    fun i k ↦ (finCongr (hA i k)).symm.trans (Ablk i k).equivFin.symm
  let enumB : ∀ i k, Fin (b k) ≃ ↥(Bblk i k) :=
    fun i k ↦ (finCongr (hB i k)).symm.trans (Bblk i k).equivFin.symm
  let xVec : ∀ i k, Fin (a k) → Fin (N k) → ℚ := fun i k t ↦
    TauCeti.vandermondeVec (N k) (tk k ⟨(enumA i k t).val, hsubA i k (enumA i k t).property⟩)
  let yVec : ∀ i k, Fin (b k) → Fin (N k) → ℚ := fun i k t ↦
    TauCeti.vandermondeVec (N k) (tk k ⟨(enumB i k t).val, hsubB i k (enumB i k t).property⟩)
  let pVec : ∀ i k, Fin (a k) → V := fun i k t ↦ ιk k (xVec i k t)
  let qVec : ∀ i k, Fin (b k) → V := fun i k t ↦ ιk k (yVec i k t)
  let U : Fin m → ExteriorAlgebra ℚ V := fun i ↦
    (List.ofFn fun k : Fin r ↦ ExteriorAlgebra.ιMulti ℚ (a k) (pVec i k)).prod
  let W : Fin m → ExteriorAlgebra ℚ V := fun i ↦
    (List.ofFn fun k : Fin r ↦ ExteriorAlgebra.ιMulti ℚ (b k) (qVec i k)).prod
  let stdVec : ∀ k : Fin r, Fin (N k) → V := fun k t ↦ ιk k (Pi.single t 1)
  have hmul_block : ∀ i j k,
      ExteriorAlgebra.ιMulti ℚ (a k) (pVec i k) * ExteriorAlgebra.ιMulti ℚ (b k) (qVec j k) =
        ExteriorAlgebra.map (ιk k)
          (ExteriorAlgebra.ιMulti ℚ (N k) (Fin.append (xVec i k) (yVec j k))) := by
    intro i j k
    have happ : (ιk k ∘ Fin.append (xVec i k) (yVec j k)) = Fin.append (pVec i k) (qVec j k) := by
      ext t
      exact Fin.addCases (fun _ ↦ by simp [pVec]) (fun _ ↦ by simp [qVec]) t
    rw [ExteriorAlgebra.ιMulti_mul_ιMulti, ← happ, ← ExteriorAlgebra.map_apply_ιMulti]
  have hU_li : LinearIndependent ℚ U := by
    refine ExteriorAlgebra.linearIndependent_of_mul_ne_zero_of_lt_eq_zero (v := W)
      (fun i ↦ ?_) (fun i j hij ↦ ?_)
    · obtain ⟨ε, hε⟩ := exists_units_smul_listProd_mul ℚ a b (pVec i) (qVec i)
      rw [hε]
      let bStd : ∀ k, Module.Basis (Fin (N k)) ℚ (Fin (N k) → ℚ) :=
        fun k ↦ Pi.basisFun ℚ (Fin (N k))
      let detk : Fin r → ℚ := fun k ↦ (bStd k).det (Fin.append (xVec i k) (yVec i k))
      have hdet_ne : ∀ k, detk k ≠ 0 := fun k ↦
        det_vandermonde_append_ne_zero
          ((hskew.disjoint i).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          (hsubA i k) (hsubB i k) (htk_inj k) (enumA i k) (enumB i k)
      have hterm : ∀ k,
          ExteriorAlgebra.ιMulti ℚ (a k) (pVec i k) * ExteriorAlgebra.ιMulti ℚ (b k) (qVec i k) =
            detk k • ExteriorAlgebra.ιMulti ℚ (N k) (stdVec k) := by
        intro k
        rw [hmul_block i i k, ← exteriorPower.ιMulti_apply_coe,
          (bStd k).exteriorPower_ιMulti_eq_det_smul, Submodule.coe_smul, map_smul,
          exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.map_apply_ιMulti]
        congr 2
        ext t
        simp [bStd, stdVec]
      have hlist :
          (List.ofFn fun k ↦
            ExteriorAlgebra.ιMulti ℚ (a k) (pVec i k) *
              ExteriorAlgebra.ιMulti ℚ (b k) (qVec i k)).prod =
            (∏ k : Fin r, detk k) •
              (List.ofFn fun k ↦ ExteriorAlgebra.ιMulti ℚ (N k) (stdVec k)).prod := by
        simpa only [hterm] using listProd_smul detk
          (fun k ↦ ExteriorAlgebra.ιMulti ℚ (N k) (stdVec k))
      rw [hlist, smul_smul]
      have hscalar_ne : (ε : ℚ) * (∏ k : Fin r, detk k) ≠ 0 :=
        mul_ne_zero ε.ne_zero (Finset.prod_ne_zero_iff.2 fun k _ ↦ hdet_ne k)
      exact fun h0 ↦ (smul_eq_zero.1 h0).elim hscalar_ne (listProd_ιMulti_std_ne_zero N)
    · obtain ⟨ε, hε⟩ := exists_units_smul_listProd_mul ℚ a b (pVec i) (qVec j)
      rw [hε]
      obtain ⟨p, hpA, hpB⟩ := Finset.not_disjoint_iff.1 (hskew.not_disjoint hij)
      let k₀ : Fin r := p.1
      let t₁ : Fin (a k₀) := (enumA i k₀).symm ⟨p, Finset.mem_filter.2 ⟨hpA, rfl⟩⟩
      let t₂ : Fin (b k₀) := (enumB j k₀).symm ⟨p, Finset.mem_filter.2 ⟨hpB, rfl⟩⟩
      have ht₁ : (enumA i k₀ t₁).val = p := congrArg Subtype.val ((enumA i k₀).apply_symm_apply _)
      have ht₂ : (enumB j k₀ t₂).val = p := congrArg Subtype.val ((enumB j k₀).apply_symm_apply _)
      have hzero_k₀ :
          ExteriorAlgebra.ιMulti ℚ (a k₀) (pVec i k₀) *
            ExteriorAlgebra.ιMulti ℚ (b k₀) (qVec j k₀) = 0 := by
        rw [ExteriorAlgebra.ιMulti_mul_ιMulti]
        refine (ExteriorAlgebra.ιMulti ℚ (N k₀)).map_eq_zero_of_eq
          (Fin.append (pVec i k₀) (qVec j k₀))
          (i := Fin.castAdd (b k₀) t₁) (j := Fin.natAdd (a k₀) t₂) ?_ ?_
        · simp only [Fin.append_left, Fin.append_right, pVec, qVec, xVec, yVec]
          congr 3
          exact Subtype.ext (ht₁.trans ht₂.symm)
        · exact Fin.ne_of_val_ne (ne_of_lt (by simp; omega))
      rw [listProd_eq_zero_of_eq_zero _ k₀ hzero_k₀, smul_zero]
  let gk : ∀ k : Fin r, Set.powersetCard (Fin (N k)) (a k) → ExteriorAlgebra ℚ V := fun k s ↦
    ExteriorAlgebra.map (ιk k) (((Pi.basisFun ℚ (Fin (N k))).exteriorPower (a k) s :
      ⋀[ℚ]^(a k) (Fin (N k) → ℚ)) : ExteriorAlgebra ℚ (Fin (N k) → ℚ))
  let G : (∀ k : Fin r, Set.powersetCard (Fin (N k)) (a k)) → ExteriorAlgebra ℚ V :=
    fun s ↦ (List.ofFn fun k ↦ gk k (s k)).prod
  have hU_mem : ∀ i, U i ∈ Submodule.span ℚ (Set.range G) := by
    intro i
    refine listProd_mem_span_pi gk
      (fun k ↦ ExteriorAlgebra.ιMulti ℚ (a k) (pVec i k)) (fun k ↦ ?_)
    let φk : ⋀[ℚ]^(a k) (Fin (N k) → ℚ) →ₗ[ℚ] ExteriorAlgebra ℚ V :=
      (ExteriorAlgebra.map (ιk k)).toLinearMap.comp (⋀[ℚ]^(a k) (Fin (N k) → ℚ)).subtype
    have hgk_eq : gk k = φk ∘ ((Pi.basisFun ℚ (Fin (N k))).exteriorPower (a k)) := rfl
    have hmem_top :
        exteriorPower.ιMulti ℚ (a k) (xVec i k) ∈
          Submodule.span ℚ (Set.range ((Pi.basisFun ℚ (Fin (N k))).exteriorPower (a k))) := by
      rw [((Pi.basisFun ℚ (Fin (N k))).exteriorPower (a k)).span_eq]
      trivial
    have himg :
        φk (exteriorPower.ιMulti ℚ (a k) (xVec i k)) ∈ Submodule.span ℚ (Set.range (gk k)) := by
      rw [hgk_eq, Set.range_comp, ← Submodule.map_span]
      exact Submodule.mem_map_of_mem hmem_top
    rw [LinearMap.comp_apply, Submodule.coe_subtype, exteriorPower.ιMulti_apply_coe,
      AlgHom.toLinearMap_apply, ExteriorAlgebra.map_apply_ιMulti] at himg
    exact himg
  let SpanG := Submodule.span ℚ (Set.range G)
  have : FiniteDimensional ℚ ↥SpanG := FiniteDimensional.span_of_finite ℚ (Set.finite_range G)
  let Usub : Fin m → ↥SpanG := fun i ↦ ⟨U i, hU_mem i⟩
  have hUsub_li : LinearIndependent ℚ Usub := hU_li.of_comp SpanG.subtype
  have hm_le_dim : m ≤ Module.finrank ℚ ↥SpanG := by
    simpa using hUsub_li.fintype_card_le_finrank
  have hdim_le_card :
      Module.finrank ℚ ↥SpanG ≤
        Fintype.card (∀ k : Fin r, Set.powersetCard (Fin (N k)) (a k)) := by
    refine (finrank_span_le_card (Set.range G)).trans ?_
    rw [Set.toFinset_range]
    exact Finset.card_image_le
  have hcard_prod :
      Fintype.card (∀ k : Fin r, Set.powersetCard (Fin (N k)) (a k)) =
        ∏ k : Fin r, (a k + b k).choose (a k) := by
    rw [Fintype.card_pi]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [Fintype.card_eq_nat_card, Set.powersetCard.card, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  exact hm_le_dim.trans (hdim_le_card.trans_eq hcard_prod)

/-- **Alon's Partitioned Skew Bollobás Theorem**: let `X : Fin r → Finset α` be pairwise disjoint
finite blocks with union `Finset.univ.biUnion X`, and let `A, B : Fin m → Finset α` be an ordered
skew Bollobás system supported in `Finset.univ.biUnion X` satisfying `#(A i ∩ X k) = a k` and
`#(B i ∩ X k) = b k` for all `i` and `k`. Then `m ≤ ∏ k : Fin r, (a k + b k).choose (a k)`. -/
theorem card_le_prod_choose_of_isOrderedSkewBollobas
    {α : Type*} [DecidableEq α] {r m : ℕ} {X : Fin r → Finset α}
    (hX : Pairwise fun k₁ k₂ ↦ Disjoint (X k₁) (X k₂))
    {A B : Fin m → Finset α}
    (hAX : ∀ i, A i ⊆ Finset.univ.biUnion X)
    (hBX : ∀ i, B i ⊆ Finset.univ.biUnion X)
    (hskew : IsOrderedSkewBollobas A B) {a b : Fin r → ℕ}
    (hA : ∀ i k, #(A i ∩ X k) = a k) (hB : ∀ i k, #(B i ∩ X k) = b k) :
    m ≤ ∏ k : Fin r, (a k + b k).choose (a k) := by
  let U : Finset α := Finset.univ.biUnion X
  have hbij : Function.Bijective (fun p : Σ k : Fin r, ↥(X k) ↦
      (⟨p.2.val, Finset.mem_biUnion.2 ⟨p.1, Finset.mem_univ _, p.2.property⟩⟩ : ↥U)) := by
    refine ⟨fun ⟨k₁, x₁⟩ ⟨k₂, x₂⟩ heq ↦ ?_, fun ⟨x, hxU⟩ ↦ ?_⟩
    · have hval : x₁.val = x₂.val := congrArg Subtype.val heq
      by_cases hk : k₁ = k₂
      · subst hk
        exact congrArg (Sigma.mk k₁) (Subtype.ext hval)
      · exact False.elim (Finset.disjoint_left.1 (hX hk) x₁.property (hval ▸ x₂.property))
    · obtain ⟨k, _, hxk⟩ := Finset.mem_biUnion.1 hxU
      exact ⟨⟨k, ⟨x, hxk⟩⟩, rfl⟩
  let e : (Σ k : Fin r, ↥(X k)) ≃ ↥U := Equiv.ofBijective _ hbij
  let Asig : Fin m → Finset (Σ k : Fin r, ↥(X k)) :=
    fun i ↦ ((A i).subtype (· ∈ U)).map e.symm.toEmbedding
  let Bsig : Fin m → Finset (Σ k : Fin r, ↥(X k)) :=
    fun i ↦ ((B i).subtype (· ∈ U)).map e.symm.toEmbedding
  have hskew_sub : IsOrderedSkewBollobas
      (fun i ↦ (A i).subtype (· ∈ U)) (fun i ↦ (B i).subtype (· ∈ U)) := by
    refine isOrderedSkewBollobas_iff.2 ⟨fun i ↦ ?_, fun i j hij hdisj ↦ hskew.not_disjoint hij ?_⟩
    · rw [Finset.disjoint_left]
      intro u huA huB
      exact Finset.disjoint_left.1 (hskew.disjoint i)
        (Finset.mem_subtype.1 huA) (Finset.mem_subtype.1 huB)
    · rw [Finset.disjoint_left]
      intro x hxA hxB
      have huA : (⟨x, hAX i hxA⟩ : ↥U) ∈ (A i).subtype (· ∈ U) := Finset.mem_subtype.2 hxA
      have huB : (⟨x, hBX j hxB⟩ : ↥U) ∈ (B j).subtype (· ∈ U) := Finset.mem_subtype.2 hxB
      exact Finset.disjoint_left.1 hdisj huA huB
  have hskew_sig : IsOrderedSkewBollobas Asig Bsig := hskew_sub.map_embedding e.symm.toEmbedding
  have hcard_blk (S : Finset α) (k : Fin r) :
      #(((S.subtype (· ∈ U)).map e.symm.toEmbedding).filter fun p ↦ p.1 = k) = #(S ∩ X k) := by
    let fk : ↥(S ∩ X k) →
        ↥(((S.subtype (· ∈ U)).map e.symm.toEmbedding).filter fun p ↦ p.1 = k) :=
      fun x ↦ ⟨⟨k, ⟨x.val, (Finset.mem_inter.1 x.property).2⟩⟩, by
        refine Finset.mem_filter.2 ⟨Finset.mem_map.2 ⟨⟨x.val, Finset.mem_biUnion.2
          ⟨k, Finset.mem_univ k, (Finset.mem_inter.1 x.property).2⟩⟩,
          Finset.mem_subtype.2 (Finset.mem_inter.1 x.property).1, ?_⟩, rfl⟩
        exact e.symm_apply_eq.2 rfl⟩
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    symm
    refine Fintype.card_congr (Equiv.ofBijective fk ⟨fun x₁ x₂ hx ↦ ?_, fun ⟨p, hp⟩ ↦ ?_⟩)
    · have hval := congrArg (fun q ↦ (q.val.2 : α)) hx
      exact Subtype.ext hval
    · rcases p with ⟨k', xk'⟩
      obtain ⟨hp_map, rfl⟩ := Finset.mem_filter.1 hp
      obtain ⟨u, huS, hue⟩ := Finset.mem_map.1 hp_map
      have heu : e ⟨k', xk'⟩ = u := e.eq_symm_apply.1 hue.symm
      have hxS : xk'.val ∈ S := by
        have hval : xk'.val = u.val := congrArg Subtype.val heu
        exact hval ▸ Finset.mem_subtype.1 huS
      refine ⟨⟨xk'.val, Finset.mem_inter.2 ⟨hxS, xk'.property⟩⟩, ?_⟩
      apply Subtype.ext
      rfl
  exact card_le_prod_choose_of_isOrderedSkewBollobas_sigma hskew_sig
    (fun i k ↦ (hcard_blk (A i) k).trans (hA i k))
    (fun i k ↦ (hcard_blk (B i) k).trans (hB i k))

/-- Inequality-bound generalization of `Finset.card_le_prod_choose_of_isOrderedSkewBollobas`:
for any covering `A i ⊆ Finset.univ.biUnion X` by `r` finite subsets `X : Fin r → Finset α` (not
even required to be pairwise disjoint) and any ordered skew Bollobás system `(A, B)` with
`#(A i ∩ X k) ≤ a k` and `#(B i ∩ X k) ≤ b k`, we have
`m ≤ ∏ k : Fin r, (a k + b k).choose (a k)`. -/
theorem card_le_prod_choose_of_isOrderedSkewBollobas_of_le
    {α : Type*} [DecidableEq α] {r m : ℕ} {X : Fin r → Finset α}
    {A B : Fin m → Finset α} (hAX : ∀ i, A i ⊆ Finset.univ.biUnion X)
    (hskew : IsOrderedSkewBollobas A B) {a b : Fin r → ℕ}
    (hA : ∀ i k, #(A i ∩ X k) ≤ a k) (hB : ∀ i k, #(B i ∩ X k) ≤ b k) :
    m ≤ ∏ k : Fin r, (a k + b k).choose (a k) := by
  classical
  let β : Fin r → Type _ := fun _ ↦ α ⊕ (Fin m × Bool × ℕ)
  let inlEmb (k : Fin r) : α ↪ Σ k' : Fin r, β k' :=
    ⟨fun x ↦ ⟨k, Sum.inl x⟩, fun _ _ h ↦ Sum.inl.inj (eq_of_heq (Sigma.mk.inj h).2)⟩
  let padEmb (k : Fin r) (i : Fin m) (flag : Bool) : ℕ ↪ Σ k' : Fin r, β k' :=
    ⟨fun t ↦ ⟨k, Sum.inr (i, flag, t)⟩, fun _ _ h ↦ by
      have h2 := Sum.inr.inj (eq_of_heq (Sigma.mk.inj h).2)
      cases h2
      rfl⟩
  let Asig (i : Fin m) : Finset (Σ k' : Fin r, β k') :=
    Finset.univ.biUnion fun k ↦
      (A i ∩ X k).map (inlEmb k) ∪
        (Finset.range (a k - #(A i ∩ X k))).map (padEmb k i false)
  let Bsig (i : Fin m) : Finset (Σ k' : Fin r, β k') :=
    Finset.univ.biUnion fun k ↦
      (B i ∩ X k).map (inlEmb k) ∪
        (Finset.range (b k - #(B i ∩ X k))).map (padEmb k i true)
  have hskew_sig : IsOrderedSkewBollobas Asig Bsig := by
    refine isOrderedSkewBollobas_iff.2 ⟨fun i ↦ ?_, fun i j hij hdisj ↦ ?_⟩
    · rw [Finset.disjoint_left]
      intro p hpA hpB
      obtain ⟨k₁, _, hpA₁⟩ := Finset.mem_biUnion.1 hpA
      obtain ⟨k₂, _, hpB₂⟩ := Finset.mem_biUnion.1 hpB
      rcases Finset.mem_union.1 hpA₁ with hpA_l | hpA_r <;>
        rcases Finset.mem_union.1 hpB₂ with hpB_l | hpB_r
      · rcases Finset.mem_map.1 hpA_l with ⟨x, hxA, rfl⟩
        rcases Finset.mem_map.1 hpB_l with ⟨y, hyB, hyx⟩
        have hxy : y = x := Sum.inl.inj (eq_of_heq (Sigma.mk.inj hyx).2)
        subst hxy
        exact Finset.disjoint_left.1 (hskew.disjoint i)
          (Finset.mem_inter.1 hxA).1 (Finset.mem_inter.1 hyB).1
      · rcases Finset.mem_map.1 hpA_l with ⟨x, _, rfl⟩
        rcases Finset.mem_map.1 hpB_r with ⟨t, _, hcontra⟩
        exact Sum.inl_ne_inr (eq_of_heq (Sigma.mk.inj hcontra).2).symm
      · rcases Finset.mem_map.1 hpA_r with ⟨t, _, rfl⟩
        rcases Finset.mem_map.1 hpB_l with ⟨y, _, hcontra⟩
        exact Sum.inl_ne_inr (eq_of_heq (Sigma.mk.inj hcontra).2)
      · rcases Finset.mem_map.1 hpA_r with ⟨t₁, _, rfl⟩
        rcases Finset.mem_map.1 hpB_r with ⟨t₂, _, hcontra⟩
        have h2 := Sum.inr.inj (eq_of_heq (Sigma.mk.inj hcontra).2)
        have hflag : true = false := congrArg (fun q : Fin m × Bool × ℕ ↦ q.2.1) h2
        exact Bool.false_ne_true hflag.symm
    · obtain ⟨x, hxA, hxB⟩ := Finset.not_disjoint_iff.1 (hskew.not_disjoint hij)
      obtain ⟨k₀, _, hxk₀⟩ := Finset.mem_biUnion.1 (hAX i hxA)
      have hpA : inlEmb k₀ x ∈ Asig i := Finset.mem_biUnion.2 ⟨k₀, Finset.mem_univ k₀,
        Finset.mem_union_left _ (Finset.mem_map.2 ⟨x, Finset.mem_inter.2 ⟨hxA, hxk₀⟩, rfl⟩)⟩
      have hpB : inlEmb k₀ x ∈ Bsig j := Finset.mem_biUnion.2 ⟨k₀, Finset.mem_univ k₀,
        Finset.mem_union_left _ (Finset.mem_map.2 ⟨x, Finset.mem_inter.2 ⟨hxB, hxk₀⟩, rfl⟩)⟩
      exact Finset.disjoint_left.1 hdisj hpA hpB
  have hfilter_eq (S : Finset α) (i : Fin m) (flag : Bool) (c : Fin r → ℕ) (k : Fin r) :
      ((Finset.univ.biUnion fun k' ↦
          (S ∩ X k').map (inlEmb k') ∪
            (Finset.range (c k' - #(S ∩ X k'))).map (padEmb k' i flag)).filter
        fun p ↦ p.1 = k) =
        (S ∩ X k).map (inlEmb k) ∪ (Finset.range (c k - #(S ∩ X k))).map (padEmb k i flag) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨k', hp⟩, hk⟩
      have hk' : k' = p.1 := by
        rcases Finset.mem_union.1 hp with h1 | h2
        · rcases Finset.mem_map.1 h1 with ⟨_, _, rfl⟩; rfl
        · rcases Finset.mem_map.1 h2 with ⟨_, _, rfl⟩; rfl
      have hkk' : k' = k := hk'.trans hk
      subst hkk'
      exact hp
    · intro hp
      refine ⟨⟨k, hp⟩, ?_⟩
      rcases Finset.mem_union.1 hp with h1 | h2
      · rcases Finset.mem_map.1 h1 with ⟨_, _, rfl⟩; rfl
      · rcases Finset.mem_map.1 h2 with ⟨_, _, rfl⟩; rfl
  have hdisj_union (S : Finset α) (i : Fin m) (flag : Bool) (n : ℕ) (k : Fin r) :
      Disjoint ((S ∩ X k).map (inlEmb k)) ((Finset.range n).map (padEmb k i flag)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_map.1 hp1 with ⟨_, _, rfl⟩
    rcases Finset.mem_map.1 hp2 with ⟨_, _, hcontra⟩
    exact Sum.inl_ne_inr (eq_of_heq (Sigma.mk.inj hcontra).2).symm
  refine card_le_prod_choose_of_isOrderedSkewBollobas_sigma hskew_sig
    (fun i k ↦ ?_) (fun i k ↦ ?_)
  · rw [hfilter_eq (A i) i false a k, Finset.card_union_of_disjoint (hdisj_union _ _ _ _ _),
      Finset.card_map, Finset.card_map, Finset.card_range]
    have := hA i k
    omega
  · rw [hfilter_eq (B i) i true b k, Finset.card_union_of_disjoint (hdisj_union _ _ _ _ _),
      Finset.card_map, Finset.card_map, Finset.card_range]
    have := hB i k
    omega

/-- `Fintype` and `LinearOrder` version of
`Finset.card_le_prod_choose_of_isOrderedSkewBollobas_of_le`: for any finite linearly ordered index
type `ι`, any ordered skew Bollobás system `(A, B)` with `A i ⊆ Finset.univ.biUnion X`,
`#(A i ∩ X k) ≤ a k`, and `#(B i ∩ X k) ≤ b k` satisfies
`Fintype.card ι ≤ ∏ k : Fin r, (a k + b k).choose (a k)`. -/
theorem fintypeCard_le_prod_choose_of_isOrderedSkewBollobas
    {α ι : Type*} [DecidableEq α] [Fintype ι] [LinearOrder ι] {r : ℕ} {X : Fin r → Finset α}
    {A B : ι → Finset α} (hAX : ∀ i, A i ⊆ Finset.univ.biUnion X)
    (hskew : IsOrderedSkewBollobas A B) {a b : Fin r → ℕ}
    (hA : ∀ i k, #(A i ∩ X k) ≤ a k) (hB : ∀ i k, #(B i ∩ X k) ≤ b k) :
    Fintype.card ι ≤ ∏ k : Fin r, (a k + b k).choose (a k) := by
  let e : Fin (Fintype.card ι) ≃o ↥(Finset.univ : Finset ι) :=
    (Finset.univ : Finset ι).orderIsoOfFin (Finset.card_univ)
  let g : Fin (Fintype.card ι) → ι := fun k ↦ (e k).val
  have hg : StrictMono g := fun _ _ hlt ↦ Subtype.mk_lt_mk.1 (e.strictMono hlt)
  exact card_le_prod_choose_of_isOrderedSkewBollobas_of_le
    (fun k ↦ hAX (g k)) (hskew.comp_strictMono hg)
    (fun k j ↦ hA (g k) j) (fun k j ↦ hB (g k) j)

/-- Concrete `[Nontrivial]` sharpness witness for Alon's partitioned skew Bollobás theorem on
`Fin 5` partitioned into `X = ![{0, 1}, {2, 3, 4}]` (`r = 2`, `a = ![1, 2]`, `b = ![1, 1]`):
`6` product pairs achieve exact equality
`6 = (1 + 1).choose 1 * (2 + 1).choose 2 < (3 + 2).choose 3 = 10`. -/
theorem exists_isOrderedSkewBollobas_card_eq_prod_choose_fin_five :
    Nontrivial (Fin 5) ∧
      ∃ (X : Fin 2 → Finset (Fin 5)) (A B : Fin 6 → Finset (Fin 5)),
        (Pairwise fun k₁ k₂ ↦ Disjoint (X k₁) (X k₂)) ∧
          (∀ i, A i ⊆ Finset.univ.biUnion X) ∧
          (∀ i, B i ⊆ Finset.univ.biUnion X) ∧
          PaperLib.Finset.IsCrossDisjointPairs A B ∧
          IsOrderedSkewBollobas A B ∧
          (∀ i k, #(A i ∩ X k) = (![1, 2] : Fin 2 → ℕ) k) ∧
          (∀ i k, #(B i ∩ X k) = (![1, 1] : Fin 2 → ℕ) k) ∧
          6 = (∏ k : Fin 2,
            ((![1, 2] : Fin 2 → ℕ) k + (![1, 1] : Fin 2 → ℕ) k).choose
              ((![1, 2] : Fin 2 → ℕ) k)) ∧
          (∏ k : Fin 2,
            ((![1, 2] : Fin 2 → ℕ) k + (![1, 1] : Fin 2 → ℕ) k).choose
              ((![1, 2] : Fin 2 → ℕ) k)) < (3 + 2).choose 3 := by
  let X : Fin 2 → Finset (Fin 5) := ![{0, 1}, {2, 3, 4}]
  let A : Fin 6 → Finset (Fin 5) :=
    ![{0, 2, 3}, {0, 2, 4}, {0, 3, 4}, {1, 2, 3}, {1, 2, 4}, {1, 3, 4}]
  let B : Fin 6 → Finset (Fin 5) :=
    ![{1, 4}, {1, 3}, {1, 2}, {0, 4}, {0, 3}, {0, 2}]
  have hX : Pairwise fun k₁ k₂ ↦ Disjoint (X k₁) (X k₂) := by
    intro k₁ k₂ hk
    revert k₁ k₂ hk
    decide
  have hcross : PaperLib.Finset.IsCrossDisjointPairs A B := by
    refine ⟨by decide, fun i j hij ↦ ?_⟩
    revert i j hij
    decide
  refine ⟨inferInstance, X, A, B, hX, by decide, by decide, hcross,
    .of_isCrossDisjointPairs hcross, by decide, by decide, by decide, by decide⟩

end AlonTheorem

end Finset
