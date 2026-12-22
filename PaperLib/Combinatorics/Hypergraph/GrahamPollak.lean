/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Hypergraph.CompletePartiteCover
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Linear-Algebraic Lower Bounds for Biclique and Hypergraph Partitions and Odd Covers

This module formalizes the classical linear-algebraic lower bounds for complete-partite partitions
and odd covers of complete graphs and complete uniform hypergraphs:

* **Babai–Frankl odd cover lower bound (1992)**: `n ≤ 2 * b(n) + 1` for all `n : ℕ`, giving
  `b(n) ≥ ⌊n / 2⌋` for all `n`, `b(2 * k + 1) ≥ k + 1` for odd orders `≥ 3`, and
  `b_3(n) ≥ ⌊n / 2⌋` via the vertex-link inequality.
* **Graham–Pollak theorem (1971)**: `f_2(n) = n - 1` for all `n ≥ 1`.
* **Alon's hypergraph partition bounds (1986)**: `f_3(n) = n - 2` for all `n ≥ 2` and
  `n * (n - 3) ≤ 6 * f_4(n)` (i.e., `f_4(n) ≥ (1 / 3) * (n.choose 2 - n)`) for all `n : ℕ`.

## References

* Imre Leader, Ta Sheng Tan, *Odd Covers of Complete Graphs and Hypergraphs*, arXiv:2408.05053
  (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Finset

namespace SimpleGraph

section BabaiFrankl

/-- The `𝔽_2`-linear incidence map sending `x : Fin n → ZMod 2` to the part sums
`(∑ u ∈ A i, x u, ∑ u ∈ B i, x u)` of a family of bicliques `(A_i, B_i)_{i ∈ Fin m}`. -/
private def oddCoverParityMap {n m : ℕ} (A B : Fin m → Finset (Fin n)) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m × Fin 2 → ZMod 2) where
  toFun x p := if p.2 = 0 then ∑ u ∈ A p.1, x u else ∑ u ∈ B p.1, x u
  map_add' x y := by
    ext ⟨i, b⟩
    fin_cases b <;> simp [Finset.sum_add_distrib]
  map_smul' c x := by
    ext ⟨i, b⟩
    fin_cases b <;> simp [Finset.mul_sum]

private lemma sum_mem_eq_sum_ite {α M : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid M]
    (S : Finset α) (f : α → M) :
    ∑ u ∈ S, f u = ∑ u : α, if u ∈ S then f u else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext u
  simp

private lemma ker_oddCoverParityMap_le_span_one {n m : ℕ} {A B : Fin m → Finset (Fin n)}
    (hcov : IsBicliqueOddCover Finset.univ A B (⊤ : SimpleGraph (Fin n))) :
    LinearMap.ker (oddCoverParityMap A B) ≤
      Submodule.span (ZMod 2) {fun _ : Fin n ↦ (1 : ZMod 2)} := by
  intro x hx
  rw [LinearMap.mem_ker] at hx
  have hA : ∀ i : Fin m, ∑ u ∈ A i, x u = 0 := by
    intro i
    simpa [oddCoverParityMap] using congr_fun hx (i, 0)
  have hB : ∀ i : Fin m, ∑ u ∈ B i, x u = 0 := by
    intro i
    simpa [oddCoverParityMap] using congr_fun hx (i, 1)
  have hconst : ∀ v : Fin n, x v = ∑ u : Fin n, x u := by
    intro v
    have hsum0 :
        ∑ i : Fin m,
          ((if v ∈ B i then ∑ u ∈ A i, x u else 0) +
            (if v ∈ A i then ∑ u ∈ B i, x u else 0)) = 0 := by
      simp [hA, hB]
    have hrewrite :
        ∑ i : Fin m,
          ((if v ∈ B i then ∑ u ∈ A i, x u else 0) +
            (if v ∈ A i then ∑ u ∈ B i, x u else 0)) =
        ∑ i : Fin m, ∑ u : Fin n,
          (if (u ∈ A i ∧ v ∈ B i) ∨ (v ∈ A i ∧ u ∈ B i) then x u else 0) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hdisj := Finset.disjoint_left.mp (hcov.1 i (Finset.mem_univ i))
      rw [sum_mem_eq_sum_ite (A i) x, sum_mem_eq_sum_ite (B i) x]
      by_cases hvB : v ∈ B i
      · have hvA : v ∉ A i := fun h ↦ hdisj h hvB
        simp only [hvB, ↓reduceIte, hvA, add_zero]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        by_cases huA : u ∈ A i <;> simp [huA]
      · by_cases hvA : v ∈ A i
        · simp only [hvB, ↓reduceIte, hvA, zero_add]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          by_cases huB : u ∈ B i <;> simp [huB]
        · simp only [hvB, ↓reduceIte, hvA, add_zero]
          symm
          exact Finset.sum_eq_zero fun u _ ↦ by simp
    rw [hrewrite, Finset.sum_comm] at hsum0
    have herase : ∑ u ∈ Finset.univ.erase v, x u = 0 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v)] at hsum0
      have hv0 :
          ∑ i : Fin m, (if (v ∈ A i ∧ v ∈ B i) ∨ (v ∈ A i ∧ v ∈ B i) then x v else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hdisj := Finset.disjoint_left.mp (hcov.1 i (Finset.mem_univ i))
        by_cases h1 : v ∈ A i <;> by_cases h2 : v ∈ B i
        · exact absurd h2 (hdisj h1)
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]
      rw [hv0, zero_add] at hsum0
      rw [← hsum0]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have huv : u ≠ v := (Finset.mem_erase.mp hu).1
      have hodd := hcov.2 u v huv
      simp only [top_adj] at hodd
      have hmod : #{i : Fin m | (u ∈ A i ∧ v ∈ B i) ∨ (v ∈ A i ∧ u ∈ B i)} % 2 = 1 := by
        simpa [huv] using hodd
      have hdiv : #{i : Fin m | (u ∈ A i ∧ v ∈ B i) ∨ (v ∈ A i ∧ u ∈ B i)} =
          2 * (#{i : Fin m | (u ∈ A i ∧ v ∈ B i) ∨ (v ∈ A i ∧ u ∈ B i)} / 2) + 1 := by
        have hd := Nat.div_add_mod (#{i : Fin m | (u ∈ A i ∧ v ∈ B i) ∨ (v ∈ A i ∧ u ∈ B i)}) 2
        omega
      have hcast : (#{i : Fin m | (u ∈ A i ∧ v ∈ B i) ∨ (v ∈ A i ∧ u ∈ B i)} : ZMod 2) = 1 := by
        rw [hdiv]
        push_cast
        have htwo : (2 : ZMod 2) = 0 := rfl
        rw [htwo, zero_mul, zero_add]
      have hsum_ite :
          ∑ i : Fin m, (if (u ∈ A i ∧ v ∈ B i) ∨ (v ∈ A i ∧ u ∈ B i) then x u else 0) =
            (#{i : Fin m | (u ∈ A i ∧ v ∈ B i) ∨ (v ∈ A i ∧ u ∈ B i)} : ZMod 2) * x u := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hsum_ite, hcast, one_mul]
    have hsplit := Finset.add_sum_erase Finset.univ x (Finset.mem_univ v)
    rw [herase, add_zero] at hsplit
    exact hsplit
  have hx_eq : x = (∑ u : Fin n, x u) • (fun _ : Fin n ↦ (1 : ZMod 2)) := by
    ext v
    simp [hconst v]
  rw [hx_eq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

/-- **Babai–Frankl odd cover bound (1992)**: for every `n : ℕ`, `n ≤ 2 * b(n) + 1`. -/
theorem babaiFrankl_bicliqueOddCoverNumber_two_mul_add_one (n : ℕ) :
    n ≤ 2 * bicliqueOddCoverNumber n + 1 := by
  set m := bicliqueOddCoverNumber n
  obtain ⟨A, B, hcov⟩ :
      ∃ (A B : Fin m → Finset (Fin n)), IsBicliqueOddCover Finset.univ A B ⊤ :=
    exists_isBicliqueOddCover_bicliqueOddCoverNumber n
  let Φ := oddCoverParityMap A B
  have hrk := LinearMap.finrank_range_add_finrank_ker Φ
  have hdom : Module.finrank (ZMod 2) (Fin n → ZMod 2) = n := by
    simp
  have hcod : Module.finrank (ZMod 2) (Fin m × Fin 2 → ZMod 2) = 2 * m := by
    simp [Nat.mul_comm]
  have hrange : Module.finrank (ZMod 2) (LinearMap.range Φ) ≤ 2 * m :=
    (Submodule.finrank_le (LinearMap.range Φ)).trans_eq hcod
  have hker : Module.finrank (ZMod 2) (LinearMap.ker Φ) ≤ 1 := by
    have hle := Submodule.finrank_mono (ker_oddCoverParityMap_le_span_one hcov)
    have hspan :
        Module.finrank (ZMod 2)
          (Submodule.span (ZMod 2)
            ({fun _ : Fin n ↦ (1 : ZMod 2)} : Set (Fin n → ZMod 2))) ≤ 1 := by
      simpa using (finrank_span_le_card ({fun _ : Fin n ↦ (1 : ZMod 2)} : Set (Fin n → ZMod 2)))
    exact hle.trans hspan
  omega

/-- **Babai–Frankl lower bound**: `b(n) ≥ ⌊n / 2⌋` for every `n : ℕ`. -/
theorem babaiFrankl_bicliqueOddCoverNumber (n : ℕ) :
    n / 2 ≤ bicliqueOddCoverNumber n := by
  have h := babaiFrankl_bicliqueOddCoverNumber_two_mul_add_one n
  omega

/-- Odd-order biclique odd cover lower bound: `b(2 * k + 1) ≥ k + 1` for every `k ≥ 1`. -/
theorem odd_bicliqueOddCoverNumber_ge {k : ℕ} (hk : 1 ≤ k) :
    k + 1 ≤ bicliqueOddCoverNumber (2 * k + 1) := by
  by_contra hlt
  have hm_le : bicliqueOddCoverNumber (2 * k + 1) ≤ k := by omega
  have hbf := babaiFrankl_bicliqueOddCoverNumber_two_mul_add_one (2 * k + 1)
  have hm_eq : bicliqueOddCoverNumber (2 * k + 1) = k := by omega
  obtain ⟨A₀, B₀, hcov₀⟩ := exists_isBicliqueOddCover_bicliqueOddCoverNumber (2 * k + 1)
  let A : Fin k → Finset (Fin (2 * k + 1)) := fun i ↦ A₀ (i.cast hm_eq.symm)
  let B : Fin k → Finset (Fin (2 * k + 1)) := fun i ↦ B₀ (i.cast hm_eq.symm)
  have hcov : IsBicliqueOddCover Finset.univ A B ⊤ := by
    refine ⟨fun i _ ↦ hcov₀.1 _ (Finset.mem_univ _), fun u v huv ↦ ?_⟩
    have hcongr :
        #{i ∈ Finset.univ | (u ∈ A i ∧ v ∈ B i) ∨ (v ∈ A i ∧ u ∈ B i)} =
          #{i ∈ Finset.univ | (u ∈ A₀ i ∧ v ∈ B₀ i) ∨ (v ∈ A₀ i ∧ u ∈ B₀ i)} := by
      refine Finset.card_bij (fun i _ ↦ i.cast hm_eq.symm) ?_ ?_ ?_
      · intro i hi
        simpa [A, B] using hi
      · intro i j _ _ hij
        exact Fin.ext (by simpa using congrArg Fin.val hij)
      · intro i hi
        refine ⟨i.cast hm_eq, ?_, by ext; simp⟩
        simpa [A, B] using hi
    rw [hcongr]
    exact hcov₀.2 u v huv
  let n := 2 * k + 1
  let Φ := oddCoverParityMap A B
  have hrk := LinearMap.finrank_range_add_finrank_ker Φ
  have hdom : Module.finrank (ZMod 2) (Fin n → ZMod 2) = n := by simp
  have hcod : Module.finrank (ZMod 2) (Fin k × Fin 2 → ZMod 2) = 2 * k := by simp [Nat.mul_comm]
  have hrange : Module.finrank (ZMod 2) (LinearMap.range Φ) ≤ 2 * k :=
    (Submodule.finrank_le (LinearMap.range Φ)).trans_eq hcod
  have hker_ge : 1 ≤ Module.finrank (ZMod 2) (LinearMap.ker Φ) := by
    dsimp only [n] at hdom
    omega
  have hker_le := ker_oddCoverParityMap_le_span_one hcov
  have hker_eq :
      LinearMap.ker Φ = Submodule.span (ZMod 2) {fun _ : Fin n ↦ (1 : ZMod 2)} := by
    apply Submodule.eq_of_le_of_finrank_le hker_le
    have hspan :
        Module.finrank (ZMod 2)
          (Submodule.span (ZMod 2)
            ({fun _ : Fin n ↦ (1 : ZMod 2)} : Set (Fin n → ZMod 2))) ≤ 1 := by
      simpa using (finrank_span_le_card ({fun _ : Fin n ↦ (1 : ZMod 2)} : Set (Fin n → ZMod 2)))
    exact hspan.trans hker_ge
  have hone_ker : (fun _ : Fin n ↦ (1 : ZMod 2)) ∈ LinearMap.ker Φ := by
    rw [hker_eq]
    exact Submodule.subset_span (Set.mem_singleton _)
  rw [LinearMap.mem_ker] at hone_ker
  have hA_even : ∀ i : Fin k, ∑ u ∈ A i, (1 : ZMod 2) = 0 := fun i ↦ by
    simpa [Φ, oddCoverParityMap] using congr_fun hone_ker (i, 0)
  have hB_even : ∀ i : Fin k, ∑ u ∈ B i, (1 : ZMod 2) = 0 := fun i ↦ by
    simpa [Φ, oddCoverParityMap] using congr_fun hone_ker (i, 1)
  let V : Submodule (ZMod 2) (Fin n → ZMod 2) :=
    { carrier := {x | ∑ u : Fin n, x u = 0}
      zero_mem' := by simp
      add_mem' := fun {a b} hx hy ↦ by
        change ∑ u : Fin n, (a + b) u = 0
        simp [Finset.sum_add_distrib, show ∑ u, a u = 0 from hx, show ∑ u, b u = 0 from hy]
      smul_mem' := fun c {a} hx ↦ by
        change ∑ u : Fin n, (c • a) u = 0
        simp [← Finset.mul_sum, show ∑ u, a u = 0 from hx] }
  have hone_not_V : (fun _ : Fin n ↦ (1 : ZMod 2)) ∉ V := by
    change ∑ _ : Fin n, (1 : ZMod 2) ≠ 0
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, n]
    push_cast
    have htwo : (2 : ZMod 2) = 0 := rfl
    rw [htwo, zero_mul, zero_add]
    exact one_ne_zero
  have hker_V : LinearMap.ker (Φ.domRestrict V) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro ⟨x, hxV⟩ hxker
    rw [LinearMap.mem_ker, LinearMap.domRestrict_apply] at hxker
    have hxspan := hker_le hxker
    rw [Submodule.mem_span_singleton] at hxspan
    obtain ⟨c, rfl⟩ := hxspan
    fin_cases c
    · rfl
    · exact absurd hxV hone_not_V
  have hV_finrank : Module.finrank (ZMod 2) V = 2 * k := by
    let tot : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun x ↦ ∑ u : Fin n, x u
        map_add' := fun x y ↦ by simp [Finset.sum_add_distrib]
        map_smul' := fun c x ↦ by simp [← Finset.mul_sum] }
    have hV_eq : V = LinearMap.ker tot := by
      ext x; rfl
    have htot_surj : LinearMap.range tot = ⊤ := by
      rw [eq_top_iff]
      intro c _
      refine ⟨fun _ ↦ c, ?_⟩
      change ∑ _ : Fin n, c = c
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, n]
      push_cast
      have htwo : (2 : ZMod 2) = 0 := rfl
      rw [htwo, zero_mul, zero_add, one_mul]
    have hrk_tot := LinearMap.finrank_range_add_finrank_ker tot
    rw [htot_surj, finrank_top, Module.finrank_self, ← hV_eq, hdom] at hrk_tot
    change 1 + Module.finrank (ZMod 2) V = 2 * k + 1 at hrk_tot
    omega
  have hsurj_V : LinearMap.range (Φ.domRestrict V) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hrk_V := LinearMap.finrank_range_add_finrank_ker (Φ.domRestrict V)
    rw [hker_V, finrank_bot, add_zero, hV_finrank] at hrk_V
    exact hrk_V.trans hcod.symm
  let i₀ : Fin k := ⟨0, hk⟩
  let a₀ : Fin n → ZMod 2 := fun u ↦ if u ∈ A i₀ then 1 else 0
  have ha₀_V : a₀ ∈ V := by
    change ∑ u : Fin n, a₀ u = 0
    simp only [a₀, ← Finset.sum_filter]
    have hfilt : Finset.univ.filter (· ∈ A i₀) = A i₀ := by ext u; simp
    rw [hfilt]
    exact hA_even i₀
  have hlin_id :
      ∀ x ∈ V, ∀ v : Fin n,
        x v = ∑ i : Fin k,
          ((∑ u ∈ A i, x u) * (if v ∈ B i then 1 else 0) +
            (∑ u ∈ B i, x u) * (if v ∈ A i then 1 else 0)) := by
    intro x hxV v
    have hrewrite :
        ∑ i : Fin k,
          ((∑ u ∈ A i, x u) * (if v ∈ B i then (1 : ZMod 2) else 0) +
            (∑ u ∈ B i, x u) * (if v ∈ A i then 1 else 0)) =
        ∑ i : Fin k, ∑ u : Fin n,
          (if (u ∈ A i ∧ v ∈ B i) ∨ (v ∈ A i ∧ u ∈ B i) then x u else 0) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hdisj := Finset.disjoint_left.mp (hcov.1 i (Finset.mem_univ i))
      rw [sum_mem_eq_sum_ite (A i) x, sum_mem_eq_sum_ite (B i) x]
      by_cases hvB : v ∈ B i
      · have hvA : v ∉ A i := fun h ↦ hdisj h hvB
        simp only [hvB, ↓reduceIte, hvA, mul_one, mul_zero, add_zero]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        by_cases huA : u ∈ A i <;> simp [huA]
      · by_cases hvA : v ∈ A i
        · simp only [hvB, ↓reduceIte, hvA, mul_zero, mul_one, zero_add]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          by_cases huB : u ∈ B i <;> simp [huB]
        · simp only [hvB, ↓reduceIte, hvA, mul_zero, add_zero]
          symm
          exact Finset.sum_eq_zero fun u _ ↦ by simp
    rw [hrewrite, Finset.sum_comm, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v)]
    have hv0 :
        ∑ i : Fin k, (if (v ∈ A i ∧ v ∈ B i) ∨ (v ∈ A i ∧ v ∈ B i) then x v else 0) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hdisj := Finset.disjoint_left.mp (hcov.1 i (Finset.mem_univ i))
      by_cases h1 : v ∈ A i <;> by_cases h2 : v ∈ B i
      · exact absurd h2 (hdisj h1)
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    rw [hv0, zero_add]
    have herase :
        (∑ u ∈ Finset.univ.erase v,
          ∑ i : Fin k, if (u ∈ A i ∧ v ∈ B i) ∨ (v ∈ A i ∧ u ∈ B i) then x u else 0) =
        ∑ u ∈ Finset.univ.erase v, x u := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have huv : u ≠ v := (Finset.mem_erase.mp hu).1
      have hodd := hcov.2 u v huv
      simp only [top_adj] at hodd
      have hmod : #{i : Fin k | (u ∈ A i ∧ v ∈ B i) ∨ (v ∈ A i ∧ u ∈ B i)} % 2 = 1 := by
        simpa [huv] using hodd
      have hdiv : #{i : Fin k | (u ∈ A i ∧ v ∈ B i) ∨ (v ∈ A i ∧ u ∈ B i)} =
          2 * (#{i : Fin k | (u ∈ A i ∧ v ∈ B i) ∨ (v ∈ A i ∧ u ∈ B i)} / 2) + 1 := by
        have hd := Nat.div_add_mod (#{i : Fin k | (u ∈ A i ∧ v ∈ B i) ∨ (v ∈ A i ∧ u ∈ B i)}) 2
        omega
      have hcast : (#{i : Fin k | (u ∈ A i ∧ v ∈ B i) ∨ (v ∈ A i ∧ u ∈ B i)} : ZMod 2) = 1 := by
        rw [hdiv]
        push_cast
        have htwo : (2 : ZMod 2) = 0 := rfl
        rw [htwo, zero_mul, zero_add]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcast, one_mul]
    rw [herase]
    have hsplit := Finset.add_sum_erase Finset.univ x (Finset.mem_univ v)
    have htot0 : ∑ u : Fin n, x u = 0 := hxV
    rw [htot0] at hsplit
    have heq : x v = -(∑ u ∈ Finset.univ.erase v, x u) := eq_neg_of_add_eq_zero_left hsplit
    rw [heq]
    exact CharTwo.neg_eq (∑ u ∈ Finset.univ.erase v, x u)
  have hmem : Pi.single (i₀, (0 : Fin 2)) (1 : ZMod 2) ∈ LinearMap.range (Φ.domRestrict V) := by
    rw [hsurj_V]
    exact Submodule.mem_top
  obtain ⟨⟨y, hyV⟩, hΦy⟩ := hmem
  change Φ y = Pi.single (i₀, 0) 1 at hΦy
  have hlhs : ∑ v : Fin n, y v * a₀ v = 1 := by
    have h1 : ∑ v : Fin n, y v * a₀ v = ∑ v ∈ A i₀, y v := by
      rw [sum_mem_eq_sum_ite (A i₀) y]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hv : v ∈ A i₀ <;> simp [a₀, hv]
    have h2 : ∑ v ∈ A i₀, y v = Φ y (i₀, 0) := rfl
    rw [h1, h2, hΦy, Pi.single_eq_same]
  have hrhs : ∑ v : Fin n, y v * a₀ v = 0 := by
    have h_expand :
        ∑ v : Fin n, y v * a₀ v =
        ∑ i : Fin k,
          ((∑ u ∈ A i, y u) * (∑ v : Fin n, (if v ∈ B i then (1 : ZMod 2) else 0) * a₀ v) +
            (∑ u ∈ B i, y u) * (∑ v : Fin n, (if v ∈ A i then (1 : ZMod 2) else 0) * a₀ v)) := by
      calc
        ∑ v : Fin n, y v * a₀ v
            = ∑ v : Fin n, (∑ i : Fin k,
                ((∑ u ∈ A i, y u) * (if v ∈ B i then 1 else 0) +
                  (∑ u ∈ B i, y u) * (if v ∈ A i then 1 else 0))) * a₀ v := by
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              rw [hlin_id y hyV v]
        _ = ∑ v : Fin n, ∑ i : Fin k,
              ((∑ u ∈ A i, y u) * ((if v ∈ B i then 1 else 0) * a₀ v) +
                (∑ u ∈ B i, y u) * ((if v ∈ A i then 1 else 0) * a₀ v)) := by
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              ring
        _ = ∑ i : Fin k, ∑ v : Fin n,
              ((∑ u ∈ A i, y u) * ((if v ∈ B i then 1 else 0) * a₀ v) +
                (∑ u ∈ B i, y u) * ((if v ∈ A i then 1 else 0) * a₀ v)) := Finset.sum_comm
        _ = ∑ i : Fin k,
              ((∑ u ∈ A i, y u) * (∑ v : Fin n, (if v ∈ B i then 1 else 0) * a₀ v) +
                (∑ u ∈ B i, y u) * (∑ v : Fin n, (if v ∈ A i then 1 else 0) * a₀ v)) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [h_expand]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hBi : ∑ u ∈ B i, y u = 0 := by
      have h := congr_fun hΦy (i, (1 : Fin 2))
      simpa [Φ, oddCoverParityMap] using h
    rw [hBi, zero_mul, add_zero]
    by_cases hi : i = i₀
    · subst hi
      have hdisj0 := Finset.disjoint_left.mp (hcov.1 i₀ (Finset.mem_univ i₀))
      have hdot0 : ∑ v : Fin n, (if v ∈ B i₀ then (1 : ZMod 2) else 0) * a₀ v = 0 := by
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        by_cases hvB : v ∈ B i₀
        · have hvA : v ∉ A i₀ := fun h ↦ hdisj0 h hvB
          simp [a₀, hvB, hvA]
        · simp [hvB]
      rw [hdot0, mul_zero]
    · have hAi : ∑ u ∈ A i, y u = 0 := by
        have h := congr_fun hΦy (i, (0 : Fin 2))
        have hne : ((i, (0 : Fin 2)) : Fin k × Fin 2) ≠ (i₀, 0) := by
          intro heq
          exact hi (Prod.mk.inj heq).1
        simpa [Φ, oddCoverParityMap, Pi.single_eq_of_ne hne] using h
      rw [hAi, zero_mul]
  have h10 : (1 : ZMod 2) = 0 := hlhs.symm.trans hrhs
  exact one_ne_zero h10

end BabaiFrankl

section GrahamPollak

/-- The `ℚ`-linear map sending `x : Fin n → ℚ` to `(∑ u ∈ A i, x u)_{i ∈ Fin m}` together with
the total sum `∑ u, x u`. -/
private def bicliquePartitionRatMap {n m : ℕ} (A : Fin m → Finset (Fin n)) :
    (Fin n → ℚ) →ₗ[ℚ] (Fin (m + 1) → ℚ) where
  toFun x := Fin.lastCases (∑ u : Fin n, x u) (fun i ↦ ∑ u ∈ A i, x u)
  map_add' x y := by
    ext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [Finset.sum_add_distrib]
  map_smul' c x := by
    ext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [Finset.mul_sum]

private lemma ker_bicliquePartitionRatMap_eq_bot {n m : ℕ} {A B : Fin m → Finset (Fin n)}
    (hpart : IsBicliquePartition Finset.univ A B (⊤ : SimpleGraph (Fin n))) :
    LinearMap.ker (bicliquePartitionRatMap A) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  rw [LinearMap.mem_ker] at hx
  have htot : ∑ u : Fin n, x u = 0 := by
    simpa [bicliquePartitionRatMap] using congr_fun hx (Fin.last m)
  have hA : ∀ i : Fin m, ∑ u ∈ A i, x u = 0 := by
    intro i
    simpa [bicliquePartitionRatMap] using congr_fun hx i.castSucc
  have hprod0 : ∑ i : Fin m, (∑ u ∈ A i, x u) * (∑ w ∈ B i, x w) = 0 := by
    simp [hA]
  have hoffdiag :
      ∑ u : Fin n, ∑ w ∈ Finset.univ.erase u, x u * x w =
        2 * ∑ i : Fin m, (∑ u ∈ A i, x u) * (∑ w ∈ B i, x w) := by
    have hterm :
        ∀ i : Fin m,
          2 * ((∑ u ∈ A i, x u) * (∑ w ∈ B i, x w)) =
            ∑ u : Fin n, ∑ w ∈ Finset.univ.erase u,
              (if (u ∈ A i ∧ w ∈ B i) ∨ (w ∈ A i ∧ u ∈ B i) then x u * x w else 0) := by
      intro i
      have hprod_expand :
          ∀ (U W : Finset (Fin n)), Disjoint U W →
            (∑ u ∈ U, x u) * (∑ w ∈ W, x w) =
              ∑ u : Fin n, ∑ w ∈ Finset.univ.erase u,
                (if u ∈ U ∧ w ∈ W then x u * x w else 0) := by
        intro U W hUW
        have hdisjUW := Finset.disjoint_left.mp hUW
        rw [sum_mem_eq_sum_ite U x, sum_mem_eq_sum_ite W x, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
        have hdiag : (if u ∈ U then x u else 0) * (if u ∈ W then x u else 0) = 0 := by
          by_cases huU : u ∈ U <;> by_cases huW : u ∈ W
          · exact absurd huW (hdisjUW huU)
          · simp [huU, huW]
          · simp [huU, huW]
          · simp [huU, huW]
        rw [hdiag, zero_add]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        by_cases huU : u ∈ U <;> by_cases hwW : w ∈ W <;> simp [huU, hwW]
      have h1 :
          (∑ u ∈ A i, x u) * (∑ w ∈ B i, x w) =
            ∑ u : Fin n, ∑ w ∈ Finset.univ.erase u,
              (if u ∈ A i ∧ w ∈ B i then x u * x w else 0) :=
        hprod_expand (A i) (B i) (hpart.1 i (Finset.mem_univ i))
      have h2 :
          (∑ u ∈ A i, x u) * (∑ w ∈ B i, x w) =
            ∑ u : Fin n, ∑ w ∈ Finset.univ.erase u,
              (if w ∈ A i ∧ u ∈ B i then x u * x w else 0) := by
        rw [mul_comm, hprod_expand (B i) (A i) (hpart.1 i (Finset.mem_univ i)).symm]
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
        simp [and_comm]
      have hdisj := Finset.disjoint_left.mp (hpart.1 i (Finset.mem_univ i))
      have hsum12 :
          2 * ((∑ u ∈ A i, x u) * (∑ w ∈ B i, x w)) =
            (∑ u : Fin n, ∑ w ∈ Finset.univ.erase u,
              (if u ∈ A i ∧ w ∈ B i then x u * x w else 0)) +
            (∑ u : Fin n, ∑ w ∈ Finset.univ.erase u,
              (if w ∈ A i ∧ u ∈ B i then x u * x w else 0)) :=
        (two_mul _).trans (congrArg₂ (· + ·) h1 h2)
      rw [hsum12, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases h1' : u ∈ A i ∧ w ∈ B i
      · have h2' : ¬(w ∈ A i ∧ u ∈ B i) := fun h ↦ hdisj h1'.1 h.2
        simp [h1', h2']
      · by_cases h2' : w ∈ A i ∧ u ∈ B i
        · simp [h1', h2']
        · simp [h1', h2']
    rw [Finset.mul_sum]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have huw : u ≠ w := (Finset.mem_erase.mp hw).1.symm
    have hcov1 := hpart.2 u w huw
    split_ifs at hcov1 with htop
    · rw [← Finset.sum_filter, Finset.sum_const, hcov1, one_nsmul]
    · exact absurd huw htop
  rw [hprod0, mul_zero] at hoffdiag
  have hsq : ∑ u : Fin n, x u ^ 2 = 0 := by
    have hmul : (∑ u : Fin n, x u) * (∑ w : Fin n, x w) = 0 := by simp [htot]
    rw [Finset.sum_mul_sum] at hmul
    have hsplit :
        ∑ u : Fin n, ∑ w : Fin n, x u * x w =
          (∑ u : Fin n, x u ^ 2) + ∑ u : Fin n, ∑ w ∈ Finset.univ.erase u, x u * x w := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.add_sum_erase Finset.univ (fun w ↦ x u * x w) (Finset.mem_univ u), sq]
    rw [hsplit, hoffdiag, add_zero] at hmul
    exact hmul
  have hall0 := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ ↦ sq_nonneg (x u))).mp hsq
  ext u
  exact sq_eq_zero_iff.mp (hall0 u (Finset.mem_univ u))

/-- **Graham–Pollak lower bound (1971)**: `n - 1 ≤ f_2(n)` for every `n : ℕ`. -/
theorem grahamPollak_bicliquePartitionNumber_ge (n : ℕ) :
    n - 1 ≤ bicliquePartitionNumber n := by
  set m := bicliquePartitionNumber n
  obtain ⟨A, B, hpart⟩ :
      ∃ (A B : Fin m → Finset (Fin n)), IsBicliquePartition Finset.univ A B ⊤ :=
    exists_isBicliquePartition_bicliquePartitionNumber n
  let Ψ := bicliquePartitionRatMap A
  have hrk := LinearMap.finrank_range_add_finrank_ker Ψ
  have hdom : Module.finrank ℚ (Fin n → ℚ) = n := by
    simp
  have hcod : Module.finrank ℚ (Fin (m + 1) → ℚ) = m + 1 := by
    simp
  have hrange : Module.finrank ℚ (LinearMap.range Ψ) ≤ m + 1 :=
    (Submodule.finrank_le (LinearMap.range Ψ)).trans_eq hcod
  have hker : Module.finrank ℚ (LinearMap.ker Ψ) = 0 := by
    dsimp only [Ψ]
    rw [ker_bicliquePartitionRatMap_eq_bot hpart, finrank_bot]
  omega

/-- **Graham–Pollak theorem (1971)**: for every `n ≥ 1`, `f_2(n) = n - 1`. -/
theorem grahamPollak_bicliquePartitionNumber {n : ℕ} (hn : 1 ≤ n) :
    bicliquePartitionNumber n = n - 1 := by
  apply le_antisymm _ (grahamPollak_bicliquePartitionNumber_ge n)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [Nat.succ_sub_one]
  let A : Fin k → Finset (Fin (k + 1)) := fun i ↦ {i.castSucc}
  let B : Fin k → Finset (Fin (k + 1)) := fun i ↦ Finset.univ.filter (i.castSucc < ·)
  refine Nat.sInf_le (show k ∈ _ from ⟨A, B, ⟨fun i _ ↦ ?_, fun u v huv ↦ ?_⟩⟩)
  · simp [A, B]
  · split_ifs with htop
    · have hmin :
          Finset.univ.filter
              (fun i : Fin k ↦ (u ∈ A i ∧ v ∈ B i) ∨ (v ∈ A i ∧ u ∈ B i)) =
            {⟨(min u v).val, by
              have hlt_max : (min u v).val < (max u v).val := by
                rcases lt_trichotomy u v with hlt | rfl | hgt
                · rw [min_eq_left hlt.le, max_eq_right hlt.le]
                  exact hlt
                · exact absurd rfl huv
                · rw [min_eq_right hgt.le, max_eq_left hgt.le]
                  exact hgt
              have hmax_lt : (max u v).val < k + 1 := (max u v).isLt
              omega⟩} := by
        ext i
        simp only [A, B, Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and,
          Fin.ext_iff]
        rcases lt_trichotomy u v with hlt | rfl | hgt
        · rw [min_eq_left hlt.le]
          constructor
          · rintro (⟨hu, _⟩ | ⟨hv, hvu⟩)
            · exact hu.symm
            · rw [Fin.ext hv] at hlt
              exact absurd (lt_trans hvu hlt) (lt_irrefl _)
          · rintro hi
            exact Or.inl ⟨hi.symm, (Fin.ext hi : i.castSucc = u) ▸ hlt⟩
        · exact absurd rfl huv
        · rw [min_eq_right hgt.le]
          constructor
          · rintro (⟨hu, huv'⟩ | ⟨hv, _⟩)
            · rw [Fin.ext hu] at hgt
              exact absurd (lt_trans huv' hgt) (lt_irrefl _)
            · exact hv.symm
          · rintro hi
            exact Or.inr ⟨hi.symm, (Fin.ext hi : i.castSucc = v) ▸ hgt⟩
      rw [hmin, Finset.card_singleton]
    · exact absurd huv htop

end GrahamPollak

end SimpleGraph

namespace TauCeti.UniformHypergraph

section HypergraphLowerBounds

/-- Hypergraph consequence of Babai–Frankl and the vertex-link inequality:
`b_3(n) ≥ ⌊n / 2⌋` for every `n ≥ 3`. -/
theorem threeUniform_oddCoverNumber_ge_half {n : ℕ} (hn : 3 ≤ n) :
    n / 2 ≤ oddCoverNumber 3 n := by
  rcases n with _ | m
  · omega
  · rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have h1 : k ≤ SimpleGraph.bicliqueOddCoverNumber (k + k) := by
        have hbf := SimpleGraph.babaiFrankl_bicliqueOddCoverNumber (k + k)
        omega
      rw [SimpleGraph.bicliqueOddCoverNumber_eq_oddCoverNumber] at h1
      have h2 := h1.trans (oddCoverNumber_le_oddCoverNumber_succ 1 (k + k))
      have hdiv : (k + k + 1) / 2 = k := by omega
      rwa [hdiv]
    · have hk : 1 ≤ k := by omega
      have h1 : k + 1 ≤ SimpleGraph.bicliqueOddCoverNumber (2 * k + 1) :=
        SimpleGraph.odd_bicliqueOddCoverNumber_ge hk
      rw [SimpleGraph.bicliqueOddCoverNumber_eq_oddCoverNumber] at h1
      have h2 := h1.trans (oddCoverNumber_le_oddCoverNumber_succ 1 (2 * k + 1))
      have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      rwa [hdiv]

/-- Complete `3`-partite `3`-graph on `Fin (m + 2)` splitting vertices around pivot `i + 1`. -/
private def middlePartitionParts {m : ℕ} (i : Fin m) : Fin 3 → Finset (Fin (m + 2)) :=
  fun j ↦
    if j = 0 then Finset.univ.filter (fun x : Fin (m + 2) ↦ x.val < i.val + 1)
    else if j = 1 then {⟨i.val + 1, by omega⟩}
    else Finset.univ.filter (fun x : Fin (m + 2) ↦ i.val + 1 < x.val)

private lemma mem_middlePartitionParts_iff {m : ℕ} (i : Fin m) (j : Fin 3) (x : Fin (m + 2)) :
    x ∈ middlePartitionParts i j ↔
      (j = 0 ∧ x.val < i.val + 1) ∨ (j = 1 ∧ x.val = i.val + 1) ∨ (j = 2 ∧ i.val + 1 < x.val) := by
  fin_cases j <;> simp [middlePartitionParts, Fin.ext_iff]

private lemma pairwise_disjoint_middlePartitionParts {m : ℕ} (i : Fin m) :
    Pairwise (Function.onFun Disjoint (middlePartitionParts i)) := by
  intro j k hjk
  rw [Function.onFun, Finset.disjoint_left]
  intro x hxj hxk
  rw [mem_middlePartitionParts_iff] at hxj hxk
  fin_cases j <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Fin.reduceEq, false_and, true_and, or_false, false_or] at hxj hxk hjk <;> omega

/-- **Alon's 3-uniform partition theorem (1986)**: for every `n ≥ 2`, `f_3(n) = n - 2`. -/
theorem alon_threeUniform_partitionNumber {n : ℕ} (hn : 2 ≤ n) :
    completePartitePartitionNumber 3 n = n - 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  apply le_antisymm
  · refine Nat.sInf_le (show m ∈ _ from
      ⟨middlePartitionParts, fun i _ ↦ pairwise_disjoint_middlePartitionParts i, fun e ↦ ?_⟩)
    by_cases hcard : e.card = 3
    · have hmem_complete : e ∈ (complete 3 (Fin (m + 2))).edges := mem_edges_complete.mpr hcard
      simp only [hmem_complete, ↓reduceIte]
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
      let s := ({a, b, c} : Finset (Fin (m + 2))).sort (· ≤ ·)
      have hs_len : s.length = 3 := by
        rw [Finset.length_sort]
        exact Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩
      have hs_nd : s.Nodup := Finset.sort_nodup _ _
      have hs_sorted : s.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
      rcases List.length_eq_three.mp hs_len with ⟨x, y, z, hs_eq⟩
      rw [hs_eq] at hs_nd hs_sorted
      have hxy : x < y := lt_of_le_of_ne
        ((List.pairwise_cons.mp hs_sorted).1 y List.mem_cons_self)
        (fun h ↦ (List.nodup_cons.mp hs_nd).1 (h ▸ List.mem_cons_self))
      have hs_sorted2 : ([y, z] : List (Fin (m + 2))).Pairwise (· ≤ ·) :=
        (List.pairwise_cons.mp hs_sorted).2
      have hs_nd2 : ([y, z] : List (Fin (m + 2))).Nodup := (List.nodup_cons.mp hs_nd).2
      have hyz : y < z := lt_of_le_of_ne
        ((List.pairwise_cons.mp hs_sorted2).1 z List.mem_cons_self)
        (fun h ↦ (List.nodup_cons.mp hs_nd2).1 (h ▸ List.mem_cons_self))
      have he_eq : ({a, b, c} : Finset (Fin (m + 2))) = {x, y, z} := by
        have h1 : ({a, b, c} : Finset (Fin (m + 2))) = s.toFinset := (Finset.sort_toFinset _ _).symm
        rw [h1, hs_eq]
        ext w
        simp
      have hy_lo : 1 ≤ y.val := by
        have hx0 : 0 ≤ x.val := Nat.zero_le _
        exact Nat.succ_le_of_lt (hx0.trans_lt hxy)
      have hy_hi : y.val ≤ m := by
        have hz_lt : z.val < m + 2 := z.isLt
        have hyz' : y.val < z.val := hyz
        omega
      let i₀ : Fin m := ⟨y.val - 1, by omega⟩
      have hset :
          Finset.univ.filter (fun i : Fin m ↦
            ({a, b, c} : Finset (Fin (m + 2))) ∈
              (completePartiteOfParts (middlePartitionParts i)).edges) = {i₀} := by
        ext i
        rw [he_eq]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          mem_completePartiteOfParts_edges, Finset.mem_singleton]
        constructor
        · rintro ⟨_, _, hall⟩
          obtain ⟨w, hw⟩ := hall 1
          rcases Finset.mem_inter.mp hw with ⟨hwmem, hw1⟩
          rw [mem_middlePartitionParts_iff] at hw1
          have h10 : (1 : Fin 3) ≠ 0 := by decide
          simp only [h10, false_and, true_and, Fin.reduceEq, or_false, false_or] at hw1
          have hxy' : x.val < y.val := hxy
          have hyz' : y.val < z.val := hyz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hwmem
          rcases hwmem with rfl | rfl | rfl
          · obtain ⟨u, hu⟩ := hall 0
            rcases Finset.mem_inter.mp hu with ⟨humem, hu0⟩
            rw [mem_middlePartitionParts_iff] at hu0
            simp only [true_and, Fin.zero_ne_one, false_and, Fin.reduceEq, or_false] at hu0
            simp only [Finset.mem_insert, Finset.mem_singleton] at humem
            rcases humem with rfl | rfl | rfl <;> omega
          · exact Fin.ext (by simp only [i₀]; omega)
          · obtain ⟨u, hu⟩ := hall 2
            rcases Finset.mem_inter.mp hu with ⟨humem, hu2⟩
            rw [mem_middlePartitionParts_iff] at hu2
            simp only [Fin.reduceEq, false_and, true_and, false_or] at hu2
            simp only [Finset.mem_insert, Finset.mem_singleton] at humem
            rcases humem with rfl | rfl | rfl <;> omega
        · rintro rfl
          refine ⟨Finset.card_eq_three.mpr ⟨x, y, z, hxy.ne, (hxy.trans hyz).ne, hyz.ne, rfl⟩,
            pairwise_disjoint_middlePartitionParts i₀, fun j ↦ ?_⟩
          have hxy' : x.val < y.val := hxy
          have hyz' : y.val < z.val := hyz
          fin_cases j
          · refine ⟨x, Finset.mem_inter.mpr ⟨by simp, ?_⟩⟩
            rw [mem_middlePartitionParts_iff]
            left
            refine ⟨rfl, ?_⟩
            simp only [i₀]
            omega
          · refine ⟨y, Finset.mem_inter.mpr ⟨by simp, ?_⟩⟩
            rw [mem_middlePartitionParts_iff]
            right; left
            refine ⟨rfl, ?_⟩
            simp only [i₀]
            omega
          · refine ⟨z, Finset.mem_inter.mpr ⟨by simp, ?_⟩⟩
            rw [mem_middlePartitionParts_iff]
            right; right
            refine ⟨rfl, ?_⟩
            simp only [i₀]
            omega
      rw [hset, Finset.card_singleton]
    · have hnot : e ∉ (complete 3 (Fin (m + 2))).edges := by
        simp [hcard]
      simp only [hnot, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ hmem
      exact hcard (mem_completePartiteOfParts_edges.mp hmem).1
  · have hgp := SimpleGraph.grahamPollak_bicliquePartitionNumber (n := m + 1) (by omega)
    rw [SimpleGraph.bicliquePartitionNumber_eq_completePartitePartitionNumber] at hgp
    have hlink :
        completePartitePartitionNumber 2 (m + 1) ≤ completePartitePartitionNumber 3 (m + 2) :=
      completePartitePartitionNumber_le_succ 1 (m + 1)
    omega

/-- Unordered pairs of vertices in `Fin n`. -/
private abbrev VertexPair (n : ℕ) := {e : Finset (Fin n) // e.card = 2}

/-- Sum of `z` over pairs meeting parts `a` and `b` of a `4`-tuple `P : Fin 4 → Finset (Fin n)`. -/
private def partPairSum {n : ℕ} (P : Fin 4 → Finset (Fin n)) (a b : Fin 4)
    (z : VertexPair n → ℚ) : ℚ :=
  ∑ e : VertexPair n with (e.val ∩ P a).Nonempty ∧ (e.val ∩ P b).Nonempty, z e

/-- The `ℚ`-linear map used in Alon's lower bound for `f_4(n)`, combining the `n` vertex-star
sums with the `3 * m` balanced pair-product sums of a `4`-partite partition `(P_i)_{i ∈ Fin m}`. -/
private def fourUniformRatMap {n m : ℕ} (P : Fin m → Fin 4 → Finset (Fin n)) :
    (VertexPair n → ℚ) →ₗ[ℚ] ((Fin n ⊕ (Fin m × Fin 3)) → ℚ) where
  toFun z := Sum.elim
    (fun v ↦ ∑ e : VertexPair n with v ∈ e.val, z e)
    (fun p ↦
      if p.2 = 0 then partPairSum (P p.1) 0 1 z + partPairSum (P p.1) 2 3 z
      else if p.2 = 1 then partPairSum (P p.1) 0 2 z + partPairSum (P p.1) 1 3 z
      else partPairSum (P p.1) 0 3 z + partPairSum (P p.1) 1 2 z)
  map_add' z₁ z₂ := by
    ext x
    rcases x with v | ⟨i, t⟩
    · simp [Finset.sum_add_distrib]
    · fin_cases t <;> simp [partPairSum, Finset.sum_add_distrib] <;> ring
  map_smul' c z := by
    ext x
    rcases x with v | ⟨i, t⟩
    · simp [Finset.mul_sum]
    · fin_cases t <;> simp only [Sum.elim_inr, Fin.zero_eta, Fin.isValue, ↓reduceIte,
        Fin.mk_one, Fin.reduceEq, Fin.reduceFinMk, partPairSum, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply] <;>
        simp_rw [← Finset.mul_sum] <;>
        exact (mul_add c _ _).symm

private lemma disjoint_pair_union_card_four {n : ℕ} {e₁ e₂ : VertexPair n}
    (hdisj : Disjoint e₁.val e₂.val) : (e₁.val ∪ e₂.val).card = 4 := by
  rw [Finset.card_union_of_disjoint hdisj, e₁.property, e₂.property]

private lemma pair_hits_two_parts_iff {n : ℕ} {P : Fin 4 → Finset (Fin n)}
    (hdisj : Pairwise (Function.onFun Disjoint P))
    {e : VertexPair n} {a b : Fin 4} (hab : a ≠ b) :
    ((e.val ∩ P a).Nonempty ∧ (e.val ∩ P b).Nonempty) ↔
      ∃ u v, u ≠ v ∧ e.val = {u, v} ∧ u ∈ P a ∧ v ∈ P b := by
  have hpab := Finset.disjoint_left.mp (hdisj hab)
  constructor
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    rcases Finset.mem_inter.mp hu with ⟨hue, hua⟩
    rcases Finset.mem_inter.mp hv with ⟨hve, hvb⟩
    have huv : u ≠ v := fun h ↦ hpab (h ▸ hua) hvb
    refine ⟨u, v, huv, ?_, hua, hvb⟩
    have hsub : {u, v} ⊆ e.val := Finset.insert_subset hue (Finset.singleton_subset_iff.mpr hve)
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair huv, e.property])).symm
  · rintro ⟨u, v, _, he, hua, hvb⟩
    rw [he]
    exact ⟨⟨u, Finset.mem_inter.mpr ⟨by simp, hua⟩⟩, ⟨v, Finset.mem_inter.mpr ⟨by simp, hvb⟩⟩⟩

private lemma split_four_tuple_iff {n : ℕ} {P : Fin 4 → Finset (Fin n)}
    (hdisjP : Pairwise (Function.onFun Disjoint P))
    {e₁ e₂ : VertexPair n} (hdisj : Disjoint e₁.val e₂.val) :
    (e₁.val ∪ e₂.val) ∈ (completePartiteOfParts P).edges ↔
      (((e₁.val ∩ P 0).Nonempty ∧ (e₁.val ∩ P 1).Nonempty) ∧
        ((e₂.val ∩ P 2).Nonempty ∧ (e₂.val ∩ P 3).Nonempty)) ∨
      (((e₁.val ∩ P 2).Nonempty ∧ (e₁.val ∩ P 3).Nonempty) ∧
        ((e₂.val ∩ P 0).Nonempty ∧ (e₂.val ∩ P 1).Nonempty)) ∨
      (((e₁.val ∩ P 0).Nonempty ∧ (e₁.val ∩ P 2).Nonempty) ∧
        ((e₂.val ∩ P 1).Nonempty ∧ (e₂.val ∩ P 3).Nonempty)) ∨
      (((e₁.val ∩ P 1).Nonempty ∧ (e₁.val ∩ P 3).Nonempty) ∧
        ((e₂.val ∩ P 0).Nonempty ∧ (e₂.val ∩ P 2).Nonempty)) ∨
      (((e₁.val ∩ P 0).Nonempty ∧ (e₁.val ∩ P 3).Nonempty) ∧
        ((e₂.val ∩ P 1).Nonempty ∧ (e₂.val ∩ P 2).Nonempty)) ∨
      (((e₁.val ∩ P 1).Nonempty ∧ (e₁.val ∩ P 2).Nonempty) ∧
        ((e₂.val ∩ P 0).Nonempty ∧ (e₂.val ∩ P 3).Nonempty)) := by
  rw [mem_completePartiteOfParts_edges]
  constructor
  · rintro ⟨_, _, hall⟩
    obtain ⟨w₀, hw₀⟩ := hall 0
    obtain ⟨w₁, hw₁⟩ := hall 1
    obtain ⟨w₂, hw₂⟩ := hall 2
    obtain ⟨w₃, hw₃⟩ := hall 3
    rcases Finset.mem_inter.mp hw₀ with ⟨hw₀u, hw₀p⟩
    rcases Finset.mem_inter.mp hw₁ with ⟨hw₁u, hw₁p⟩
    rcases Finset.mem_inter.mp hw₂ with ⟨hw₂u, hw₂p⟩
    rcases Finset.mem_inter.mp hw₃ with ⟨hw₃u, hw₃p⟩
    have hd01 : w₀ ≠ w₁ :=
      fun h ↦ Finset.disjoint_left.mp (hdisjP (by decide)) hw₀p (h ▸ hw₁p)
    have hd02 : w₀ ≠ w₂ :=
      fun h ↦ Finset.disjoint_left.mp (hdisjP (by decide)) hw₀p (h ▸ hw₂p)
    have hd03 : w₀ ≠ w₃ :=
      fun h ↦ Finset.disjoint_left.mp (hdisjP (by decide)) hw₀p (h ▸ hw₃p)
    have hd12 : w₁ ≠ w₂ :=
      fun h ↦ Finset.disjoint_left.mp (hdisjP (by decide)) hw₁p (h ▸ hw₂p)
    have hd13 : w₁ ≠ w₃ :=
      fun h ↦ Finset.disjoint_left.mp (hdisjP (by decide)) hw₁p (h ▸ hw₃p)
    have hd23 : w₂ ≠ w₃ :=
      fun h ↦ Finset.disjoint_left.mp (hdisjP (by decide)) hw₂p (h ▸ hw₃p)
    have hdisj' := Finset.disjoint_left.mp hdisj
    rcases Finset.mem_union.mp hw₀u with h0_1 | h0_2 <;>
    rcases Finset.mem_union.mp hw₁u with h1_1 | h1_2 <;>
    rcases Finset.mem_union.mp hw₂u with h2_1 | h2_2 <;>
    rcases Finset.mem_union.mp hw₃u with h3_1 | h3_2
    all_goals
      try (exfalso
           have hsub : {w₀, w₁, w₂} ⊆ e₁.val := by
             intro x hx
             simp only [Finset.mem_insert, Finset.mem_singleton] at hx
             rcases hx with rfl | rfl | rfl <;> assumption
           have hcard := Finset.card_le_card hsub
           rw [Finset.card_insert_of_notMem (by simp [hd01, hd02]),
             Finset.card_pair hd12, e₁.property] at hcard
           omega)
      try (exfalso
           have hsub : {w₀, w₁, w₃} ⊆ e₁.val := by
             intro x hx
             simp only [Finset.mem_insert, Finset.mem_singleton] at hx
             rcases hx with rfl | rfl | rfl <;> assumption
           have hcard := Finset.card_le_card hsub
           rw [Finset.card_insert_of_notMem (by simp [hd01, hd03]),
             Finset.card_pair hd13, e₁.property] at hcard
           omega)
      try (exfalso
           have hsub : {w₀, w₂, w₃} ⊆ e₁.val := by
             intro x hx
             simp only [Finset.mem_insert, Finset.mem_singleton] at hx
             rcases hx with rfl | rfl | rfl <;> assumption
           have hcard := Finset.card_le_card hsub
           rw [Finset.card_insert_of_notMem (by simp [hd02, hd03]),
             Finset.card_pair hd23, e₁.property] at hcard
           omega)
      try (exfalso
           have hsub : {w₁, w₂, w₃} ⊆ e₁.val := by
             intro x hx
             simp only [Finset.mem_insert, Finset.mem_singleton] at hx
             rcases hx with rfl | rfl | rfl <;> assumption
           have hcard := Finset.card_le_card hsub
           rw [Finset.card_insert_of_notMem (by simp [hd12, hd13]),
             Finset.card_pair hd23, e₁.property] at hcard
           omega)
      try (exfalso
           have hsub : {w₀, w₁, w₂} ⊆ e₂.val := by
             intro x hx
             simp only [Finset.mem_insert, Finset.mem_singleton] at hx
             rcases hx with rfl | rfl | rfl <;> assumption
           have hcard := Finset.card_le_card hsub
           rw [Finset.card_insert_of_notMem (by simp [hd01, hd02]),
             Finset.card_pair hd12, e₂.property] at hcard
           omega)
      try (exfalso
           have hsub : {w₀, w₁, w₃} ⊆ e₂.val := by
             intro x hx
             simp only [Finset.mem_insert, Finset.mem_singleton] at hx
             rcases hx with rfl | rfl | rfl <;> assumption
           have hcard := Finset.card_le_card hsub
           rw [Finset.card_insert_of_notMem (by simp [hd01, hd03]),
             Finset.card_pair hd13, e₂.property] at hcard
           omega)
      try (exfalso
           have hsub : {w₀, w₂, w₃} ⊆ e₂.val := by
             intro x hx
             simp only [Finset.mem_insert, Finset.mem_singleton] at hx
             rcases hx with rfl | rfl | rfl <;> assumption
           have hcard := Finset.card_le_card hsub
           rw [Finset.card_insert_of_notMem (by simp [hd02, hd03]),
             Finset.card_pair hd23, e₂.property] at hcard
           omega)
      try (exfalso
           have hsub : {w₁, w₂, w₃} ⊆ e₂.val := by
             intro x hx
             simp only [Finset.mem_insert, Finset.mem_singleton] at hx
             rcases hx with rfl | rfl | rfl <;> assumption
           have hcard := Finset.card_le_card hsub
           rw [Finset.card_insert_of_notMem (by simp [hd12, hd13]),
             Finset.card_pair hd23, e₂.property] at hcard
           omega)
    · exact Or.inl ⟨⟨⟨w₀, Finset.mem_inter.mpr ⟨h0_1, hw₀p⟩⟩,
        ⟨w₁, Finset.mem_inter.mpr ⟨h1_1, hw₁p⟩⟩⟩,
        ⟨⟨w₂, Finset.mem_inter.mpr ⟨h2_2, hw₂p⟩⟩, ⟨w₃, Finset.mem_inter.mpr ⟨h3_2, hw₃p⟩⟩⟩⟩
    · exact Or.inr (Or.inr (Or.inl ⟨⟨⟨w₀, Finset.mem_inter.mpr ⟨h0_1, hw₀p⟩⟩,
        ⟨w₂, Finset.mem_inter.mpr ⟨h2_1, hw₂p⟩⟩⟩,
        ⟨⟨w₁, Finset.mem_inter.mpr ⟨h1_2, hw₁p⟩⟩, ⟨w₃, Finset.mem_inter.mpr ⟨h3_2, hw₃p⟩⟩⟩⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨⟨w₀, Finset.mem_inter.mpr ⟨h0_1, hw₀p⟩⟩,
        ⟨w₃, Finset.mem_inter.mpr ⟨h3_1, hw₃p⟩⟩⟩,
        ⟨⟨w₁, Finset.mem_inter.mpr ⟨h1_2, hw₁p⟩⟩, ⟨w₂, Finset.mem_inter.mpr ⟨h2_2, hw₂p⟩⟩⟩⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨⟨w₁, Finset.mem_inter.mpr ⟨h1_1, hw₁p⟩⟩,
        ⟨w₂, Finset.mem_inter.mpr ⟨h2_1, hw₂p⟩⟩⟩,
        ⟨⟨w₀, Finset.mem_inter.mpr ⟨h0_2, hw₀p⟩⟩, ⟨w₃, Finset.mem_inter.mpr ⟨h3_2, hw₃p⟩⟩⟩⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨⟨w₁, Finset.mem_inter.mpr ⟨h1_1, hw₁p⟩⟩,
        ⟨w₃, Finset.mem_inter.mpr ⟨h3_1, hw₃p⟩⟩⟩,
        ⟨⟨w₀, Finset.mem_inter.mpr ⟨h0_2, hw₀p⟩⟩, ⟨w₂, Finset.mem_inter.mpr ⟨h2_2, hw₂p⟩⟩⟩⟩)))
    · exact Or.inr (Or.inl ⟨⟨⟨w₂, Finset.mem_inter.mpr ⟨h2_1, hw₂p⟩⟩,
        ⟨w₃, Finset.mem_inter.mpr ⟨h3_1, hw₃p⟩⟩⟩,
        ⟨⟨w₀, Finset.mem_inter.mpr ⟨h0_2, hw₀p⟩⟩, ⟨w₁, Finset.mem_inter.mpr ⟨h1_2, hw₁p⟩⟩⟩⟩)
  · intro hor
    refine ⟨disjoint_pair_union_card_four hdisj, hdisjP, fun j ↦ ?_⟩
    rcases hor with ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩ | ⟨⟨h2, h3⟩, ⟨h0, h1⟩⟩ |
      ⟨⟨h0, h2⟩, ⟨h1, h3⟩⟩ | ⟨⟨h1, h3⟩, ⟨h0, h2⟩⟩ |
      ⟨⟨h0, h3⟩, ⟨h1, h2⟩⟩ | ⟨⟨h1, h2⟩, ⟨h0, h3⟩⟩
    · fin_cases j
      · obtain ⟨w, hw⟩ := h0; exact ⟨w, Finset.mem_inter.mpr
          ⟨Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mp hw).1), (Finset.mem_inter.mp hw).2⟩⟩
      · obtain ⟨w, hw⟩ := h1; exact ⟨w, Finset.mem_inter.mpr
          ⟨Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mp hw).1), (Finset.mem_inter.mp hw).2⟩⟩
      · obtain ⟨w, hw⟩ := h2; exact ⟨w, Finset.mem_inter.mpr
          ⟨Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mp hw).1), (Finset.mem_inter.mp hw).2⟩⟩
      · obtain ⟨w, hw⟩ := h3; exact ⟨w, Finset.mem_inter.mpr
          ⟨Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mp hw).1), (Finset.mem_inter.mp hw).2⟩⟩
    · fin_cases j
      · obtain ⟨w, hw⟩ := h0; exact ⟨w, Finset.mem_inter.mpr
          ⟨Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mp hw).1), (Finset.mem_inter.mp hw).2⟩⟩
      · obtain ⟨w, hw⟩ := h1; exact ⟨w, Finset.mem_inter.mpr
          ⟨Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mp hw).1), (Finset.mem_inter.mp hw).2⟩⟩
      · obtain ⟨w, hw⟩ := h2; exact ⟨w, Finset.mem_inter.mpr
          ⟨Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mp hw).1), (Finset.mem_inter.mp hw).2⟩⟩
      · obtain ⟨w, hw⟩ := h3; exact ⟨w, Finset.mem_inter.mpr
          ⟨Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mp hw).1), (Finset.mem_inter.mp hw).2⟩⟩
    · fin_cases j
      · obtain ⟨w, hw⟩ := h0; exact ⟨w, Finset.mem_inter.mpr
          ⟨Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mp hw).1), (Finset.mem_inter.mp hw).2⟩⟩
      · obtain ⟨w, hw⟩ := h1; exact ⟨w, Finset.mem_inter.mpr
          ⟨Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mp hw).1), (Finset.mem_inter.mp hw).2⟩⟩
      · obtain ⟨w, hw⟩ := h2; exact ⟨w, Finset.mem_inter.mpr
          ⟨Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mp hw).1), (Finset.mem_inter.mp hw).2⟩⟩
      · obtain ⟨w, hw⟩ := h3; exact ⟨w, Finset.mem_inter.mpr
          ⟨Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mp hw).1), (Finset.mem_inter.mp hw).2⟩⟩
    · fin_cases j
      · obtain ⟨w, hw⟩ := h0; exact ⟨w, Finset.mem_inter.mpr
          ⟨Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mp hw).1), (Finset.mem_inter.mp hw).2⟩⟩
      · obtain ⟨w, hw⟩ := h1; exact ⟨w, Finset.mem_inter.mpr
          ⟨Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mp hw).1), (Finset.mem_inter.mp hw).2⟩⟩
      · obtain ⟨w, hw⟩ := h2; exact ⟨w, Finset.mem_inter.mpr
          ⟨Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mp hw).1), (Finset.mem_inter.mp hw).2⟩⟩
      · obtain ⟨w, hw⟩ := h3; exact ⟨w, Finset.mem_inter.mpr
          ⟨Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mp hw).1), (Finset.mem_inter.mp hw).2⟩⟩
    · fin_cases j
      · obtain ⟨w, hw⟩ := h0; exact ⟨w, Finset.mem_inter.mpr
          ⟨Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mp hw).1), (Finset.mem_inter.mp hw).2⟩⟩
      · obtain ⟨w, hw⟩ := h1; exact ⟨w, Finset.mem_inter.mpr
          ⟨Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mp hw).1), (Finset.mem_inter.mp hw).2⟩⟩
      · obtain ⟨w, hw⟩ := h2; exact ⟨w, Finset.mem_inter.mpr
          ⟨Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mp hw).1), (Finset.mem_inter.mp hw).2⟩⟩
      · obtain ⟨w, hw⟩ := h3; exact ⟨w, Finset.mem_inter.mpr
          ⟨Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mp hw).1), (Finset.mem_inter.mp hw).2⟩⟩
    · fin_cases j
      · obtain ⟨w, hw⟩ := h0; exact ⟨w, Finset.mem_inter.mpr
          ⟨Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mp hw).1), (Finset.mem_inter.mp hw).2⟩⟩
      · obtain ⟨w, hw⟩ := h1; exact ⟨w, Finset.mem_inter.mpr
          ⟨Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mp hw).1), (Finset.mem_inter.mp hw).2⟩⟩
      · obtain ⟨w, hw⟩ := h2; exact ⟨w, Finset.mem_inter.mpr
          ⟨Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mp hw).1), (Finset.mem_inter.mp hw).2⟩⟩
      · obtain ⟨w, hw⟩ := h3; exact ⟨w, Finset.mem_inter.mpr
          ⟨Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mp hw).1), (Finset.mem_inter.mp hw).2⟩⟩

private lemma ker_fourUniformRatMap_eq_bot {n m : ℕ} {P : Fin m → Fin 4 → Finset (Fin n)}
    (hpart : IsCompletePartitePartition Finset.univ P (complete 4 (Fin n))) :
    LinearMap.ker (fourUniformRatMap P) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro z hz
  rw [LinearMap.mem_ker] at hz
  have hstar : ∀ v : Fin n, ∑ e : VertexPair n with v ∈ e.val, z e = 0 := by
    intro v
    simpa [fourUniformRatMap] using congr_fun hz (Sum.inl v)
  have hb0 : ∀ i : Fin m, partPairSum (P i) 0 1 z + partPairSum (P i) 2 3 z = 0 := by
    intro i
    simpa [fourUniformRatMap] using congr_fun hz (Sum.inr (i, 0))
  have hb1 : ∀ i : Fin m, partPairSum (P i) 0 2 z + partPairSum (P i) 1 3 z = 0 := by
    intro i
    simpa [fourUniformRatMap] using congr_fun hz (Sum.inr (i, 1))
  have hb2 : ∀ i : Fin m, partPairSum (P i) 0 3 z + partPairSum (P i) 1 2 z = 0 := by
    intro i
    simpa [fourUniformRatMap] using congr_fun hz (Sum.inr (i, 2))
  have htot : ∑ e : VertexPair n, z e = 0 := by
    have h2 : (2 : ℚ) * ∑ e : VertexPair n, z e = 0 := by
      have hsum_v : ∑ v : Fin n, ∑ e : VertexPair n, (if v ∈ e.val then z e else 0) = 0 := by
        simp only [← Finset.sum_filter, hstar, Finset.sum_const_zero]
      rw [← hsum_v, Finset.sum_comm]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [← Finset.sum_filter]
      have hcnt : #{v : Fin n | v ∈ e.val} = 2 := by
        have hfilt : Finset.univ.filter (fun v : Fin n ↦ v ∈ e.val) = e.val := by
          ext v; simp
        rw [hfilt, e.property]
      rw [Finset.sum_const, hcnt, nsmul_eq_mul, Nat.cast_ofNat]
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hdisj_self :
      ∀ e₀ : VertexPair n, ∑ e : VertexPair n with Disjoint e.val e₀.val, z e = z e₀ := by
    intro e₀
    obtain ⟨u, v, huv, he₀⟩ := Finset.card_eq_two.mp e₀.property
    have hdisj_iff : ∀ e : VertexPair n, Disjoint e.val e₀.val ↔ u ∉ e.val ∧ v ∉ e.val := by
      intro e
      rw [he₀, Finset.disjoint_right]
      simp
    have h1 :
        (Finset.univ.filter fun e : VertexPair n ↦ Disjoint e.val e₀.val) ∪
          (Finset.univ.filter fun e : VertexPair n ↦ u ∈ e.val) =
          Finset.univ.filter fun e : VertexPair n ↦ u ∈ e.val ∨ v ∉ e.val := by
      ext e
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, hdisj_iff]
      by_cases hu : u ∈ e.val <;> by_cases hv : v ∈ e.val <;> simp [hu, hv]
    have hd1 :
        Disjoint (Finset.univ.filter fun e : VertexPair n ↦ Disjoint e.val e₀.val)
          (Finset.univ.filter fun e : VertexPair n ↦ u ∈ e.val) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdisj_iff] at he1 he2
      exact he1.1 he2
    have h2 :
        (Finset.univ.filter fun e : VertexPair n ↦ u ∈ e.val ∨ v ∉ e.val) ∪
          (Finset.univ.filter fun e : VertexPair n ↦ u ∉ e.val ∧ v ∈ e.val) = Finset.univ := by
      ext e
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hu : u ∈ e.val <;> by_cases hv : v ∈ e.val <;> simp [hu, hv]
    have hd2 :
        Disjoint (Finset.univ.filter fun e : VertexPair n ↦ u ∈ e.val ∨ v ∉ e.val)
          (Finset.univ.filter fun e : VertexPair n ↦ u ∉ e.val ∧ v ∈ e.val) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he1 he2
      rcases he1 with hu | hv
      · exact he2.1 hu
      · exact hv he2.2
    have h3 :
        (Finset.univ.filter fun e : VertexPair n ↦ u ∈ e.val ∧ v ∈ e.val) ∪
          (Finset.univ.filter fun e : VertexPair n ↦ u ∉ e.val ∧ v ∈ e.val) =
          Finset.univ.filter fun e : VertexPair n ↦ v ∈ e.val := by
      ext e
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hu : u ∈ e.val <;> by_cases hv : v ∈ e.val <;> simp [hu, hv]
    have hd3 :
        Disjoint (Finset.univ.filter fun e : VertexPair n ↦ u ∈ e.val ∧ v ∈ e.val)
          (Finset.univ.filter fun e : VertexPair n ↦ u ∉ e.val ∧ v ∈ e.val) := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he1 he2
      exact he2.1 he1.1
    have hs1 := Finset.sum_union hd1 (f := z)
    rw [h1] at hs1
    have hs2 := Finset.sum_union hd2 (f := z)
    rw [h2, hs1] at hs2
    have hs3 := Finset.sum_union hd3 (f := z)
    rw [h3] at hs3
    have hb_single :
        (∑ e : VertexPair n with u ∈ e.val ∧ v ∈ e.val, z e) = z e₀ := by
      have hset : (Finset.univ.filter fun e : VertexPair n ↦ u ∈ e.val ∧ v ∈ e.val) = {e₀} := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hu, hv⟩
          apply Subtype.ext
          have hsub : {u, v} ⊆ e.val := Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv)
          rw [he₀]
          exact (Finset.eq_of_subset_of_card_le hsub
              (by rw [Finset.card_pair huv, e.property])).symm
        · rintro rfl
          rw [he₀]
          simp
      rw [hset, Finset.sum_singleton]
    rw [htot, hstar u] at hs2
    rw [hstar v, hb_single] at hs3
    linarith
  have hnonpos :
      ∑ e₁ : VertexPair n, ∑ e₂ : VertexPair n with Disjoint e₁.val e₂.val, z e₁ * z e₂ ≤ 0 := by
    have hidentity :
        ∑ e₁ : VertexPair n, ∑ e₂ : VertexPair n with Disjoint e₁.val e₂.val, z e₁ * z e₂ =
          ∑ i : Fin m,
            2 * (partPairSum (P i) 0 1 z * partPairSum (P i) 2 3 z +
                 partPairSum (P i) 0 2 z * partPairSum (P i) 1 3 z +
                 partPairSum (P i) 0 3 z * partPairSum (P i) 1 2 z) := by
      have hexpand :
          ∀ (i : Fin m) (a b c d : Fin 4),
            Disjoint ({a, b} : Finset (Fin 4)) {c, d} →
            a ≠ b → c ≠ d →
            partPairSum (P i) a b z * partPairSum (P i) c d z =
              ∑ e₁ : VertexPair n, ∑ e₂ : VertexPair n with Disjoint e₁.val e₂.val,
                (if ((e₁.val ∩ P i a).Nonempty ∧ (e₁.val ∩ P i b).Nonempty) ∧
                    ((e₂.val ∩ P i c).Nonempty ∧ (e₂.val ∩ P i d).Nonempty)
                 then z e₁ * z e₂ else 0) := by
        intro i a b c d habcd hab hcd
        have hdisjPi := hpart.1 i (Finset.mem_univ i)
        simp only [partPairSum, Finset.sum_filter]
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
        refine Finset.sum_congr rfl fun e₂ _ ↦ ?_
        by_cases h1 : (e₁.val ∩ P i a).Nonempty ∧ (e₁.val ∩ P i b).Nonempty
        · by_cases h2 : (e₂.val ∩ P i c).Nonempty ∧ (e₂.val ∩ P i d).Nonempty
          · have hdisj_e : Disjoint e₁.val e₂.val := by
              obtain ⟨u₁, v₁, _, he₁_eq, hu₁, hv₁⟩ :=
                (pair_hits_two_parts_iff hdisjPi hab).mp h1
              obtain ⟨u₂, v₂, _, he₂_eq, hu₂, hv₂⟩ :=
                (pair_hits_two_parts_iff hdisjPi hcd).mp h2
              rw [he₁_eq, he₂_eq, Finset.disjoint_left]
              intro x hx1 hx2
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
              have hdisj4 := Finset.disjoint_left.mp habcd
              have hac : a ≠ c := fun h ↦ hdisj4 (a := a) (by simp) (by simp [h])
              have had : a ≠ d := fun h ↦ hdisj4 (a := a) (by simp) (by simp [h])
              have hbc : b ≠ c := fun h ↦ hdisj4 (a := b) (by simp) (by simp [h])
              have hbd : b ≠ d := fun h ↦ hdisj4 (a := b) (by simp) (by simp [h])
              rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
              · exact Finset.disjoint_left.mp (hdisjPi hac) hu₁ (by rwa [h])
              · exact Finset.disjoint_left.mp (hdisjPi had) hu₁ (by rwa [h])
              · exact Finset.disjoint_left.mp (hdisjPi hbc) hv₁ (by rwa [h])
              · exact Finset.disjoint_left.mp (hdisjPi hbd) hv₁ (by rwa [h])
            simp [h1, h2, hdisj_e]
          · simp [h1, h2]
        · simp [h1]
      have h01 : Disjoint ({0, 1} : Finset (Fin 4)) {2, 3} := by decide
      have h23 : Disjoint ({2, 3} : Finset (Fin 4)) {0, 1} := by decide
      have h02 : Disjoint ({0, 2} : Finset (Fin 4)) {1, 3} := by decide
      have h13 : Disjoint ({1, 3} : Finset (Fin 4)) {0, 2} := by decide
      have h03 : Disjoint ({0, 3} : Finset (Fin 4)) {1, 2} := by decide
      have h12 : Disjoint ({1, 2} : Finset (Fin 4)) {0, 3} := by decide
      have hdouble :
          ∀ i : Fin m,
            2 * (partPairSum (P i) 0 1 z * partPairSum (P i) 2 3 z +
                 partPairSum (P i) 0 2 z * partPairSum (P i) 1 3 z +
                 partPairSum (P i) 0 3 z * partPairSum (P i) 1 2 z) =
              partPairSum (P i) 0 1 z * partPairSum (P i) 2 3 z +
              partPairSum (P i) 2 3 z * partPairSum (P i) 0 1 z +
              partPairSum (P i) 0 2 z * partPairSum (P i) 1 3 z +
              partPairSum (P i) 1 3 z * partPairSum (P i) 0 2 z +
              partPairSum (P i) 0 3 z * partPairSum (P i) 1 2 z +
              partPairSum (P i) 1 2 z * partPairSum (P i) 0 3 z := fun i ↦ by ring
      simp_rw [hdouble,
        hexpand _ 0 1 2 3 h01 (by decide) (by decide),
        hexpand _ 2 3 0 1 h23 (by decide) (by decide),
        hexpand _ 0 2 1 3 h02 (by decide) (by decide),
        hexpand _ 1 3 0 2 h13 (by decide) (by decide),
        hexpand _ 0 3 1 2 h03 (by decide) (by decide),
        hexpand _ 1 2 0 3 h12 (by decide) (by decide),
        ← Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e₂ he₂ ↦ ?_
      have hdisj : Disjoint e₁.val e₂.val := (Finset.mem_filter.mp he₂).2
      have hcard4 : (e₁.val ∪ e₂.val) ∈ (complete 4 (Fin n)).edges :=
        mem_edges_complete.mpr (disjoint_pair_union_card_four hdisj)
      have hcov1 := hpart.2 (e₁.val ∪ e₂.val)
      simp only [hcard4, ↓reduceIte] at hcov1
      conv_lhs =>
        rw [← one_mul (z e₁ * z e₂), ← Nat.cast_one (R := ℚ), ← hcov1,
          ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hdisjPi := hpart.1 i (Finset.mem_univ i)
      have hsplit := split_four_tuple_iff hdisjPi hdisj
      by_cases hmem : (e₁.val ∪ e₂.val) ∈ (completePartiteOfParts (P i)).edges
      · simp only [hmem, ↓reduceIte]
        have hor := hsplit.mp hmem
        have h_no_third :
            ∀ (e : VertexPair n) (a b c : Fin 4),
              a ≠ b → c ≠ a → c ≠ b →
              (↑e ∩ P i a).Nonempty → (↑e ∩ P i b).Nonempty → ¬(↑e ∩ P i c).Nonempty := by
          intro e a b c hab hca hcb ha hb hc
          obtain ⟨xa, hxa⟩ := ha
          obtain ⟨xb, hxb⟩ := hb
          obtain ⟨xc, hxc⟩ := hc
          rcases Finset.mem_inter.mp hxa with ⟨hxae, hxap⟩
          rcases Finset.mem_inter.mp hxb with ⟨hxbe, hxbp⟩
          rcases Finset.mem_inter.mp hxc with ⟨hxce, hxcp⟩
          have hdab : xa ≠ xb := fun h ↦ Finset.disjoint_left.mp (hdisjPi hab) hxap (h ▸ hxbp)
          have hdca : xc ≠ xa := fun h ↦ Finset.disjoint_left.mp (hdisjPi hca) hxcp (h ▸ hxap)
          have hdcb : xc ≠ xb := fun h ↦ Finset.disjoint_left.mp (hdisjPi hcb) hxcp (h ▸ hxbp)
          have hsub : {xc, xa, xb} ⊆ (↑e : Finset (Fin n)) := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          have hle := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem (by simp [hdca, hdcb]),
            Finset.card_pair hdab, e.property] at hle
          omega
        rcases hor with ⟨h01', h23'⟩ | ⟨h23', h01'⟩ | ⟨h02', h13'⟩ |
          ⟨h13', h02'⟩ | ⟨h03', h12'⟩ | ⟨h12', h03'⟩
        · have hn2 := h_no_third e₁ 0 1 2 (by decide) (by decide) (by decide) h01'.1 h01'.2
          have hn3 := h_no_third e₁ 0 1 3 (by decide) (by decide) (by decide) h01'.1 h01'.2
          simp [h01', h23', hn2, hn3]
        · have hn0 := h_no_third e₁ 2 3 0 (by decide) (by decide) (by decide) h23'.1 h23'.2
          have hn1 := h_no_third e₁ 2 3 1 (by decide) (by decide) (by decide) h23'.1 h23'.2
          simp [h01', h23', hn0, hn1]
        · have hn1 := h_no_third e₁ 0 2 1 (by decide) (by decide) (by decide) h02'.1 h02'.2
          have hn3 := h_no_third e₁ 0 2 3 (by decide) (by decide) (by decide) h02'.1 h02'.2
          simp [h02', h13', hn1, hn3]
        · have hn0 := h_no_third e₁ 1 3 0 (by decide) (by decide) (by decide) h13'.1 h13'.2
          have hn2 := h_no_third e₁ 1 3 2 (by decide) (by decide) (by decide) h13'.1 h13'.2
          simp [h13', h02', hn0, hn2]
        · have hn1 := h_no_third e₁ 0 3 1 (by decide) (by decide) (by decide) h03'.1 h03'.2
          have hn2 := h_no_third e₁ 0 3 2 (by decide) (by decide) (by decide) h03'.1 h03'.2
          simp [h03', h12', hn1, hn2]
        · have hn0 := h_no_third e₁ 1 2 0 (by decide) (by decide) (by decide) h12'.1 h12'.2
          have hn3 := h_no_third e₁ 1 2 3 (by decide) (by decide) (by decide) h12'.1 h12'.2
          simp [h12', h03', hn0, hn3]
      · simp only [hmem, ↓reduceIte]
        have hnot := mt hsplit.mpr hmem
        have hn1 : ¬(((↑e₁ ∩ P i 0).Nonempty ∧ (↑e₁ ∩ P i 1).Nonempty) ∧
            (↑e₂ ∩ P i 2).Nonempty ∧ (↑e₂ ∩ P i 3).Nonempty) := fun h ↦ hnot (Or.inl h)
        have hn2 : ¬(((↑e₁ ∩ P i 2).Nonempty ∧ (↑e₁ ∩ P i 3).Nonempty) ∧
            (↑e₂ ∩ P i 0).Nonempty ∧ (↑e₂ ∩ P i 1).Nonempty) := fun h ↦ hnot (Or.inr (Or.inl h))
        have hn3 : ¬(((↑e₁ ∩ P i 0).Nonempty ∧ (↑e₁ ∩ P i 2).Nonempty) ∧
            (↑e₂ ∩ P i 1).Nonempty ∧ (↑e₂ ∩ P i 3).Nonempty) :=
          fun h ↦ hnot (Or.inr (Or.inr (Or.inl h)))
        have hn4 : ¬(((↑e₁ ∩ P i 1).Nonempty ∧ (↑e₁ ∩ P i 3).Nonempty) ∧
            (↑e₂ ∩ P i 0).Nonempty ∧ (↑e₂ ∩ P i 2).Nonempty) :=
          fun h ↦ hnot (Or.inr (Or.inr (Or.inr (Or.inl h))))
        have hn5 : ¬(((↑e₁ ∩ P i 0).Nonempty ∧ (↑e₁ ∩ P i 3).Nonempty) ∧
            (↑e₂ ∩ P i 1).Nonempty ∧ (↑e₂ ∩ P i 2).Nonempty) :=
          fun h ↦ hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        have hn6 : ¬(((↑e₁ ∩ P i 1).Nonempty ∧ (↑e₁ ∩ P i 2).Nonempty) ∧
            (↑e₂ ∩ P i 0).Nonempty ∧ (↑e₂ ∩ P i 3).Nonempty) :=
          fun h ↦ hnot (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hn2),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hn3),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hn4),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hn5),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hn6)]
        ring
    rw [hidentity]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    have h0 : partPairSum (P i) 2 3 z = -partPairSum (P i) 0 1 z :=
      eq_neg_of_add_eq_zero_right (hb0 i)
    have h1 : partPairSum (P i) 1 3 z = -partPairSum (P i) 0 2 z :=
      eq_neg_of_add_eq_zero_right (hb1 i)
    have h2 : partPairSum (P i) 1 2 z = -partPairSum (P i) 0 3 z :=
      eq_neg_of_add_eq_zero_right (hb2 i)
    rw [h0, h1, h2]
    nlinarith [sq_nonneg (partPairSum (P i) 0 1 z), sq_nonneg (partPairSum (P i) 0 2 z),
      sq_nonneg (partPairSum (P i) 0 3 z)]
  have hsq : ∑ e₀ : VertexPair n, z e₀ ^ 2 ≤ 0 := by
    have heq : ∑ e₀ : VertexPair n, z e₀ ^ 2 =
        ∑ e₁ : VertexPair n, ∑ e₂ : VertexPair n with Disjoint e₁.val e₂.val, z e₁ * z e₂ := by
      refine Finset.sum_congr rfl fun e₀ _ ↦ ?_
      have hcomm :
          ∑ e₂ : VertexPair n with Disjoint e₀.val e₂.val, z e₂ =
            ∑ e : VertexPair n with Disjoint e.val e₀.val, z e := by
        congr 1
        ext e
        simp [disjoint_comm]
      rw [← Finset.mul_sum, hcomm, hdisj_self e₀, sq]
    rwa [heq]
  have hsq0 : ∑ e₀ : VertexPair n, z e₀ ^ 2 = 0 :=
    le_antisymm hsq (Finset.sum_nonneg fun e₀ _ ↦ sq_nonneg (z e₀))
  have hall0 := (Finset.sum_eq_zero_iff_of_nonneg (fun e₀ _ ↦ sq_nonneg (z e₀))).mp hsq0
  ext e₀
  exact sq_eq_zero_iff.mp (hall0 e₀ (Finset.mem_univ e₀))

/-- **Alon's 4-uniform partition lower bound (1986)**: for every `n : ℕ`,
`n * (n - 3) ≤ 6 * f_4(n)`, equivalently `f_4(n) ≥ (1 / 3) * (n.choose 2 - n)`. -/
theorem alon_fourUniform_partitionNumber_lower (n : ℕ) :
    n * (n - 3) ≤ 6 * completePartitePartitionNumber 4 n := by
  set m := completePartitePartitionNumber 4 n
  obtain ⟨P, hpart⟩ :
      ∃ P : Fin m → Fin 4 → Finset (Fin n),
        IsCompletePartitePartition Finset.univ P (complete 4 (Fin n)) :=
    exists_isCompletePartitePartition_completePartitePartitionNumber 4 n
  let Ψ := fourUniformRatMap P
  have hrk := LinearMap.finrank_range_add_finrank_ker Ψ
  have hcard_pair : Fintype.card (VertexPair n) = n.choose 2 := by
    rw [Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun e : Finset (Fin n) ↦ e.card = 2) =
        Finset.univ.powersetCard 2 := by
      ext e; simp
    rw [hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hdom : Module.finrank ℚ (VertexPair n → ℚ) = n.choose 2 := by
    rw [Module.finrank_pi, hcard_pair]
  have hcod : Module.finrank ℚ ((Fin n ⊕ (Fin m × Fin 3)) → ℚ) = n + 3 * m := by
    simp [Nat.mul_comm]
  have hrange : Module.finrank ℚ (LinearMap.range Ψ) ≤ n + 3 * m :=
    hcod ▸ Submodule.finrank_le (LinearMap.range Ψ)
  have hker : Module.finrank ℚ (LinearMap.ker Ψ) = 0 := by
    dsimp only [Ψ]
    rw [ker_fourUniformRatMap_eq_bot hpart, finrank_bot]
  have hchoose : n.choose 2 ≤ n + 3 * m := by omega
  have htwo_choose : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  rcases lt_or_ge n 3 with hn3 | hn3
  · have hsub0 : n - 3 = 0 := by omega
    rw [hsub0, mul_zero]
    exact Nat.zero_le _
  · have hprod : n * (n - 3) + 2 * n = n * (n - 1) := by
      zify [hn3, (show 1 ≤ n by omega)]
      ring
    omega

end HypergraphLowerBounds

end TauCeti.UniformHypergraph
