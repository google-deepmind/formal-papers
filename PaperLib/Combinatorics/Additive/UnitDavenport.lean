module

public import PaperLib.Combinatorics.Additive.PrimePowerWeights
public import PaperLib.Combinatorics.Additive.WeightedEquiv
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.List.FinRange
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Unit-Power Davenport Constants, Superadditivity, and Luca's Theorem

This module establishes the general lower bound and multiplicative superadditivity of the weighted
Davenport constant `D_A(n)` over `ZMod n` together with Luca's exact formula
`D_{U(n)}(n) = Ω(n) + 1`.

## Main declarations

- **General bounds and superadditivity**: `ZMod.weightedDavenport_int_eq`,
  `ZMod.weightedDavenport_ge_two`, `ZMod.weightedDavenport_mul_ge`.
- **Luca's theorem (`D_{U(n)}(n) = Ω(n) + 1`)**: `ZMod.weightedDavenport_unitPowSet_one`.
- **Concrete witness**: `ZMod.twelve_unitPowSet_one_witness`.

## References

* Santanu Mondal, Krishnendu Paul, Shameek Paul, *Zero-sum constants related to the Jacobi
  symbol*, arXiv:2111.14477 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators ArithmeticFunction.Omega

namespace ZMod

/-! ### 1. General Weighted Davenport Bounds, Integral Bridge, and Superadditivity -/

private lemma exists_sublist_of_sublist_map {α β : Type*} (f : α → β) :
    ∀ {S : List α} {T' : List β}, List.Sublist T' (S.map f) → ∃ T, List.Sublist T S ∧ T.map f = T'
  | [], _, h => by obtain rfl := List.sublist_nil.mp h; exact ⟨[], List.Sublist.refl [], rfl⟩
  | _ :: _, [], _ => ⟨[], List.nil_sublist _, rfl⟩
  | a :: S, _ :: _, h => by
    rw [List.map_cons] at h
    cases h with
    | cons _ h_drop =>
      rcases exists_sublist_of_sublist_map f h_drop with ⟨T, hTS, hmap⟩
      exact ⟨T, List.Sublist.cons a hTS, hmap⟩
    | cons_cons _ h_keep =>
      rcases exists_sublist_of_sublist_map f h_keep with ⟨T, hTS, hmap⟩
      exact ⟨a :: T, List.Sublist.cons_cons a hTS, by simp [hmap]⟩

private lemma isWeightedZeroSum_castHom_of_mul {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    {A : Set (ZMod (m₁ * m₂))} {A₁ : Set (ZMod m₁)}
    (hf₁ : castHom (dvd_mul_right m₁ m₂) (ZMod m₁) '' A ⊆ A₁)
    {U : List (ZMod (m₁ * m₂))}
    (hU : (U.map fun x ↦ (m₂ : ZMod (m₁ * m₂)) * x).IsWeightedZeroSum A) :
    (U.map (castHom (dvd_mul_right m₁ m₂) (ZMod m₁))).IsWeightedZeroSum A₁ := by
  have : NeZero (m₁ * m₂) := NeZero.mul
  rcases hU with ⟨a, ha, hzero⟩
  have hlen : (U.map fun x ↦ (m₂ : ZMod (m₁ * m₂)) * x).length = U.length := List.length_map _
  have hlen1 : (U.map (castHom (dvd_mul_right m₁ m₂) (ZMod m₁))).length = U.length :=
    List.length_map _
  refine ⟨fun i ↦ castHom (dvd_mul_right m₁ m₂) (ZMod m₁) (a (i.cast (hlen1.trans hlen.symm))),
    fun i ↦ hf₁ ⟨_, ha _, rfl⟩, ?_⟩
  have hsum_cast :
      ((m₂ * ∑ i : Fin U.length,
          (a (i.cast hlen.symm)).val * U[i].val : ℕ) : ZMod (m₁ * m₂)) = 0 := by
    calc
      ((m₂ * ∑ i : Fin U.length,
          (a (i.cast hlen.symm)).val * U[i].val : ℕ) : ZMod (m₁ * m₂))
          = ∑ i : Fin U.length,
              a (i.cast hlen.symm) * ((m₂ : ZMod (m₁ * m₂)) * U[i]) := by
            push_cast
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [ZMod.natCast_zmod_val]
            ring
      _ = ∑ i : Fin (U.map fun x ↦ (m₂ : ZMod (m₁ * m₂)) * x).length,
            a i * (U.map fun x ↦ (m₂ : ZMod (m₁ * m₂)) * x)[i] :=
          Fintype.sum_equiv (finCongr hlen.symm) _ _ fun i ↦ by simp [List.getElem_map]
      _ = 0 := by simpa [smul_eq_mul] using hzero
  have hdvd_mul : m₁ * m₂ ∣ m₂ * ∑ i : Fin U.length, (a (i.cast hlen.symm)).val * U[i].val :=
    (ZMod.natCast_eq_zero_iff _ (m₁ * m₂)).mp hsum_cast
  have hm2_pos : 0 < m₂ := Nat.pos_of_ne_zero (NeZero.ne m₂)
  have hdvd : m₁ ∣ ∑ i : Fin U.length, (a (i.cast hlen.symm)).val * U[i].val :=
    (Nat.mul_dvd_mul_iff_left hm2_pos).mp (dvd_trans (dvd_of_eq (mul_comm m₂ m₁)) hdvd_mul)
  have hzero1 :
      ((∑ i : Fin U.length, (a (i.cast hlen.symm)).val * U[i].val : ℕ) : ZMod m₁) = 0 :=
    (ZMod.natCast_eq_zero_iff _ m₁).mpr hdvd
  have hcast_mul : ∀ x y : ZMod (m₁ * m₂),
      castHom (dvd_mul_right m₁ m₂) (ZMod m₁) x *
        castHom (dvd_mul_right m₁ m₂) (ZMod m₁) y = ((x.val * y.val : ℕ) : ZMod m₁) := by
    intro x y
    conv_lhs => rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y]
    rw [ZMod.castHom_apply, ZMod.castHom_apply, ZMod.cast_natCast (dvd_mul_right m₁ m₂),
      ZMod.cast_natCast (dvd_mul_right m₁ m₂), Nat.cast_mul]
  refine (Fintype.sum_equiv (finCongr hlen1) _
    (fun i : Fin U.length ↦
      castHom (dvd_mul_right m₁ m₂) (ZMod m₁) (a (i.cast hlen.symm)) •
        castHom (dvd_mul_right m₁ m₂) (ZMod m₁) U[i]) fun i ↦ by simp).trans ?_
  calc
    ∑ i : Fin U.length,
        castHom (dvd_mul_right m₁ m₂) (ZMod m₁) (a (i.cast hlen.symm)) •
          castHom (dvd_mul_right m₁ m₂) (ZMod m₁) U[i]
        = ((∑ i : Fin U.length, (a (i.cast hlen.symm)).val * U[i].val : ℕ) : ZMod m₁) := by
          push_cast
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_eq_mul, hcast_mul, Nat.cast_mul]
    _ = 0 := hzero1

/-- Over `ZMod n`, `ℤ`-weighted Davenport constant on `A : Set ℤ` equals the `ZMod n`-weighted
Davenport constant on the reduced image `Int.castRingHom (ZMod n) '' A`. -/
theorem weightedDavenport_int_eq (n : ℕ) (A : Set ℤ) :
    Module.weightedDavenport ℤ (ZMod n) A =
      Module.weightedDavenport (ZMod n) (ZMod n) (Int.castRingHom (ZMod n) '' A) := by
  have his : ∀ S : List (ZMod n),
      S.IsWeightedZeroSum A ↔ S.IsWeightedZeroSum (Int.castRingHom (ZMod n) '' A) := by
    intro S
    constructor
    · rintro ⟨a, ha, hsum⟩
      refine ⟨fun i ↦ Int.castRingHom (ZMod n) (a i), fun i ↦ ⟨a i, ha i, rfl⟩, ?_⟩
      simpa [zsmul_eq_mul, smul_eq_mul] using hsum
    · rintro ⟨b, hb, hsum⟩
      classical
      choose a ha hab using fun i ↦ hb i
      refine ⟨a, ha, ?_⟩
      rw [← hsum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [zsmul_eq_mul, smul_eq_mul, ← hab i]
      rfl
  have hhas : ∀ S : List (ZMod n),
      S.HasWeightedZeroSumSubseq A ↔
        S.HasWeightedZeroSumSubseq (Int.castRingHom (ZMod n) '' A) := by
    intro S
    simp only [List.hasWeightedZeroSumSubseq_iff, his]
  simp only [Module.weightedDavenport_def, hhas]

/-- For a nonzero modulus `n` (`ZMod n`) and a nonempty weight set `A` with `0 ∉ A`, we have
`2 ≤ D_A(n)`. -/
theorem weightedDavenport_ge_two {n : ℕ} [NeZero n]
    {A : Set (ZMod n)} (hA : A.Nonempty) (h0 : (0 : ZMod n) ∉ A) :
    2 ≤ Module.weightedDavenport (ZMod n) (ZMod n) A := by
  suffices 1 < Module.weightedDavenport (ZMod n) (ZMod n) A by omega
  rw [Module.lt_weightedDavenport_iff hA]
  refine ⟨[1], rfl, ?_⟩
  rw [List.hasWeightedZeroSumSubseq_singleton]
  rintro ⟨a, ha, hsum⟩
  rw [smul_eq_mul, mul_one] at hsum
  exact h0 (hsum ▸ ha)

/-- **Multiplicative superadditivity for `D_A(n)`**: if `n = m₁ * m₂` with `m₁, m₂ ≠ 0`, `A` is a
nonempty weight set in `ZMod (m₁ * m₂)` whose projections into `ZMod m₁` and `ZMod m₂` lie in
`A₁` and `A₂`, then `D_{A₁}(m₁) + D_{A₂}(m₂) - 1 ≤ D_A(m₁ * m₂)`. -/
theorem weightedDavenport_mul_ge {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    {A : Set (ZMod (m₁ * m₂))} (hA : A.Nonempty)
    {A₁ : Set (ZMod m₁)} {A₂ : Set (ZMod m₂)}
    (hf₁ : castHom (dvd_mul_right m₁ m₂) (ZMod m₁) '' A ⊆ A₁)
    (hf₂ : castHom (dvd_mul_left m₂ m₁) (ZMod m₂) '' A ⊆ A₂) :
    Module.weightedDavenport (ZMod m₁) (ZMod m₁) A₁ +
        Module.weightedDavenport (ZMod m₂) (ZMod m₂) A₂ - 1 ≤
      Module.weightedDavenport (ZMod (m₁ * m₂)) (ZMod (m₁ * m₂)) A := by
  classical
  have : NeZero (m₁ * m₂) := NeZero.mul
  have hA₁ : A₁.Nonempty := (hA.image _).mono hf₁
  have hA₂ : A₂.Nonempty := (hA.image _).mono hf₂
  set k := Module.weightedDavenport (ZMod m₁) (ZMod m₁) A₁
  set l := Module.weightedDavenport (ZMod m₂) (ZMod m₂) A₂
  have hk_pos : 0 < k := Module.weightedDavenport_pos (ZMod m₁) (ZMod m₁) hA₁
  have hl_pos : 0 < l := Module.weightedDavenport_pos (ZMod m₂) (ZMod m₂) hA₂
  obtain ⟨S₁', hS₁'_len, hno₁⟩ :=
    Module.exists_not_hasWeightedZeroSumSubseq_sub_one (ZMod m₁) (ZMod m₁) hA₁
  obtain ⟨S₂', hS₂'_len, hno₂⟩ :=
    Module.exists_not_hasWeightedZeroSumSubseq_sub_one (ZMod m₂) (ZMod m₂) hA₂
  have hsurj₁ : Function.Surjective (castHom (dvd_mul_right m₁ m₂) (ZMod m₁)) :=
    castHom_surjective (dvd_mul_right m₁ m₂)
  have hsurj₂ : Function.Surjective (castHom (dvd_mul_left m₂ m₁) (ZMod m₂)) :=
    castHom_surjective (dvd_mul_left m₂ m₁)
  let W₁ : List (ZMod (m₁ * m₂)) := S₁'.map fun x ↦ (hsurj₁ x).choose
  let S₁ : List (ZMod (m₁ * m₂)) := W₁.map fun x ↦ (m₂ : ZMod (m₁ * m₂)) * x
  let S₂ : List (ZMod (m₁ * m₂)) := S₂'.map fun y ↦ (hsurj₂ y).choose
  have hW₁_map : W₁.map (castHom (dvd_mul_right m₁ m₂) (ZMod m₁)) = S₁' := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id S₁']
    exact List.map_congr_left fun x _ ↦ (hsurj₁ x).choose_spec
  have hS₂_map : S₂.map (castHom (dvd_mul_left m₂ m₁) (ZMod m₂)) = S₂' := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id S₂']
    exact List.map_congr_left fun y _ ↦ (hsurj₂ y).choose_spec
  have hS_len : (S₁ ++ S₂).length = k + l - 2 := by
    simp only [List.length_append, List.length_map, S₁, W₁, S₂, hS₁'_len, hS₂'_len]
    omega
  suffices hnot : ¬ (S₁ ++ S₂).HasWeightedZeroSumSubseq A by
    have hlt := (Module.lt_weightedDavenport_iff (R := ZMod (m₁ * m₂))
      (M := ZMod (m₁ * m₂)) hA).mpr ⟨S₁ ++ S₂, hS_len, hnot⟩
    omega
  rintro ⟨T, hTne, hTsub, hTwzs⟩
  obtain ⟨T₁, T₂, hTeq, hT₁sub, hT₂sub⟩ := List.sublist_append_iff.mp hTsub
  rw [hTeq] at hTne hTwzs
  by_cases hT₂ne : T₂ = []
  · rw [hT₂ne, List.append_nil] at hTne hTwzs
    obtain ⟨U, hUsub, hUmap⟩ := exists_sublist_of_sublist_map
      (fun x : ZMod (m₁ * m₂) ↦ (m₂ : ZMod (m₁ * m₂)) * x) hT₁sub
    have hUne : U ≠ [] := fun h ↦ hTne (by rw [← hUmap, h, List.map_nil])
    have hUwzs := isWeightedZeroSum_castHom_of_mul hf₁ (hUmap.symm ▸ hTwzs)
    exact hno₁ ⟨U.map (castHom (dvd_mul_right m₁ m₂) (ZMod m₁)), by simpa using hUne,
      hW₁_map ▸ hUsub.map _, hUwzs⟩
  · let φ₂ := castHom (dvd_mul_left m₂ m₁) (ZMod m₂)
    have hmap_wzs : ((T₁ ++ T₂).map φ₂).IsWeightedZeroSum A₂ :=
      hTwzs.map_ringHom φ₂ hf₂
    have hT₁zero : T₁.map φ₂ = List.replicate T₁.length (0 : ZMod m₂) := by
      refine List.eq_replicate_iff.mpr ⟨List.length_map _, fun y hy ↦ ?_⟩
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      rcases List.mem_map.mp (hT₁sub.subset hx) with ⟨w, _, rfl⟩
      simp [φ₂]
    rcases hmap_wzs with ⟨b, hb, hsum⟩
    have hlen2 : (T₂.map φ₂).length = T₂.length := List.length_map _
    refine hno₂ ⟨T₂.map φ₂, by simpa using hT₂ne, hS₂_map ▸ hT₂sub.map _, ?_⟩
    refine ⟨fun j ↦ b (Fin.natAdd T₁.length j |>.cast (by simp)), fun j ↦ hb _, ?_⟩
    have hsum' : ∑ i : Fin (T₁.length + T₂.length),
        b (i.cast (by simp)) • (T₁.map φ₂ ++ T₂.map φ₂)[i.val] = 0 := by
      refine (Fintype.sum_equiv (finCongr (by simp)) _ _ fun i ↦ ?_).trans hsum
      simp [List.map_append]
    rw [Fin.sum_univ_add] at hsum'
    have hzero1 : ∑ i : Fin T₁.length,
        b ((Fin.castAdd T₂.length i).cast (by simp)) •
          (T₁.map φ₂ ++ T₂.map φ₂)[(Fin.castAdd T₂.length i).val] = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hidx : (T₁.map φ₂ ++ T₂.map φ₂)[i.val]'(by simp; omega) =
          (T₁.map φ₂)[i.val]'(by simp) := List.getElem_append_left (by simp)
      have hmem0 : (T₁.map φ₂)[i.val]'(by simp) = 0 := by
        simp only [List.getElem_map]
        rcases List.mem_map.mp (hT₁sub.subset (List.getElem_mem i.isLt)) with ⟨w, _, hw⟩
        rw [← hw]
        simp [φ₂]
      simp [hidx, hmem0]
    rw [hzero1, zero_add] at hsum'
    refine (Fintype.sum_equiv (finCongr hlen2) _ _ fun j ↦ ?_).trans hsum'
    have hidx2 : (T₁.map φ₂ ++ T₂.map φ₂)[T₁.length + (finCongr hlen2 j).val]'(by simp; omega) =
        (T₂.map φ₂)[j.val]'(j.isLt) := by
      have hlen1 : (T₁.map φ₂).length ≤ T₁.length + (finCongr hlen2 j).val := by simp
      rw [List.getElem_append_right hlen1]
      congr 1
      simp
    have hb_eq : b (Fin.cast (by simp) (Fin.natAdd T₁.length j)) =
        b (Fin.cast (by simp) (Fin.natAdd T₁.length (finCongr hlen2 j))) := by
      congr 1
    dsimp only
    rw [hb_eq, Fin.getElem_fin, ← hidx2]
    simp

/-! ### 2. Luca's Theorem `D_{U(n)}(n) = Ω(n) + 1` -/

private lemma zmod2_eq_one_iff_isUnit (y : ZMod 2) : y = 1 ↔ IsUnit y := by
  have h01 : ∀ w : ZMod 2, w = 0 ∨ w = 1 := by decide
  rcases h01 y with rfl | rfl
  · exact ⟨fun h ↦ absurd h zero_ne_one, fun h ↦ absurd h not_isUnit_zero⟩
  · exact ⟨fun _ ↦ isUnit_one, fun _ ↦ rfl⟩

private lemma zmod2_ne_one_eq_zero {y : ZMod 2} (h : y ≠ 1) : y = 0 := by
  fin_cases y
  · rfl
  · exact absurd rfl h

private lemma zmod2_neg_one_ne_zero : (-1 : ZMod 2) ≠ 0 := by decide

private def prefixPrimeProdList (n : ℕ) : ℕ → List ℕ → List (ZMod n)
  | _, [] => []
  | c, p :: ps => (c : ZMod n) :: prefixPrimeProdList n (c * p) ps

private lemma prefixPrimeProdList_length (n : ℕ) (c : ℕ) (ps : List ℕ) :
    (prefixPrimeProdList n c ps).length = ps.length := by
  induction ps generalizing c with
  | nil => rfl
  | cons p ps ih => simp [prefixPrimeProdList, ih]

private lemma mem_prefixPrimeProdList_dvd {n : ℕ} :
    ∀ {c : ℕ} {ps : List ℕ} {y : ZMod n},
      y ∈ prefixPrimeProdList n c ps → ∃ k : ℕ, y = ((c * k : ℕ) : ZMod n)
  | c, [], y, hy => by simp [prefixPrimeProdList] at hy
  | c, p :: ps, y, hy => by
    simp only [prefixPrimeProdList, List.mem_cons] at hy
    rcases hy with rfl | hy'
    · exact ⟨1, by simp⟩
    · rcases mem_prefixPrimeProdList_dvd hy' with ⟨k, rfl⟩
      exact ⟨p * k, by simp [mul_assoc]⟩

private lemma not_hasWeightedZeroSumSubseq_prefixPrimeProdList {n : ℕ} (hn : n ≠ 0) :
    ∀ {c : ℕ} {ps : List ℕ} {T : List (ZMod n)},
      0 < c → c * ps.prod ∣ n → (∀ p ∈ ps, p.Prime) →
      T ≠ [] → List.Sublist T (prefixPrimeProdList n c ps) → ¬ T.IsWeightedZeroSum (unitPowSet n 1)
  | _, [], T, _, _, _, hTne, hTsub, _ => by
    obtain rfl := List.sublist_nil.mp hTsub
    exact hTne rfl
  | c, p :: ps, T, hc, hdvd, hprime, hTne, hTsub, hTwzs => by
    have : NeZero n := ⟨hn⟩
    have hp : p.Prime := hprime p List.mem_cons_self
    have hprime' : ∀ q ∈ ps, q.Prime := fun q hq ↦ hprime q (List.mem_cons_of_mem _ hq)
    have hcp : 0 < c * p := Nat.mul_pos hc hp.pos
    have hdvd' : (c * p) * ps.prod ∣ n := by simpa [List.prod_cons, mul_assoc] using hdvd
    cases hTsub with
    | cons _ hsub' =>
      exact not_hasWeightedZeroSumSubseq_prefixPrimeProdList hn hcp hdvd' hprime' hTne hsub' hTwzs
    | cons_cons _ hsub' =>
      rename_i T'
      rcases hTwzs with ⟨a, ha, hzero⟩
      have hT'mul : ∀ x ∈ T', ∃ k : ℕ, x = ((c * p * k : ℕ) : ZMod n) := fun x hx ↦
        mem_prefixPrimeProdList_dvd (hsub'.subset hx)
      have hexK : ∀ i : Fin T'.length, ∃ k : ℕ, T'[i] = ((c * p * k : ℕ) : ZMod n) := fun i ↦
        hT'mul T'[i] (List.getElem_mem _)
      classical
      choose k hk using hexK
      let K : ℕ := ∑ i : Fin T'.length, (a i.succ).val * k i
      have htail : ∑ i : Fin T'.length, a i.succ • T'[i] = ((c * p * K : ℕ) : ZMod n) := by
        dsimp only [K]
        push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_eq_mul, hk i, ZMod.natCast_zmod_val, Nat.cast_mul, Nat.cast_mul]
        ring
      have hhead : ((a 0).val * c + c * p * K : ℕ) ≡ 0 [MOD n] := by
        have hsum0 : (a 0 • (c : ZMod n)) + ∑ i : Fin T'.length, a i.succ • T'[i] = 0 := by
          simpa [Fin.sum_univ_succ] using hzero
        rw [htail, smul_eq_mul, ← ZMod.natCast_zmod_val (a 0), ← Nat.cast_mul, ← Nat.cast_add]
          at hsum0
        exact Nat.modEq_zero_iff_dvd.mpr ((ZMod.natCast_eq_zero_iff _ n).mp hsum0)
      have hndvd : n ∣ (a 0).val * c + c * p * K := Nat.modEq_zero_iff_dvd.mp hhead
      have hcp_dvd_n : c * p ∣ n := dvd_trans (dvd_mul_right (c * p) ps.prod) hdvd'
      have hcp_dvd_sum : c * p ∣ (a 0).val * c + c * p * K := dvd_trans hcp_dvd_n hndvd
      have hcp_dvd_term : c * p ∣ (a 0).val * c :=
        (Nat.dvd_add_left (dvd_mul_right (c * p) K)).mp hcp_dvd_sum
      have hp_dvd_a0 : p ∣ (a 0).val := by
        have : p * c ∣ (a 0).val * c := by simpa [mul_comm c p] using hcp_dvd_term
        exact (Nat.mul_dvd_mul_iff_right hc).mp this
      have ha0_unit : IsUnit (a 0) := by
        simpa [unitPowSet_one_exponent] using ha 0
      have hcop : (a 0).val.Coprime n :=
        (ZMod.isUnit_iff_coprime (a 0).val n).mp (by simpa [ZMod.natCast_zmod_val] using ha0_unit)
      have hp_dvd_n : p ∣ n := dvd_trans (dvd_mul_left p c) hcp_dvd_n
      have hp_dvd_1 : p ∣ 1 := hcop ▸ Nat.dvd_gcd hp_dvd_a0 hp_dvd_n
      exact hp.not_dvd_one hp_dvd_1

private lemma twoPow_even_units_zeroSum {r : ℕ} (hr : 1 ≤ r) {S : List (ZMod (2 ^ r))}
    (hunits_even : Even (Nat.card {i : Fin S.length // IsUnit S[i]}))
    (hunits_pos : 0 < Nat.card {i : Fin S.length // IsUnit S[i]}) :
    S.IsWeightedZeroSum (unitPowSet (2 ^ r) 1) := by
  classical
  have : NeZero (2 ^ r) := ⟨pow_ne_zero r (by decide)⟩
  let Uidx : Finset (Fin S.length) := Finset.univ.filter fun i ↦ IsUnit S[i]
  have hUcard : Uidx.card = Nat.card {i : Fin S.length // IsUnit S[i]} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h2le : 2 ≤ Uidx.card := by
    rcases hunits_even with ⟨m, hm⟩
    omega
  obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < Uidx.card)
  have hu₁ : IsUnit S[i₁] := (Finset.mem_filter.mp hi₁).2
  have hu₂ : IsUnit S[i₂] := (Finset.mem_filter.mp hi₂).2
  let Rset : Finset (Fin S.length) := Finset.univ \ {i₁, i₂}
  let restSum : ZMod (2 ^ r) := ∑ k ∈ Rset, S[k]
  have heven_rest : 2 ∣ restSum.val := by
    have hsplit : Rset = (Uidx \ {i₁, i₂}) ∪ Uidxᶜ := by
      ext k
      simp only [Rset, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]
      by_cases hk : k ∈ Uidx
      · simp [hk]
      · have hk12 : k ≠ i₁ ∧ k ≠ i₂ := ⟨fun h ↦ hk (h ▸ hi₁), fun h ↦ hk (h ▸ hi₂)⟩
        simp [hk, hk12]
    have hdisj : Disjoint (Uidx \ {i₁, i₂}) Uidxᶜ :=
      disjoint_sdiff_self_right.mono_left Finset.sdiff_subset
    have hsub : {i₁, i₂} ⊆ Uidx := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> assumption
    have hcard_u : (Uidx \ {i₁, i₂}).card = Uidx.card - 2 := by
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair hne]
    have heven_u : Even (Uidx \ {i₁, i₂}).card := by
      rw [hcard_u]
      rcases hunits_even with ⟨m, hm⟩
      refine ⟨m - 1, ?_⟩
      omega
    have hcast2 : ∀ k : Fin S.length,
        (castHom (dvd_pow_self 2 (by omega)) (ZMod 2) S[k] = 1) ↔ k ∈ Uidx := by
      intro k
      have hk_unit : IsUnit (castHom (dvd_pow_self 2 (by omega)) (ZMod 2) S[k]) ↔
          IsUnit S[k] := by
        constructor
        · intro h
          rw [isUnit_iff_not_dvd_val_of_primePow Nat.prime_two hr]
          intro hdvd
          have h0 : castHom (dvd_pow_self 2 (by omega)) (ZMod 2) S[k] = 0 := by
            conv_lhs => rw [← ZMod.natCast_zmod_val S[k]]
            rw [ZMod.castHom_apply, ZMod.cast_natCast (dvd_pow_self 2 (by omega)),
              ZMod.natCast_eq_zero_iff]
            exact hdvd
          exact absurd h0 h.ne_zero
        · exact fun h ↦ h.map _
      simp only [Uidx, Finset.mem_filter, Finset.mem_univ, true_and, ← hk_unit,
        zmod2_eq_one_iff_isUnit]
    have hcast_rest : castHom (dvd_pow_self 2 (by omega)) (ZMod 2) restSum = 0 := by
      dsimp only [restSum]
      rw [hsplit, Finset.sum_union hdisj, map_add, map_sum, map_sum]
      have h1 : ∑ k ∈ Uidx \ {i₁, i₂},
          castHom (dvd_pow_self 2 (by omega)) (ZMod 2) S[k] = 0 := by
        have hsum1 : ∑ k ∈ Uidx \ {i₁, i₂},
            castHom (dvd_pow_self 2 (by omega)) (ZMod 2) S[k] =
              (((Uidx \ {i₁, i₂}).card : ℕ) : ZMod 2) := by
          calc
            ∑ k ∈ Uidx \ {i₁, i₂}, castHom (dvd_pow_self 2 (by omega)) (ZMod 2) S[k]
                = ∑ _ ∈ Uidx \ {i₁, i₂}, (1 : ZMod 2) :=
                  Finset.sum_congr rfl fun k hk ↦ (hcast2 k).mpr (Finset.mem_sdiff.mp hk).1
            _ = (((Uidx \ {i₁, i₂}).card : ℕ) : ZMod 2) := by simp
        rw [hsum1, ZMod.natCast_eq_zero_iff]
        exact even_iff_two_dvd.mp heven_u
      have h2 : ∑ k ∈ Uidxᶜ, castHom (dvd_pow_self 2 (by omega)) (ZMod 2) S[k] = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hnot : castHom (dvd_pow_self 2 (by omega)) (ZMod 2) S[k] ≠ 1 := by
          rw [Ne, hcast2 k]
          simpa using hk
        exact zmod2_ne_one_eq_zero hnot
      rw [h1, h2, add_zero]
    rw [← ZMod.natCast_zmod_val restSum, ZMod.castHom_apply,
      ZMod.cast_natCast (dvd_pow_self 2 (by omega)), ZMod.natCast_eq_zero_iff] at hcast_rest
    exact hcast_rest
  have hodd_neg_one : ¬ 2 ∣ (-restSum - 1).val := by
    intro hdvd
    have hcast : castHom (dvd_pow_self 2 (by omega)) (ZMod 2) (-restSum - 1) = 0 := by
      conv_lhs => rw [← ZMod.natCast_zmod_val (-restSum - 1)]
      rw [ZMod.castHom_apply, ZMod.cast_natCast (dvd_pow_self 2 (by omega)),
        ZMod.natCast_eq_zero_iff]
      exact hdvd
    have hrest0 : castHom (dvd_pow_self 2 (by omega)) (ZMod 2) restSum = 0 := by
      conv_lhs => rw [← ZMod.natCast_zmod_val restSum]
      rw [ZMod.castHom_apply, ZMod.cast_natCast (dvd_pow_self 2 (by omega)),
        ZMod.natCast_eq_zero_iff]
      exact heven_rest
    rw [map_sub, map_neg, map_one, hrest0, neg_zero, zero_sub] at hcast
    exact zmod2_neg_one_ne_zero hcast
  have hunit_w : IsUnit (-restSum - 1) :=
    (isUnit_iff_not_dvd_val_of_primePow Nat.prime_two hr (-restSum - 1)).mpr hodd_neg_one
  let a₁ : (ZMod (2 ^ r))ˣ := hu₁.unit⁻¹
  let a₂ : (ZMod (2 ^ r))ˣ := hunit_w.unit * hu₂.unit⁻¹
  let a : Fin S.length → ZMod (2 ^ r) := fun k ↦
    if k = i₁ then a₁ else if k = i₂ then a₂ else 1
  refine ⟨a, fun k ↦ ?_, ?_⟩
  · dsimp only [a]
    split_ifs
    · rw [unitPowSet_one_exponent]; exact a₁.isUnit
    · rw [unitPowSet_one_exponent]; exact a₂.isUnit
    · exact one_mem_unitPowSet _ 1
  · have hsplit : Finset.univ = ({i₁, i₂} : Finset (Fin S.length)) ∪ Rset := by
      ext k; simp only [Rset, Finset.mem_univ, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_sdiff, true_and, true_iff]; tauto
    have hdisj : Disjoint ({i₁, i₂} : Finset (Fin S.length)) Rset := by
      simp [Rset, disjoint_sdiff_self_right]
    simp only [smul_eq_mul]
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_pair hne]
    have ha1 : a i₁ * S[i₁] = 1 := by
      have h : a i₁ = a₁ := by simp [a]
      rw [h]
      dsimp only [a₁]
      conv_lhs => arg 2; rw [← hu₁.unit_spec]
      exact Units.inv_mul hu₁.unit
    have ha2 : a i₂ * S[i₂] = -restSum - 1 := by
      have h : a i₂ = a₂ := by simp [a, hne.symm]
      rw [h]
      dsimp only [a₂]
      rw [Units.val_mul, mul_assoc]
      conv_lhs => arg 2; arg 2; rw [← hu₂.unit_spec]
      rw [Units.inv_mul, mul_one, hunit_w.unit_spec]
    have hrest : ∑ k ∈ Rset, a k * S[k] = restSum := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rcases Finset.mem_sdiff.mp hk with ⟨_, hnotin⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnotin
      simp [a, hnotin.1, hnotin.2]
    rw [ha1, ha2, hrest]
    ring

private lemma luca_prime_factor_zeroSum {n p e : ℕ} (hn : n ≠ 0) (hp : p ∈ n.primeFactors)
    (hp_prime : p.Prime) {S : List (ZMod n)} {Tidx : Finset (Fin S.length)}
    (he_lt : e < n.factorization p) (he_dvd : ∀ i ∈ Tidx, p ^ e ∣ S[i].val)
    {Mp : Finset (Fin S.length)}
    (hMp_eq : Mp = Tidx.filter fun i ↦ p ^ e ∣ S[i].val ∧ ¬ p ^ (e + 1) ∣ S[i].val)
    (hMp_ne : Mp.Nonempty) (hMp_even : Even Mp.card) :
    let idxs := (List.finRange S.length).filter (· ∈ Tidx)
    let T := idxs.map fun i ↦ S[i]
    (T.map (castHom (Nat.ordProj_dvd n p) (ZMod (p ^ n.factorization p)))).IsWeightedZeroSum
      (unitPowSet (p ^ n.factorization p) 1) := by
  classical
  have : NeZero n := ⟨hn⟩
  intro idxs T
  let r := n.factorization p
  let φ := castHom (Nat.ordProj_dvd n p) (ZMod (p ^ r))
  let pe : ℕ := p ^ e
  let pre : ℕ := p ^ (r - e)
  have hpr0 : p ^ r ≠ 0 := pow_ne_zero r hp_prime.ne_zero
  have hpe_dvd : pe ∣ p ^ r := pow_dvd_pow p he_lt.le
  have hdiv_eq : p ^ r / pe = pre := by
    have hmul : pe * pre = p ^ r := by
      dsimp only [pe, pre]
      rw [← pow_add, Nat.add_sub_cancel' he_lt.le]
    exact Nat.div_eq_of_eq_mul_right (pow_pos hp_prime.pos e) hmul.symm
  have hT_div : ∀ y ∈ T.map φ, pe ∣ y.val := by
    intro y hy
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
    have hiT : i ∈ Tidx := by simpa [idxs] using (List.mem_filter.mp hi).2
    have hcast_val : (φ S[i]).val = S[i].val % (p ^ r) := by
      dsimp only [φ]
      conv_lhs => rw [← ZMod.natCast_zmod_val S[i]]
      rw [ZMod.castHom_apply, ZMod.cast_natCast (Nat.ordProj_dvd n p), ZMod.val_natCast]
    rw [hcast_val]
    exact (Nat.dvd_mod_iff hpe_dvd).mpr (he_dvd i hiT)
  refine isWeightedZeroSum_unitPowSet_of_dvd_val hpr0 hpe_dvd hT_div ?_
  rw [hdiv_eq]
  let L : List (ZMod pre) := (T.map φ).map fun y ↦ ((y.val / pe : ℕ) : ZMod pre)
  have hre_pos : 1 ≤ r - e := by omega
  have hMp_ge2 : 2 ≤ Mp.card := by
    rcases hMp_even with ⟨m, hm⟩
    have hpos := hMp_ne.card_pos
    omega
  have hcard_mp : Mp.card = Nat.card {j : Fin idxs.length // idxs[j] ∈ Mp} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hnodup : idxs.Nodup := (List.nodup_finRange S.length).filter _
    have hinj : Function.Injective (fun j : Fin idxs.length ↦ idxs[j]) := fun j₁ j₂ h ↦
      Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp h)
    have himg : (Finset.univ.filter fun j : Fin idxs.length ↦ idxs[j] ∈ Mp).image
        (fun j : Fin idxs.length ↦ idxs[j]) = Mp := by
      ext i
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact hj
      · intro hiMp
        have hiT : i ∈ Tidx := by
          rw [hMp_eq] at hiMp
          exact (Finset.mem_filter.mp hiMp).1
        have hi_idxs : i ∈ idxs := by
          simp [idxs, List.mem_filter, List.mem_finRange, hiT]
        obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hi_idxs
        exact ⟨⟨k, hk⟩, hget ▸ hiMp, hget⟩
    conv_lhs => rw [← himg]
    rw [Finset.card_image_of_injective _ hinj]
  have hlenLT : L.length = idxs.length := by simp [L, T]
  have hisUnit_L_iff : ∀ j : Fin idxs.length,
      IsUnit (L[j.val]'(hlenLT.symm ▸ j.isLt)) ↔ idxs[j] ∈ Mp := by
    intro j
    have hj_idx : idxs[j] ∈ Tidx := by
      simpa [idxs] using (List.mem_filter.mp (List.getElem_mem j.isLt)).2
    have hi_pe : pe ∣ S[idxs[j]].val := he_dvd _ hj_idx
    have hcast_val : (φ S[idxs[j]]).val = S[idxs[j]].val % (p ^ r) := by
      dsimp only [φ]
      conv_lhs => rw [← ZMod.natCast_zmod_val S[idxs[j]]]
      rw [ZMod.castHom_apply, ZMod.cast_natCast (Nat.ordProj_dvd n p), ZMod.val_natCast]
    have hL_val : L[j.val]'(hlenLT.symm ▸ j.isLt) =
        (((φ S[idxs[j]]).val / pe : ℕ) : ZMod pre) := by
      simp [L, T]
    have : NeZero pre := ⟨pow_ne_zero _ hp_prime.ne_zero⟩
    rw [hL_val, isUnit_iff_not_dvd_val_of_primePow hp_prime hre_pos, ZMod.val_natCast,
      Nat.dvd_mod_iff (dvd_pow_self p (by omega))]
    have hdiv_pe : pe ∣ (φ S[idxs[j]]).val := by
      rw [hcast_val]; exact (Nat.dvd_mod_iff hpe_dvd).mpr hi_pe
    have hpe1_pr : p ^ (e + 1) ∣ p ^ r := pow_dvd_pow p (by omega)
    have hdvd_equiv : p ∣ (φ S[idxs[j]]).val / pe ↔ p ^ (e + 1) ∣ S[idxs[j]].val := by
      constructor
      · intro hpdiv
        have hpe1 : p ^ (e + 1) ∣ (φ S[idxs[j]]).val := by
          rw [pow_succ']
          obtain ⟨q, hq⟩ := hpdiv
          calc
            p * pe ∣ pe * ((φ S[idxs[j]]).val / pe) := by rw [hq]; exact ⟨q, by ring⟩
            _ = (φ S[idxs[j]]).val := Nat.mul_div_cancel' hdiv_pe
        rw [hcast_val] at hpe1
        exact (Nat.dvd_mod_iff hpe1_pr).mp hpe1
      · intro hpe1
        have hdvd_y : p ^ (e + 1) ∣ (φ S[idxs[j]]).val := by
          rw [hcast_val]; exact (Nat.dvd_mod_iff hpe1_pr).mpr hpe1
        rw [pow_succ'] at hdvd_y
        have hmul_dvd : p * pe ∣ pe * ((φ S[idxs[j]]).val / pe) := by
          rw [Nat.mul_div_cancel' hdiv_pe]
          simpa [pe, mul_comm] using hdvd_y
        exact (Nat.mul_dvd_mul_iff_right (pow_pos hp_prime.pos e)).mp
          (by simpa [mul_comm] using hmul_dvd)
    rw [hdvd_equiv, hMp_eq]
    exact ⟨fun hnot ↦ Finset.mem_filter.mpr ⟨hj_idx, hi_pe, hnot⟩,
      fun hMp ↦ (Finset.mem_filter.mp hMp).2.2⟩
  have hL_eq_card : Nat.card {j : Fin L.length // IsUnit L[j]} = Mp.card := by
    rw [hcard_mp]
    symm
    refine Nat.card_congr (Equiv.subtypeEquiv (finCongr hlenLT.symm) fun j ↦ ?_)
    exact (hisUnit_L_iff j).symm
  rw [← hL_eq_card] at hMp_ge2 hMp_even
  change L.IsWeightedZeroSum (unitPowSet pre 1)
  by_cases hp2 : p = 2
  · subst hp2
    exact twoPow_even_units_zeroSum hre_pos hMp_even (by omega)
  · exact isWeightedZeroSum_unitPowSet_one_of_primePow hp_prime hp2 (r - e) hMp_ge2

private lemma weightedDavenport_unitPowSet_one_le {n : ℕ} (hn : n ≠ 0) :
    Module.weightedDavenport (ZMod n) (ZMod n) (unitPowSet n 1) ≤ Ω n + 1 := by
  classical
  have : NeZero n := ⟨hn⟩
  rw [Module.weightedDavenport_le_iff (unitPowSet_nonempty n 1)]
  refine ⟨Nat.succ_pos _, fun S hS ↦ ?_⟩
  rcases eq_or_ne n 1 with rfl | hn1
  · refine ⟨S, List.ne_nil_of_length_eq_add_one (by simpa using hS), List.Sublist.refl S,
      fun _ ↦ 1, fun _ ↦ one_mem_unitPowSet 1 1, ?_⟩
    exact Finset.sum_eq_zero fun i _ ↦ Subsingleton.elim _ 0
  · let I := Σ p : n.primeFactors, Fin (n.factorization p.val)
    have hcardI : Fintype.card I = Ω n := by
      rw [Fintype.card_sigma]
      calc
        ∑ p : n.primeFactors, Fintype.card (Fin (n.factorization p.val))
            = ∑ p : n.primeFactors, n.factorization p.val := by simp
        _ = ∑ p ∈ n.primeFactors, n.factorization p := by
            rw [Finset.univ_eq_attach, Finset.sum_attach]
        _ = n.factorization.sum fun _ k ↦ k := by rw [Finsupp.sum, n.support_factorization]
        _ = Ω n := ArithmeticFunction.cardFactors_eq_sum_factorization.symm
    let v : Fin S.length → (I → ZMod 2) := fun i ⟨p, k⟩ ↦
      if p.val ^ k.val ∣ S[i].val ∧ ¬ p.val ^ (k.val + 1) ∣ S[i].val then 1 else 0
    let F : Finset (Fin S.length) → (I → ZMod 2) := fun U pk ↦ ∑ i ∈ U, v i pk
    have hcardLt : Fintype.card (I → ZMod 2) < Fintype.card (Finset (Fin S.length)) := by
      rw [Fintype.card_fun, ZMod.card, hcardI, Fintype.card_finset, Fintype.card_fin, hS]
      exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self (Ω n))
    obtain ⟨U₁, U₂, hne, hFeq⟩ := Fintype.exists_ne_map_eq_of_card_lt F hcardLt
    let Tidx : Finset (Fin S.length) := symmDiff U₁ U₂
    have hTne : Tidx.Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      intro hempty
      apply hne
      ext x
      have hx : x ∉ Tidx := by rw [hempty]; simp
      change x ∉ symmDiff U₁ U₂ at hx
      rw [Finset.mem_symmDiff] at hx
      tauto
    have hTzero : ∀ pk : I, ∑ i ∈ Tidx, v i pk = 0 := by
      intro pk
      have h12 : F U₁ pk + F U₂ pk = 0 := by
        have h : F U₁ pk = F U₂ pk := congrArg (fun f ↦ f pk) hFeq
        rw [h, ← two_mul]
        have : (2 : ZMod 2) = 0 := rfl
        rw [this, zero_mul]
      have hsym : ∑ i ∈ Tidx, v i pk = ∑ i ∈ U₁ \ U₂, v i pk + ∑ i ∈ U₂ \ U₁, v i pk := by
        change ∑ i ∈ (U₁ \ U₂) ∪ (U₂ \ U₁), v i pk = _
        exact Finset.sum_union disjoint_sdiff_sdiff
      have hU1 : F U₁ pk = ∑ i ∈ U₁ \ U₂, v i pk + ∑ i ∈ U₁ ∩ U₂, v i pk := by
        dsimp only [F]
        rw [← Finset.sum_union (Finset.disjoint_sdiff_inter U₁ U₂), Finset.sdiff_union_inter]
      have hU2 : F U₂ pk = ∑ i ∈ U₂ \ U₁, v i pk + ∑ i ∈ U₂ ∩ U₁, v i pk := by
        dsimp only [F]
        rw [← Finset.sum_union (Finset.disjoint_sdiff_inter U₂ U₁), Finset.sdiff_union_inter]
      have hinter : ∑ i ∈ U₁ ∩ U₂, v i pk + ∑ i ∈ U₂ ∩ U₁, v i pk = 0 := by
        rw [Finset.inter_comm U₂ U₁, ← two_mul]
        have : (2 : ZMod 2) = 0 := rfl
        rw [this, zero_mul]
      calc
        ∑ i ∈ Tidx, v i pk = ∑ i ∈ U₁ \ U₂, v i pk + ∑ i ∈ U₂ \ U₁, v i pk := hsym
        _ = (∑ i ∈ U₁ \ U₂, v i pk + ∑ i ∈ U₁ ∩ U₂, v i pk) +
              (∑ i ∈ U₂ \ U₁, v i pk + ∑ i ∈ U₂ ∩ U₁, v i pk) -
              (∑ i ∈ U₁ ∩ U₂, v i pk + ∑ i ∈ U₂ ∩ U₁, v i pk) := by ring
        _ = F U₁ pk + F U₂ pk - 0 := by rw [← hU1, ← hU2, hinter]
        _ = 0 := by rw [h12, sub_zero]
    let idxs : List (Fin S.length) := (List.finRange S.length).filter (· ∈ Tidx)
    let T : List (ZMod n) := idxs.map fun i ↦ S[i]
    have hTsub : List.Sublist T S := by
      have hfilt : List.Sublist idxs (List.finRange S.length) := List.filter_sublist
      have hof : (List.finRange S.length).map (fun i : Fin S.length ↦ S[i]) = S := by
        rw [← List.ofFn_eq_map]
        exact List.ofFn_getElem
      simpa [T, hof] using hfilt.map fun i : Fin S.length ↦ S[i]
    have hTlist_ne : T ≠ [] := by
      rcases hTne with ⟨i₀, hi₀⟩
      apply List.ne_nil_of_mem (a := S[i₀])
      exact List.mem_map.mpr
        ⟨i₀, List.mem_filter.mpr ⟨List.mem_finRange i₀, decide_eq_true hi₀⟩, rfl⟩
    refine ⟨T, hTlist_ne, hTsub, ?_⟩
    rw [isWeightedZeroSum_unitPowSet_one_iff_forall_primeFactors hn]
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    let r := n.factorization p
    have hr_pos : 0 < r :=
      Nat.Prime.factorization_pos_of_dvd hp_prime hn (Nat.dvd_of_mem_primeFactors hp)
    let φ := castHom (Nat.ordProj_dvd n p) (ZMod (p ^ r))
    by_cases hall : ∀ i ∈ Tidx, p ^ r ∣ S[i].val
    · refine ⟨fun _ ↦ 1, fun _ ↦ one_mem_unitPowSet _ 1, ?_⟩
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj_len : j.val < idxs.length := by simpa [T] using j.isLt
      let i : Fin S.length := idxs[j.val]
      have hiT : i ∈ Tidx := by
        simpa [idxs, i] using (List.mem_filter.mp (List.getElem_mem hj_len)).2
      have hj_mem : (T.map (castHom (Nat.ordProj_dvd n p) (ZMod (p ^ n.factorization p))))[j] =
          0 := by
        have hstep : (T.map (castHom (Nat.ordProj_dvd n p) (ZMod (p ^ n.factorization p))))[j] =
            castHom (Nat.ordProj_dvd n p) (ZMod (p ^ n.factorization p)) S[i] := by
          simp [Fin.getElem_fin, List.getElem_map, T, i]
        rw [hstep]
        conv_lhs => rw [← ZMod.natCast_zmod_val S[i]]
        rw [ZMod.castHom_apply, ZMod.cast_natCast (Nat.ordProj_dvd n p),
          ZMod.natCast_eq_zero_iff]
        exact hall _ hiT
      rw [hj_mem, smul_zero]
    · push Not at hall
      have hex_k : ∃ k : ℕ, ∃ i ∈ Tidx, ¬ p ^ (k + 1) ∣ S[i].val := by
        rcases hall with ⟨i, hi, hnot⟩
        exact ⟨r - 1, i, hi, by simpa [Nat.sub_add_cancel hr_pos] using hnot⟩
      set e : ℕ := Nat.find hex_k
      have he_spec : ∃ i ∈ Tidx, ¬ p ^ (e + 1) ∣ S[i].val := Nat.find_spec hex_k
      have he_lt : e < r := by
        have hr1 : ∃ i ∈ Tidx, ¬ p ^ ((r - 1) + 1) ∣ S[i].val := by
          rcases hall with ⟨i, hi, hnot⟩
          exact ⟨i, hi, by simpa [Nat.sub_add_cancel hr_pos] using hnot⟩
        have hle : e ≤ r - 1 := Nat.find_min' hex_k hr1
        omega
      have he_dvd : ∀ i ∈ Tidx, p ^ e ∣ S[i].val := by
        intro i hi
        cases he_eq : e with
        | zero => simp
        | succ m =>
          by_contra hnot
          exact Nat.find_min hex_k (by omega : m < Nat.find hex_k) ⟨i, hi, hnot⟩
      let Mp : Finset (Fin S.length) :=
        Tidx.filter fun i ↦ p ^ e ∣ S[i].val ∧ ¬ p ^ (e + 1) ∣ S[i].val
      have hMp_ne : Mp.Nonempty := by
        rcases he_spec with ⟨i, hi, hnot⟩
        exact ⟨i, Finset.mem_filter.mpr ⟨hi, he_dvd i hi, hnot⟩⟩
      have hMp_even : Even Mp.card := by
        have hv : ∑ i ∈ Tidx, v i ⟨⟨p, hp⟩, ⟨e, he_lt⟩⟩ = (Mp.card : ZMod 2) := by
          have hsub : Mp ⊆ Tidx := Finset.filter_subset _ _
          have hsum_mp : ∑ i ∈ Tidx, v i ⟨⟨p, hp⟩, ⟨e, he_lt⟩⟩ =
              ∑ i ∈ Mp, v i ⟨⟨p, hp⟩, ⟨e, he_lt⟩⟩ := by
            rw [← Finset.sum_subset hsub]
            intro i hi hnotin
            have hfalse : ¬ (p ^ e ∣ S[i].val ∧ ¬ p ^ (e + 1) ∣ S[i].val) := fun h ↦
              hnotin (Finset.mem_filter.mpr ⟨hi, h⟩)
            simp only [v, hfalse, ite_false]
          rw [hsum_mp]
          calc
            ∑ i ∈ Mp, v i ⟨⟨p, hp⟩, ⟨e, he_lt⟩⟩ = ∑ _ ∈ Mp, (1 : ZMod 2) :=
              Finset.sum_congr rfl fun i hi ↦ by
                have htrue := (Finset.mem_filter.mp hi).2
                dsimp only [v]
                split_ifs with h
                · rfl
                · exact (h htrue).elim
            _ = (Mp.card : ZMod 2) := by simp
        have hz := hTzero ⟨⟨p, hp⟩, ⟨e, he_lt⟩⟩
        rw [hv, ZMod.natCast_eq_zero_iff] at hz
        exact even_iff_two_dvd.mpr hz
      exact luca_prime_factor_zeroSum hn hp hp_prime he_lt he_dvd rfl hMp_ne hMp_even

/-- **Luca's theorem (2007)**: for every `n ≠ 0`, `D_{U(n)}(n) = Ω(n) + 1`. -/
theorem weightedDavenport_unitPowSet_one (n : ℕ) [NeZero n] :
    Module.weightedDavenport (ZMod n) (ZMod n) (unitPowSet n 1) = Ω n + 1 := by
  apply le_antisymm (weightedDavenport_unitPowSet_one_le (NeZero.ne n))
  suffices Ω n < Module.weightedDavenport (ZMod n) (ZMod n) (unitPowSet n 1) by omega
  rw [Module.lt_weightedDavenport_iff (unitPowSet_nonempty n 1)]
  refine ⟨prefixPrimeProdList n 1 n.primeFactorsList, ?_, ?_⟩
  · rw [prefixPrimeProdList_length, ArithmeticFunction.cardFactors_apply]
  · rintro ⟨T, hTne, hTsub, hTwzs⟩
    have hdvd : 1 * n.primeFactorsList.prod ∣ n := by
      rw [one_mul, Nat.prod_primeFactorsList (NeZero.ne n)]
    exact not_hasWeightedZeroSumSubseq_prefixPrimeProdList (NeZero.ne n) one_pos hdvd
      (fun p hp ↦ Nat.prime_of_mem_primeFactorsList hp) hTne hTsub hTwzs

/-! ### 3. Concrete Witness -/

/-- Concrete witness for Luca's theorem at `n = 12`: `D_{U(12)}(12) = 4` and `[1, 2, 6]` is
`U(12)`-extremal. -/
theorem twelve_unitPowSet_one_witness :
    Module.weightedDavenport (ZMod 12) (ZMod 12) (unitPowSet 12 1) = 4 ∧
      Module.IsWeightedExtremal (ZMod 12) (ZMod 12) (unitPowSet 12 1) [1, 2, 6] := by
  have h12 : Ω (12 : ℕ) = 3 := by
    have h : (12 : ℕ) = 2 * 2 * 3 := by decide
    rw [h, ArithmeticFunction.cardFactors_mul (by decide) (by decide),
      ArithmeticFunction.cardFactors_mul (by decide) (by decide),
      ArithmeticFunction.cardFactors_apply_prime Nat.prime_two,
      ArithmeticFunction.cardFactors_apply_prime Nat.prime_three]
  have hD : Module.weightedDavenport (ZMod 12) (ZMod 12) (unitPowSet 12 1) = 4 := by
    rw [weightedDavenport_unitPowSet_one 12, h12]
  refine ⟨hD, ?_⟩
  rw [Module.isWeightedExtremal_iff, hD]
  refine ⟨rfl, ?_⟩
  have hS : ([1, 2, 6] : List (ZMod 12)) = prefixPrimeProdList 12 1 [2, 3, 2] := by
    simp [prefixPrimeProdList]
  rw [hS]
  rintro ⟨T, hTne, hTsub, hTwzs⟩
  exact not_hasWeightedZeroSumSubseq_prefixPrimeProdList (by decide) one_pos (by decide)
    (fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> decide)
    hTne hTsub hTwzs

end ZMod

end
