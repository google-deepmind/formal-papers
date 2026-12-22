module

public import PaperLib.Combinatorics.Additive.Kneser
public import PaperLib.Combinatorics.Additive.SumFree
public import Mathlib.Algebra.Group.Pointwise.Finset.SelfInv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.GroupTheory.Torsion

/-!
# Dyadic Sumset Spanning, `(k, ℓ)`-Sum-Free Sets, and Hyers–Ulam–Ruzsa Stability

This module develops three foundational results in additive combinatorics on finite and general
abelian groups, building on Kneser's theorem (`PaperLib.Combinatorics.Additive.Kneser`),
sum-free sets (`PaperLib.Combinatorics.Additive.SumFree`), and Mathlib's pointwise sumset
operations (`Finset.nsmul`, `IsSelfNeg`):

1. **Iterated `m`-fold Kneser inequality, Freiman–Kneser `3/2`-doubling, and logarithmic dyadic
   spanning**: We prove stabilizer invariance `((A + H).addStabilizer = H)` for
   `H := (A + B).addStabilizer` and deduce the `m`-fold Kneser inequality
   `∑ i, #(B i + H) ≤ #(∑ i, B i) + (m - 1) * #H` (`Finset.sum_card_add_stabilizer_le`). For any
   nonempty subset `A` of a finite abelian group `G` not contained in any coset of a proper
   subgroup, Kneser's theorem yields the dichotomy `A + A = univ ∨ 3 * #A ≤ 2 * #(A + A)`
   (`Finset.add_self_eq_univ_or_three_mul_card_le`). Iterating this dichotomy proves that whenever
   `c > 0` and `#A ≥ c * Fintype.card G`, the deterministic dyadic sumset `(2 ^ L) • A` at
   `L := ⌈Real.log (1 / c) / Real.log (3 / 2)⌉₊` equals `univ`
   (`Finset.nsmul_two_pow_ceil_log_eq_univ`), giving `1 ≤ k ≤ L` for `0 < c < 1`
   (`Finset.exists_nsmul_two_pow_eq_univ`) and specializing to `ZMod d` under `1 / c < d.minFac`
   (`ZMod.exists_nsmul_two_pow_eq_univ`).
2. **`(k, ℓ)`-sum-free sets and the Bajnok–Hamidoune–Plagne bound**: Over any additive monoid, we
   define `Set.IsKLFree k ℓ S` and `Finset.IsKLFree k ℓ A` (`Disjoint (k • A) (ℓ • A)`), bridge
   `(2, 1)`-freeness to `Set.IsSumFree`, and prove via the `(k + ℓ)`-fold Kneser inequality on
   `k • A - ℓ • A` that every `(k, ℓ)`-sum-free subset `A` of a finite abelian group `G` of order
   `n` (`k, ℓ ≥ 1`) satisfies `#A ≤ max_{f ∣ n} (n / f) * (1 + ⌊(f - 2) / (k + ℓ)⌋)`
   (`Finset.card_le_klFreeBound_of_isKLFree`, `ZMod.natCast_card_le_sup'_divisors_of_isKLFree`).
   On `ZMod n` (`n ≥ 2`), this yields `(#A : ℝ) ≤ n * (1 / n.minFac + 1 / (2 * k + 1))` for every
   `(2 * k, 1)`-sum-free subset (`ZMod.card_le_mul_inv_minFac_add_inv_two_mul_add_one`).
3. **Hyers–Ulam–Ruzsa approximate homomorphism stability**: For any commutative additive monoid `G`
   and real Banach space `E`, every map `φ : G → E` with `‖φ (x + y) - φ x - φ y‖ ≤ ε` admits a
   unique additive homomorphism `ψ : G →+ E` (`AddMonoidHom.ofApproxAdd`) satisfying
   `‖φ x - ψ x‖ ≤ ε` (`AddMonoidHom.existsUnique_norm_sub_le`,
   `AddMonoidHom.existsUnique_abs_sub_le`). On torsion additive monoids (`IsAddTorsion G`), every
   real-vector-space homomorphism vanishes (`AddMonoidHom.eq_zero_of_isAddTorsion`), while on any
   finite (even non-abelian) group `G`, direct translation averaging yields `‖φ x‖ ≤ ε` and
   `|φ x| ≤ ε` (`AddMonoidHom.norm_le_of_norm_add_sub_le_of_finite`,
   `AddMonoidHom.abs_le_of_abs_add_sub_le_of_finite`).

## Main declarations

- `Finset.addStabilizer_add_addStabilizer_eq`, `Finset.sum_card_add_stabilizer_le`,
  `Finset.card_nsmul_add_nsmul_stabilizer_le`: stabilizer invariance under thickening and the
  `m`-fold iterated Kneser theorem.
- `Finset.add_self_eq_univ_or_three_mul_card_le`, `Finset.zero_mem_add_self_of_isSelfNeg`,
  `Finset.nsmul_two_pow_subset_nsmul_two_pow_of_isSelfNeg`,
  `Finset.not_subset_vadd_proper_addSubgroup_of_isSelfNeg_of_odd_card`,
  `Finset.nsmul_two_pow_ceil_log_eq_univ`, `Finset.exists_nsmul_two_pow_eq_univ`,
  `Finset.exists_nsmul_two_pow_eq_univ_max_one`: Freiman–Kneser `3/2`-doubling, symmetric dyadic
  sumset properties, and logarithmic dyadic spanning.
- `ZMod.not_subset_vadd_proper_addSubgroup_of_minFac`, `ZMod.nsmul_two_pow_ceil_log_eq_univ`,
  `ZMod.exists_nsmul_two_pow_eq_univ`, `ZMod.exists_nsmul_two_pow_eq_univ_max_one`,
  `ZMod.not_exists_pos_le_ceil_log_at_one`: cyclic dyadic spanning under `1 / c < d.minFac` and
  sharpness at `c = 1`.
- `Set.IsKLFree`, `Finset.IsKLFree`, `Finset.isKLFree_two_one_iff_isSumFree`,
  `Finset.IsKLFree.exists_maximal_superset`, `Nat.klFreeBound`,
  `Finset.card_le_klFreeBound_of_isKLFree`, `ZMod.card_le_klFreeBound_of_isKLFree`,
  `ZMod.natCast_card_le_sup'_divisors_of_isKLFree`,
  `ZMod.card_le_mul_inv_minFac_add_inv_of_isKLFree`,
  `ZMod.card_le_mul_inv_minFac_add_inv_two_mul_add_one`: `(k, ℓ)`-sum-free sets and the
  Bajnok–Hamidoune–Plagne theorem.
- `AddMonoidHom.ofApproxAdd`, `AddMonoidHom.norm_sub_ofApproxAdd_le`,
  `AddMonoidHom.eq_ofApproxAdd_of_norm_sub_le`, `AddMonoidHom.existsUnique_norm_sub_le`,
  `AddMonoidHom.existsUnique_abs_sub_le`, `AddMonoidHom.eq_zero_of_isAddTorsion`,
  `AddMonoidHom.norm_le_of_norm_add_sub_le_of_finite`,
  `AddMonoidHom.abs_le_of_abs_add_sub_le_of_finite`: Hyers–Ulam–Ruzsa stability and finite-group
  averaging bounds.

## References

* Alexander P. Mangerel, *Large Sums of High Order Characters*, arXiv:2207.14377 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Topology
open scoped BigOperators Finset Pointwise

/-! ### 1. Iterated Kneser inequality, `3/2`-doubling, and logarithmic dyadic spanning -/

namespace Finset

section IteratedKneser

variable {G : Type*} [CommGroup G] [DecidableEq G]

/-- Thickening the first factor of a product `A * B` by the product's stabilizer
`H := (A * B).mulStabilizer` produces a set whose stabilizer is again `H`. -/
@[to_additive
/-- Thickening the first summand of a sumset `A + B` by the sumset's stabilizer
`H := (A + B).addStabilizer` produces a set whose stabilizer is again `H`. -/]
theorem mulStabilizer_mul_mulStabilizer_eq {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) :
    (A * (A * B).mulStabilizer).mulStabilizer = (A * B).mulStabilizer := by
  have hAB : (A * B).Nonempty := hA.mul hB
  have hH : (A * B).mulStabilizer.Nonempty := mulStabilizer_nonempty hAB
  apply Subset.antisymm
  · have hsub := mulStabilizer_subset_mulStabilizer_mul_right (hA.mul hH) hB
    have heq : A * (A * B).mulStabilizer * B = A * B := by
      rw [mul_right_comm, mul_mulStabilizer_eq_self hAB]
    rwa [heq] at hsub
  · have hsub := mulStabilizer_subset_mulStabilizer_mul_left hA hH
    have hself : (A * B).mulStabilizer.mulStabilizer = (A * B).mulStabilizer := by
      ext g
      rw [mem_mulStabilizer_iff hH]
      refine ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
      · have h1 : g * 1 ∈ g • (A * B).mulStabilizer :=
          smul_mem_smul_finset (one_mem_mulStabilizer hAB)
        simpa [hg] using h1
      · ext x
        simp only [mem_smul_finset, smul_eq_mul]
        refine ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ mul_mem_mulStabilizer hAB hg hy,
          fun hx ↦ ⟨g⁻¹ * x, mul_mem_mulStabilizer hAB (inv_mem_mulStabilizer hAB hg) hx,
            mul_inv_cancel_left g x⟩⟩
    rwa [hself] at hsub

end IteratedKneser

section IteratedKneserAdd

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private lemma sum_fin_add_stabilizer_eq {m : ℕ} (hm : 1 ≤ m) (B : Fin m → Finset G)
    (K : Finset G) (hK : K + K = K) :
    ∑ i : Fin m, (B i + K) = (∑ i : Fin m, B i) + K := by
  induction m with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp
    | succ r =>
      rw [Fin.sum_univ_castSucc (f := fun i ↦ B i + K),
        ih (by omega) (fun i ↦ B (Fin.castSucc i))]
      conv_rhs => rw [Fin.sum_univ_castSucc (f := B)]
      calc
        (∑ i : Fin (r + 1), B (Fin.castSucc i)) + K + (B (Fin.last (r + 1)) + K)
            = (∑ i : Fin (r + 1), B (Fin.castSucc i)) + B (Fin.last (r + 1)) + (K + K) := by abel
        _ = (∑ i : Fin (r + 1), B (Fin.castSucc i)) + B (Fin.last (r + 1)) + K := by rw [hK]

private lemma nonempty_sum_fin {m : ℕ} {B : Fin m → Finset G} (hB : ∀ i, (B i).Nonempty) :
    (∑ i : Fin m, B i).Nonempty := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    exact (ih fun i ↦ hB (Fin.castSucc i)).add (hB (Fin.last n))

/-- **Iterated `m`-fold Kneser theorem**: for `m ≥ 1` and nonempty finite subsets
`B : Fin m → Finset G` of an additive commutative group `G` with sumset `S := ∑ i, B i` and
stabilizer `H := S.addStabilizer`, one has `∑ i, #(B i + H) ≤ #S + (m - 1) * #H`. -/
theorem sum_card_add_stabilizer_le {m : ℕ} (hm : 1 ≤ m) {B : Fin m → Finset G}
    (hB : ∀ i, (B i).Nonempty) :
    ∑ i : Fin m, #(B i + (∑ j : Fin m, B j).addStabilizer) ≤
      #(∑ j : Fin m, B j) + (m - 1) * #(∑ j : Fin m, B j).addStabilizer := by
  induction m with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.sum_univ_zero, zero_add, Fin.last_zero, Nat.reduceSubDiff, zero_mul, add_zero]
      have hsum1 : (∑ j : Fin 1, B j) = B 0 := by rw [Fin.sum_univ_castSucc]; simp
      rw [hsum1, add_addStabilizer_eq_self (hB 0)]
    | succ r =>
      set Binit : Fin (r + 1) → Finset G := fun i ↦ B (Fin.castSucc i)
      set S' : Finset G := ∑ i : Fin (r + 1), Binit i
      set Bm : Finset G := B (Fin.last (r + 1))
      have hS_eq : (∑ j : Fin (r + 2), B j) = S' + Bm := Fin.sum_univ_castSucc B
      set H : Finset G := (S' + Bm).addStabilizer
      have hS'_ne : S'.Nonempty := nonempty_sum_fin fun i ↦ hB (Fin.castSucc i)
      have hBm_ne : Bm.Nonempty := hB (Fin.last (r + 1))
      have hS_ne : (S' + Bm).Nonempty := hS'_ne.add hBm_ne
      have hH_ne : H.Nonempty := addStabilizer_nonempty hS_ne
      have hHH : H + H = H := addStabilizer_add_self hS_ne
      have h2 := card_add_stabilizer_add_le hS'_ne hBm_ne
      change #(S' + H) + #(Bm + H) ≤ #(S' + Bm) + #H at h2
      have h_ih := ih (by omega) (B := fun i ↦ Binit i + H) (fun i ↦ (hB _).add hH_ne)
      rw [sum_fin_add_stabilizer_eq (by omega) Binit H hHH,
        addStabilizer_add_addStabilizer_eq hS'_ne hBm_ne] at h_ih
      change (∑ i : Fin (r + 1), #(Binit i + H + H)) ≤ #(S' + H) + (r + 1 - 1) * #H at h_ih
      have h_idem : ∀ i : Fin (r + 1), Binit i + H + H = Binit i + H := fun i ↦ by
        rw [add_assoc, hHH]
      simp_rw [h_idem, Nat.add_sub_cancel] at h_ih
      rw [Fin.sum_univ_castSucc]
      simp only [hS_eq, Nat.add_sub_cancel]
      change (∑ x : Fin (r + 1), #(Binit x + H)) + #(Bm + H) ≤ #(S' + Bm) + (r + 1) * #H
      have hmul : (r + 1) * #H = r * #H + #H := Nat.succ_mul r #H
      omega

private lemma sum_const_add_const_fin (k ℓ : ℕ) (A B : Finset G) :
    (∑ i : Fin (k + ℓ), if (i : ℕ) < k then A else B) = k • A + ℓ • B := by
  rw [Fin.sum_univ_add]
  simp

/-- Two-block `(k, ℓ)` specialization of the iterated Kneser theorem: for `k, ℓ ≥ 1` and nonempty
`A, B : Finset G` in an additive commutative group `G` with `H := (k • A + ℓ • B).addStabilizer`,
`k * #(A + H) + ℓ * #(B + H) ≤ #(k • A + ℓ • B) + (k + ℓ - 1) * #H`. -/
theorem card_nsmul_add_nsmul_stabilizer_le {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) :
    k * #(A + (k • A + ℓ • B).addStabilizer) + ℓ * #(B + (k • A + ℓ • B).addStabilizer) ≤
      #(k • A + ℓ • B) + (k + ℓ - 1) * #(k • A + ℓ • B).addStabilizer := by
  let F : Fin (k + ℓ) → Finset G := fun i ↦ if (i : ℕ) < k then A else B
  have hF_ne : ∀ i, (F i).Nonempty := fun i ↦ by dsimp [F]; split_ifs <;> assumption
  have h_it := sum_card_add_stabilizer_le (by omega) hF_ne
  rw [sum_const_add_const_fin k ℓ A B] at h_it
  set H := (k • A + ℓ • B).addStabilizer
  have h_lhs : (∑ i : Fin (k + ℓ), #(F i + H)) = k * #(A + H) + ℓ * #(B + H) := by
    rw [Fin.sum_univ_add]
    simp [F]
  rwa [h_lhs] at h_it

end IteratedKneserAdd

section DoublingAndSpan

/-- **Freiman–Kneser `3/2`-doubling dichotomy** (multiplicative form): in a finite commutative
group `G`, every nonempty subset `A : Finset G` not contained in any left coset of a proper
subgroup of `G` satisfies either `A * A = univ` or `3 * #A ≤ 2 * #(A * A)`. -/
@[to_additive add_self_eq_univ_or_three_mul_card_le
/-- **Freiman–Kneser `3/2`-doubling dichotomy**: in a finite additive commutative group `G`, every
nonempty subset `A : Finset G` not contained in any coset of a proper additive subgroup of `G`
satisfies either `A + A = univ` or `3 * #A ≤ 2 * #(A + A)`. -/]
theorem mul_self_eq_univ_or_three_mul_card_le {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {A : Finset G} (hA : A.Nonempty)
    (hcoset : ∀ H : Subgroup G, H ≠ ⊤ → ∀ b : G, ¬ (A : Set G) ⊆ b • (H : Set G)) :
    A * A = univ ∨ 3 * #A ≤ 2 * #(A * A) := by
  classical
  have hAA : (A * A).Nonempty := hA.mul hA
  set Hsub : Subgroup G := MulAction.stabilizer G (A * A)
  set K : Finset G := (A * A).mulStabilizer
  by_cases htop : Hsub = ⊤
  · left
    rw [eq_univ_iff_forall]
    obtain ⟨s₀, hs₀⟩ := hAA
    intro x
    have hstab : (x * s₀⁻¹) • (A * A) = A * A := by
      refine MulAction.mem_stabilizer_iff.mp ?_
      change x * s₀⁻¹ ∈ Hsub
      rw [htop]
      exact Subgroup.mem_top _
    rw [← hstab]
    simpa [inv_mul_cancel_right] using smul_mem_smul_finset (a := x * s₀⁻¹) hs₀
  · right
    let π := QuotientGroup.mk' Hsub
    set m := #(A.image π)
    have hm_ge_two : 2 ≤ m := by
      by_contra hlt
      obtain ⟨a₀, ha₀⟩ := hA
      refine hcoset Hsub htop a₀ fun a ha ↦ ?_
      have hπ : π a = π a₀ :=
        card_le_one.mp (by omega) (π a) (mem_image_of_mem π ha) (π a₀) (mem_image_of_mem π ha₀)
      exact ⟨a₀⁻¹ * a, QuotientGroup.eq.mp hπ.symm, mul_inv_cancel_left a₀ a⟩
    have hkneser := card_mul_stabilizer_add_le hA hA
    change #(A * K) + #(A * K) ≤ #(A * A) + #K at hkneser
    have hK_mem : ∀ g, g ∈ K ↔ g ∈ Hsub := fun _ ↦ mem_mulStabilizer_iff_mem_stabilizer hAA
    have hAK : #(A * K) = m * #K := card_mul_subgroup_eq_card_image_mul_card Hsub hK_mem A
    have hA_le_AK : #A ≤ #(A * K) :=
      card_le_card fun a ha ↦ mem_mul.mpr ⟨a, ha, 1, one_mem_mulStabilizer hAA, mul_one a⟩
    rw [hAK] at hkneser hA_le_AK
    have h1 : (2 * m - 1) * #K ≤ #(A * A) := by
      have hsplit : (2 * m - 1) * #K + #K = m * #K + m * #K := by
        have : 2 * m - 1 + 1 = 2 * m := by omega
        calc
          (2 * m - 1) * #K + #K = (2 * m - 1 + 1) * #K := (Nat.succ_mul _ _).symm
          _ = (2 * m) * #K := by rw [this]
          _ = m * #K + m * #K := by rw [two_mul, add_mul]
      omega
    have hcalc : (3 * m) * #K ≤ 2 * #(A * A) :=
      (Nat.mul_le_mul_right #K (show 3 * m ≤ 2 * (2 * m - 1) by omega)).trans
        (by rw [mul_assoc]; exact Nat.mul_le_mul_left 2 h1)
    exact (Nat.mul_le_mul_left 3 hA_le_AK).trans (by rwa [← mul_assoc])

section SymmetricProperties

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Every nonempty symmetric subset `A` (`IsSelfNeg A`, i.e. `-A = A`) of an additive group
contains `0` in its sumset `A + A`. -/
theorem zero_mem_add_self_of_isSelfNeg {A : Finset G} (hA : A.Nonempty) (hsym : IsSelfNeg A) :
    (0 : G) ∈ A + A := by
  obtain ⟨a, ha⟩ := hA
  have hmem := add_mem_add ha (Finset.isSelfNeg_iff_forall_neg_mem.mp hsym ha)
  rwa [add_neg_cancel] at hmem

/-- For a nonempty symmetric subset `A` (`IsSelfNeg A`), the dyadic sumsets `(2 ^ i) • A` are
nested (`(2 ^ i) • A ⊆ (2 ^ j) • A`) for all `1 ≤ i ≤ j`. -/
theorem nsmul_two_pow_subset_nsmul_two_pow_of_isSelfNeg {A : Finset G} (hA : A.Nonempty)
    (hsym : IsSelfNeg A) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    (2 ^ i) • A ⊆ (2 ^ j) • A := by
  have h0_two : (0 : G) ∈ (2 : ℕ) • A := by
    rw [two_nsmul]; exact zero_mem_add_self_of_isSelfNeg hA hsym
  have h0_pow : (0 : G) ∈ (2 ^ i) • A := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [pow_add, pow_one, mul_nsmul']
    exact zero_mem_nsmul h0_two
  have hpow : 2 ^ j = 2 ^ (j - i) * 2 ^ i := by rw [← pow_add, Nat.sub_add_cancel hij]
  rw [hpow, mul_nsmul']
  exact subset_nsmul h0_pow (pow_ne_zero (j - i) two_ne_zero)

/-- In a finite abelian group of odd order, every symmetric subset `A` generating `G` avoids all
cosets of proper additive subgroups of `G`. -/
theorem not_subset_vadd_proper_addSubgroup_of_isSelfNeg_of_odd_card [Fintype G]
    (hodd : Odd (Fintype.card G)) {A : Finset G} (hsym : IsSelfNeg A)
    (hgen : AddSubgroup.closure (A : Set G) = ⊤) (H : AddSubgroup G) (hH : H ≠ ⊤) (b : G) :
    ¬ (A : Set G) ⊆ b +ᵥ (H : Set G) := by
  classical
  intro hsub
  have hA_ne : A.Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    rw [hempty, coe_empty, AddSubgroup.closure_empty] at hgen
    apply hH
    rw [AddSubgroup.eq_top_iff']
    intro x
    have hx : x ∈ (⊥ : AddSubgroup G) := hgen ▸ AddSubgroup.mem_top x
    exact (AddSubgroup.mem_bot.mp hx) ▸ H.zero_mem
  obtain ⟨a, ha⟩ := hA_ne
  obtain ⟨h₁, hh₁, ha_eq⟩ := hsub ha
  obtain ⟨h₂, hh₂, hna_eq⟩ := hsub (Finset.isSelfNeg_iff_forall_neg_mem.mp hsym ha)
  change b + h₁ = a at ha_eq
  change b + h₂ = -a at hna_eq
  have h2b : (2 : ℕ) • b ∈ H := by
    have heq : (2 : ℕ) • b = -(h₁ + h₂) := by
      rw [two_nsmul]
      apply eq_neg_of_add_eq_zero_left
      calc
        b + b + (h₁ + h₂) = (b + h₁) + (b + h₂) := by abel
        _ = a + -a := by rw [ha_eq, hna_eq]
        _ = 0 := add_neg_cancel a
    exact heq ▸ H.neg_mem (H.add_mem hh₁ hh₂)
  let π := QuotientAddGroup.mk' H
  have hodd_quot : Odd (Fintype.card (G ⧸ H)) := by
    have hmul := H.card_eq_card_quotient_mul_card_addSubgroup
    simp only [Nat.card_eq_fintype_card] at hmul
    by_contra heven
    rw [Nat.not_odd_iff_even] at heven
    exact Nat.not_even_iff_odd.mpr hodd (hmul ▸ heven.mul_right _)
  obtain ⟨k, hk⟩ := hodd_quot
  have hπ2b : (2 : ℕ) • π b = 0 := by
    rw [← map_nsmul, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]; exact h2b
  have hπ_ord : (2 * k + 1) • π b = 0 := hk ▸ card_nsmul_eq_zero
  have hπb : π b = 0 := by
    have h2k : (2 * k) • π b = 0 := by rw [mul_comm, mul_nsmul', hπ2b, nsmul_zero]
    calc
      π b = (2 * k + 1) • π b - (2 * k) • π b := by rw [succ_nsmul, add_sub_cancel_left]
      _ = 0 := by rw [hπ_ord, h2k, sub_self]
  have hbH : b ∈ H := (QuotientAddGroup.eq_zero_iff b).mp hπb
  have hA_sub_H : (A : Set G) ⊆ (H : Set G) := hsub.trans (by rw [vadd_coe_set hbH])
  exact hH (top_unique (hgen ▸ (AddSubgroup.closure_le (K := H)).mpr hA_sub_H))

end SymmetricProperties

/-- If a nonempty subset `B` avoids all cosets of `H`, then `B + B` also avoids all cosets
of `H`. -/
theorem not_subset_vadd_of_add_self_not_subset_vadd {G : Type*} [AddCommGroup G] [DecidableEq G]
    {B : Finset G} (hB : B.Nonempty) {H : AddSubgroup G}
    (hcoset : ∀ b : G, ¬ (B : Set G) ⊆ b +ᵥ (H : Set G)) (b : G) :
    ¬ ((B + B : Finset G) : Set G) ⊆ b +ᵥ (H : Set G) := by
  intro hsub
  obtain ⟨b₀, hb₀⟩ := hB
  refine hcoset (b - b₀) fun x hx ↦ ?_
  obtain ⟨h, hh, heq⟩ := hsub (add_mem_add hb₀ hx)
  change b + h = b₀ + x at heq
  refine ⟨h, hh, ?_⟩
  change b - b₀ + h = x
  calc
    b - b₀ + h = -b₀ + (b + h) := by abel
    _ = -b₀ + (b₀ + x) := by rw [heq]
    _ = x := neg_add_cancel_left b₀ x

/-- If a nonempty subset `A` avoids all cosets of `H`, then every dyadic sumset `(2 ^ j) • A`
avoids all cosets of `H`. -/
theorem not_subset_vadd_nsmul_two_pow {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} (hA : A.Nonempty) {H : AddSubgroup G}
    (hcoset : ∀ b : G, ¬ (A : Set G) ⊆ b +ᵥ (H : Set G)) (j : ℕ) (b : G) :
    ¬ (((2 ^ j) • A : Finset G) : Set G) ⊆ b +ᵥ (H : Set G) := by
  induction j generalizing b with
  | zero =>
    simpa using hcoset b
  | succ j ih =>
    have hstep : (2 ^ (j + 1)) • A = (2 ^ j) • A + (2 ^ j) • A := by
      rw [pow_succ, mul_two, add_nsmul]
    rw [hstep]
    exact not_subset_vadd_of_add_self_not_subset_vadd hA.nsmul ih b

/-- **Logarithmic dyadic sumset spanning** (deterministic exponent form): in a finite additive
commutative group `G`, if `c > 0`, `c * Fintype.card G ≤ #A`, and `A` is not contained in any coset
of a proper additive subgroup of `G`, then `(2 ^ L) • A = univ` for
`L := ⌈Real.log (1 / c) / Real.log (3 / 2)⌉₊`. -/
theorem nsmul_two_pow_ceil_log_eq_univ {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {A : Finset G} {c : ℝ} (hc : 0 < c) (hcard : c * (Fintype.card G : ℝ) ≤ (#A : ℝ))
    (hcoset : ∀ H : AddSubgroup G, H ≠ ⊤ → ∀ b : G, ¬ (A : Set G) ⊆ b +ᵥ (H : Set G)) :
    (2 ^ ⌈Real.log (1 / c) / Real.log (3 / 2)⌉₊) • A = univ := by
  have hG_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hA_pos : 0 < #A := by
    have : (0 : ℝ) < (#A : ℝ) := lt_of_lt_of_le (mul_pos hc hG_pos) hcard
    exact_mod_cast this
  have hA_ne : A.Nonempty := card_pos.mp hA_pos
  set L := ⌈Real.log (1 / c) / Real.log (3 / 2)⌉₊
  by_contra hne_univ
  have hnot_univ : ∀ j ≤ L, (2 ^ j) • A ≠ univ := by
    intro j hj h_eq
    apply hne_univ
    have hpow : 2 ^ L = 2 ^ (L - j) * 2 ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hj]
    rw [hpow, mul_nsmul', h_eq, nsmul_univ (pow_ne_zero (L - j) two_ne_zero)]
  have hgrowth : ∀ j ≤ L, ((3 / 2 : ℝ) ^ j) * (#A : ℝ) ≤ (#((2 ^ j) • A) : ℝ) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have hj_le : j ≤ L := Nat.le_of_succ_le hj
      have hstep_eq : (2 ^ (j + 1)) • A = (2 ^ j) • A + (2 ^ j) • A := by
        rw [pow_succ, mul_two, add_nsmul]
      have hcoset_j : ∀ H : AddSubgroup G, H ≠ ⊤ →
          ∀ b : G, ¬ (((2 ^ j) • A : Finset G) : Set G) ⊆ b +ᵥ (H : Set G) :=
        fun H hH b ↦ not_subset_vadd_nsmul_two_pow hA_ne (hcoset H hH) j b
      have hdich := add_self_eq_univ_or_three_mul_card_le (A := (2 ^ j) • A) hA_ne.nsmul hcoset_j
      rw [← hstep_eq] at hdich
      have h32_nat : 3 * #((2 ^ j) • A) ≤ 2 * #((2 ^ (j + 1)) • A) :=
        hdich.resolve_left (hnot_univ (j + 1) hj)
      have h32_real : ((3 / 2 : ℝ)) * (#((2 ^ j) • A) : ℝ) ≤ (#((2 ^ (j + 1)) • A) : ℝ) := by
        have hcast : (3 : ℝ) * (#((2 ^ j) • A) : ℝ) ≤ 2 * (#((2 ^ (j + 1)) • A) : ℝ) := by
          exact_mod_cast h32_nat
        linarith
      calc
        (3 / 2 : ℝ) ^ (j + 1) * (#A : ℝ)
            = (3 / 2 : ℝ) * ((3 / 2 : ℝ) ^ j * (#A : ℝ)) := by ring
        _ ≤ (3 / 2 : ℝ) * (#((2 ^ j) • A) : ℝ) := by
              exact mul_le_mul_of_nonneg_left (ih hj_le) (by norm_num)
        _ ≤ (#((2 ^ (j + 1)) • A) : ℝ) := h32_real
  have hlog32_pos : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hL_ge : Real.log (1 / c) / Real.log (3 / 2) ≤ (L : ℝ) := Nat.le_ceil _
  have hlog_le : Real.log (1 / c) ≤ Real.log ((3 / 2 : ℝ) ^ L) := by
    rw [Real.log_pow]
    exact (div_le_iff₀ hlog32_pos).mp hL_ge
  have hpow_ge : 1 / c ≤ (3 / 2 : ℝ) ^ L := by
    rw [← Real.exp_log (one_div_pos.mpr hc),
      ← Real.exp_log (pow_pos (by norm_num : (0 : ℝ) < 3 / 2) L)]
    exact Real.exp_le_exp.mpr hlog_le
  have hone_le : 1 ≤ (3 / 2 : ℝ) ^ L * c := by
    have := (div_le_iff₀ hc).mp hpow_ge
    linarith
  have hcard_L : (Fintype.card G : ℝ) ≤ (#((2 ^ L) • A) : ℝ) := by
    calc
      (Fintype.card G : ℝ) = 1 * (Fintype.card G : ℝ) := (one_mul _).symm
      _ ≤ ((3 / 2 : ℝ) ^ L * c) * (Fintype.card G : ℝ) :=
            mul_le_mul_of_nonneg_right hone_le hG_pos.le
      _ = (3 / 2 : ℝ) ^ L * (c * (Fintype.card G : ℝ)) := by ring
      _ ≤ (3 / 2 : ℝ) ^ L * (#A : ℝ) :=
            mul_le_mul_of_nonneg_left hcard (pow_nonneg (by norm_num) L)
      _ ≤ (#((2 ^ L) • A) : ℝ) := hgrowth L le_rfl
  have hcard_eq : #((2 ^ L) • A) = Fintype.card G :=
    le_antisymm (card_le_univ _) (by exact_mod_cast hcard_L)
  exact hne_univ (eq_univ_of_card _ hcard_eq)

/-- **Logarithmic dyadic sumset spanning** (positive-exponent form for `0 < c < 1`): if `0 < c < 1`,
`c * Fintype.card G ≤ #A`, and `A` avoids all cosets of proper additive subgroups of `G`, then
`(2 ^ k) • A = univ` for some `1 ≤ k ≤ ⌈Real.log (1 / c) / Real.log (3 / 2)⌉₊`. -/
theorem exists_nsmul_two_pow_eq_univ {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {A : Finset G} {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hcard : c * (Fintype.card G : ℝ) ≤ (#A : ℝ))
    (hcoset : ∀ H : AddSubgroup G, H ≠ ⊤ → ∀ b : G, ¬ (A : Set G) ⊆ b +ᵥ (H : Set G)) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ ⌈Real.log (1 / c) / Real.log (3 / 2)⌉₊ ∧ (2 ^ k) • A = univ := by
  refine ⟨⌈Real.log (1 / c) / Real.log (3 / 2)⌉₊, ?_, le_rfl,
    nsmul_two_pow_ceil_log_eq_univ hc hcard hcoset⟩
  have h1c : 1 < 1 / c := (one_lt_div hc).mpr hc1
  have hpos : 0 < Real.log (1 / c) / Real.log (3 / 2) :=
    div_pos (Real.log_pos h1c) (Real.log_pos (by norm_num))
  exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'

/-- **Logarithmic dyadic sumset spanning** (unconditional `c > 0` positive-exponent form): for
every `c > 0` with `c * Fintype.card G ≤ #A` and `A` avoiding cosets of proper subgroups, there
exists `1 ≤ k ≤ max 1 ⌈Real.log (1 / c) / Real.log (3 / 2)⌉₊` with `(2 ^ k) • A = univ`. -/
theorem exists_nsmul_two_pow_eq_univ_max_one {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {A : Finset G} {c : ℝ} (hc : 0 < c)
    (hcard : c * (Fintype.card G : ℝ) ≤ (#A : ℝ))
    (hcoset : ∀ H : AddSubgroup G, H ≠ ⊤ → ∀ b : G, ¬ (A : Set G) ⊆ b +ᵥ (H : Set G)) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ max 1 ⌈Real.log (1 / c) / Real.log (3 / 2)⌉₊ ∧ (2 ^ k) • A = univ := by
  set L := ⌈Real.log (1 / c) / Real.log (3 / 2)⌉₊
  refine ⟨max 1 L, le_max_left 1 L, le_rfl, ?_⟩
  have hL : (2 ^ L) • A = univ := nsmul_two_pow_ceil_log_eq_univ hc hcard hcoset
  have hle : L ≤ max 1 L := le_max_right 1 L
  have hpow : 2 ^ max 1 L = 2 ^ (max 1 L - L) * 2 ^ L := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [hpow, mul_nsmul', hL, nsmul_univ (pow_ne_zero _ two_ne_zero)]

end DoublingAndSpan

end Finset

namespace ZMod

/-- In `ZMod d` (`[NeZero d]`), if `c > 0`, `1 / c < d.minFac`, and `c * d ≤ #A`, then `A` is not
contained in any coset of a proper additive subgroup of `ZMod d`. -/
theorem not_subset_vadd_proper_addSubgroup_of_minFac {d : ℕ} [NeZero d] {A : Finset (ZMod d)}
    {c : ℝ} (hc : 0 < c) (hmin : 1 / c < (d.minFac : ℝ)) (hcard : c * (d : ℝ) ≤ (#A : ℝ))
    (H : AddSubgroup (ZMod d)) (hH : H ≠ ⊤) (b : ZMod d) :
    ¬ (A : Set (ZMod d)) ⊆ b +ᵥ (H : Set (ZMod d)) := by
  intro hsub
  classical
  let Hfin : Finset (ZMod d) := Finset.univ.filter (· ∈ H)
  have hHfin_card : #Hfin = Nat.card H := by
    rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype Hfin (fun x ↦ Finset.mem_filter_univ x)]
  have hA_sub_fin : A ⊆ b +ᵥ Hfin := by
    intro x hx
    obtain ⟨h, hh, rfl⟩ := hsub hx
    exact Finset.mem_vadd_finset.mpr ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ h, hh⟩, rfl⟩
  have hA_le_H : #A ≤ Nat.card H := by
    rw [← hHfin_card, ← Finset.card_vadd_finset b Hfin]
    exact Finset.card_le_card hA_sub_fin
  have hdvd : Nat.card H ∣ d := by
    have := H.card_addSubgroup_dvd_card
    rwa [Nat.card_zmod d] at this
  have hH_pos : 0 < Nat.card H := Nat.card_pos
  have hH_lt : Nat.card H < d := by
    have hle : Nat.card H ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne d)) hdvd
    rcases eq_or_lt_of_le hle with heq | hlt
    · exfalso
      apply hH
      rw [AddSubgroup.eq_top_iff']
      have hfull : #Hfin = Fintype.card (ZMod d) := by rw [hHfin_card, heq, ZMod.card d]
      have huniv : Hfin = Finset.univ := Finset.eq_univ_of_card Hfin hfull
      intro x
      have hx : x ∈ Hfin := huniv ▸ Finset.mem_univ x
      exact (Finset.mem_filter.mp hx).2
    · exact hlt
  set q := d / Nat.card H
  have hmul_q : Nat.card H * q = d := Nat.mul_div_cancel' hdvd
  have hq_ge : 2 ≤ q := by
    by_contra hq_lt
    have hq_le : q ≤ 1 := by omega
    have : d ≤ Nat.card H := by
      calc
        d = Nat.card H * q := hmul_q.symm
        _ ≤ Nat.card H * 1 := Nat.mul_le_mul_left _ hq_le
        _ = Nat.card H := mul_one _
    omega
  have hq_dvd : q ∣ d := ⟨Nat.card H, by rw [mul_comm, hmul_q]⟩
  have hmin_le_q : d.minFac ≤ q := Nat.minFac_le_of_dvd hq_ge hq_dvd
  have hprod_le : Nat.card H * d.minFac ≤ d := by
    calc
      Nat.card H * d.minFac ≤ Nat.card H * q := Nat.mul_le_mul_left _ hmin_le_q
      _ = d := hmul_q
  have hA_min_le : (#A : ℝ) * (d.minFac : ℝ) ≤ (d : ℝ) := by
    calc
      (#A : ℝ) * (d.minFac : ℝ) ≤ (Nat.card H : ℝ) * (d.minFac : ℝ) := by
            exact_mod_cast Nat.mul_le_mul_right d.minFac hA_le_H
      _ ≤ (d : ℝ) := by exact_mod_cast hprod_le
  have h1_lt : 1 < c * (d.minFac : ℝ) := by
    have := (div_lt_iff₀ hc).mp hmin
    linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hd_lt : (d : ℝ) < (#A : ℝ) * (d.minFac : ℝ) := by
    calc
      (d : ℝ) = 1 * (d : ℝ) := (one_mul _).symm
      _ < (c * (d.minFac : ℝ)) * (d : ℝ) := mul_lt_mul_of_pos_right h1_lt hd_pos
      _ = (c * (d : ℝ)) * (d.minFac : ℝ) := by ring
      _ ≤ (#A : ℝ) * (d.minFac : ℝ) :=
            mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg d.minFac)
  linarith

/-- **Cyclic dyadic sumset spanning** (deterministic exponent form): for `d ≥ 1` (`[NeZero d]`),
`c > 0` with `1 / c < d.minFac`, and `A : Finset (ZMod d)` with `c * d ≤ #A`,
`(2 ^ ⌈Real.log (1 / c) / Real.log (3 / 2)⌉₊) • A = univ`. -/
theorem nsmul_two_pow_ceil_log_eq_univ {d : ℕ} [NeZero d] {A : Finset (ZMod d)} {c : ℝ}
    (hc : 0 < c) (hmin : 1 / c < (d.minFac : ℝ)) (hcard : c * (d : ℝ) ≤ (#A : ℝ)) :
    (2 ^ ⌈Real.log (1 / c) / Real.log (3 / 2)⌉₊) • A = Finset.univ := by
  refine Finset.nsmul_two_pow_ceil_log_eq_univ hc ?_
    (not_subset_vadd_proper_addSubgroup_of_minFac hc hmin hcard)
  rwa [ZMod.card d]

/-- **Cyclic dyadic sumset spanning** (positive-exponent form for `0 < c < 1`): for `d ≥ 1`
(`[NeZero d]`), `0 < c < 1` with `1 / c < d.minFac`, and `A : Finset (ZMod d)` with `c * d ≤ #A`,
there exists `1 ≤ k ≤ ⌈Real.log (1 / c) / Real.log (3 / 2)⌉₊` such that `(2 ^ k) • A = univ`. -/
theorem exists_nsmul_two_pow_eq_univ {d : ℕ} [NeZero d] {A : Finset (ZMod d)} {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1) (hmin : 1 / c < (d.minFac : ℝ)) (hcard : c * (d : ℝ) ≤ (#A : ℝ)) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ ⌈Real.log (1 / c) / Real.log (3 / 2)⌉₊ ∧ (2 ^ k) • A = Finset.univ := by
  refine Finset.exists_nsmul_two_pow_eq_univ hc hc1 ?_
    (not_subset_vadd_proper_addSubgroup_of_minFac hc hmin hcard)
  rwa [ZMod.card d]

/-- **Cyclic dyadic sumset spanning** (unconditional `c > 0` positive-exponent form): for `d ≥ 1`
(`[NeZero d]`), `c > 0` with `1 / c < d.minFac`, and `A : Finset (ZMod d)` with `c * d ≤ #A`,
there exists `1 ≤ k ≤ max 1 ⌈Real.log (1 / c) / Real.log (3 / 2)⌉₊` with `(2 ^ k) • A = univ`. -/
theorem exists_nsmul_two_pow_eq_univ_max_one {d : ℕ} [NeZero d] {A : Finset (ZMod d)} {c : ℝ}
    (hc : 0 < c) (hmin : 1 / c < (d.minFac : ℝ)) (hcard : c * (d : ℝ) ≤ (#A : ℝ)) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ max 1 ⌈Real.log (1 / c) / Real.log (3 / 2)⌉₊ ∧
      (2 ^ k) • A = Finset.univ := by
  refine Finset.exists_nsmul_two_pow_eq_univ_max_one hc ?_
    (not_subset_vadd_proper_addSubgroup_of_minFac hc hmin hcard)
  rwa [ZMod.card d]

/-- Even-order sharpness witness on `ZMod 4`: `A = {1, 3}` is symmetric (`IsSelfNeg A`) and
generates `ZMod 4`, yet is contained in a coset of `{0, 2}` and violates both `A + A = univ` and
`3 * #A ≤ 2 * #(A + A)` (showing `Odd (Fintype.card G)` is essential in
`Finset.not_subset_vadd_proper_addSubgroup_of_isSelfNeg_of_odd_card`). -/
theorem exists_isSelfNeg_closure_eq_top_subset_coset_four :
    ∃ A : Finset (ZMod 4),
      Nontrivial (ZMod 4) ∧
      IsSelfNeg A ∧
      AddSubgroup.closure (A : Set (ZMod 4)) = ⊤ ∧
      A + A ≠ Finset.univ ∧
      ¬ (3 * #A ≤ 2 * #(A + A)) := by
  refine ⟨{1, 3}, ⟨⟨0, 1, by decide⟩⟩, by decide, ?_, by decide, by decide⟩
  rw [AddSubgroup.eq_top_iff']
  intro x
  have h1 : (1 : ZMod 4) ∈ AddSubgroup.closure (({1, 3} : Finset (ZMod 4)) : Set (ZMod 4)) :=
    AddSubgroup.subset_closure (by simp)
  have hx : x = x.val • (1 : ZMod 4) := by simp
  rw [hx]
  exact nsmul_mem h1 x.val

/-- Boundary sharpness witness on `ZMod 3` at `c = 1`: all hypotheses of cyclic dyadic spanning
hold for `A = univ` except `c < 1`, while `⌈Real.log (1 / c) / Real.log (3 / 2)⌉₊ = 0` precludes
any `k` satisfying `1 ≤ k ≤ ⌈Real.log (1 / c) / Real.log (3 / 2)⌉₊`. -/
theorem not_exists_pos_le_ceil_log_at_one :
    let c : ℝ := 1
    let A : Finset (ZMod 3) := Finset.univ
    0 < c ∧ 1 / c < ((3 : ℕ).minFac : ℝ) ∧ IsSelfNeg A ∧ c * (3 : ℝ) ≤ (#A : ℝ) ∧
      ¬ ∃ k : ℕ, 1 ≤ k ∧ k ≤ ⌈Real.log (1 / c) / Real.log (3 / 2)⌉₊ ∧
        (2 ^ k) • A = Finset.univ := by
  dsimp only
  have hmin : (3 : ℕ).minFac = 3 := Nat.Prime.minFac_eq (by decide)
  refine ⟨by norm_num, by rw [hmin]; norm_num, by decide, by simp, ?_⟩
  rintro ⟨k, hk1, hk2, -⟩
  simp only [div_one, Real.log_one, zero_div, Nat.ceil_zero] at hk2
  omega

end ZMod

/-! ### 2. `(k, ℓ)`-sum-free sets and the Bajnok–Hamidoune–Plagne bound -/

namespace Set

section AddMonoid

variable {M : Type*} [AddMonoid M]

/-- A subset `S` of an additive monoid `M` is *`(k, ℓ)`-sum-free* (`Set.IsKLFree k ℓ S`) if its
iterated pointwise sumsets `k • S` and `ℓ • S` are disjoint. -/
def IsKLFree (k ℓ : ℕ) (S : Set M) : Prop :=
  Disjoint (k • S) (ℓ • S)

/-- Definitional equality for `Set.IsKLFree`. -/
theorem isKLFree_def (k ℓ : ℕ) (S : Set M) :
    S.IsKLFree k ℓ = Disjoint (k • S) (ℓ • S) := rfl

/-- Logical characterization of `Set.IsKLFree`. -/
@[grind =]
theorem isKLFree_iff {k ℓ : ℕ} {S : Set M} :
    S.IsKLFree k ℓ ↔ Disjoint (k • S) (ℓ • S) := Iff.rfl

theorem IsKLFree.symm {k ℓ : ℕ} {S : Set M} (h : S.IsKLFree k ℓ) : S.IsKLFree ℓ k :=
  Disjoint.symm h

@[grind =]
theorem isKLFree_comm {k ℓ : ℕ} {S : Set M} : S.IsKLFree k ℓ ↔ S.IsKLFree ℓ k :=
  disjoint_comm

theorem IsKLFree.mono {k ℓ : ℕ} {S T : Set M} (hTS : T ⊆ S) (hS : S.IsKLFree k ℓ) :
    T.IsKLFree k ℓ :=
  Disjoint.mono (nsmul_subset_nsmul_left hTS) (nsmul_subset_nsmul_left hTS) hS

theorem IsKLFree.zero_notMem {k ℓ : ℕ} {S : Set M} (hS : S.IsKLFree k ℓ) : (0 : M) ∉ S :=
  fun h0 ↦ Set.disjoint_left.mp hS (zero_mem_nsmul h0) (zero_mem_nsmul h0)

/-- A subset is `(2, 1)`-sum-free if and only if it is sum-free (`Set.IsSumFree`). -/
theorem isKLFree_two_one_iff_isSumFree {S : Set M} : S.IsKLFree 2 1 ↔ S.IsSumFree := by
  rw [isKLFree_iff, two_nsmul, one_nsmul, isSumFree_iff_disjoint_add]

theorem isKLFree_one_two_iff_isSumFree {S : Set M} : S.IsKLFree 1 2 ↔ S.IsSumFree := by
  rw [isKLFree_comm, isKLFree_two_one_iff_isSumFree]

end AddMonoid

section HomPullback

variable {M N F : Type*} [AddMonoid M] [AddMonoid N] [FunLike F M N] [AddMonoidHomClass F M N]

/-- Pulling back a `(k, ℓ)`-sum-free subset along an additive monoid homomorphism yields a
`(k, ℓ)`-sum-free subset. -/
theorem IsKLFree.preimage (f : F) {k ℓ : ℕ} {S : Set N} (hS : S.IsKLFree k ℓ) :
    (f ⁻¹' S).IsKLFree k ℓ := by
  rw [isKLFree_iff, Set.disjoint_left] at hS ⊢
  intro x hxk hxℓ
  have hmap : ∀ (m : ℕ), m • (f ⁻¹' S) ⊆ f ⁻¹' (m • S) := by
    intro m
    induction m with
    | zero =>
      rw [zero_nsmul, zero_nsmul]
      rintro y rfl
      simp
    | succ m ih =>
      rw [succ_nsmul, succ_nsmul]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      simp only [mem_preimage, map_add]
      exact add_mem_add (ih ha) hb
  exact hS (hmap k hxk) (hmap ℓ hxℓ)

end HomPullback

end Set

namespace Finset

section AddMonoid

variable {M : Type*} [AddMonoid M] [DecidableEq M]

/-- A finite subset `A` of an additive monoid `M` is *`(k, ℓ)`-sum-free* (`Finset.IsKLFree k ℓ A`)
if its iterated pointwise sumsets `k • A` and `ℓ • A` are disjoint. -/
def IsKLFree (k ℓ : ℕ) (A : Finset M) : Prop :=
  Disjoint (k • A) (ℓ • A)

/-- Definitional equality for `Finset.IsKLFree`. -/
theorem isKLFree_def (k ℓ : ℕ) (A : Finset M) :
    A.IsKLFree k ℓ = Disjoint (k • A) (ℓ • A) := rfl

/-- Logical characterization of `Finset.IsKLFree`. -/
@[grind =]
theorem isKLFree_iff {k ℓ : ℕ} {A : Finset M} :
    A.IsKLFree k ℓ ↔ Disjoint (k • A) (ℓ • A) := Iff.rfl

@[simp, grind =]
theorem isKLFree_coe_iff {k ℓ : ℕ} {A : Finset M} :
    Set.IsKLFree k ℓ (A : Set M) ↔ A.IsKLFree k ℓ := by
  rw [Set.isKLFree_iff, isKLFree_iff, ← coe_nsmul, ← coe_nsmul, disjoint_coe]

/-- Finite decidability of `Finset.IsKLFree`. -/
instance instDecidableIsKLFree (k ℓ : ℕ) (A : Finset M) : Decidable (A.IsKLFree k ℓ) :=
  inferInstanceAs (Decidable (Disjoint (k • A) (ℓ • A)))

theorem IsKLFree.symm {k ℓ : ℕ} {A : Finset M} (h : A.IsKLFree k ℓ) : A.IsKLFree ℓ k :=
  Disjoint.symm h

@[grind =]
theorem isKLFree_comm {k ℓ : ℕ} {A : Finset M} : A.IsKLFree k ℓ ↔ A.IsKLFree ℓ k :=
  disjoint_comm

theorem IsKLFree.mono {k ℓ : ℕ} {A B : Finset M} (hBA : B ⊆ A) (hA : A.IsKLFree k ℓ) :
    B.IsKLFree k ℓ :=
  Disjoint.mono (nsmul_subset_nsmul_left hBA) (nsmul_subset_nsmul_left hBA) hA

theorem IsKLFree.zero_notMem {k ℓ : ℕ} {A : Finset M} (hA : A.IsKLFree k ℓ) : (0 : M) ∉ A :=
  (isKLFree_coe_iff.mpr hA).zero_notMem

@[simp]
theorem isKLFree_empty_iff {k ℓ : ℕ} : (∅ : Finset M).IsKLFree k ℓ ↔ k ≠ 0 ∨ ℓ ≠ 0 := by
  rcases eq_or_ne k 0 with rfl | hk <;> rcases eq_or_ne ℓ 0 with rfl | hℓ
  · rw [isKLFree_iff, zero_nsmul, disjoint_self, bot_eq_empty]
    simp only [ne_eq, not_true_eq_false, or_self, iff_false]
    intro h0
    have hmem : (0 : M) ∈ (0 : Finset M) := zero_mem_zero
    rw [h0] at hmem
    exact notMem_empty 0 hmem
  · simp [isKLFree_iff, hℓ]
  · simp [isKLFree_iff, hk]
  · simp [isKLFree_iff, hk, hℓ]

@[simp]
theorem isKLFree_self_iff {k : ℕ} (hk : 1 ≤ k) {A : Finset M} :
    A.IsKLFree k k ↔ A = ∅ := by
  rw [isKLFree_iff, disjoint_self, bot_eq_empty, nsmul_eq_empty]
  have hk0 : k ≠ 0 := by omega
  simp [hk0]

/-- A finite subset `A` is `(2, 1)`-sum-free if and only if `(A : Set M)` is sum-free. -/
theorem isKLFree_two_one_iff_isSumFree {A : Finset M} :
    A.IsKLFree 2 1 ↔ Set.IsSumFree (A : Set M) := by
  rw [← isKLFree_coe_iff, Set.isKLFree_two_one_iff_isSumFree]

theorem isKLFree_one_two_iff_isSumFree {A : Finset M} :
    A.IsKLFree 1 2 ↔ Set.IsSumFree (A : Set M) := by
  rw [isKLFree_comm, isKLFree_two_one_iff_isSumFree]

/-- Every `(k, ℓ)`-sum-free subset of a finite additive monoid is contained in a maximal
`(k, ℓ)`-sum-free subset with respect to inclusion. -/
theorem IsKLFree.exists_maximal_superset [Finite M] {k ℓ : ℕ} {A : Finset M}
    (hA : A.IsKLFree k ℓ) :
    ∃ B : Finset M, A ⊆ B ∧ Maximal (IsKLFree k ℓ) B := by
  let _ := Fintype.ofFinite M
  let S : Finset (Finset M) := univ.filter fun B ↦ A ⊆ B ∧ B.IsKLFree k ℓ
  have hS_ne : S.Nonempty := ⟨A, mem_filter.mpr ⟨mem_univ A, Subset.rfl, hA⟩⟩
  obtain ⟨B, hB_mem, hB_max⟩ := exists_max_image S card hS_ne
  obtain ⟨-, hAB, hB_free⟩ := mem_filter.mp hB_mem
  refine ⟨B, hAB, ⟨hB_free, fun C hC hBC ↦ ?_⟩⟩
  have hC_mem : C ∈ S := mem_filter.mpr ⟨mem_univ C, hAB.trans hBC, hC⟩
  have hcard_eq : #C = #B := le_antisymm (hB_max C hC_mem) (card_le_card hBC)
  exact (eq_of_subset_of_card_le hBC hcard_eq.le).symm.subset

end AddMonoid

section Witnesses

/-- Positive nontrivial witness on `ℤ`: `{1, 2}` is `(3, 1)`-sum-free since
`3 • {1, 2} = {3, 4, 5, 6}` is disjoint from `{1, 2}`. -/
theorem isKLFree_pair_one_two_int :
    Nontrivial ℤ ∧ ({1, 2} : Finset ℤ).IsKLFree 3 1 :=
  ⟨inferInstance, by decide⟩

/-- Negative nontrivial witness on `ℤ`: `{1, 3}` is not `(3, 1)`-sum-free since `1 + 1 + 1 = 3`. -/
theorem not_isKLFree_pair_one_three_int :
    Nontrivial ℤ ∧ ¬ ({1, 3} : Finset ℤ).IsKLFree 3 1 :=
  ⟨inferInstance, by decide⟩

end Witnesses

end Finset

namespace Nat

/-- The Bajnok–Hamidoune–Plagne upper bound on the cardinality of a `(k, ℓ)`-sum-free subset of a
finite abelian group of order `n`:
`max_{f ∣ n, f ≥ 2} (n / f) * (1 + (f - 2) / (k + ℓ))` (equal to `0` when `n ≤ 1`). -/
def klFreeBound (n k ℓ : ℕ) : ℕ :=
  (n.divisors.erase 1).sup fun f ↦ (n / f) * (1 + (f - 2) / (k + ℓ))

/-- Definitional equality for `Nat.klFreeBound`. -/
theorem klFreeBound_def (n k ℓ : ℕ) :
    klFreeBound n k ℓ = (n.divisors.erase 1).sup fun f ↦ (n / f) * (1 + (f - 2) / (k + ℓ)) :=
  rfl

@[simp]
theorem klFreeBound_zero_left (k ℓ : ℕ) : klFreeBound 0 k ℓ = 0 := by
  simp [klFreeBound_def]

@[simp]
theorem klFreeBound_one_left (k ℓ : ℕ) : klFreeBound 1 k ℓ = 0 := by
  simp [klFreeBound_def]

/-- For `n ≥ 1` and `k + ℓ ≥ 1`, `Nat.klFreeBound n k ℓ` coincides with the integer maximum
`max_{f ∣ n} (n / f) * (1 + ⌊((f : ℝ) - 2) / (k + ℓ : ℝ)⌋)` over all divisors `f` of `n`
(since at `f = 1` the summand equals `0`). -/
theorem coe_klFreeBound_eq_sup'_divisors {n k ℓ : ℕ} (hn : 1 ≤ n) (hkℓ : 1 ≤ k + ℓ) :
    (klFreeBound n k ℓ : ℤ) =
      n.divisors.sup' (Nat.nonempty_divisors.mpr (by omega))
        (fun f ↦ ((n / f : ℕ) : ℤ) * (1 + ⌊((f : ℝ) - 2) / ((k + ℓ : ℕ) : ℝ)⌋)) := by
  have h1_mem : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr (by omega)
  have hterm_one :
      ((n / 1 : ℕ) : ℤ) * (1 + ⌊(((1 : ℕ) : ℝ) - 2) / ((k + ℓ : ℕ) : ℝ)⌋) = 0 := by
    have hfloor : ⌊(((1 : ℕ) : ℝ) - 2) / ((k + ℓ : ℕ) : ℝ)⌋ = -1 := by
      rw [Int.floor_eq_iff]
      have hpos : (0 : ℝ) < ((k + ℓ : ℕ) : ℝ) := by exact_mod_cast hkℓ
      have hge1 : (1 : ℝ) ≤ (k : ℝ) + (ℓ : ℝ) := by exact_mod_cast hkℓ
      constructor
      · rw [le_div_iff₀ hpos]
        push_cast
        linarith
      · rw [div_lt_iff₀ hpos]
        push_cast
        linarith
    rw [hfloor]
    ring
  have hterm_ge_two : ∀ f : ℕ, 2 ≤ f →
      ((n / f : ℕ) : ℤ) * (1 + ⌊((f : ℝ) - 2) / ((k + ℓ : ℕ) : ℝ)⌋) =
        (((n / f) * (1 + (f - 2) / (k + ℓ)) : ℕ) : ℤ) := by
    intro f hf
    have hfloor : ⌊((f : ℝ) - 2) / ((k + ℓ : ℕ) : ℝ)⌋ = (((f - 2) / (k + ℓ) : ℕ) : ℤ) := by
      have hsub : ((f - 2 : ℕ) : ℝ) = (f : ℝ) - 2 := by
        rw [Nat.cast_sub hf, Nat.cast_ofNat]
      rw [← hsub, Int.floor_eq_iff]
      have hpos : (0 : ℝ) < ((k + ℓ : ℕ) : ℝ) := by exact_mod_cast hkℓ
      constructor
      · rw [le_div_iff₀ hpos]
        exact_mod_cast Nat.div_mul_le_self (f - 2) (k + ℓ)
      · rw [div_lt_iff₀ hpos]
        have hlt : f - 2 < ((f - 2) / (k + ℓ) + 1) * (k + ℓ) := by
          have := Nat.lt_mul_div_succ (f - 2) hkℓ
          rwa [mul_comm] at this
        exact_mod_cast hlt
    rw [hfloor]
    push_cast
    ring
  apply le_antisymm
  · rw [klFreeBound_def]
    set M := n.divisors.sup' (Nat.nonempty_divisors.mpr (by omega))
      (fun f ↦ ((n / f : ℕ) : ℤ) * (1 + ⌊((f : ℝ) - 2) / ((k + ℓ : ℕ) : ℝ)⌋))
    have hnonneg : 0 ≤ M := by
      have := Finset.le_sup'
        (f := fun d ↦ ((n / d : ℕ) : ℤ) * (1 + ⌊((d : ℝ) - 2) / ((k + ℓ : ℕ) : ℝ)⌋)) h1_mem
      rwa [hterm_one] at this
    have hsup_le : (n.divisors.erase 1).sup (fun f ↦ (n / f) * (1 + (f - 2) / (k + ℓ))) ≤
        Int.toNat M := by
      refine Finset.sup_le fun f hf ↦ ?_
      obtain ⟨hf_ne1, hf_div⟩ := Finset.mem_erase.mp hf
      have hf_pos : 0 < f := Nat.pos_of_mem_divisors hf_div
      have hf_ge2 : 2 ≤ f := by omega
      have hle : ((n / f : ℕ) : ℤ) * (1 + ⌊((f : ℝ) - 2) / ((k + ℓ : ℕ) : ℝ)⌋) ≤ M :=
        Finset.le_sup'
          (f := fun d ↦ ((n / d : ℕ) : ℤ) * (1 + ⌊((d : ℝ) - 2) / ((k + ℓ : ℕ) : ℝ)⌋)) hf_div
      rw [hterm_ge_two f hf_ge2] at hle
      exact (Int.le_toNat hnonneg).mpr hle
    exact (Int.ofNat_le.mpr hsup_le).trans (Int.toNat_of_nonneg hnonneg).le
  · refine Finset.sup'_le _ _ fun f hf ↦ ?_
    rcases eq_or_ne f 1 with rfl | hf_ne1
    · rw [hterm_one]
      exact Int.natCast_nonneg _
    · have hf_pos : 0 < f := Nat.pos_of_mem_divisors hf
      have hf_ge2 : 2 ≤ f := by omega
      rw [hterm_ge_two f hf_ge2, klFreeBound_def]
      exact Int.ofNat_le.mpr (Finset.le_sup (f := fun d ↦ (n / d) * (1 + (d - 2) / (k + ℓ)))
        (Finset.mem_erase.mpr ⟨hf_ne1, hf⟩))

end Nat

namespace Finset

/-- **Bajnok–Hamidoune–Plagne `(k, ℓ)`-sum-free bound** in arbitrary finite abelian groups:
for `k, ℓ ≥ 1` and any `(k, ℓ)`-sum-free subset `A` of a finite additive commutative group `G`,
`#A ≤ Nat.klFreeBound (Fintype.card G) k ℓ`. -/
theorem card_le_klFreeBound_of_isKLFree {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) {A : Finset G} (hA : A.IsKLFree k ℓ) :
    #A ≤ Nat.klFreeBound (Fintype.card G) k ℓ := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hA_ne
  · simp
  set n := Fintype.card G
  have hn_pos : 1 ≤ n := Fintype.card_pos
  set S : Finset G := k • A + ℓ • (-A)
  have hℓ_neg : ℓ • (-A) = -(ℓ • A) := by
    induction ℓ with
    | zero => simp
    | succ r _ => simp [succ_nsmul, neg_add_rev, add_comm]
  have hS_eq_sub : S = k • A - ℓ • A := by
    rw [sub_eq_add_neg, ← hℓ_neg]
  have h0_notMem_S : (0 : G) ∉ S := by
    rw [hS_eq_sub, zero_notMem_sub_iff]
    exact hA
  have hS_ne : S.Nonempty := hA_ne.nsmul.add hA_ne.neg.nsmul
  set H : Finset G := S.addStabilizer
  set Hsub : AddSubgroup G := AddAction.stabilizer G S
  have hH_mem : ∀ g, g ∈ H ↔ g ∈ Hsub := fun _ ↦ mem_addStabilizer_iff_mem_stabilizer hS_ne
  have hH_pos : 0 < #H := card_addStabilizer_pos hS_ne
  have hH_eq_natCard : #H = Nat.card Hsub := card_addStabilizer_eq_natCard hS_ne
  have hH_dvd : #H ∣ n := by
    rw [hH_eq_natCard]
    have := Hsub.card_addSubgroup_dvd_card
    rwa [Nat.card_eq_fintype_card (α := G)] at this
  set f := n / #H
  have hmul_f : f * #H = n := Nat.div_mul_cancel hH_dvd
  have hf_dvd : f ∣ n := ⟨#H, hmul_f.symm⟩
  have hf_card_quot : Fintype.card (G ⧸ Hsub) = f := by
    have hq := Hsub.card_eq_card_quotient_mul_card_addSubgroup
    rw [← hH_eq_natCard, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hq
    exact Nat.eq_of_mul_eq_mul_right hH_pos (hq.symm.trans hmul_f.symm)
  let π := QuotientAddGroup.mk' Hsub
  have h0_notMem_Sq : (0 : G ⧸ Hsub) ∉ S.image π := by
    rintro hmem
    obtain ⟨s, hs, hs0⟩ := mem_image.mp hmem
    have hsHsub : s ∈ Hsub := (QuotientAddGroup.eq_zero_iff s).mp hs0
    have hnsH : -s ∈ H := neg_mem_addStabilizer hS_ne ((hH_mem s).mpr hsHsub)
    have h0S : (0 : G) ∈ H + S := by
      rw [← neg_add_cancel s]
      exact add_mem_add hnsH hs
    rw [addStabilizer_add_eq_self hS_ne] at h0S
    exact h0_notMem_S h0S
  have hSq_sub : S.image π ⊆ univ.erase 0 := fun q hq ↦
    mem_erase.mpr ⟨fun hq0 ↦ h0_notMem_Sq (hq0 ▸ hq), mem_univ q⟩
  have hf_ge2 : 2 ≤ f := by
    have hSq_pos : 0 < #(S.image π) := (hS_ne.image π).card_pos
    have hSq_le : #(S.image π) ≤ f - 1 := by
      have hcard_erase : #(univ.erase (0 : G ⧸ Hsub)) = f - 1 := by
        rw [card_erase_of_mem (mem_univ _), card_univ, hf_card_quot]
      exact hcard_erase ▸ card_le_card hSq_sub
    omega
  have hS_card_le : #S ≤ (f - 1) * #H := by
    have hS_eq : #S = #(S.image π) * #H := by
      have h := card_add_addSubgroup_eq_card_image_add_card Hsub hH_mem S
      rwa [add_addStabilizer_eq_self hS_ne] at h
    have hSq_le : #(S.image π) ≤ f - 1 := by
      have hcard_erase : #(univ.erase (0 : G ⧸ Hsub)) = f - 1 := by
        rw [card_erase_of_mem (mem_univ _), card_univ, hf_card_quot]
      exact hcard_erase ▸ card_le_card hSq_sub
    rw [hS_eq]
    exact Nat.mul_le_mul_right #H hSq_le
  have hkneser := card_nsmul_add_nsmul_stabilizer_le hk hℓ hA_ne hA_ne.neg
  change k * #(A + H) + ℓ * #(-A + H) ≤ #S + (k + ℓ - 1) * #H at hkneser
  have hneg_H : -H = H := by
    ext x
    rw [mem_neg']
    exact ⟨fun hx ↦ by simpa using neg_mem_addStabilizer hS_ne hx, neg_mem_addStabilizer hS_ne⟩
  have hnegA_H : #(-A + H) = #(A + H) := by
    have heq : -(A + H) = -A + H := by rw [neg_add_rev, add_comm, hneg_H]
    rw [← heq, card_neg]
  rw [hnegA_H] at hkneser
  set m := #(A.image π)
  have hAH : #(A + H) = m * #H := card_add_addSubgroup_eq_card_image_add_card Hsub hH_mem A
  have hm_bound : (k + ℓ) * m ≤ (k + ℓ) + (f - 2) := by
    have hmul : ((k + ℓ) * m) * #H ≤ ((k + ℓ) + (f - 2)) * #H := by
      have hlhs : ((k + ℓ) * m) * #H = k * #(A + H) + ℓ * #(A + H) := by
        rw [hAH]; ring
      have hrhs : #S + (k + ℓ - 1) * #H ≤ ((k + ℓ) + (f - 2)) * #H := by
        have hsum : (f - 1) + (k + ℓ - 1) = (k + ℓ) + (f - 2) := by omega
        calc
          #S + (k + ℓ - 1) * #H ≤ (f - 1) * #H + (k + ℓ - 1) * #H :=
                Nat.add_le_add_right hS_card_le _
          _ = ((f - 1) + (k + ℓ - 1)) * #H := (add_mul _ _ _).symm
          _ = ((k + ℓ) + (f - 2)) * #H := by rw [hsum]
      exact (hlhs ▸ hkneser).trans hrhs
    exact Nat.le_of_mul_le_mul_right hmul hH_pos
  have hm_le_div : m ≤ 1 + (f - 2) / (k + ℓ) := by
    have hkℓ_pos : 0 < k + ℓ := by omega
    rw [Nat.le_iff_lt_add_one]
    have hdiv_lt : ((k + ℓ) + (f - 2)) / (k + ℓ) = 1 + (f - 2) / (k + ℓ) :=
      (Nat.add_div_left (f - 2) hkℓ_pos).trans (add_comm _ 1)
    have hm_le := Nat.div_le_div_right (c := k + ℓ) hm_bound
    rw [Nat.mul_div_cancel_left m hkℓ_pos, hdiv_lt] at hm_le
    omega
  have hA_le_AH : #A ≤ m * #H := by
    rw [← hAH]
    exact card_le_card fun a ha ↦ mem_add.mpr ⟨a, ha, 0, zero_mem_addStabilizer hS_ne, add_zero a⟩
  have hn_div_f : n / f = #H := by
    rw [← hmul_f, Nat.mul_div_cancel_left #H (by omega)]
  have hf_mem : f ∈ n.divisors.erase 1 :=
    mem_erase.mpr ⟨by omega, Nat.mem_divisors.mpr ⟨hf_dvd, by omega⟩⟩
  calc
    #A ≤ #H * m := by rwa [mul_comm] at hA_le_AH
    _ = (n / f) * m := by rw [hn_div_f]
    _ ≤ (n / f) * (1 + (f - 2) / (k + ℓ)) := Nat.mul_le_mul_left _ hm_le_div
    _ ≤ Nat.klFreeBound n k ℓ := by
          rw [Nat.klFreeBound_def]
          exact Finset.le_sup (f := fun d ↦ (n / d) * (1 + (d - 2) / (k + ℓ))) hf_mem

/-- **Bajnok–Hamidoune–Plagne `(k, ℓ)`-sum-free bound** (integer floor-maximum form on arbitrary
finite abelian groups): for `k, ℓ ≥ 1` and `A.IsKLFree k ℓ`,
`(#A : ℤ) ≤ max_{f ∣ |G|} (|G| / f) * (1 + ⌊((f : ℝ) - 2) / (k + ℓ)⌋)`. -/
theorem natCast_card_le_sup'_divisors_of_isKLFree {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) {A : Finset G} (hA : A.IsKLFree k ℓ) :
    (#A : ℤ) ≤
      (Fintype.card G).divisors.sup' (Nat.nonempty_divisors.mpr Fintype.card_ne_zero)
        (fun f ↦ ((Fintype.card G / f : ℕ) : ℤ) *
          (1 + ⌊((f : ℝ) - 2) / ((k + ℓ : ℕ) : ℝ)⌋)) := by
  rw [← Nat.coe_klFreeBound_eq_sup'_divisors Fintype.card_pos (by omega)]
  exact Int.ofNat_le.mpr (card_le_klFreeBound_of_isKLFree hk hℓ hA)

end Finset

namespace ZMod

/-- **Bajnok–Hamidoune–Plagne `(k, ℓ)`-sum-free bound** on `ZMod n` (`[NeZero n]`): for `k, ℓ ≥ 1`
and `A : Finset (ZMod n)` with `A.IsKLFree k ℓ`, `#A ≤ Nat.klFreeBound n k ℓ`. -/
theorem card_le_klFreeBound_of_isKLFree {n k ℓ : ℕ} [NeZero n] (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    {A : Finset (ZMod n)} (hA : A.IsKLFree k ℓ) :
    #A ≤ Nat.klFreeBound n k ℓ := by
  simpa [ZMod.card n] using Finset.card_le_klFreeBound_of_isKLFree hk hℓ hA

/-- **Bajnok–Hamidoune–Plagne `(k, ℓ)`-sum-free bound** on `ZMod n` (integer floor-maximum form):
`(#A : ℤ) ≤ max_{f ∣ n} (n / f) * (1 + ⌊((f : ℝ) - 2) / (k + ℓ)⌋)`. -/
theorem natCast_card_le_sup'_divisors_of_isKLFree {n k ℓ : ℕ} [NeZero n] (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ)
    {A : Finset (ZMod n)} (hA : A.IsKLFree k ℓ) :
    (#A : ℤ) ≤
      n.divisors.sup' (Nat.nonempty_divisors.mpr (NeZero.ne n))
        (fun f ↦ ((n / f : ℕ) : ℤ) * (1 + ⌊((f : ℝ) - 2) / ((k + ℓ : ℕ) : ℝ)⌋)) := by
  rw [← Nat.coe_klFreeBound_eq_sup'_divisors (Nat.pos_of_ne_zero (NeZero.ne n)) (by omega)]
  exact Int.ofNat_le.mpr (card_le_klFreeBound_of_isKLFree hk hℓ hA)

/-- **Smallest-prime-factor density bound** for `(k, ℓ)`-sum-free subsets of `ZMod n` (`n ≥ 2`,
`k, ℓ ≥ 1`): `(#A : ℝ) ≤ n * (1 / n.minFac + 1 / (k + ℓ))`. -/
theorem card_le_mul_inv_minFac_add_inv_of_isKLFree {n k ℓ : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
    (hℓ : 1 ≤ ℓ) {A : Finset (ZMod n)} (hA : A.IsKLFree k ℓ) :
    (#A : ℝ) ≤ (n : ℝ) * (1 / (n.minFac : ℝ) + 1 / ((k : ℝ) + (ℓ : ℝ))) := by
  have : NeZero n := ⟨by omega⟩
  have hbound : #A ≤ Nat.klFreeBound n k ℓ := card_le_klFreeBound_of_isKLFree hk hℓ hA
  have hmin_ge2 : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
  have hmin_pos : (0 : ℝ) < (n.minFac : ℝ) := by exact_mod_cast (show 0 < n.minFac by omega)
  have hkℓ_pos : (0 : ℝ) < (k : ℝ) + (ℓ : ℝ) := by positivity
  have hsup_real : (Nat.klFreeBound n k ℓ : ℝ) ≤
      (n : ℝ) * (1 / (n.minFac : ℝ) + 1 / ((k : ℝ) + (ℓ : ℝ))) := by
    rw [Nat.klFreeBound_def]
    rcases (n.divisors.erase 1).eq_empty_or_nonempty with hemp | hne
    · simp only [hemp, Finset.sup_empty, bot_eq_zero, Nat.cast_zero]
      positivity
    · obtain ⟨f, hf_mem, hf_eq⟩ := Finset.exists_mem_eq_sup (n.divisors.erase 1) hne
        (fun d ↦ (n / d) * (1 + (d - 2) / (k + ℓ)))
      rw [hf_eq]
      obtain ⟨hf_ne1, hf_div⟩ := Finset.mem_erase.mp hf_mem
      obtain ⟨hf_dvd, -⟩ := Nat.mem_divisors.mp hf_div
      have hf_pos_nat : 0 < f := Nat.pos_of_mem_divisors hf_div
      have hf_ge2 : 2 ≤ f := by omega
      have hf_pos : (0 : ℝ) < (f : ℝ) := by exact_mod_cast hf_pos_nat
      have hmin_le_f : (n.minFac : ℝ) ≤ (f : ℝ) := by
        exact_mod_cast Nat.minFac_le_of_dvd hf_ge2 hf_dvd
      have hdiv_cast : ((n / f : ℕ) : ℝ) = (n : ℝ) / (f : ℝ) := Nat.cast_div hf_dvd hf_pos.ne'
      have hquot_le : (((f - 2) / (k + ℓ) : ℕ) : ℝ) ≤ (f : ℝ) / ((k : ℝ) + (ℓ : ℝ)) := by
        rw [le_div_iff₀ hkℓ_pos]
        have h1 : ((f - 2) / (k + ℓ)) * (k + ℓ) ≤ f :=
          (Nat.div_mul_le_self (f - 2) (k + ℓ)).trans (Nat.sub_le f 2)
        have hcast : ((((f - 2) / (k + ℓ)) * (k + ℓ) : ℕ) : ℝ) ≤ (f : ℝ) := by
          exact_mod_cast h1
        simpa [Nat.cast_mul, Nat.cast_add] using hcast
      push_cast
      rw [hdiv_cast]
      calc
        (n : ℝ) / (f : ℝ) * (1 + (((f - 2) / (k + ℓ) : ℕ) : ℝ))
            ≤ (n : ℝ) / (f : ℝ) * (1 + (f : ℝ) / ((k : ℝ) + (ℓ : ℝ))) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (n : ℝ) * (1 / (f : ℝ) + 1 / ((k : ℝ) + (ℓ : ℝ))) := by
              field_simp
        _ ≤ (n : ℝ) * (1 / (n.minFac : ℝ) + 1 / ((k : ℝ) + (ℓ : ℝ))) := by
              refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
              exact add_le_add_left (one_div_le_one_div_of_le hmin_pos hmin_le_f) _
  exact (Nat.cast_le.mpr hbound).trans hsup_real

/-- **Divisor-minimum `(2 * k, 1)`-sum-free density bound** on `ZMod n` (`n ≥ 2`): for every
`k : ℕ` and every `(2 * k, 1)`-sum-free subset `A : Finset (ZMod n)`,
`(#A : ℝ) ≤ n * (1 / n.minFac + 1 / (2 * k + 1))`. -/
theorem card_le_mul_inv_minFac_add_inv_two_mul_add_one {n k : ℕ} (hn : 2 ≤ n)
    {A : Finset (ZMod n)} (hA : A.IsKLFree (2 * k) 1) :
    (#A : ℝ) ≤ (n : ℝ) * (1 / (n.minFac : ℝ) + 1 / (2 * (k : ℝ) + 1)) := by
  cases k with
  | zero =>
    have : NeZero n := ⟨by omega⟩
    have hcard : (#A : ℝ) ≤ (n : ℝ) := by
      have hle : #A ≤ Fintype.card (ZMod n) := Finset.card_le_univ A
      rw [ZMod.card n] at hle
      exact_mod_cast hle
    have hmin_nonneg : (0 : ℝ) ≤ 1 / (n.minFac : ℝ) := by positivity
    simp only [Nat.cast_zero, mul_zero, zero_add, div_one]
    nlinarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
  | succ r =>
    have h := card_le_mul_inv_minFac_add_inv_of_isKLFree hn (show 1 ≤ 2 * (r + 1) by omega)
      le_rfl hA
    simpa [Nat.cast_mul, Nat.cast_add] using h

/-- Tightness witness on `ZMod 6` (`(2, 1)`-sum-free): `A = {1, 3, 5}` attains
`#A = 3 = Nat.klFreeBound 6 2 1` via the index-`2` divisor `f = 2`. -/
theorem exists_isKLFree_card_eq_klFreeBound_six :
    ∃ A : Finset (ZMod 6),
      Nontrivial (ZMod 6) ∧ A.IsKLFree 2 1 ∧ #A = 3 ∧ #A = Nat.klFreeBound 6 2 1 :=
  ⟨{1, 3, 5}, ⟨⟨0, 1, by decide⟩⟩, by decide, by decide, by decide⟩

/-- Tightness witness on `ZMod 7` (`(4, 1)`-sum-free): `A = {2, 5}` attains
`#A = 2 = Nat.klFreeBound 7 4 1` via the full-order divisor `f = 7`. -/
theorem exists_isKLFree_card_eq_klFreeBound_seven :
    ∃ A : Finset (ZMod 7),
      Nontrivial (ZMod 7) ∧ A.IsKLFree 4 1 ∧ #A = 2 ∧ #A = Nat.klFreeBound 7 4 1 :=
  ⟨{2, 5}, ⟨⟨0, 1, by decide⟩⟩, by decide, by decide, by decide⟩

end ZMod

/-! ### 3. Hyers–Ulam–Ruzsa approximate homomorphism stability -/

namespace AddMonoidHom

section BanachHyers

variable {G E : Type*} [AddCommMonoid G] [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma dist_hyers_succ {φ : G → E} {ε : ℝ}
    (hφ : ∀ x y : G, ‖φ (x + y) - φ x - φ y‖ ≤ ε) (x : G) (n : ℕ) :
    dist (((2 : ℝ)⁻¹ ^ n) • φ ((2 ^ n) • x))
      (((2 : ℝ)⁻¹ ^ (n + 1)) • φ ((2 ^ (n + 1)) • x)) ≤ ε / 2 / 2 ^ n := by
  rw [dist_eq_norm]
  set y := (2 ^ n) • x
  have hy : (2 ^ (n + 1)) • x = y + y := by
    rw [pow_succ, mul_two, add_nsmul]
  rw [hy]
  have htwo : ((2 : ℝ)⁻¹ ^ n) • φ y = ((2 : ℝ)⁻¹ ^ (n + 1)) • (φ y + φ y) := by
    have hpow : (2 : ℝ)⁻¹ ^ n = (2 : ℝ)⁻¹ ^ (n + 1) * 2 := by rw [pow_succ]; ring
    rw [hpow, mul_smul, two_smul]
  have hdiff : ((2 : ℝ)⁻¹ ^ n) • φ y - ((2 : ℝ)⁻¹ ^ (n + 1)) • φ (y + y) =
      -(((2 : ℝ)⁻¹ ^ (n + 1)) • (φ (y + y) - φ y - φ y)) := by
    rw [htwo]
    module
  rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc
    (2 : ℝ)⁻¹ ^ (n + 1) * ‖φ (y + y) - φ y - φ y‖
        ≤ (2 : ℝ)⁻¹ ^ (n + 1) * ε :=
          mul_le_mul_of_nonneg_left (hφ y y) (by positivity)
    _ = ε / 2 / 2 ^ n := by
          rw [pow_succ, inv_pow]
          ring

variable [CompleteSpace E]

private lemma tendsto_hyers_seq {φ : G → E} {ε : ℝ}
    (hφ : ∀ x y : G, ‖φ (x + y) - φ x - φ y‖ ≤ ε) (x : G) :
    Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹ ^ n) • φ ((2 ^ n) • x)) atTop
      (𝓝 (limUnder atTop fun n : ℕ ↦ ((2 : ℝ)⁻¹ ^ n) • φ ((2 ^ n) • x))) :=
  (cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric_two (dist_hyers_succ hφ x))).choose_spec.limUnder_eq ▸
    (cauchySeq_tendsto_of_complete
      (cauchySeq_of_le_geometric_two (dist_hyers_succ hφ x))).choose_spec

/-- **Hyers homomorphism** associated to an `ε`-approximately additive map `φ : G → E` from a
commutative additive monoid `G` into a real Banach space `E`, defined pointwise by the dyadic
limit `x ↦ lim_{n → ∞} 2⁻ⁿ • φ (2ⁿ • x)`. -/
noncomputable def ofApproxAdd (φ : G → E) (ε : ℝ)
    (hφ : ∀ x y : G, ‖φ (x + y) - φ x - φ y‖ ≤ ε) : G →+ E where
  toFun x := limUnder atTop fun n : ℕ ↦ ((2 : ℝ)⁻¹ ^ n) • φ ((2 ^ n) • x)
  map_zero' := by
    have h0_bound : ‖φ 0‖ ≤ ε := by
      have h := hφ 0 0
      simpa [sub_self] using h
    have htend : Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹ ^ n) • φ ((2 ^ n) • (0 : G))) atTop (𝓝 0) := by
      simp only [nsmul_zero]
      have hconst : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) atTop (𝓝 (0 : ℝ)) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
      simpa using hconst.smul_const (φ 0)
    exact htend.limUnder_eq
  map_add' x y := by
    have hx := tendsto_hyers_seq hφ x
    have hy := tendsto_hyers_seq hφ y
    have hxy := tendsto_hyers_seq hφ (x + y)
    have hdiff_zero : Tendsto (fun n : ℕ ↦
        ((2 : ℝ)⁻¹ ^ n) • φ ((2 ^ n) • (x + y)) -
          (((2 : ℝ)⁻¹ ^ n) • φ ((2 ^ n) • x) + ((2 : ℝ)⁻¹ ^ n) • φ ((2 ^ n) • y)))
        atTop (𝓝 0) := by
      have hε : 0 ≤ ε := le_trans (norm_nonneg _) (hφ 0 0)
      refine squeeze_zero_norm (fun n ↦ ?_)
        (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
          (by positivity : (0 : ℝ) ≤ 2⁻¹) (by norm_num)).mul_const ε)
      have hsmul : ((2 : ℝ)⁻¹ ^ n) • φ ((2 ^ n) • (x + y)) -
          (((2 : ℝ)⁻¹ ^ n) • φ ((2 ^ n) • x) + ((2 : ℝ)⁻¹ ^ n) • φ ((2 ^ n) • y)) =
          ((2 : ℝ)⁻¹ ^ n) • (φ ((2 ^ n) • x + (2 ^ n) • y) -
            φ ((2 ^ n) • x) - φ ((2 ^ n) • y)) := by
        rw [nsmul_add]
        module
      rw [hsmul, norm_smul, Real.norm_of_nonneg (by positivity), inv_pow]
      exact mul_le_mul_of_nonneg_left (hφ _ _) (by positivity)
    have hsum : Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹ ^ n) • φ ((2 ^ n) • (x + y))) atTop
        (𝓝 (limUnder atTop (fun n : ℕ ↦ ((2 : ℝ)⁻¹ ^ n) • φ ((2 ^ n) • x)) +
          limUnder atTop (fun n : ℕ ↦ ((2 : ℝ)⁻¹ ^ n) • φ ((2 ^ n) • y)))) := by
      simpa using hdiff_zero.add (hx.add hy)
    exact tendsto_nhds_unique hxy hsum

/-- Definitional pointwise formula for `AddMonoidHom.ofApproxAdd`. -/
theorem ofApproxAdd_def (φ : G → E) (ε : ℝ)
    (hφ : ∀ x y : G, ‖φ (x + y) - φ x - φ y‖ ≤ ε) (x : G) :
    ofApproxAdd φ ε hφ x =
      limUnder atTop fun n : ℕ ↦ ((2 : ℝ)⁻¹ ^ n) • φ ((2 ^ n) • x) :=
  rfl

/-- The dyadic sequence `2⁻ⁿ • φ (2ⁿ • x)` converges to `ofApproxAdd φ ε hφ x`. -/
theorem tendsto_ofApproxAdd (φ : G → E) (ε : ℝ)
    (hφ : ∀ x y : G, ‖φ (x + y) - φ x - φ y‖ ≤ ε) (x : G) :
    Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹ ^ n) • φ ((2 ^ n) • x)) atTop
      (𝓝 (ofApproxAdd φ ε hφ x)) :=
  tendsto_hyers_seq hφ x

/-- **Hyers error bound**: `‖φ x - ofApproxAdd φ ε hφ x‖ ≤ ε` for every `x : G`. -/
theorem norm_sub_ofApproxAdd_le (φ : G → E) (ε : ℝ)
    (hφ : ∀ x y : G, ‖φ (x + y) - φ x - φ y‖ ≤ ε) (x : G) :
    ‖φ x - ofApproxAdd φ ε hφ x‖ ≤ ε := by
  have h := dist_le_of_le_geometric_two_of_tendsto₀ (dist_hyers_succ hφ x)
    (tendsto_ofApproxAdd φ ε hφ x)
  simpa [dist_eq_norm] using h

/-- **Uniqueness of the Hyers homomorphism**: any additive monoid homomorphism `ψ : G →+ E` whose
uniform distance from `φ` is bounded by some constant `C` equals `ofApproxAdd φ ε hφ`. -/
theorem eq_ofApproxAdd_of_norm_sub_le {φ : G → E} {ε C : ℝ}
    (hφ : ∀ x y : G, ‖φ (x + y) - φ x - φ y‖ ≤ ε) {ψ : G →+ E}
    (hψ : ∀ x : G, ‖φ x - ψ x‖ ≤ C) :
    ψ = ofApproxAdd φ ε hφ := by
  ext x
  suffices h0 : ‖ψ x - ofApproxAdd φ ε hφ x‖ = 0 by
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  apply le_antisymm _ (norm_nonneg _)
  by_contra hpos
  push Not at hpos
  obtain ⟨m, hm⟩ := exists_nat_gt ((C + ε) / ‖ψ x - ofApproxAdd φ ε hφ x‖)
  have hm_pos_real : (0 : ℝ) < (m : ℝ) := by
    have hε : 0 ≤ ε := le_trans (norm_nonneg _) (hφ 0 0)
    have hC : 0 ≤ C := le_trans (norm_nonneg _) (hψ 0)
    exact lt_of_le_of_lt (div_nonneg (add_nonneg hC hε) hpos.le) hm
  have hmul_gt : C + ε < (m : ℝ) * ‖ψ x - ofApproxAdd φ ε hφ x‖ :=
    (div_lt_iff₀ hpos).mp hm
  have hmul_le : (m : ℝ) * ‖ψ x - ofApproxAdd φ ε hφ x‖ ≤ C + ε := by
    have hnsmul : ‖ψ (m • x) - ofApproxAdd φ ε hφ (m • x)‖ =
        (m : ℝ) * ‖ψ x - ofApproxAdd φ ε hφ x‖ := by
      rw [map_nsmul, map_nsmul, ← nsmul_sub, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul,
        Real.norm_of_nonneg (Nat.cast_nonneg m)]
    rw [← hnsmul]
    calc
      ‖ψ (m • x) - ofApproxAdd φ ε hφ (m • x)‖
          = ‖(φ (m • x) - ofApproxAdd φ ε hφ (m • x)) - (φ (m • x) - ψ (m • x))‖ := by abel_nf
      _ ≤ ‖φ (m • x) - ofApproxAdd φ ε hφ (m • x)‖ + ‖φ (m • x) - ψ (m • x)‖ :=
            norm_sub_le _ _
      _ ≤ ε + C := add_le_add (norm_sub_ofApproxAdd_le φ ε hφ (m • x)) (hψ (m • x))
      _ = C + ε := add_comm _ _
  linarith

/-- **Hyers–Ulam stability theorem**: for any commutative additive monoid `G`, real Banach space
`E`, and map `φ : G → E` satisfying `‖φ (x + y) - φ x - φ y‖ ≤ ε` for all `x, y : G`, there exists
a unique `ψ : G →+ E` such that `‖φ x - ψ x‖ ≤ ε` for all `x : G`. -/
theorem existsUnique_norm_sub_le {φ : G → E} {ε : ℝ}
    (hφ : ∀ x y : G, ‖φ (x + y) - φ x - φ y‖ ≤ ε) :
    ∃! ψ : G →+ E, ∀ x : G, ‖φ x - ψ x‖ ≤ ε :=
  ⟨ofApproxAdd φ ε hφ, norm_sub_ofApproxAdd_le φ ε hφ,
    fun _ hψ ↦ eq_ofApproxAdd_of_norm_sub_le hφ hψ⟩

end BanachHyers

section RealHyers

variable {G : Type*} [AddCommMonoid G]

/-- **Real-valued Hyers–Ulam stability** (unique existence): for any commutative additive monoid
`G` and `φ : G → ℝ` with `|φ (x + y) - φ x - φ y| ≤ ε`, there is a unique `ψ : G →+ ℝ` such that
`|φ x - ψ x| ≤ ε` for all `x : G`. -/
theorem existsUnique_abs_sub_le {φ : G → ℝ} {ε : ℝ}
    (hφ : ∀ x y : G, |φ (x + y) - φ x - φ y| ≤ ε) :
    ∃! ψ : G →+ ℝ, ∀ x : G, |φ x - ψ x| ≤ ε := by
  simpa only [Real.norm_eq_abs] using
    existsUnique_norm_sub_le (E := ℝ) (φ := φ) (ε := ε) (by simpa only [Real.norm_eq_abs] using hφ)

/-- **Real-valued Hyers–Ulam stability**: for any commutative additive monoid `G` and `φ : G → ℝ`
with `|φ (x + y) - φ x - φ y| ≤ ε`, there exists `ψ : G →+ ℝ` such that `|φ x - ψ x| ≤ ε` for all
`x : G`. -/
theorem exists_abs_sub_le {φ : G → ℝ} {ε : ℝ}
    (hφ : ∀ x y : G, |φ (x + y) - φ x - φ y| ≤ ε) :
    ∃ ψ : G →+ ℝ, ∀ x : G, |φ x - ψ x| ≤ ε :=
  (existsUnique_abs_sub_le hφ).exists

end RealHyers

section TorsionAndFinite

/-- Every additive monoid homomorphism from a torsion additive monoid `G` (`IsAddTorsion G`) into a
real vector space `V` is identically zero. -/
theorem eq_zero_of_isAddTorsion {G V : Type*} [AddMonoid G] [AddCommGroup V] [Module ℝ V]
    (htors : IsAddTorsion G) (ψ : G →+ V) :
    ψ = 0 := by
  ext x
  obtain ⟨n, hn_pos, hnx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (htors x)
  have hnsmul : (n : ℝ) • ψ x = 0 := by
    rw [Nat.cast_smul_eq_nsmul, ← map_nsmul, hnx, map_zero]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  simpa [hn_ne] using congrArg ((n : ℝ)⁻¹ • ·) hnsmul

/-- On a torsion commutative additive monoid `G` (`IsAddTorsion G`), any map `φ : G → E` into a
real Banach space with `‖φ (x + y) - φ x - φ y‖ ≤ ε` satisfies `‖φ x‖ ≤ ε` for all `x : G`. -/
theorem norm_le_of_isAddTorsion {G E : Type*} [AddCommMonoid G] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (htors : IsAddTorsion G) {φ : G → E} {ε : ℝ}
    (hφ : ∀ x y : G, ‖φ (x + y) - φ x - φ y‖ ≤ ε) (x : G) :
    ‖φ x‖ ≤ ε := by
  have h := norm_sub_ofApproxAdd_le φ ε hφ x
  rw [eq_zero_of_isAddTorsion htors (ofApproxAdd φ ε hφ), zero_apply, sub_zero] at h
  exact h

/-- Real-valued torsion corollary of Hyers's theorem: if `IsAddTorsion G` and
`|φ (x + y) - φ x - φ y| ≤ ε`, then `|φ x| ≤ ε` for all `x : G`. -/
theorem abs_le_of_isAddTorsion {G : Type*} [AddCommMonoid G] (htors : IsAddTorsion G)
    {φ : G → ℝ} {ε : ℝ} (hφ : ∀ x y : G, |φ (x + y) - φ x - φ y| ≤ ε) (x : G) :
    |φ x| ≤ ε := by
  simpa only [Real.norm_eq_abs] using
    norm_le_of_isAddTorsion (E := ℝ) htors (by simpa only [Real.norm_eq_abs] using hφ) x

/-- **Ruzsa's finite-group averaging bound** (seminormed vector-space form): for any (not
necessarily commutative) finite additive group `G`, seminormed real vector space `E`, and map
`φ : G → E` satisfying `‖φ (x + y) - φ x - φ y‖ ≤ ε` for all `x, y : G`, one has `‖φ x‖ ≤ ε` for
every `x : G`. -/
theorem norm_le_of_norm_add_sub_le_of_finite {G E : Type*} [AddGroup G] [Finite G]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {φ : G → E} {ε : ℝ}
    (hφ : ∀ x y : G, ‖φ (x + y) - φ x - φ y‖ ≤ ε) (x : G) :
    ‖φ x‖ ≤ ε := by
  let _ := Fintype.ofFinite G
  have hshift : ∑ y : G, φ (x + y) = ∑ y : G, φ y :=
    Equiv.sum_comp (Equiv.addLeft x) φ
  have hident : (Fintype.card G : ℝ) • φ x = ∑ y : G, -(φ (x + y) - φ x - φ y) := by
    have hterm : ∀ y : G, -(φ (x + y) - φ x - φ y) = φ x + φ y - φ (x + y) := fun y ↦ by abel
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, hshift, add_sub_cancel_right, Nat.cast_smul_eq_nsmul]
  have hcard_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hmul : (Fintype.card G : ℝ) * ‖φ x‖ ≤ (Fintype.card G : ℝ) * ε := by
    calc
      (Fintype.card G : ℝ) * ‖φ x‖
          = ‖(Fintype.card G : ℝ) • φ x‖ := by
              rw [norm_smul, Real.norm_of_nonneg hcard_pos.le]
      _ = ‖∑ y : G, -(φ (x + y) - φ x - φ y)‖ := by rw [hident]
      _ ≤ ∑ y : G, ‖-(φ (x + y) - φ x - φ y)‖ := norm_sum_le _ _
      _ = ∑ y : G, ‖φ (x + y) - φ x - φ y‖ := by simp only [norm_neg]
      _ ≤ ∑ _y : G, ε := Finset.sum_le_sum fun y _ ↦ hφ x y
      _ = (Fintype.card G : ℝ) * ε := by simp
  exact le_of_mul_le_mul_left hmul hcard_pos

/-- **Ruzsa's finite-group averaging bound** (real-valued form): for any finite additive group `G`
and `φ : G → ℝ` satisfying `|φ (x + y) - φ x - φ y| ≤ ε` for all `x, y : G`, one has `|φ x| ≤ ε`
for every `x : G`. -/
theorem abs_le_of_abs_add_sub_le_of_finite {G : Type*} [AddGroup G] [Finite G]
    {φ : G → ℝ} {ε : ℝ} (hφ : ∀ x y : G, |φ (x + y) - φ x - φ y| ≤ ε) (x : G) :
    |φ x| ≤ ε := by
  simpa only [Real.norm_eq_abs] using
    norm_le_of_norm_add_sub_le_of_finite (E := ℝ) (by simpa only [Real.norm_eq_abs] using hφ) x

end TorsionAndFinite

section StabilityWitnesses

/-- Sharpness witness on `ZMod 5`: the constant map `φ x = 1` satisfies
`|φ (x + y) - φ x - φ y| ≤ 1` for all `x, y` and attains `|φ x| = 1` everywhere, showing the bound
`ε` in `abs_le_of_abs_add_sub_le_of_finite` cannot be improved. -/
theorem exists_approx_add_tight_zmod_five :
    ∃ φ : ZMod 5 → ℝ,
      Nontrivial (ZMod 5) ∧
      (∀ x y : ZMod 5, |φ (x + y) - φ x - φ y| ≤ 1) ∧
      (∀ x : ZMod 5, |φ x| = 1) :=
  ⟨fun _ ↦ 1, ⟨⟨0, 1, by decide⟩⟩, fun _ _ ↦ by norm_num, fun _ ↦ by norm_num⟩

/-- Hypothesis-sharpness witness on `ℤ`: the affine map `φ n = 2 * n + 1` satisfies
`|φ (m + n) - φ m - φ n| = 1 ≤ 1` and has nonzero Hyers homomorphism `ψ n = 2 * n`, while `φ` is
unbounded (`¬ ∀ n : ℤ, |φ n| ≤ 1`), showing torsion/finiteness is essential to conclude
`|φ x| ≤ ε`. -/
theorem exists_approx_add_unbounded_int :
    ∃ (φ : ℤ → ℝ) (ψ : ℤ →+ ℝ),
      Nontrivial ℤ ∧
      (∀ m n : ℤ, |φ (m + n) - φ m - φ n| ≤ 1) ∧
      (∀ n : ℤ, |φ n - ψ n| = 1) ∧
      ψ ≠ 0 ∧
      ¬ (∀ n : ℤ, |φ n| ≤ 1) := by
  refine ⟨fun n : ℤ ↦ 2 * (n : ℝ) + 1,
    { toFun := fun n : ℤ ↦ 2 * (n : ℝ)
      map_zero' := by simp
      map_add' := fun m n ↦ by push_cast; ring },
    inferInstance, ?_, ?_, ?_, ?_⟩
  · intro m n
    have : 2 * ((m + n : ℤ) : ℝ) + 1 - (2 * (m : ℝ) + 1) - (2 * (n : ℝ) + 1) = -1 := by
      push_cast; ring
    rw [this]
    norm_num
  · intro n
    change |2 * (n : ℝ) + 1 - 2 * (n : ℝ)| = 1
    ring_nf
    norm_num
  · intro h0
    have := DFunLike.congr_fun h0 (1 : ℤ)
    norm_num at this
  · intro hbdd
    have h1 := hbdd 1
    norm_num at h1

end StabilityWitnesses

end AddMonoidHom
