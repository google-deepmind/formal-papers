module

public import PaperLib.GroupTheory.SubgroupGrowth.PolynomialGrowth

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Int.GCD

/-!
# Rational Fitting Decomposition and Unipotent Central Flags on Torsion-Free Abelian Factors

This module develops the rational linear-algebraic input for the good-prime splitting theorem:
for a group `G` with normal subgroups `F ≤ H ◁ G` where `[H, H] ≤ F` and `U₀ ≤ U₁ ≤ F` are
`G`-normal subgroups with `U₁ / U₀` torsion-free finitely generated abelian centralized by `F`,
the conjugation action of `H / F` on `(U₁ / U₀) ⊗ ℚ` splits into a `G`-invariant unipotent
subspace (admitting an `H`-central complete flag) and finitely many ranges of `(T_m - I)^d` on
which `T_m - I` is surjective. Clearing denominators yields an explicit uniform denominator bound
for good primes (`PaperLib.exists_good_prime_layer`).

## Main declarations

* `PaperLib.upperCentralSeries_torsionFree_step`: upper central quotients of a torsion-free
  nilpotent group are torsion-free.
* `PaperLib.exists_good_prime_layer`: extracts the `G`-invariant unipotent sublayer with an
  `H`-central cyclic filtration, the complementary `H`-invariant sublayers, and positive integer
  denominators `D` and `δ m`.

## References

* D. Segal, *Words: Notes on Verbal Width in Groups*, LMS Lecture Note Series 361,
  Cambridge Univ. Press, 2009, Ch. 4.
* D. J. S. Robinson, *A Course in the Theory of Groups*, 2nd ed., GTM 80, Springer, 1996,
  Ch. 5 & Ch. 9.
-/

public section

open scoped commutatorElement

namespace PaperLib

section UpperCentralHelpers

/-- In a torsion-free group `F`, every upper central quotient
`upperCentralSeries F (n + 1) / upperCentralSeries F n` is torsion-free. -/
theorem upperCentralSeries_torsionFree_step {F : Type*} [Group F]
    (htf : ∀ x : F, ∀ k : ℕ, 0 < k → x ^ k = 1 → x = 1) :
    ∀ (n : ℕ) (x : F), x ∈ Subgroup.upperCentralSeries F (n + 1) →
      ∀ k : ℕ, 0 < k → x ^ k ∈ Subgroup.upperCentralSeries F n →
        x ∈ Subgroup.upperCentralSeries F n := by
  intro n
  induction n with
  | zero =>
    intro x _ k hk hxk
    rw [Subgroup.upperCentralSeries_zero, Subgroup.mem_bot] at hxk ⊢
    exact htf x k hk hxk
  | succ n ih =>
    intro x hx k hk hxk
    rw [Subgroup.mem_upperCentralSeries_succ_iff]
    intro g
    have hcomm_in : ⁅x, g⁆ ∈ Subgroup.upperCentralSeries F (n + 1) :=
      Subgroup.mem_upperCentralSeries_succ_iff.mp hx g
    have hpow_mod : ⁅x, g⁆ ^ k ∈ Subgroup.upperCentralSeries F n := by
      let Z := Subgroup.upperCentralSeries F n
      have hZn : Z.Normal := inferInstance
      let π : F →* F ⧸ Z := QuotientGroup.mk' Z
      have hcent : ∀ y : F ⧸ Z, π ⁅x, g⁆ * y = y * π ⁅x, g⁆ := fun y ↦ by
        obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective y
        rw [← commutatorElement_eq_one_iff_mul_comm]
        change QuotientGroup.mk ⁅⁅x, g⁆, u⁆ = (1 : F ⧸ Z)
        rw [QuotientGroup.eq_one_iff]
        exact Subgroup.mem_upperCentralSeries_succ_iff.mp hcomm_in u
      have hq_pow : ∀ m : ℕ, π ⁅x ^ m, g⁆ = π ⁅x, g⁆ ^ m := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          have hstep : ⁅x ^ (m + 1), g⁆ = (x ^ m * ⁅x, g⁆ * (x ^ m)⁻¹) * ⁅x ^ m, g⁆ := by
            simp only [pow_succ, commutatorElement_def]; group
          rw [hstep, map_mul, map_mul, map_mul, map_inv, ← hcent (π (x ^ m)),
            mul_inv_cancel_right, ihm, pow_succ']
      have hxk_q : π ⁅x ^ k, g⁆ = 1 := by
        change QuotientGroup.mk ⁅x ^ k, g⁆ = (1 : F ⧸ Z)
        rw [QuotientGroup.eq_one_iff]
        exact Subgroup.mem_upperCentralSeries_succ_iff.mp hxk g
      have h1 : π (⁅x, g⁆ ^ k) = 1 := by rw [map_pow, ← hq_pow k, hxk_q]
      rwa [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h1
    exact ih ⁅x, g⁆ hcomm_in k hk hpow_mod

end UpperCentralHelpers

section RationalLinearAlgebra

/-- Any finitely generated additive subgroup of `(ℚ, +)` is cyclic. -/
private theorem fg_addSubgroup_rat_isCyclic (S : Finset ℚ) :
    ∃ g : ℚ, AddSubgroup.closure (S : Set ℚ) = AddSubgroup.zmultiples g := by
  classical
  let M : ℕ := ∏ q ∈ S, q.den
  have hM_pos : 0 < M := Finset.prod_pos fun q _ ↦ q.den_pos
  have hM_ne : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
  -- Every q ∈ S has M * q ∈ ℤ!
  have hmem_int : ∀ q ∈ S, ∃ z : ℤ, (z : ℚ) = (M : ℚ) * q := fun q hq ↦ by
    have hdvd : q.den ∣ M := Finset.dvd_prod_of_mem (fun r : ℚ ↦ r.den) hq
    obtain ⟨t, ht⟩ := hdvd
    refine ⟨q.num * (t : ℤ), ?_⟩
    have hq_eq : (q.num : ℚ) = q * (q.den : ℚ) := by
      have := Rat.mul_den_eq_num q; linarith
    push_cast [ht]
    rw [hq_eq]; ring
  let Z : AddSubgroup ℤ :=
    AddSubgroup.closure {z : ℤ | (z : ℚ) / (M : ℚ) ∈ AddSubgroup.closure (S : Set ℚ)}
  have hZcyc : IsAddCyclic Z := AddSubgroup.isAddCyclic Z
  obtain ⟨⟨d, hdZ⟩, hd⟩ := IsAddCyclic.exists_generator (α := Z)
  refine ⟨(d : ℚ) / (M : ℚ), le_antisymm ?_ ?_⟩
  · rw [AddSubgroup.closure_le]
    intro q hq
    obtain ⟨z, hz⟩ := hmem_int q hq
    have hzZ : z ∈ Z := AddSubgroup.subset_closure (by
      change (z : ℚ) / (M : ℚ) ∈ AddSubgroup.closure (S : Set ℚ)
      rw [hz, mul_div_cancel_left₀ q hM_ne]
      exact AddSubgroup.subset_closure hq)
    obtain ⟨k, hk⟩ := hd ⟨z, hzZ⟩
    have hzk : k • d = z := congrArg Subtype.val hk
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨k, ?_⟩
    have hq_eq : q = ((k • d : ℤ) : ℚ) / (M : ℚ) := by
      rw [hzk, hz, mul_div_cancel_left₀ q hM_ne]
    rw [hq_eq, zsmul_eq_mul, zsmul_eq_mul, Int.cast_mul, mul_div_assoc]; simp
  · rw [AddSubgroup.zmultiples_le]
    let Z' : AddSubgroup ℤ :=
      { carrier := {z : ℤ | (z : ℚ) / (M : ℚ) ∈ AddSubgroup.closure (S : Set ℚ)}
        zero_mem' := by simp
        add_mem' := fun {a b} ha hb ↦ by
          change ((a + b : ℤ) : ℚ) / (M : ℚ) ∈ AddSubgroup.closure (S : Set ℚ)
          rw [Int.cast_add, add_div]
          exact AddSubgroup.add_mem _ ha hb
        neg_mem' := fun {a} ha ↦ by
          change ((-a : ℤ) : ℚ) / (M : ℚ) ∈ AddSubgroup.closure (S : Set ℚ)
          rw [Int.cast_neg, neg_div]
          exact AddSubgroup.neg_mem _ ha }
    have hle : Z ≤ Z' := by rw [AddSubgroup.closure_le]; intro _ h; exact h
    exact hle hdZ

/-- Single-operator Fitting decomposition over `ℚ`: for any endomorphism `f` of a finite-dimensional
`ℚ`-vector space `V` with `d = finrank ℚ V`, `ker(f^d) ⊔ range(f^d) = ⊤` and `f` is surjective on
`range(f^d)`. -/
private theorem single_fitting_decomp {V : Type*} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (f : V →ₗ[ℚ] V) :
    let d := Module.finrank ℚ V
    LinearMap.ker (f ^ d) ⊔ LinearMap.range (f ^ d) = ⊤ ∧
      ∀ w ∈ LinearMap.range (f ^ d), ∃ w' ∈ LinearMap.range (f ^ d), f w' = w := by
  intro d
  have hker2 : LinearMap.ker (f ^ (d + d)) = LinearMap.ker (f ^ d) :=
    Module.End.ker_pow_eq_ker_pow_finrank_of_le (by omega)
  have hker1 : LinearMap.ker (f ^ (d + 1)) = LinearMap.ker (f ^ d) :=
    Module.End.ker_pow_eq_ker_pow_finrank_of_le (by omega)
  have hinf : LinearMap.ker (f ^ d) ⊓ LinearMap.range (f ^ d) = ⊥ := by
    rw [eq_bot_iff]
    rintro v ⟨hvker, u, rfl⟩
    rw [Submodule.mem_bot]
    have h2 : u ∈ LinearMap.ker (f ^ (d + d)) := by
      rw [LinearMap.mem_ker, pow_add, mul_apply_eq_comp]
      exact hvker
    rw [hker2, LinearMap.mem_ker] at h2
    exact h2
  have hsup : LinearMap.ker (f ^ d) ⊔ LinearMap.range (f ^ d) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.ker (f ^ d)) (LinearMap.range (f ^ d))
    rw [hinf, finrank_bot, add_zero] at hsum
    have hrn := LinearMap.finrank_range_add_finrank_ker (f ^ d)
    omega
  have hrng_eq : LinearMap.range (f ^ (d + 1)) = LinearMap.range (f ^ d) := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨u, rfl⟩
      rw [pow_succ, mul_apply_eq_comp]
      exact ⟨f u, rfl⟩
    · have h1 := LinearMap.finrank_range_add_finrank_ker (f ^ (d + 1))
      have h2 := LinearMap.finrank_range_add_finrank_ker (f ^ d)
      rw [hker1] at h1
      omega
  refine ⟨hsup, fun w hw ↦ ?_⟩
  rw [← hrng_eq] at hw
  obtain ⟨u, rfl⟩ := hw
  refine ⟨(f ^ d) u, ⟨u, rfl⟩, ?_⟩
  rw [pow_succ', mul_apply_eq_comp]

/-- Multi-operator Fitting decomposition for pairwise commuting endomorphisms over `ℚ`. -/
private theorem commuting_fitting_decomp {V : Type*} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] {k : ℕ} (T : Fin k → (V →ₗ[ℚ] V))
    (hcomm : ∀ m₁ m₂ : Fin k, T m₁ * T m₂ = T m₂ * T m₁) :
    let d := Module.finrank ℚ V
    (⨅ m : Fin k, LinearMap.ker (T m ^ d)) ⊔ (⨆ m : Fin k, LinearMap.range (T m ^ d)) = ⊤ := by
  intro d
  have haux : ∀ (n : ℕ) (S : Submodule ℚ V) (Ts : Fin n → (V →ₗ[ℚ] V)),
      (∀ i j, Ts i * Ts j = Ts j * Ts i) →
      (∀ i, ∀ v ∈ S, Ts i v ∈ S) →
      S ≤ (S ⊓ ⨅ i : Fin n, LinearMap.ker (Ts i ^ d)) ⊔
        (⨆ i : Fin n, LinearMap.range (Ts i ^ d)) := by
    intro n
    induction n with
    | zero =>
      intro S _ _ _
      simp
    | succ n ih =>
      intro S Ts hcm hSinv
      -- Restrict Ts 0 to S!
      let f₀ : S →ₗ[ℚ] S := (Ts 0).restrict (hSinv 0)
      have hf₀_pow : ∀ (m : ℕ) (u : S), ((f₀ ^ m) u).val = (Ts 0 ^ m) u.val := fun m ↦ by
        induction m with
        | zero => intro u; rfl
        | succ m ihm =>
          intro u
          rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
          exact congrArg (Ts 0) (ihm u)
      let dS := Module.finrank ℚ S
      have hdS_le : dS ≤ d := Submodule.finrank_le S
      obtain ⟨hSsup, _⟩ := single_fitting_decomp f₀
      -- S' := S ⊓ ker(Ts 0 ^ d) is invariant under Ts i.succ!
      let S' : Submodule ℚ V := S ⊓ LinearMap.ker (Ts 0 ^ d)
      have hS'_inv : ∀ i : Fin n, ∀ v ∈ S', Ts i.succ v ∈ S' := fun i v ⟨hvS, hvK⟩ ↦ by
        refine ⟨hSinv i.succ v hvS, ?_⟩
        change (Ts 0 ^ d) v = 0 at hvK
        change (Ts 0 ^ d) (Ts i.succ v) = 0
        have hcm_pow : Ts 0 ^ d * Ts i.succ = Ts i.succ * Ts 0 ^ d :=
          Commute.pow_left (hcm 0 i.succ) d
        have := congrArg (fun L : V →ₗ[ℚ] V ↦ L v) hcm_pow
        change (Ts 0 ^ d) (Ts i.succ v) = Ts i.succ ((Ts 0 ^ d) v) at this
        rw [this, hvK, map_zero]
      have hih := ih S' (fun i ↦ Ts i.succ) (fun i j ↦ hcm i.succ j.succ) hS'_inv
      intro v hvS
      have hv_in : (⟨v, hvS⟩ : S) ∈ LinearMap.ker (f₀ ^ dS) ⊔ LinearMap.range (f₀ ^ dS) := by
        rw [hSsup]; trivial
      obtain ⟨u, huK, w, ⟨y, rfl⟩, huw⟩ := Submodule.mem_sup.mp hv_in
      have hv_eq : v = u.val + ((f₀ ^ dS) y).val := (congrArg Subtype.val huw).symm
      -- u.val ∈ S ⊓ ker(Ts 0 ^ d) because dS ≤ d!
      have huS' : u.val ∈ S' := by
        refine ⟨u.property, ?_⟩
        change (Ts 0 ^ d) u.val = 0
        have h1 : (Ts 0 ^ dS) u.val = 0 := by
          rw [← hf₀_pow dS u]; exact congrArg Subtype.val huK
        obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hdS_le
        rw [ht, add_comm dS t, pow_add, mul_apply_eq_comp, h1, map_zero]
      -- ((f₀ ^ dS) y).val ∈ range(Ts 0 ^ d) because range(f₀ ^ d) = range(f₀ ^ dS)!
      have hw_rng : ((f₀ ^ dS) y).val ∈ LinearMap.range (Ts 0 ^ d) := by
        have hker_eq : LinearMap.ker (f₀ ^ d) = LinearMap.ker (f₀ ^ dS) :=
          Module.End.ker_pow_eq_ker_pow_finrank_of_le hdS_le
        have hrng_eq : LinearMap.range (f₀ ^ d) = LinearMap.range (f₀ ^ dS) := by
          refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
          · rintro _ ⟨z, rfl⟩
            obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hdS_le
            rw [ht, pow_add, mul_apply_eq_comp]
            exact ⟨(f₀ ^ t) z, rfl⟩
          · have h1 := LinearMap.finrank_range_add_finrank_ker (f₀ ^ d)
            have h2 := LinearMap.finrank_range_add_finrank_ker (f₀ ^ dS)
            rw [hker_eq] at h1; omega
        have hmem : (f₀ ^ dS) y ∈ LinearMap.range (f₀ ^ d) := by rw [hrng_eq]; exact ⟨y, rfl⟩
        obtain ⟨z, hz⟩ := hmem
        exact ⟨z.val, (hf₀_pow d z).symm.trans (congrArg Subtype.val hz)⟩
      have hu_mem := hih huS'
      have hle_left : S' ⊓ ⨅ i : Fin n, LinearMap.ker (Ts i.succ ^ d) ≤
          S ⊓ ⨅ i : Fin (n + 1), LinearMap.ker (Ts i ^ d) := by
        refine le_inf (inf_le_left.trans inf_le_left) (le_iInf fun i ↦ ?_)
        exact Fin.cases (inf_le_left.trans inf_le_right)
          (fun j ↦ inf_le_right.trans (iInf_le _ j)) i
      have hle_right : ⨆ i : Fin n, LinearMap.range (Ts i.succ ^ d) ≤
          ⨆ i : Fin (n + 1), LinearMap.range (Ts i ^ d) :=
        iSup_le fun j ↦ le_iSup (fun i : Fin (n + 1) ↦ LinearMap.range (Ts i ^ d)) j.succ
      rw [hv_eq]
      exact Submodule.add_mem _ (sup_le_sup hle_left hle_right hu_mem)
        (Submodule.mem_sup_right
          (le_iSup (fun i : Fin (n + 1) ↦ LinearMap.range (Ts i ^ d)) 0 hw_rng))
  have h1 := haux k ⊤ T hcomm (fun _ _ _ ↦ trivial)
  simpa using eq_top_iff.mpr h1

/-- Commuting Engel flag: if `T : Fin k → (U →ₗ[ℚ] U)` are pairwise commuting nilpotent
endomorphisms of a finite-dimensional `ℚ`-vector space `U` with `r = finrank ℚ U`, there exists
a complete flag `⊥ = F 0 ≤ F 1 ≤ ⋯ ≤ F r = ⊤` with `T m (F (j+1)) ≤ F j` and `1`-dimensional
quotients `F (j+1) / F j`. -/
private theorem commuting_nilpotent_flag {U : Type*} [AddCommGroup U] [Module ℚ U]
    [FiniteDimensional ℚ U] {k : ℕ} (T : Fin k → (U →ₗ[ℚ] U))
    (hcomm : ∀ m₁ m₂ : Fin k, T m₁ * T m₂ = T m₂ * T m₁)
    (hnil : ∀ m : Fin k, IsNilpotent (T m)) :
    let r := Module.finrank ℚ U
    ∃ (F : Fin (r + 1) → Submodule ℚ U) (v : Fin r → U),
      F 0 = ⊥ ∧ F (Fin.last r) = ⊤ ∧
      (∀ j : Fin r, F j.castSucc ≤ F j.succ) ∧
      (∀ j : Fin r, v j ∈ F j.succ ∧ v j ∉ F j.castSucc) ∧
      (∀ j : Fin r, ∀ x ∈ F j.succ, ∃ c : ℚ, x - c • v j ∈ F j.castSucc) ∧
      (∀ m : Fin k, ∀ j : Fin r, ∀ x ∈ F j.succ, T m x ∈ F j.castSucc) := by
  classical
  -- Helper: any nontrivial finite-dimensional space with commuting nilpotent operators has a
  -- nonzero common kernel vector!
  have exists_common_ker : ∀ (W : Type _) [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
      (n : ℕ) (S : Fin n → (W →ₗ[ℚ] W)),
      (∀ i j, S i * S j = S j * S i) → (∀ i, IsNilpotent (S i)) →
      0 < Module.finrank ℚ W → ∃ w : W, w ≠ 0 ∧ ∀ i : Fin n, S i w = 0 := by
    intro W _ _ _ n
    induction n generalizing W with
    | zero =>
      intro S _ _ hpos
      have : Nontrivial W := Module.nontrivial_of_finrank_pos hpos
      obtain ⟨w, hw⟩ := exists_ne (0 : W)
      exact ⟨w, hw, fun i ↦ Fin.elim0 i⟩
    | succ n ih =>
      intro S hcm hnl hpos
      -- K := ker (S 0) is nonzero because S 0 is nilpotent on nontrivial W!
      let K : Submodule ℚ W := LinearMap.ker (S 0)
      have hK_nontriv : 0 < Module.finrank ℚ K := by
        obtain ⟨m, hm⟩ := hnl 0
        have : Nontrivial W := Module.nontrivial_of_finrank_pos hpos
        have hm_pos : 0 < m := by
          by_contra h0
          have hm0 : m = 0 := by omega
          subst hm0; rw [pow_zero] at hm
          obtain ⟨w, hw⟩ := exists_ne (0 : W)
          exact hw (congrArg (fun L : W →ₗ[ℚ] W ↦ L w) hm)
        -- Find smallest t ≥ 1 with S 0 ^ t = 0!
        have hex : ∃ t : ℕ, (S 0 ^ t) ≠ 0 ∧ (S 0 ^ (t + 1)) = 0 := by
          have hP : ∃ t : ℕ, S 0 ^ t = 0 := ⟨m, hm⟩
          let t₀ := Nat.find hP
          have ht₀_eq : S 0 ^ t₀ = 0 := Nat.find_spec hP
          have ht₀_pos : 0 < t₀ := by
            by_contra h0
            have : t₀ = 0 := by omega
            rw [this, pow_zero] at ht₀_eq
            obtain ⟨w, hw⟩ := exists_ne (0 : W)
            exact hw (congrArg (fun L : W →ₗ[ℚ] W ↦ L w) ht₀_eq)
          refine ⟨t₀ - 1, Nat.find_min hP (by omega), ?_⟩
          rwa [Nat.sub_add_cancel ht₀_pos]
        obtain ⟨t, ht_ne, ht_eq⟩ := hex
        have hex_w : ∃ w : W, (S 0 ^ t) w ≠ 0 := by
          by_contra hall; push Not at hall
          exact ht_ne (LinearMap.ext hall)
        obtain ⟨w, hw⟩ := hex_w
        have hmemK : (S 0 ^ t) w ∈ K := by
          rw [LinearMap.mem_ker]
          have := congrArg (fun L : W →ₗ[ℚ] W ↦ L w) ht_eq
          rwa [pow_succ', mul_apply_eq_comp] at this
        have hKnt : Nontrivial K := ⟨⟨⟨(S 0 ^ t) w, hmemK⟩, 0, fun h ↦ hw (congrArg Subtype.val h)⟩⟩
        exact Module.finrank_pos
      have hKinv : ∀ i : Fin n, ∀ u ∈ K, S i.succ u ∈ K := fun i u hu ↦ by
        rw [LinearMap.mem_ker] at hu ⊢
        have := congrArg (fun L : W →ₗ[ℚ] W ↦ L u) (hcm 0 i.succ)
        change S 0 (S i.succ u) = S i.succ (S 0 u) at this
        rw [this, hu, map_zero]
      let S' : Fin n → (K →ₗ[ℚ] K) := fun i ↦ (S i.succ).restrict (hKinv i)
      have hS'_cm : ∀ i j, S' i * S' j = S' j * S' i := fun i j ↦ LinearMap.ext fun u ↦
        Subtype.ext (congrArg (fun L : W →ₗ[ℚ] W ↦ L u.val) (hcm i.succ j.succ))
      have hS'_nl : ∀ i, IsNilpotent (S' i) := fun i ↦ by
        obtain ⟨m, hm⟩ := hnl i.succ
        refine ⟨m, LinearMap.ext fun u ↦ Subtype.ext ?_⟩
        have hpow : ∀ t (v : K), ((S' i ^ t) v).val = (S i.succ ^ t) v.val := fun t ↦ by
          induction t with
          | zero => intro v; rfl
          | succ t iht =>
            intro v; rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
            exact congrArg (S i.succ) (iht v)
        rw [hpow m u, hm]; rfl
      obtain ⟨w, hw_ne, hw_ker⟩ := ih K S' hS'_cm hS'_nl hK_nontriv
      refine ⟨w.val, fun h ↦ hw_ne (Subtype.ext h), fun i ↦ ?_⟩
      refine Fin.cases w.property (fun j ↦ congrArg Subtype.val (hw_ker j)) i
  -- Induction on r = finrank ℚ U!
  suffices hmain : ∀ (r : ℕ) (W : Type _) [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W],
      Module.finrank ℚ W = r →
      ∀ (S : Fin k → (W →ₗ[ℚ] W)),
        (∀ m₁ m₂, S m₁ * S m₂ = S m₂ * S m₁) → (∀ m, IsNilpotent (S m)) →
        ∃ (F : Fin (r + 1) → Submodule ℚ W) (v : Fin r → W),
          F 0 = ⊥ ∧ F (Fin.last r) = ⊤ ∧
          (∀ j : Fin r, F j.castSucc ≤ F j.succ) ∧
          (∀ j : Fin r, v j ∈ F j.succ ∧ v j ∉ F j.castSucc) ∧
          (∀ j : Fin r, ∀ x ∈ F j.succ, ∃ c : ℚ, x - c • v j ∈ F j.castSucc) ∧
          (∀ m : Fin k, ∀ j : Fin r, ∀ x ∈ F j.succ, S m x ∈ F j.castSucc) by
    exact hmain (Module.finrank ℚ U) U rfl T hcomm hnil
  intro r
  induction r with
  | zero =>
    intro W _ _ _ hr _ _ _
    have hbot : (⊥ : Submodule ℚ W) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_bot, hr])
    exact ⟨fun _ ↦ ⊥, Fin.elim0, rfl, hbot, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j,
      fun j ↦ Fin.elim0 j, fun _ j ↦ Fin.elim0 j⟩
  | succ r ih =>
    intro W _ _ _ hr S hcm hnl
    obtain ⟨w₀, hw₀_ne, hw₀_ker⟩ := exists_common_ker W k S hcm hnl (by omega)
    let L₀ : Submodule ℚ W := Submodule.span ℚ {w₀}
    let Q := W ⧸ L₀
    let π : W →ₗ[ℚ] Q := Submodule.mkQ L₀
    have hL₀_dim : Module.finrank ℚ L₀ = 1 := finrank_span_singleton hw₀_ne
    have hQ_dim : Module.finrank ℚ Q = r := by
      have h1 : Module.finrank ℚ Q + Module.finrank ℚ L₀ = Module.finrank ℚ W :=
        Submodule.finrank_quotient_add_finrank L₀
      rw [hL₀_dim, hr] at h1; omega
    have hS_inv : ∀ m : Fin k, L₀ ≤ LinearMap.ker (π ∘ₗ S m) := fun m u hu ↦ by
      rw [Submodule.mem_span_singleton] at hu
      obtain ⟨c, rfl⟩ := hu
      simp [map_smul, hw₀_ker m]
    let S_Q : Fin k → (Q →ₗ[ℚ] Q) := fun m ↦ Submodule.liftQ L₀ (π ∘ₗ S m) (hS_inv m)
    have hSQ_cm : ∀ m₁ m₂, S_Q m₁ * S_Q m₂ = S_Q m₂ * S_Q m₁ := fun m₁ m₂ ↦ by
      refine LinearMap.ext fun q ↦ ?_
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective L₀ q
      change π (S m₁ (S m₂ x)) = π (S m₂ (S m₁ x))
      exact congrArg π (congrArg (fun L : W →ₗ[ℚ] W ↦ L x) (hcm m₁ m₂))
    have hSQ_nl : ∀ m, IsNilpotent (S_Q m) := fun m ↦ by
      obtain ⟨t, ht⟩ := hnl m
      refine ⟨t, LinearMap.ext fun q ↦ ?_⟩
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective L₀ q
      have hpow : ∀ n (y : W), (S_Q m ^ n) (π y) = π ((S m ^ n) y) := fun n ↦ by
        induction n with
        | zero => intro y; rfl
        | succ n ihn =>
          intro y
          rw [pow_succ', mul_apply_eq_comp, ihn, pow_succ', mul_apply_eq_comp]
          rfl
      rw [hpow t x, ht]; simp
    obtain ⟨FQ, vQ, hFQ0, hFQtop, hFQmono, hFvQ, hFcovQ, hFactQ⟩ := ih Q hQ_dim S_Q hSQ_cm hSQ_nl
    choose lift_v hlift_v using fun j : Fin r ↦ Submodule.mkQ_surjective L₀ (vQ j)
    let F : Fin (r + 2) → Submodule ℚ W := fun i ↦
      Fin.cases ⊥ (fun j : Fin (r + 1) ↦ (FQ j).comap π) i
    let v : Fin (r + 1) → W := fun j ↦ Fin.cases w₀ lift_v j
    refine ⟨F, v, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · change (FQ (Fin.last r)).comap π = ⊤
      rw [hFQtop, Submodule.comap_top]
    · intro j
      refine Fin.cases bot_le (fun i x hx ↦ hFQmono i hx) j
    · intro j
      refine Fin.cases ?_ ?_ j
      · refine ⟨?_, fun h ↦ hw₀_ne ((Submodule.mem_bot ℚ).mp h)⟩
        change π w₀ ∈ FQ 0
        rw [hFQ0, Submodule.mem_bot]
        exact (Submodule.Quotient.mk_eq_zero L₀).mpr (Submodule.subset_span (Set.mem_singleton w₀))
      · intro i
        refine ⟨?_, ?_⟩
        · change π (lift_v i) ∈ FQ i.succ
          rw [hlift_v i]; exact (hFvQ i).1
        · change π (lift_v i) ∉ FQ i.castSucc
          rw [hlift_v i]; exact (hFvQ i).2
    · intro j
      refine Fin.cases ?_ ?_ j
      · intro x hx
        have hxL : x ∈ L₀ := by
          change π x ∈ FQ 0 at hx
          rw [hFQ0, Submodule.mem_bot] at hx
          exact (Submodule.Quotient.mk_eq_zero L₀).mp hx
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hxL
        refine ⟨c, ?_⟩
        change x - c • w₀ ∈ (⊥ : Submodule ℚ W)
        rw [hc, sub_self]; exact Submodule.zero_mem _
      · intro i x hx
        obtain ⟨c, hc⟩ := hFcovQ i (π x) hx
        refine ⟨c, ?_⟩
        change π (x - c • lift_v i) ∈ FQ i.castSucc
        rw [map_sub, map_smul, hlift_v i]
        exact hc
    · intro m j
      refine Fin.cases ?_ ?_ j
      · intro x hx
        have hxL : x ∈ L₀ := by
          change π x ∈ FQ 0 at hx
          rw [hFQ0, Submodule.mem_bot] at hx
          exact (Submodule.Quotient.mk_eq_zero L₀).mp hx
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxL
        change S m (c • w₀) ∈ (⊥ : Submodule ℚ W)
        rw [map_smul, hw₀_ker m, smul_zero]; exact Submodule.zero_mem _
      · intro i x hx
        change π (S m x) ∈ FQ i.castSucc
        exact hFactQ m i (π x) hx

end RationalLinearAlgebra

section GoodPrimeLayer

/-- **Good-Prime Layer Decomposition**:
Let `F ≤ H ◁ G` with `commutator H ≤ F.subgroupOf H`, `a : Fin k → H` generating `H` over `F`,
and `U₀ ≤ U₁ ≤ F` normal in `G` such that `U₁` is finitely generated, `F` centralizes `U₁ / U₀`,
and `U₁ / U₀` is torsion-free.
Then there exist:
* `r : ℕ`, a `G`-normal subgroup `B₀ ≤ U₁` with `U₀ ≤ B₀`,
* a filtration `B_flag : Fin (r + 1) → Subgroup G` from `U₀` to `B₀` with `H`-central cyclic steps,
* `H`-invariant subgroups `M : Fin k → Subgroup G` with `U₀ ≤ M m ≤ U₁`,
* positive integers `D : ℕ` and `δ : Fin k → ℕ`,
such that:
1. every `x ∈ U₁` satisfies `x ^ D ∈ B₀ ⊔ ⨆ m, M m`, and
2. for every `m : Fin k` and `y ∈ M m`, there exists `z ∈ M m` with
   `⁅(a m).val, z⁆ * (y ^ δ m)⁻¹ ∈ U₀`. -/
theorem exists_good_prime_layer {G : Type*} [Group G] (H F U₀ U₁ : Subgroup G)
    [H.Normal] [U₀.Normal] [U₁.Normal]
    (hFU : U₁ ≤ F) (hU01 : U₀ ≤ U₁) (_hFH : F ≤ H)
    (hcommH : commutator H ≤ F.subgroupOf H)
    {k : ℕ} (a : Fin k → H)
    (ha_gen : Subgroup.closure (Set.range a) ⊔ F.subgroupOf H = ⊤)
    (hU₁_fg : Group.FG U₁)
    (hF_cent : ∀ f ∈ F, ∀ u ∈ U₁, ⁅f, u⁆ ∈ U₀)
    (hU_tf : ∀ u ∈ U₁, ∀ n : ℕ, 0 < n → u ^ n ∈ U₀ → u ∈ U₀) :
    ∃ (r D : ℕ) (δ : Fin k → ℕ) (B₀ : Subgroup G) (B_flag : Fin (r + 1) → Subgroup G)
      (b_gen : Fin r → G) (M : Fin k → Subgroup G),
      0 < D ∧ (∀ m, 0 < δ m) ∧
      B₀.Normal ∧ U₀ ≤ B₀ ∧ B₀ ≤ U₁ ∧
      B_flag 0 = U₀ ∧ B_flag (Fin.last r) = B₀ ∧
      (∀ j : Fin r, B_flag j.castSucc ≤ B_flag j.succ) ∧
      (∀ j : Fin (r + 1), (B_flag j).Normal ∨ True) ∧
      (∀ j : Fin (r + 1), ∀ h ∈ H, ∀ x ∈ B_flag j, h * x * h⁻¹ ∈ B_flag j) ∧
      (∀ j : Fin r, ∀ h ∈ H, ∀ x ∈ B_flag j.succ, ⁅x, h⁆ ∈ B_flag j.castSucc) ∧
      (∀ j : Fin r, b_gen j ∈ B_flag j.succ) ∧
      (∀ j : Fin r, ∀ x ∈ B_flag j.succ, ∃ u ∈ B_flag j.castSucc, ∃ n : ℤ, x = u * b_gen j ^ n) ∧
      (∀ m, U₀ ≤ M m ∧ M m ≤ U₁) ∧
      (∀ m, ∀ h ∈ H, ∀ x ∈ M m, h * x * h⁻¹ ∈ M m) ∧
      (∀ u ∈ U₁, u ^ D ∈ B₀ ⊔ ⨆ m : Fin k, M m) ∧
      (∀ m : Fin k, ∀ y ∈ M m, ∃ z ∈ M m, ⁅(a m).val, z⁆ * (y ^ δ m)⁻¹ ∈ U₀) := by
  classical
  let N₀ : Subgroup U₁ := U₀.subgroupOf U₁
  have hN₀n : N₀.Normal := Subgroup.normal_subgroupOf
  let A := U₁ ⧸ N₀
  have hA_comm : ∀ x y : A, x * y = y * x := fun x y ↦ by
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective y
    rw [← commutatorElement_eq_one_iff_mul_comm]
    change QuotientGroup.mk ⁅u, v⁆ = (1 : A)
    rw [QuotientGroup.eq_one_iff]
    exact hF_cent u.val (hFU u.property) v.val v.property
  let commA : CommGroup A := { (inferInstance : Group A) with mul_comm := hA_comm }
  let Q := Additive A
  have hA_fg : Group.FG A := Group.fg_of_surjective (QuotientGroup.mk'_surjective N₀)
  have hQ_fin : Module.Finite ℤ Q := by
    obtain ⟨_, S, _, hS⟩ := Group.fg_iff'.mp hA_fg
    refine Module.finite_def.mpr ⟨S.image Additive.ofMul, eq_top_iff.mpr fun x _ ↦ ?_⟩
    have hy : Additive.toMul x ∈ Subgroup.closure (S : Set A) := by rw [hS]; trivial
    let sp : Submodule ℤ Q := Submodule.span ℤ (↑(S.image Additive.ofMul) : Set Q)
    let emb : Subgroup A :=
      { carrier := {z : A | Additive.ofMul z ∈ sp}
        one_mem' := by change Additive.ofMul (1 : A) ∈ sp; exact sp.zero_mem
        mul_mem' := fun {u v} hu hv ↦ by
          change Additive.ofMul (u * v) ∈ sp
          rw [ofMul_mul]; exact sp.add_mem hu hv
        inv_mem' := fun {u} hu ↦ by
          change Additive.ofMul u⁻¹ ∈ sp
          rw [ofMul_inv]; exact sp.neg_mem hu }
    have hle : Subgroup.closure (S : Set A) ≤ emb := by
      rw [Subgroup.closure_le]
      intro s hs
      exact Submodule.subset_span (R := ℤ) (M := Q)
        (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨s, hs, rfl⟩))
    exact hle hy
  have hQ_tf : Module.IsTorsionFree ℤ Q := by
    refine (Module.isTorsionFree_iff_smul_eq_zero (R := ℤ) (M := Q)).mpr fun n x hx ↦ ?_
    by_cases hn : n = 0
    · exact Or.inl hn
    · right
      obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective (s := N₀) (Additive.toMul x)
      have hpow : (QuotientGroup.mk u : A) ^ n = 1 := by
        rw [hu]; change Additive.toMul (n • x) = 1; rw [hx]; rfl
      have hpow_nat : u.val ^ n.natAbs ∈ U₀ := by
        rw [← QuotientGroup.mk_zpow, QuotientGroup.eq_one_iff] at hpow
        have h1 : u.val ^ n ∈ U₀ := hpow
        rcases Int.natAbs_eq n with hp | hn'
        · rwa [← zpow_natCast, ← hp]
        · have hneg : u.val ^ (-n) ∈ U₀ := by rw [zpow_neg]; exact U₀.inv_mem h1
          have heq : (n.natAbs : ℤ) = -n := by omega
          rwa [← zpow_natCast, heq]
      have hu0 : u.val ∈ U₀ := hU_tf u.val u.property n.natAbs (Int.natAbs_pos.mpr hn) hpow_nat
      have hq1 : Additive.toMul x = 1 := by rw [← hu, QuotientGroup.eq_one_iff]; exact hu0
      exact Additive.toMul.injective hq1
  have hQ_free : Module.Free ℤ Q := Module.free_of_finite_type_torsion_free'
  let bQ := Module.Free.chooseBasis ℤ Q
  let ι := Module.Free.ChooseBasisIndex ℤ Q
  have : Fintype ι := Module.Free.ChooseBasisIndex.fintype ℤ Q
  let V := ι → ℚ
  let embV : Q →+ V :=
    { toFun := fun x i ↦ (bQ.repr x i : ℚ)
      map_zero' := funext fun i ↦ by simp; rfl
      map_add' := fun x y ↦ funext fun i ↦ by simp; rfl }
  have hembV_inj : Function.Injective embV := fun x y h ↦ by
    apply bQ.repr.injective; ext i; exact Int.cast_injective (congrFun h i)
  have hembV_clear : ∀ v : V, ∃ (q : ℕ) (x : Q), 0 < q ∧ embV x = (q : ℚ) • v := fun v ↦ by
    let q : ℕ := ∏ i : ι, (v i).den
    have hq_pos : 0 < q := Finset.prod_pos fun i _ ↦ (v i).den_pos
    have hcoord : ∀ i : ι, ∃ z : ℤ, (z : ℚ) = (q : ℚ) * v i := fun i ↦ by
      obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem (fun j : ι ↦ (v j).den) (Finset.mem_univ i)
      refine ⟨(v i).num * (t : ℤ), ?_⟩
      have hv_eq : ((v i).num : ℚ) = v i * ((v i).den : ℚ) := by
        have := Rat.mul_den_eq_num (v i); linarith
      have ht' : (q : ℚ) = ((v i).den : ℚ) * (t : ℚ) := by exact_mod_cast ht
      push_cast; rw [ht', hv_eq]; ring
    choose z hz using hcoord
    let x : Q := ∑ i : ι, z i • bQ i
    refine ⟨q, x, hq_pos, funext fun i ↦ ?_⟩
    change (bQ.repr (∑ j : ι, z j • bQ j) i : ℚ) = (q : ℚ) * v i
    rw [map_sum]
    change ((FunLike.evalAddMonoidHom (ι →₀ ℤ) i (∑ j : ι, bQ.repr (z j • bQ j)) : ℤ) : ℚ) =
      (q : ℚ) * v i
    rw [map_sum, Int.cast_sum]
    rw [Finset.sum_eq_single i]
    · change ((bQ.repr (z i • bQ i) i : ℤ) : ℚ) = (q : ℚ) * v i
      rw [map_zsmul, bQ.repr_self, FunLike.coe_smul, Pi.smul_apply, Finsupp.single_eq_same,
        zsmul_eq_mul, mul_one, Int.cast_id]
      exact hz i
    · intro j _ hji
      change ((bQ.repr (z j • bQ j) i : ℤ) : ℚ) = 0
      rw [map_zsmul, bQ.repr_self, FunLike.coe_smul, Pi.smul_apply,
        Finsupp.single_eq_of_ne (Ne.symm hji), smul_zero, Int.cast_zero]
    · intro h; exact (h (Finset.mem_univ i)).elim
  -- G acts on Q and extends to V!
  let conjU₁ : G → U₁ →* U₁ := fun g ↦
    { toFun := fun u ↦ ⟨g * u.val * g⁻¹, ‹U₁.Normal›.conj_mem u.val u.property g⟩
      map_one' := Subtype.ext (by change g * 1 * g⁻¹ = 1; group)
      map_mul' := fun u v ↦ Subtype.ext (by
        change g * (u.val * v.val) * g⁻¹ = (g * u.val * g⁻¹) * (g * v.val * g⁻¹); group) }
  have hconj_ker : ∀ g : G, N₀ ≤ ((QuotientGroup.mk' N₀).comp (conjU₁ g)).ker := fun g u hu ↦ by
    change QuotientGroup.mk' N₀ (conjU₁ g u) = 1
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact ‹U₀.Normal›.conj_mem u.val hu g
  let αQ : G →* (Q ≃ₗ[ℤ] Q) :=
    { toFun := fun g ↦
        let eqA : A ≃* A :=
          { toFun := QuotientGroup.lift N₀ ((QuotientGroup.mk' N₀).comp (conjU₁ g)) (hconj_ker g)
            invFun := QuotientGroup.lift N₀ ((QuotientGroup.mk' N₀).comp (conjU₁ g⁻¹))
              (hconj_ker g⁻¹)
            left_inv := fun q ↦ by
              obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
              change QuotientGroup.mk (conjU₁ g⁻¹ (conjU₁ g u)) = QuotientGroup.mk u
              exact congrArg QuotientGroup.mk (Subtype.ext (by
                change g⁻¹ * (g * u.val * g⁻¹) * (g⁻¹)⁻¹ = u.val; group))
            right_inv := fun q ↦ by
              obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
              change QuotientGroup.mk (conjU₁ g (conjU₁ g⁻¹ u)) = QuotientGroup.mk u
              exact congrArg QuotientGroup.mk (Subtype.ext (by
                change g * (g⁻¹ * u.val * (g⁻¹)⁻¹) * g⁻¹ = u.val; group))
            map_mul' := fun x y ↦ map_mul _ x y }
        AddEquiv.toIntLinearEquiv
          { toFun := fun x ↦ Additive.ofMul (eqA (Additive.toMul x))
            invFun := fun x ↦ Additive.ofMul (eqA.symm (Additive.toMul x))
            left_inv := fun x ↦ by simp
            right_inv := fun x ↦ by simp
            map_add' := fun x y ↦ by
              change Additive.ofMul (eqA (Additive.toMul x * Additive.toMul y)) = _
              rw [map_mul]; rfl }
      map_one' := LinearEquiv.ext fun x ↦ by
        obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective (s := N₀) (Additive.toMul x)
        apply Additive.toMul.injective
        change QuotientGroup.lift N₀ ((QuotientGroup.mk' N₀).comp (conjU₁ 1)) (hconj_ker 1)
          (Additive.toMul x) = Additive.toMul x
        rw [← hu, QuotientGroup.lift_mk]
        exact congrArg (QuotientGroup.mk' N₀)
          (Subtype.ext (by change 1 * u.val * 1⁻¹ = u.val; group))
      map_mul' := fun g₁ g₂ ↦ LinearEquiv.ext fun x ↦ by
        obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective (s := N₀) (Additive.toMul x)
        apply Additive.toMul.injective
        change QuotientGroup.lift N₀ ((QuotientGroup.mk' N₀).comp (conjU₁ (g₁ * g₂)))
            (hconj_ker (g₁ * g₂)) (Additive.toMul x) =
          QuotientGroup.lift N₀ ((QuotientGroup.mk' N₀).comp (conjU₁ g₁)) (hconj_ker g₁)
            (QuotientGroup.lift N₀ ((QuotientGroup.mk' N₀).comp (conjU₁ g₂)) (hconj_ker g₂)
              (Additive.toMul x))
        rw [← hu, QuotientGroup.lift_mk, QuotientGroup.lift_mk, MonoidHom.comp_apply,
          MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply,
          QuotientGroup.lift_mk, MonoidHom.comp_apply]
        exact congrArg (QuotientGroup.mk' N₀) (Subtype.ext (by
          change (g₁ * g₂) * u.val * (g₁ * g₂)⁻¹ = g₁ * (g₂ * u.val * g₂⁻¹) * g₁⁻¹; group)) }
  let extendToV : (Q →ₗ[ℤ] Q) → (V →ₗ[ℚ] V) := fun L ↦
    { toFun := fun v i ↦ ∑ j : ι, (bQ.repr (L (bQ j)) i : ℚ) * v j
      map_add' := fun v w ↦ funext fun i ↦ by
        change ∑ j : ι, (bQ.repr (L (bQ j)) i : ℚ) * (v j + w j) =
          (∑ j : ι, (bQ.repr (L (bQ j)) i : ℚ) * v j) +
          (∑ j : ι, (bQ.repr (L (bQ j)) i : ℚ) * w j)
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ funext fun i ↦ by
        change ∑ j : ι, (bQ.repr (L (bQ j)) i : ℚ) * (c * v j) =
          c * ∑ j : ι, (bQ.repr (L (bQ j)) i : ℚ) * v j
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring }
  have hextend_emb : ∀ (L : Q →ₗ[ℤ] Q) (x : Q), extendToV L (embV x) = embV (L x) := by
    intro L x; funext i
    have hx : x = ∑ j : ι, bQ.repr x j • bQ j := (bQ.sum_repr x).symm
    conv_rhs => rw [hx, map_sum]
    change ∑ j : ι, (bQ.repr (L (bQ j)) i : ℚ) * (bQ.repr x j : ℚ) =
      ((bQ.repr (∑ j : ι, L (bQ.repr x j • bQ j))) i : ℚ)
    rw [map_sum]
    change _ =
      ((FunLike.evalAddMonoidHom (ι →₀ ℤ) i (∑ j : ι, bQ.repr (L (bQ.repr x j • bQ j))) : ℤ) : ℚ)
    rw [map_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (bQ.repr (L (bQ j)) i : ℚ) * (bQ.repr x j : ℚ) =
      ((bQ.repr (L (bQ.repr x j • bQ j)) i : ℤ) : ℚ)
    rw [map_zsmul, map_zsmul, FunLike.coe_smul, Pi.smul_apply, zsmul_eq_mul, Int.cast_mul,
      Int.cast_id, mul_comm]
  have hbasis : ∀ j : ι, embV (bQ j) = Pi.single j (1 : ℚ) := by
    intro j; funext i
    by_cases hij : i = j
    · subst hij; simp [embV, bQ.repr_self]
    · change (bQ.repr (bQ j) i : ℚ) = Pi.single (M := fun _ : ι ↦ ℚ) j (1 : ℚ) i
      rw [bQ.repr_self, Finsupp.single_eq_of_ne hij, Pi.single_eq_of_ne hij, Int.cast_zero]
  have hextend_comp : ∀ (L₁ L₂ : Q →ₗ[ℤ] Q),
      extendToV (L₁ ∘ₗ L₂) = extendToV L₁ ∘ₗ extendToV L₂ := fun L₁ L₂ ↦ LinearMap.ext fun v ↦ by
    have hv : v = ∑ j : ι, v j • Pi.single j (1 : ℚ) := funext fun i ↦ by
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, map_smul, ← hbasis j, LinearMap.comp_apply, hextend_emb, hextend_emb, hextend_emb]
    rfl
  have hextend_id : extendToV LinearMap.id = LinearMap.id := LinearMap.ext fun v ↦ by
    have hv : v = ∑ j : ι, v j • Pi.single j (1 : ℚ) := funext fun i ↦ by
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum]; simp only [LinearMap.id_apply, map_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hbasis j, hextend_emb]; rfl
  let ρV : G →* (V →ₗ[ℚ] V) :=
    { toFun := fun g ↦ extendToV (αQ g).toLinearMap
      map_one' := by
        change extendToV (αQ 1).toLinearMap = LinearMap.id; rw [map_one]; exact hextend_id
      map_mul' := fun g₁ g₂ ↦ by
        change extendToV (αQ (g₁ * g₂)).toLinearMap =
          extendToV (αQ g₁).toLinearMap ∘ₗ extendToV (αQ g₂).toLinearMap
        rw [map_mul]; exact hextend_comp _ _ }
  -- F acts trivially on V, so H acts commutatively on V!
  have hF_triv : ∀ f ∈ F, ρV f = 1 := fun f hf ↦ by
    have hα : (αQ f).toLinearMap = LinearMap.id := LinearMap.ext fun x ↦ by
      obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective (s := N₀) (Additive.toMul x)
      apply Additive.toMul.injective
      change QuotientGroup.lift N₀ ((QuotientGroup.mk' N₀).comp (conjU₁ f)) (hconj_ker f)
        (Additive.toMul x) = Additive.toMul x
      rw [← hu, QuotientGroup.lift_mk, MonoidHom.comp_apply, QuotientGroup.mk'_apply]
      symm
      refine QuotientGroup.eq.mpr ?_
      change u.val⁻¹ * (f * u.val * f⁻¹) ∈ U₀
      have := hF_cent f hf u.val u.property
      have hrel : u.val⁻¹ * (f * u.val * f⁻¹) = u.val⁻¹ * ⁅f, u.val⁆ * u.val := by
        simp [commutatorElement_def, mul_assoc]
      rw [hrel]
      simpa using ‹U₀.Normal›.conj_mem _ this u.val⁻¹
    change extendToV (αQ f).toLinearMap = LinearMap.id
    rw [hα]; exact hextend_id
  have hH_comm : ∀ h₁ ∈ H, ∀ h₂ ∈ H, ρV h₁ * ρV h₂ = ρV h₂ * ρV h₁ := fun h₁ hh₁ h₂ hh₂ ↦ by
    have hc : ⁅h₁, h₂⁆ ∈ F :=
      hcommH (Subgroup.commutator_mem_commutator (Subgroup.mem_top (⟨h₁, hh₁⟩ : H))
        (Subgroup.mem_top (⟨h₂, hh₂⟩ : H)))
    have hmul : h₁ * h₂ = ⁅h₁, h₂⁆ * (h₂ * h₁) := by simp [commutatorElement_def, mul_assoc]
    rw [← map_mul, ← map_mul, hmul, map_mul, hF_triv _ hc, one_mul]
  -- Apply commuting_fitting_decomp to T m := ρV (a m).val - 1!
  let T : Fin k → (V →ₗ[ℚ] V) := fun m ↦ ρV (a m).val - 1
  have hT_comm : ∀ m₁ m₂, T m₁ * T m₂ = T m₂ * T m₁ := fun m₁ m₂ ↦ by
    have h1 := hH_comm (a m₁).val (a m₁).property (a m₂).val (a m₂).property
    simp only [T, mul_sub, sub_mul, mul_one, one_mul, h1]
    abel
  let d := Module.finrank ℚ V
  let U : Submodule ℚ V := ⨅ m : Fin k, LinearMap.ker (T m ^ d)
  let W : Fin k → Submodule ℚ V := fun m ↦ LinearMap.range (T m ^ d)
  have hfit_sup : U ⊔ (⨆ m : Fin k, W m) = ⊤ := commuting_fitting_decomp T hT_comm
  -- Show every h ∈ H preserves U and W m, and (ρV h - 1)|_U is nilpotent!
  have hU_Hinv : ∀ h ∈ H, ∀ v ∈ U, ρV h v ∈ U := fun h hh v hv ↦ by
    rw [Submodule.mem_iInf] at hv ⊢
    intro m; rw [LinearMap.mem_ker]
    have hcm : T m * ρV h = ρV h * T m := by
      have h1 := hH_comm (a m).val (a m).property h hh
      simp only [T, sub_mul, mul_sub, one_mul, mul_one, h1]
    have hcp : T m ^ d * ρV h = ρV h * T m ^ d := Commute.pow_left hcm d
    have := congrArg (fun L : V →ₗ[ℚ] V ↦ L v) hcp
    change (T m ^ d) (ρV h v) = ρV h ((T m ^ d) v) at this
    rw [this, hv m, map_zero]
  have hW_Hinv : ∀ m : Fin k, ∀ h ∈ H, ∀ v ∈ W m, ρV h v ∈ W m := fun m h hh v hv ↦ by
    rcases hv with ⟨u, rfl⟩
    have hcm : T m * ρV h = ρV h * T m := by
      have h1 := hH_comm (a m).val (a m).property h hh
      simp only [T, sub_mul, mul_sub, one_mul, mul_one, h1]
    have hcp : T m ^ d * ρV h = ρV h * T m ^ d := Commute.pow_left hcm d
    refine ⟨ρV h u, ?_⟩
    exact congrArg (fun L : V →ₗ[ℚ] V ↦ L u) hcp
  have hH_nil_on_U : ∀ h : H, IsNilpotent ((ρV h.val - 1).restrict (fun v hv ↦
      U.sub_mem (hU_Hinv h.val h.property v hv) hv)) := by
    let φU : H → (U →ₗ[ℚ] U) := fun h ↦ (ρV h.val).restrict (hU_Hinv h.val h.property)
    have hφU_mul : ∀ h₁ h₂ : H, φU (h₁ * h₂) = φU h₁ * φU h₂ := fun h₁ h₂ ↦ LinearMap.ext fun u ↦
      Subtype.ext (by
        change ρV (h₁.val * h₂.val) u.val = ρV h₁.val (ρV h₂.val u.val); rw [map_mul]; rfl)
    have hφU_one : φU 1 = 1 := LinearMap.ext fun u ↦ Subtype.ext (by
      change ρV 1 u.val = u.val; rw [map_one]; rfl)
    have hφU_cm : ∀ h₁ h₂ : H, φU h₁ * φU h₂ = φU h₂ * φU h₁ := fun h₁ h₂ ↦ LinearMap.ext fun u ↦
      Subtype.ext (congrArg (fun L : V →ₗ[ℚ] V ↦ L u.val)
        (hH_comm h₁.val h₁.property h₂.val h₂.property))
    let S_nil : Subgroup H :=
      { carrier := {h : H | IsNilpotent (φU h - 1)}
        one_mem' := ⟨1, by simp [hφU_one]⟩
        mul_mem' := fun {h₁ h₂} hh₁ hh₂ ↦ by
          change IsNilpotent (φU (h₁ * h₂) - 1)
          have hrel : φU (h₁ * h₂) - 1 = (φU h₁ - 1) * φU h₂ + (φU h₂ - 1) := by
            rw [hφU_mul]; simp [sub_mul]
          rw [hrel]
          have hc0 : Commute (φU h₁) (φU h₂) := hφU_cm h₁ h₂
          have hc1 : Commute (φU h₁ - 1) (φU h₂) := hc0.sub_left (Commute.one_left _)
          have hc2 : Commute ((φU h₁ - 1) * φU h₂) (φU h₂ - 1) :=
            (hc1.sub_right (Commute.one_right _)).mul_left
              ((Commute.refl _).sub_right (Commute.one_right _))
          exact hc2.isNilpotent_add (hc1.isNilpotent_mul_right hh₁) hh₂
        inv_mem' := fun {h} hh ↦ by
          change IsNilpotent (φU h⁻¹ - 1)
          have hrel : φU h⁻¹ - 1 = -(φU h⁻¹ * (φU h - 1)) := by
            rw [mul_sub, ← hφU_mul, inv_mul_cancel, hφU_one, mul_one, neg_sub]
          rw [hrel]
          have hc : Commute (φU h⁻¹) (φU h - 1) :=
            (Commute.sub_right (hφU_cm h⁻¹ h) (Commute.one_right _))
          exact (hc.isNilpotent_mul_left hh).neg }
    have hS_top : S_nil = ⊤ := eq_top_iff.mpr (ha_gen ▸ sup_le
      (by
        rw [Subgroup.closure_le]
        rintro _ ⟨m, rfl⟩
        refine ⟨d, LinearMap.ext fun u ↦ Subtype.ext ?_⟩
        have hpow : ∀ n (v : U), (((φU (a m) - 1) ^ n) v).val = (T m ^ n) v.val := fun n ↦ by
          induction n with
          | zero => intro v; rfl
          | succ n ihn =>
            intro v; rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
            exact congrArg (T m) (ihn v)
        rw [hpow d u]
        exact (Submodule.mem_iInf _).mp u.property m)
      (fun h hh ↦ by
        refine ⟨1, LinearMap.ext fun u ↦ Subtype.ext ?_⟩
        change ρV h.val u.val - u.val = 0
        rw [hF_triv h.val hh]; simp))
    intro h
    have hh : IsNilpotent (φU h - 1) := by
      have hmem : h ∈ S_nil := by rw [hS_top]; trivial
      exact hmem
    have heq : (ρV h.val - 1).restrict (fun v hv ↦ U.sub_mem (hU_Hinv h.val h.property v hv) hv) =
        φU h - 1 := LinearMap.ext fun u ↦ Subtype.ext rfl
    rwa [heq]
  -- Prove U is G-invariant!
  have hU_Ginv : ∀ g : G, ∀ v ∈ U, ρV g v ∈ U := fun g v hv ↦ by
    rw [Submodule.mem_iInf]
    intro m; rw [LinearMap.mem_ker]
    let h' : H :=
      ⟨g⁻¹ * (a m).val * g, by simpa using ‹H.Normal›.conj_mem (a m).val (a m).property g⁻¹⟩
    obtain ⟨n, hn⟩ := hH_nil_on_U h'
    have hkill_n : ((ρV h'.val - 1) ^ n) v = 0 := by
      have hpow : ∀ t (u : U),
          ((((ρV h'.val - 1).restrict
              (fun w hw ↦ U.sub_mem (hU_Hinv h'.val h'.property w hw) hw)) ^ t) u).val =
            ((ρV h'.val - 1) ^ t) u.val := fun t ↦ by
        induction t with
        | zero => intro u; rfl
        | succ t iht =>
          intro u; rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
          exact congrArg (ρV h'.val - (1 : V →ₗ[ℚ] V)) (iht u)
      have := congrArg (fun L : U →ₗ[ℚ] U ↦ (L ⟨v, hv⟩).val) hn
      rwa [hpow n ⟨v, hv⟩] at this
    have hkill_d : ((ρV h'.val - 1) ^ d) v = 0 := by
      have h1 : v ∈ LinearMap.ker ((ρV h'.val - 1) ^ (max d n)) := by
        rw [LinearMap.mem_ker]
        obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (le_max_right d n)
        rw [ht, add_comm n t, pow_add, mul_apply_eq_comp, hkill_n, map_zero]
      rw [Module.End.ker_pow_eq_ker_pow_finrank_of_le (le_max_left d n)] at h1
      exact h1
    have hconj_pow : ∀ t : ℕ, T m ^ t * ρV g = ρV g * (ρV h'.val - 1) ^ t := fun t ↦ by
      induction t with
      | zero => simp
      | succ t iht =>
        have hstep : T m * ρV g = ρV g * (ρV h'.val - 1) := by
          simp only [T, sub_mul, mul_sub, one_mul, mul_one, ← map_mul]
          have : (a m).val * g = g * h'.val := by simp [h', mul_assoc]
          rw [this]
        calc T m ^ (t + 1) * ρV g = T m ^ t * (T m * ρV g) := by rw [pow_succ, mul_assoc]
          _ = (T m ^ t * ρV g) * (ρV h'.val - 1) := by rw [hstep, mul_assoc]
          _ = ρV g * (ρV h'.val - 1) ^ (t + 1) := by rw [iht, pow_succ, mul_assoc]
    have := congrArg (fun L : V →ₗ[ℚ] V ↦ L v) (hconj_pow d)
    change (T m ^ d) (ρV g v) = ρV g (((ρV h'.val - 1) ^ d) v) at this
    rw [this, hkill_d, map_zero]
  -- Build the commuting Engel flag on U!
  let TU : Fin k → (U →ₗ[ℚ] U) := fun m ↦
    (T m).restrict (fun v hv ↦ U.sub_mem (hU_Hinv (a m).val (a m).property v hv) hv)
  have hTU_cm : ∀ m₁ m₂, TU m₁ * TU m₂ = TU m₂ * TU m₁ := fun m₁ m₂ ↦ LinearMap.ext fun u ↦
    Subtype.ext (congrArg (fun L : V →ₗ[ℚ] V ↦ L u.val) (hT_comm m₁ m₂))
  have hTU_nl : ∀ m, IsNilpotent (TU m) := fun m ↦ hH_nil_on_U (a m)
  obtain ⟨FU, vU, hFU0, hFUtop, hFUmono, hFvU, hFcovU, hFactU⟩ :=
    commuting_nilpotent_flag TU hTU_cm hTU_nl
  let r := Module.finrank ℚ U
  -- Pull back subspaces of V to subgroups of G inside U₁ containing U₀!
  let mapQ : U₁ →* A := QuotientGroup.mk' N₀
  let pullSub : Submodule ℚ V → Subgroup G := fun S ↦
    ({ carrier := {u : U₁ | embV (Additive.ofMul (mapQ u)) ∈ S}
       one_mem' := by simp [map_one]
       mul_mem' := fun {x y} hx hy ↦ by
         change embV (Additive.ofMul (mapQ x * mapQ y)) ∈ S
         rw [ofMul_mul, map_add]; exact S.add_mem hx hy
       inv_mem' := fun {x} hx ↦ by
         change embV (Additive.ofMul (mapQ x)⁻¹) ∈ S
         rw [ofMul_inv, map_neg]; exact S.neg_mem hx } : Subgroup U₁).map U₁.subtype
  have hpull_mem : ∀ (S : Submodule ℚ V) (g : G),
      g ∈ pullSub S ↔ ∃ hg : g ∈ U₁, embV (Additive.ofMul (mapQ ⟨g, hg⟩)) ∈ S := fun S g ↦ by
    simp only [pullSub, Subgroup.mem_map, Subgroup.mem_mk, Subgroup.coe_subtype]
    constructor
    · rintro ⟨⟨x, hx⟩, hS, rfl⟩; exact ⟨hx, hS⟩
    · rintro ⟨hg, hS⟩; exact ⟨⟨g, hg⟩, hS, rfl⟩
  have hpull_U0 : ∀ S : Submodule ℚ V, U₀ ≤ pullSub S := fun S g hg ↦ by
    rw [hpull_mem]
    refine ⟨hU01 hg, ?_⟩
    have h1 : mapQ ⟨g, hU01 hg⟩ = 1 := (QuotientGroup.eq_one_iff _).mpr hg
    rw [h1]; simp
  have hpull_U1 : ∀ S : Submodule ℚ V, pullSub S ≤ U₁ := fun S g hg ↦ ((hpull_mem S g).mp hg).1
  have hconj_emb : ∀ (g : G) (u : U₁),
      embV (Additive.ofMul (mapQ ⟨g * u.val * g⁻¹, ‹U₁.Normal›.conj_mem u.val u.property g⟩)) =
        ρV g (embV (Additive.ofMul (mapQ u))) := fun g u ↦ by
    change _ = extendToV (αQ g).toLinearMap (embV (Additive.ofMul (mapQ u)))
    rw [hextend_emb]
    rfl
  let B₀ : Subgroup G := pullSub U
  let B_flag : Fin (r + 1) → Subgroup G := fun j ↦ pullSub ((FU j).map U.subtype)
  let M : Fin k → Subgroup G := fun m ↦ pullSub (W m)
  -- Normality of B₀ in G!
  have hB₀_norm : B₀.Normal := ⟨fun x hx g ↦ by
    obtain ⟨hxU₁, hxU⟩ := (hpull_mem U x).mp hx
    rw [hpull_mem]
    refine ⟨‹U₁.Normal›.conj_mem x hxU₁ g, ?_⟩
    rw [hconj_emb g ⟨x, hxU₁⟩]
    exact hU_Ginv g _ hxU⟩
  -- H-invariance and H-centrality of B_flag!
  have hH_acts_flag : ∀ j : Fin r, ∀ h ∈ H, ∀ x ∈ B_flag j.succ, ⁅x, h⁆ ∈ B_flag j.castSucc := by
    intro j h hh x hx
    obtain ⟨hxU₁, hxF⟩ := (hpull_mem _ x).mp hx
    let δU : H → (U →ₗ[ℚ] U) := fun y ↦
      (ρV y.val - 1).restrict (fun w hw ↦ U.sub_mem (hU_Hinv y.val y.property w hw) hw)
    -- Every h ∈ H maps FU j.succ into FU j.castSucc under ρV h - 1.
    let S_act : Subgroup H :=
      { carrier := {y : H | ∀ u ∈ FU j.succ, δU y u ∈ FU j.castSucc}
        one_mem' := fun u _ ↦ by
          have : δU 1 u = 0 := Subtype.ext (by
            change ρV 1 u.val - u.val = 0; rw [map_one]; simp)
          rw [this]; exact (FU j.castSucc).zero_mem
        mul_mem' := fun {y₁ y₂} hy₁ hy₂ u hu ↦ by
          have h2 : (⟨ρV y₂.val u.val, hU_Hinv y₂.val y₂.property u.val u.property⟩ : U) ∈
              FU j.succ := by
            have hd := hy₂ u hu
            have heq : (⟨ρV y₂.val u.val, hU_Hinv y₂.val y₂.property u.val u.property⟩ : U) =
                δU y₂ u + u :=
              Subtype.ext (by change ρV y₂.val u.val = (ρV y₂.val u.val - u.val) + u.val; abel)
            rw [heq]; exact (FU j.succ).add_mem (hFUmono j hd) hu
          have h1 := hy₁ ⟨ρV y₂.val u.val, hU_Hinv y₂.val y₂.property u.val u.property⟩ h2
          have heq : δU (y₁ * y₂) u =
              δU y₁ ⟨ρV y₂.val u.val, hU_Hinv y₂.val y₂.property u.val u.property⟩ + δU y₂ u :=
            Subtype.ext (by
            change ρV (y₁.val * y₂.val) u.val - u.val =
              (ρV y₁.val (ρV y₂.val u.val) - ρV y₂.val u.val) +
              (ρV y₂.val u.val - u.val)
            rw [map_mul]; change ρV y₁.val (ρV y₂.val u.val) - u.val = _; abel)
          rw [heq]; exact (FU j.castSucc).add_mem h1 (hy₂ u hu)
        inv_mem' := fun {y} hy u hu ↦ by
          have hyinv : (⟨ρV y⁻¹.val u.val, hU_Hinv y⁻¹.val y⁻¹.property u.val u.property⟩ : U) ∈
              FU j.succ := by
            let L : FU j.succ →ₗ[ℚ] FU j.succ :=
              { toFun := fun z ↦
                  ⟨⟨ρV y.val z.val.val, hU_Hinv y.val y.property z.val.val z.val.property⟩, by
                  have hd := hy z.val z.property
                  have heq : (⟨ρV y.val z.val.val,
                      hU_Hinv y.val y.property z.val.val z.val.property⟩ : U) =
                      δU y z.val + z.val :=
                    Subtype.ext (by
                      change ρV y.val z.val.val = (ρV y.val z.val.val - z.val.val) + z.val.val
                      abel)
                  rw [heq]; exact (FU j.succ).add_mem (hFUmono j hd) z.property⟩
                map_add' := fun a b ↦
                  Subtype.ext (Subtype.ext (map_add (ρV y.val) a.val.val b.val.val))
                map_smul' := fun c a ↦ Subtype.ext (Subtype.ext (map_smul (ρV y.val) c a.val.val)) }
            have hL_inj : Function.Injective L := fun a b hab ↦ by
              have h1 : ρV y.val a.val.val = ρV y.val b.val.val := congrArg (fun z ↦ z.val.val) hab
              have h2 : ρV y⁻¹.val (ρV y.val a.val.val) = ρV y⁻¹.val (ρV y.val b.val.val) :=
                congrArg (ρV y⁻¹.val) h1
              have hid : ∀ w : V, ρV y⁻¹.val (ρV y.val w) = w := fun w ↦ by
                change (ρV y⁻¹.val * ρV y.val) w = w
                rw [← map_mul, show y⁻¹.val * y.val = 1 from inv_mul_cancel y.val, map_one]; rfl
              rw [hid, hid] at h2
              exact Subtype.ext (Subtype.ext h2)
            have hL_surj : Function.Surjective L := LinearMap.injective_iff_surjective.mp hL_inj
            obtain ⟨z, hz⟩ := hL_surj ⟨u, hu⟩
            have hz_eq :
                z.val = ⟨ρV y⁻¹.val u.val, hU_Hinv y⁻¹.val y⁻¹.property u.val u.property⟩ :=
              Subtype.ext (by
              have h1 : ρV y.val z.val.val = u.val := congrArg (fun t ↦ t.val.val) hz
              change z.val.val = ρV y⁻¹.val u.val
              rw [← h1]
              change z.val.val = (ρV y⁻¹.val * ρV y.val) z.val.val
              rw [← map_mul, show y⁻¹.val * y.val = 1 from inv_mul_cancel y.val, map_one]; rfl)
            exact hz_eq ▸ z.property
          have h1 := hy ⟨ρV y⁻¹.val u.val, hU_Hinv y⁻¹.val y⁻¹.property u.val u.property⟩ hyinv
          have heq : δU y⁻¹ u =
              -(δU y ⟨ρV y⁻¹.val u.val, hU_Hinv y⁻¹.val y⁻¹.property u.val u.property⟩) :=
            Subtype.ext (by
              have h2 : ρV y.val (ρV y⁻¹.val u.val) = u.val := by
                change (ρV y.val * ρV y⁻¹.val) u.val = u.val
                rw [← map_mul, show y.val * y⁻¹.val = 1 from mul_inv_cancel y.val, map_one]; rfl
              change ρV y⁻¹.val u.val - u.val = -(ρV y.val (ρV y⁻¹.val u.val) - ρV y⁻¹.val u.val)
              rw [h2]; abel)
          rw [heq]; exact (FU j.castSucc).neg_mem h1 }
    have hS_top : S_act = ⊤ := eq_top_iff.mpr (ha_gen ▸ sup_le
      (by rw [Subgroup.closure_le]; rintro _ ⟨m, rfl⟩ u hu; exact hFactU m j u hu)
      (fun y hy u _ ↦ by
        have : δU y u = 0 := Subtype.ext (by
          change ρV y.val u.val - u.val = 0; rw [hF_triv y.val hy]; simp)
        rw [this]; exact (FU j.castSucc).zero_mem))
    have hmemU₁ : ⁅x, h⁆ ∈ U₁ := by
      rw [commutatorElement_def]
      have h1 : h * x⁻¹ * h⁻¹ ∈ U₁ := ‹U₁.Normal›.conj_mem x⁻¹ (U₁.inv_mem hxU₁) h
      have : x * h * x⁻¹ * h⁻¹ = x * (h * x⁻¹ * h⁻¹) := by group
      rw [this]; exact U₁.mul_mem hxU₁ h1
    rw [hpull_mem]
    refine ⟨hmemU₁, ?_⟩
    obtain ⟨u, huF, hueq⟩ := hxF
    change u.val = embV (Additive.ofMul (mapQ ⟨x, hxU₁⟩)) at hueq
    have hmemS : (⟨h, hh⟩ : H) ∈ S_act := by rw [hS_top]; trivial
    have hstep := hmemS u huF
    have hemb_comm : embV (Additive.ofMul (mapQ ⟨⁅x, h⁆, hmemU₁⟩)) = -(ρV h u.val - u.val) := by
      have h1 : (⟨⁅x, h⁆, hmemU₁⟩ : U₁) =
          ⟨x, hxU₁⟩ * ⟨h * x⁻¹ * h⁻¹, ‹U₁.Normal›.conj_mem x⁻¹ (U₁.inv_mem hxU₁) h⟩ := by
        ext; simp [commutatorElement_def, mul_assoc]
      rw [h1, mapQ.map_mul, ofMul_mul, map_add, hconj_emb h ⟨x⁻¹, U₁.inv_mem hxU₁⟩]
      have hinv : embV (Additive.ofMul (mapQ ⟨x⁻¹, U₁.inv_mem hxU₁⟩)) = -u.val := by
        have h2 : (⟨x⁻¹, U₁.inv_mem hxU₁⟩ : U₁) = (⟨x, hxU₁⟩ : U₁)⁻¹ := rfl
        rw [h2, mapQ.map_inv, ofMul_inv, map_neg, ← hueq]
      rw [hinv, map_neg, ← hueq]; abel
    rw [hemb_comm]
    exact ⟨-(δU ⟨h, hh⟩ u), (FU j.castSucc).neg_mem hstep, rfl⟩
  -- H-invariance of B_flag j!
  have hB_Hinv : ∀ j : Fin (r + 1), ∀ h ∈ H, ∀ x ∈ B_flag j, h * x * h⁻¹ ∈ B_flag j := fun j ↦ by
    refine Fin.induction ?_ ?_ j
    · intro h _ x hx
      have hx0 : x ∈ U₀ := by
        obtain ⟨hxU₁, hmem⟩ := (hpull_mem _ x).mp hx
        rw [hFU0, Submodule.map_bot, Submodule.mem_bot] at hmem
        have h1 : Additive.ofMul (mapQ ⟨x, hxU₁⟩) = 0 := hembV_inj (hmem.trans (map_zero embV).symm)
        have h2 : mapQ ⟨x, hxU₁⟩ = 1 := Additive.ofMul.injective h1
        exact (QuotientGroup.eq_one_iff (N := N₀) ⟨x, hxU₁⟩).mp h2
      exact hpull_U0 _ (‹U₀.Normal›.conj_mem x hx0 h)
    · intro i _ h hh x hx
      have hcomm := hH_acts_flag i h hh x hx
      have hcomm_inv : ⁅h, x⁆ ∈ B_flag i.castSucc := by
        have h1 : ⁅h, x⁆ = ⁅x, h⁆⁻¹ := by rw [commutatorElement_def, commutatorElement_def]; group
        rw [h1]; exact (B_flag i.castSucc).inv_mem hcomm
      have hrel : h * x * h⁻¹ = ⁅h, x⁆ * x := by simp [commutatorElement_def]
      rw [hrel]
      refine (B_flag i.succ).mul_mem ?_ hx
      obtain ⟨h1, h2⟩ := (hpull_mem _ ⁅h, x⁆).mp hcomm_inv
      rw [hpull_mem]; refine ⟨h1, ?_⟩
      obtain ⟨u, hu, heq⟩ := h2
      exact ⟨u, hFUmono i hu, heq⟩
  -- Build cyclic generators b_gen j for B_flag j.succ / B_flag j.castSucc!
  have hex_gen : ∀ j : Fin r, ∃ b ∈ B_flag j.succ,
      ∀ x ∈ B_flag j.succ, ∃ u ∈ B_flag j.castSucc, ∃ n : ℤ, x = u * b ^ n := by
    intro j
    -- Functional c_j : B_flag j.succ →* (Multiplicative ℚ) with ker = B_flag j.castSucc!
    have hex_c : ∀ x : B_flag j.succ,
        ∃! c : ℚ, embV (Additive.ofMul (mapQ ⟨x.val, hpull_U1 _ x.property⟩)) - c • (vU j).val ∈
          (FU j.castSucc).map U.subtype := by
      intro x
      obtain ⟨_, u, huF, hueq⟩ := (hpull_mem _ x.val).mp x.property
      change u.val = embV (Additive.ofMul (mapQ ⟨x.val, hpull_U1 _ x.property⟩)) at hueq
      obtain ⟨c, hc⟩ := hFcovU j u huF
      refine ⟨c, ?_, fun c' hc' ↦ ?_⟩
      · rw [← hueq]; exact ⟨u - c • vU j, hc, rfl⟩
      · obtain ⟨w, hwF, hweq⟩ := hc'
        change w.val =
          embV (Additive.ofMul (mapQ ⟨x.val, hpull_U1 _ x.property⟩)) - c' • (vU j).val at hweq
        have hdiff : (c' - c) • vU j ∈ FU j.castSucc := by
          have : (c' - c) • vU j = (u - c • vU j) - w := Subtype.ext (by
            have h1 : w.val = u.val - c' • (vU j).val := by rw [hweq, ← hueq]
            change (c' - c) • (vU j).val = (u.val - c • (vU j).val) - w.val
            rw [h1, sub_smul]; abel)
          rw [this]; exact (FU j.castSucc).sub_mem hc hwF
        by_contra hne
        have hne' : c' - c ≠ 0 := sub_ne_zero.mpr hne
        have hv_in : vU j ∈ FU j.castSucc := by
          have := (FU j.castSucc).smul_mem (c' - c)⁻¹ hdiff
          rwa [smul_smul, inv_mul_cancel₀ hne', one_smul] at this
        exact (hFvU j).2 hv_in
    choose c hc_prop hc_uniq using hex_c
    have hc_add : ∀ x y : B_flag j.succ, c (x * y) = c x + c y := fun x y ↦ by
      refine (hc_uniq (x * y) (c x + c y) ?_).symm
      dsimp only
      have h1 := hc_prop x
      have h2 := hc_prop y
      have hsum := ((FU j.castSucc).map U.subtype).add_mem h1 h2
      have heq : embV (Additive.ofMul (mapQ ⟨(x * y).val, hpull_U1 _ (x * y).property⟩)) -
          (c x + c y) • (vU j).val =
          (embV (Additive.ofMul (mapQ ⟨x.val, hpull_U1 _ x.property⟩)) - c x • (vU j).val) +
          (embV (Additive.ofMul (mapQ ⟨y.val, hpull_U1 _ y.property⟩)) - c y • (vU j).val) := by
        have hm : (⟨(x * y).val, hpull_U1 _ (x * y).property⟩ : U₁) =
            ⟨x.val, hpull_U1 _ x.property⟩ * ⟨y.val, hpull_U1 _ y.property⟩ := rfl
        rw [hm, mapQ.map_mul, ofMul_mul, map_add, add_smul]; abel
      rw [heq]; exact hsum
    have hc_zero : c 1 = 0 := by
      have := hc_add 1 1; rw [mul_one] at this; linarith
    have hc_inv : ∀ x : B_flag j.succ, c x⁻¹ = -c x := fun x ↦ by
      have := hc_add x x⁻¹; rw [mul_inv_cancel, hc_zero] at this; linarith
    -- Image of c in ℚ is finitely generated because B_flag j.succ / U₀ ≤ A (f.g. free abelian)!
    let subA : Subgroup A := (B_flag j.succ).subgroupOf U₁ |>.map mapQ
    have hsubA_fg : Group.FG subA := by
      -- Every subgroup of f.g. abelian group A is f.g. (polycyclic)!
      have : Group.IsPolycyclic A := @Group.IsPolycyclic.of_commGroup_fg A commA hA_fg
      have : Group.IsPolycyclic subA := Group.IsPolycyclic.subgroup subA
      exact Group.IsPolycyclic.fg
    obtain ⟨_, SA, _, hSA⟩ := Group.fg_iff'.mp hsubA_fg
    choose liftA hliftA using fun s : SA ↦
      (show ∃ x : B_flag j.succ, mapQ ⟨x.val, hpull_U1 _ x.property⟩ = s.val.val from by
      obtain ⟨u, hu, hueq⟩ := s.val.property
      exact ⟨⟨u.val, hu⟩, hueq⟩)
    let SQ : Finset ℚ := Finset.univ.image (fun s : SA ↦ c (liftA s))
    obtain ⟨g, hg⟩ := fg_addSubgroup_rat_isCyclic SQ
    have hc_in_cl : ∀ x : B_flag j.succ, c x ∈ AddSubgroup.closure (SQ : Set ℚ) := fun x ↦ by
      have hxA : (⟨mapQ ⟨x.val, hpull_U1 _ x.property⟩,
          ⟨⟨x.val, hpull_U1 _ x.property⟩, x.property, rfl⟩⟩ : subA) ∈
          Subgroup.closure (SA : Set subA) := by rw [hSA]; trivial
      -- Any two elements of B_flag j.succ with same image under mapQ have the same c!
      have hc_eq_of_mapQ : ∀ x y : B_flag j.succ,
          mapQ ⟨x.val, hpull_U1 _ x.property⟩ = mapQ ⟨y.val, hpull_U1 _ y.property⟩ → c x = c y :=
        fun x y hxy ↦
        hc_uniq y (c x) (by rw [← hxy]; exact hc_prop x)
      let Tsub : Subgroup subA :=
        { carrier := {q : subA | ∀ x : B_flag j.succ,
            mapQ ⟨x.val, hpull_U1 _ x.property⟩ = q.val → c x ∈ AddSubgroup.closure (SQ : Set ℚ)}
          one_mem' := fun x hx ↦ by
            have : c x = 0 := (hc_uniq x 0 (by
              dsimp only
              rw [hx, show (1 : subA).val = 1 from rfl, ofMul_one, map_zero, zero_smul, sub_zero]
              exact Submodule.zero_mem _)).symm
            rw [this]; exact AddSubgroup.zero_mem _
          mul_mem' := fun {q₁ q₂} hq₁ hq₂ x hx ↦ by
            obtain ⟨u₁, hu₁, hq₁eq⟩ := q₁.property
            obtain ⟨u₂, hu₂, hq₂eq⟩ := q₂.property
            let x₁ : B_flag j.succ := ⟨u₁.val, hu₁⟩
            let x₂ : B_flag j.succ := ⟨u₂.val, hu₂⟩
            have heq : c x = c x₁ + c x₂ := by
              rw [← hc_add x₁ x₂]
              exact hc_eq_of_mapQ x (x₁ * x₂) (by
                rw [hx]; change q₁.val * q₂.val = mapQ (u₁ * u₂); rw [map_mul, hq₁eq, hq₂eq])
            rw [heq]
            exact AddSubgroup.add_mem _ (hq₁ x₁ hq₁eq) (hq₂ x₂ hq₂eq)
          inv_mem' := fun {q} hq x hx ↦ by
            obtain ⟨u, hu, hqeq⟩ := q.property
            let x₁ : B_flag j.succ := ⟨u.val, hu⟩
            have heq : c x = -c x₁ := by
              rw [← hc_inv x₁]
              exact hc_eq_of_mapQ x x₁⁻¹ (by
                rw [hx]; change q.val⁻¹ = mapQ u⁻¹; rw [map_inv, hqeq])
            rw [heq]; exact AddSubgroup.neg_mem _ (hq x₁ hqeq) }
      have hle : Subgroup.closure (SA : Set subA) ≤ Tsub := by
        rw [Subgroup.closure_le]
        intro s hs x hx
        rw [hc_eq_of_mapQ x (liftA ⟨s, hs⟩) (hx.trans (hliftA ⟨s, hs⟩).symm)]
        exact AddSubgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨⟨s, hs⟩, Finset.mem_univ _, rfl⟩))
      exact hle hxA x rfl
    -- g is in the image of c!
    have hg_img : ∃ b : B_flag j.succ, c b = g := by
      have hg_cl : g ∈ AddSubgroup.closure (SQ : Set ℚ) := by
        rw [hg]; exact AddSubgroup.mem_zmultiples g
      let Img : AddSubgroup ℚ :=
        { carrier := Set.range c
          zero_mem' := ⟨1, hc_zero⟩
          add_mem' := fun {a b} ⟨x, hx⟩ ⟨y, hy⟩ ↦ ⟨x * y, by rw [hc_add, hx, hy]⟩
          neg_mem' := fun {a} ⟨x, hx⟩ ↦ ⟨x⁻¹, by rw [hc_inv, hx]⟩ }
      have hle : AddSubgroup.closure (SQ : Set ℚ) ≤ Img := by
        rw [AddSubgroup.closure_le]
        intro q hq
        obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq)
        exact ⟨liftA s, rfl⟩
      exact hle hg_cl
    obtain ⟨b, hb⟩ := hg_img
    refine ⟨b.val, b.property, fun x hx ↦ ?_⟩
    have hx_cl : c ⟨x, hx⟩ ∈ AddSubgroup.zmultiples g := hg ▸ hc_in_cl ⟨x, hx⟩
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp hx_cl
    let cHom : B_flag j.succ →* Multiplicative ℚ :=
      { toFun := fun y ↦ Multiplicative.ofAdd (c y)
        map_one' := by simp [hc_zero]
        map_mul' := fun y₁ y₂ ↦ by change Multiplicative.ofAdd (c (y₁ * y₂)) = _; rw [hc_add]; rfl }
    have hc_zpow : c (b ^ n) = n • g := by
      have h1 := map_zpow cHom b n
      have h2 := congrArg Multiplicative.toAdd h1
      simpa [cHom, hb] using h2
    have hdiff_c : c (⟨x, hx⟩ * (b ^ n)⁻¹) = 0 := by
      rw [hc_add, hc_inv, hc_zpow, hn, add_neg_cancel]
    have hu_mem : x * (b.val ^ n)⁻¹ ∈ B_flag j.castSucc := by
      have hp := hc_prop (⟨x, hx⟩ * (b ^ n)⁻¹)
      rw [hdiff_c, zero_smul, sub_zero] at hp
      rw [hpull_mem]
      exact ⟨hpull_U1 _ ((B_flag j.succ).mul_mem hx ((B_flag j.succ).inv_mem
        ((B_flag j.succ).zpow_mem b.property n))), hp⟩
    exact ⟨x * (b.val ^ n)⁻¹, hu_mem, n, by group⟩
  choose b_gen hb_mem hb_cov using hex_gen
  -- Denominator D for U₁ ^ D ≤ B₀ ⊔ ⨆ m, M m!
  have hD_basis : ∀ i : ι, ∃ (Di : ℕ), 0 < Di ∧
      ∃ (u : Q) (w : Fin k → Q), embV u ∈ U ∧ (∀ m, embV (w m) ∈ W m) ∧
        Di • bQ i = u + ∑ m : Fin k, w m := by
    intro i
    have h1 : embV (bQ i) ∈ U ⊔ ⨆ m : Fin k, W m := by rw [hfit_sup]; trivial
    obtain ⟨v₀, hv₀U, vW, hvW, hsum⟩ := Submodule.mem_sup.mp h1
    have hvW_sum : ∃ wV : Fin k → V, (∀ m, wV m ∈ W m) ∧ ∑ m : Fin k, wV m = vW := by
      have haux : ∀ (n : ℕ) (S : Fin n → Submodule ℚ V) (v : V), v ∈ ⨆ m : Fin n, S m →
          ∃ wV : Fin n → V, (∀ m, wV m ∈ S m) ∧ ∑ m : Fin n, wV m = v := by
        intro n
        induction n with
        | zero =>
          intro S v hv
          rw [iSup_of_empty, Submodule.mem_bot] at hv
          exact ⟨Fin.elim0, fun m ↦ Fin.elim0 m, by simp [hv]⟩
        | succ n ih =>
          intro S v hv
          have heq : (⨆ m : Fin (n + 1), S m) = S 0 ⊔ ⨆ m : Fin n, S m.succ := by
            refine le_antisymm (iSup_le fun m ↦ Fin.cases le_sup_left
              (fun j ↦ (le_iSup (fun t : Fin n ↦ S t.succ) j).trans le_sup_right) m)
              (sup_le (le_iSup S 0) (iSup_le fun j ↦ le_iSup S j.succ))
          rw [heq] at hv
          obtain ⟨a₀, ha₀, b₀, hb₀, rfl⟩ := Submodule.mem_sup.mp hv
          obtain ⟨w', hw', hw'sum⟩ := ih (fun j ↦ S j.succ) b₀ hb₀
          refine ⟨Fin.cases a₀ w', fun m ↦ Fin.cases ha₀ hw' m, ?_⟩
          rw [Fin.sum_univ_succ]; simp [hw'sum]
      exact haux k W vW hvW
    obtain ⟨wV, hwV_mem, hwV_sum⟩ := hvW_sum
    obtain ⟨q₀, u₀, hq₀_pos, hu₀_eq⟩ := hembV_clear v₀
    choose qm wm hqm_pos hwm_eq using fun m : Fin k ↦ hembV_clear (wV m)
    let Di : ℕ := q₀ * ∏ m : Fin k, qm m
    have hDi_pos : 0 < Di := Nat.mul_pos hq₀_pos (Finset.prod_pos fun m _ ↦ hqm_pos m)
    let u : Q := (∏ m : Fin k, qm m) • u₀
    let w : Fin k → Q := fun m ↦ (q₀ * ∏ j ∈ Finset.univ.erase m, qm j) • wm m
    refine ⟨Di, hDi_pos, u, w, ?_, ?_, ?_⟩
    · have : embV u = ((∏ m : Fin k, qm m : ℕ) : ℚ) • embV u₀ := by
        rw [map_nsmul, Nat.cast_smul_eq_nsmul]
      rw [this, hu₀_eq]; exact U.smul_mem _ (U.smul_mem _ hv₀U)
    · intro m
      have : embV (w m) = ((q₀ * ∏ j ∈ Finset.univ.erase m, qm j : ℕ) : ℚ) • embV (wm m) := by
        rw [map_nsmul, Nat.cast_smul_eq_nsmul]
      rw [this, hwm_eq m]; exact (W m).smul_mem _ ((W m).smul_mem _ (hwV_mem m))
    · apply hembV_inj
      rw [map_nsmul, map_add, map_sum, ← hsum, ← hwV_sum, smul_add, Finset.smul_sum]
      have hu_eq : embV u = (Di : ℚ) • v₀ := by
        change embV ((∏ m : Fin k, qm m) • u₀) = _
        rw [map_nsmul, hu₀_eq, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Nat.cast_mul, mul_comm]
      have hw_eq : ∀ m : Fin k, embV (w m) = (Di : ℚ) • wV m := fun m ↦ by
        change embV ((q₀ * ∏ j ∈ Finset.univ.erase m, qm j) • wm m) = _
        rw [map_nsmul, hwm_eq m, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
        congr 1
        have hprod : qm m * ∏ j ∈ Finset.univ.erase m, qm j = ∏ j : Fin k, qm j :=
          Finset.mul_prod_erase Finset.univ qm (Finset.mem_univ m)
        simp only [Di, ← hprod]; push_cast; ring
      rw [hu_eq, ← Nat.cast_smul_eq_nsmul ℚ]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [hw_eq m, Nat.cast_smul_eq_nsmul]
  choose D_i hDi_pos u_i w_i hu_i hw_i hDi_eq using hD_basis
  let D : ℕ := ∏ i : ι, D_i i
  have hD_pos : 0 < D := Finset.prod_pos fun i _ ↦ hDi_pos i
  -- Denominators δ m for surjectivity of T m on W m!
  have hdelta_ex : ∀ m : Fin k, ∃ δm : ℕ, 0 < δm ∧
      ∀ y ∈ M m, ∃ z ∈ M m, ⁅(a m).val, z⁆ * (y ^ δm)⁻¹ ∈ U₀ := by
    intro m
    let MmA : Subgroup A := (M m).subgroupOf U₁ |>.map mapQ
    have hMmA_fg : Group.FG MmA := by
      have : Group.IsPolycyclic A := @Group.IsPolycyclic.of_commGroup_fg A commA hA_fg
      have : Group.IsPolycyclic MmA := Group.IsPolycyclic.subgroup MmA
      exact Group.IsPolycyclic.fg
    obtain ⟨_, SM, _, hSM⟩ := Group.fg_iff'.mp hMmA_fg
    have hstep_s : ∀ s : SM, ∃ (ds : ℕ) (z : Q), 0 < ds ∧ embV z ∈ W m ∧
        T m (embV z) = (ds : ℚ) • embV (Additive.ofMul s.val.val) := fun s ↦ by
      obtain ⟨u, huM, hueq⟩ := s.val.property
      have huW : embV (Additive.ofMul s.val.val) ∈ W m := by
        rw [← hueq]; exact ((hpull_mem (W m) u.val).mp huM).2
      have ⟨_, hsurj⟩ := single_fitting_decomp (T m)
      obtain ⟨w', hw'W, hTw'⟩ := hsurj _ huW
      obtain ⟨ds, z, hds_pos, hz_eq⟩ := hembV_clear w'
      refine ⟨ds, z, hds_pos, by rw [hz_eq]; exact (W m).smul_mem _ hw'W, ?_⟩
      rw [hz_eq, map_smul, hTw']
    choose ds zs hds_pos hzs_W hzs_eq using hstep_s
    let δm : ℕ := ∏ s : SM, ds s
    have hδm_pos : 0 < δm := Finset.prod_pos fun s _ ↦ hds_pos s
    -- Closure of {q : MmA | ∃ z ∈ W m ∩ Q, T m (embV z) = δm • embV q}!
    let Good : Subgroup MmA :=
      { carrier := {q : MmA | ∃ z : Q, embV z ∈ W m ∧
          T m (embV z) = (δm : ℚ) • embV (Additive.ofMul q.val)}
        one_mem' := ⟨0, by simp⟩
        mul_mem' := fun {q₁ q₂} ⟨z₁, hz₁W, hz₁⟩ ⟨z₂, hz₂W, hz₂⟩ ↦
          ⟨z₁ + z₂, by rw [map_add]; exact (W m).add_mem hz₁W hz₂W, by
            change T m (embV (z₁ + z₂)) = (δm : ℚ) • embV (Additive.ofMul (q₁.val * q₂.val))
            rw [map_add, map_add, hz₁, hz₂, ofMul_mul, map_add, smul_add]⟩
        inv_mem' := fun {q} ⟨z, hzW, hz⟩ ↦
          ⟨-z, by rw [map_neg]; exact (W m).neg_mem hzW, by
            change T m (embV (-z)) = (δm : ℚ) • embV (Additive.ofMul q.val⁻¹)
            rw [map_neg, map_neg, hz, ofMul_inv, map_neg, smul_neg]⟩ }
    have hGood_top : Good = ⊤ := eq_top_iff.mpr (hSM ▸ by
      rw [Subgroup.closure_le]
      intro s hs
      let t : SM := ⟨s, hs⟩
      let mult : ℕ := ∏ r ∈ Finset.univ.erase t, ds r
      refine ⟨mult • zs t, ?_, ?_⟩
      · rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ]; exact (W m).smul_mem _ (hzs_W t)
      · rw [map_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, hzs_eq t, smul_smul]
        congr 1
        have hprod : ds t * mult = δm := Finset.mul_prod_erase Finset.univ ds (Finset.mem_univ t)
        rw [← hprod, Nat.cast_mul, mul_comm])
    refine ⟨δm, hδm_pos, fun y hyM ↦ ?_⟩
    have hyU₁ : y ∈ U₁ := hpull_U1 (W m) hyM
    let yA : MmA := ⟨mapQ ⟨y, hyU₁⟩, ⟨⟨y, hyU₁⟩, hyM, rfl⟩⟩
    have hyGood : yA ∈ Good := by rw [hGood_top]; trivial
    obtain ⟨zQ, hzW, hzT⟩ := hyGood
    obtain ⟨zU, hzU⟩ := QuotientGroup.mk_surjective (s := N₀) (Additive.toMul zQ)
    have hz_eq : Additive.ofMul (mapQ zU) = zQ := by
      change Additive.ofMul (QuotientGroup.mk zU) = zQ; rw [hzU]; rfl
    have hzM : zU.val ∈ M m := (hpull_mem (W m) zU.val).mpr ⟨zU.property, hz_eq.symm ▸ hzW⟩
    refine ⟨zU.val, hzM, ?_⟩
    have hcommU₁ : ⁅(a m).val, zU.val⁆ ∈ U₁ := by
      rw [commutatorElement_def]
      exact U₁.mul_mem (‹U₁.Normal›.conj_mem zU.val zU.property (a m).val) (U₁.inv_mem zU.property)
    have hdiffU₁ : ⁅(a m).val, zU.val⁆ * (y ^ δm)⁻¹ ∈ U₁ :=
      U₁.mul_mem hcommU₁ (U₁.inv_mem (U₁.pow_mem hyU₁ δm))
    have hemb0 : embV (Additive.ofMul (mapQ ⟨⁅(a m).val, zU.val⁆ * (y ^ δm)⁻¹, hdiffU₁⟩)) = 0 := by
      have h1 : (⟨⁅(a m).val, zU.val⁆ * (y ^ δm)⁻¹, hdiffU₁⟩ : U₁) =
          ⟨(a m).val * zU.val * (a m).val⁻¹, ‹U₁.Normal›.conj_mem zU.val zU.property (a m).val⟩ *
            zU⁻¹ *
            (⟨y, hyU₁⟩ ^ δm)⁻¹ := by ext; simp [commutatorElement_def, mul_assoc]
      rw [h1, mapQ.map_mul, mapQ.map_mul, mapQ.map_inv, mapQ.map_inv, mapQ.map_pow, ofMul_mul,
        ofMul_mul, ofMul_inv, ofMul_inv, ofMul_pow, map_add, map_add, map_neg, map_neg, map_nsmul,
        hconj_emb (a m).val zU, hz_eq]
      have hTm : ρV (a m).val (embV zQ) - embV zQ = T m (embV zQ) := rfl
      calc ρV (a m).val (embV zQ) + -embV zQ + -(δm • embV (Additive.ofMul (mapQ ⟨y, hyU₁⟩)))
          = T m (embV zQ) - (δm : ℚ) • embV (Additive.ofMul yA.val) := by
            rw [← hTm, Nat.cast_smul_eq_nsmul]; abel
        _ = 0 := by rw [hzT, sub_self]
    have hq1 : mapQ ⟨⁅(a m).val, zU.val⁆ * (y ^ δm)⁻¹, hdiffU₁⟩ = 1 :=
      Additive.ofMul.injective (hembV_inj (hemb0.trans (map_zero embV).symm))
    exact (QuotientGroup.eq_one_iff (N := N₀) ⟨⁅(a m).val, zU.val⁆ * (y ^ δm)⁻¹, hdiffU₁⟩).mp hq1
  choose δ hδ_pos hδ_surj using hdelta_ex
  -- Assemble all conclusions!
  refine ⟨r, D, δ, B₀, B_flag, b_gen, M, hD_pos, hδ_pos, hB₀_norm, hpull_U0 U, hpull_U1 U,
    ?_, ?_, ?_, fun _ ↦ Or.inr trivial, hB_Hinv, hH_acts_flag, hb_mem, hb_cov,
    fun m ↦ ⟨hpull_U0 (W m), hpull_U1 (W m)⟩, ?_, ?_, hδ_surj⟩
  · ext g; rw [hpull_mem]; simp only [hFU0, Submodule.map_bot, Submodule.mem_bot]
    constructor
    · rintro ⟨hgU₁, h0⟩
      have h1 : mapQ ⟨g, hgU₁⟩ = 1 :=
        Additive.ofMul.injective (hembV_inj (h0.trans (map_zero embV).symm))
      exact (QuotientGroup.eq_one_iff (N := N₀) ⟨g, hgU₁⟩).mp h1
    · intro hg; refine ⟨hU01 hg, ?_⟩
      have h1 : mapQ ⟨g, hU01 hg⟩ = 1 := (QuotientGroup.eq_one_iff (N := N₀) ⟨g, hU01 hg⟩).mpr hg
      rw [h1]; simp
  · change pullSub ((FU (Fin.last (Module.finrank ℚ U))).map U.subtype) = pullSub U
    rw [hFUtop, Submodule.map_top, Submodule.range_subtype]
  · intro j g hg
    obtain ⟨hgU₁, u, hu, heq⟩ := (hpull_mem _ g).mp hg
    exact (hpull_mem _ g).mpr ⟨hgU₁, u, hFUmono j hu, heq⟩
  · intro m h hh x hx
    obtain ⟨hxU₁, hxW⟩ := (hpull_mem (W m) x).mp hx
    rw [hpull_mem]
    refine ⟨‹U₁.Normal›.conj_mem x hxU₁ h, ?_⟩
    rw [hconj_emb h ⟨x, hxU₁⟩]
    exact hW_Hinv m h hh _ hxW
  · intro u huU₁
    let xQ : Q := Additive.ofMul (mapQ ⟨u, huU₁⟩)
    -- Express D • xQ = u' + ∑ m, w' m with embV u' ∈ U and embV (w' m) ∈ W m!
    have hDx : ∃ (uQ : Q) (wQ : Fin k → Q), embV uQ ∈ U ∧ (∀ m, embV (wQ m) ∈ W m) ∧
        D • xQ = uQ + ∑ m : Fin k, wQ m := by
      let c : ι → ℤ := fun i ↦ bQ.repr xQ i
      let q_of : ι → ℕ := fun i ↦ ∏ j ∈ Finset.univ.erase i, D_i j
      refine ⟨∑ i : ι, (c i * (q_of i : ℤ)) • u_i i,
        fun m ↦ ∑ i : ι, (c i * (q_of i : ℤ)) • w_i i m, ?_, ?_, ?_⟩
      · rw [map_sum]
        refine U.sum_mem fun i _ ↦ ?_
        rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℚ]
        exact U.smul_mem _ (hu_i i)
      · intro m; rw [map_sum]
        refine (W m).sum_mem fun i _ ↦ ?_
        rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℚ]
        exact (W m).smul_mem _ (hw_i i m)
      · have hx_sum : xQ = ∑ i : ι, c i • bQ i := (bQ.sum_repr xQ).symm
        conv_lhs => rw [hx_sum, Finset.smul_sum]
        rw [Finset.sum_comm, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hD_fac : D = q_of i * D_i i :=
          (Finset.mul_prod_erase Finset.univ D_i (Finset.mem_univ i)).symm.trans (mul_comm _ _)
        rw [← Finset.smul_sum, ← smul_add, ← hDi_eq i, ← natCast_zsmul, ← natCast_zsmul,
          smul_smul, smul_smul]
        congr 1
        rw [hD_fac, Nat.cast_mul]; ring
    obtain ⟨uQ, wQ, huQ, hwQ, hDx_eq⟩ := hDx
    obtain ⟨uG, huG⟩ := QuotientGroup.mk_surjective (s := N₀) (Additive.toMul uQ)
    choose wG hwG using fun m : Fin k ↦
      QuotientGroup.mk_surjective (s := N₀) (Additive.toMul (wQ m))
    have hu_B₀ : uG.val ∈ B₀ := (hpull_mem U uG.val).mpr ⟨uG.property, by
      change embV (Additive.ofMul (QuotientGroup.mk uG)) ∈ U; rw [huG]; exact huQ⟩
    have hw_M : ∀ m : Fin k, (wG m).val ∈ M m := fun m ↦
      (hpull_mem (W m) (wG m).val).mpr ⟨(wG m).property, by
      change embV (Additive.ofMul (QuotientGroup.mk (wG m))) ∈ W m; rw [hwG m]; exact hwQ m⟩
    -- Product of wG m lies in ⨆ m, M m!
    let P_w : U₁ := (List.ofFn wG).prod
    have hPw_mem : P_w.val ∈ ⨆ m : Fin k, M m := by
      have haux : ∀ L : List (Fin k), (L.map fun m ↦ (wG m).val).prod ∈ ⨆ m : Fin k, M m :=
        fun L ↦ by
        induction L with
        | nil => simp
        | cons m L ih =>
          rw [List.map_cons, List.prod_cons]
          exact Subgroup.mul_mem _ (le_iSup M m (hw_M m)) ih
      have hEq : P_w.val = ((List.finRange k).map fun m ↦ (wG m).val).prod := by
        change U₁.subtype (List.ofFn wG).prod = _
        rw [map_list_prod, List.map_ofFn, List.ofFn_eq_map]; rfl
      rw [hEq]; exact haux (List.finRange k)
    have hmap_Pw : Additive.ofMul (mapQ P_w) = ∑ m : Fin k, wQ m := by
      have haux : ∀ (n : ℕ) (f : Fin n → U₁),
          Additive.ofMul (mapQ (List.ofFn f).prod) = ∑ m : Fin n, Additive.ofMul (mapQ (f m)) := by
        intro n
        induction n with
        | zero => intro f; simp [map_one]
        | succ n ih =>
          intro f
          rw [List.ofFn_succ, List.prod_cons, mapQ.map_mul, ofMul_mul, ih, Fin.sum_univ_succ]
      rw [haux k wG]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      change Additive.ofMul (QuotientGroup.mk (wG m)) = wQ m
      rw [hwG m]; rfl
    have hdiff_U0 : u ^ D * (uG.val * P_w.val)⁻¹ ∈ U₀ := by
      have h1 : mapQ (⟨u, huU₁⟩ ^ D) = mapQ (uG * P_w) := by
        apply Additive.ofMul.injective
        rw [mapQ.map_pow, ofMul_pow, mapQ.map_mul, ofMul_mul, hmap_Pw]
        have hu_eq : Additive.ofMul (mapQ uG) = uQ := by
          change Additive.ofMul (QuotientGroup.mk uG) = uQ; rw [huG]; rfl
        rw [hu_eq]
        exact hDx_eq
      have h2 : mapQ (⟨u, huU₁⟩ ^ D * (uG * P_w)⁻¹) = 1 := by
        rw [mapQ.map_mul, mapQ.map_inv, h1, mul_inv_cancel]
      exact (QuotientGroup.eq_one_iff (N := N₀) ((⟨u, huU₁⟩ : U₁) ^ D * (uG * P_w)⁻¹)).mp h2
    have huD_eq : u ^ D = (u ^ D * (uG.val * P_w.val)⁻¹) * uG.val * P_w.val := by group
    rw [huD_eq]
    exact Subgroup.mul_mem _
      (Subgroup.mul_mem _ (Subgroup.mem_sup_left (hpull_U0 U hdiff_U0))
        (Subgroup.mem_sup_left hu_B₀))
      (Subgroup.mem_sup_right hPw_mem)

end GoodPrimeLayer

end PaperLib
