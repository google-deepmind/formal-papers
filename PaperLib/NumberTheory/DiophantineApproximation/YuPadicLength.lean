/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.DiophantineApproximation.YuPadicTaylor
public import PaperLib.NumberTheory.DiophantineApproximation.YuPadicGraded
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Length
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Local Length Bounds for Yu's Multiplicity Estimate

This module proves the three local length theorems bridging the Taylor local length bound
(`YuPadicTaylor.length_localizedModule_ge_choose`) and the multiplicity estimate:

1. `length_localizedModule_pow_le`: Lech-type upper bound
   `length R_p (R ⧸ I^k)_p ≤ ((k + c - 1).choose c) * length R_p (R ⧸ I)_p`
   for any `c`-generated ideal `I`.
2. `length_localizedModule_ge_pow` (Case I, unweighted):
   `((T₁ + 1)^t : ℕ∞) ≤ length R_p (R ⧸ I)_p` for a `t`-generated ideal `I` vanishing to
   order `≤ T₁` along `t` derivations with non-vanishing Jacobian determinant mod `p`.
3. `length_localizedModule_ge_pow_weighted` (Case II, weighted):
   `((T₁ + 1)^t : ℕ∞) ≤ length R_p (R ⧸ I)_p` for a `(t + 1)`-generated ideal `I` vanishing to
   order `≤ T₁` along `t` derivations killing `a_t ∈ p`, with an extra derivation `D_extra`
   satisfying `D_extra a_t ∉ p` and non-vanishing `t × t` Jacobian determinant mod `p`, proved via
   the flat radical extension `S = AdjoinRoot (X^(T₁+1) - C a_t)` and Case I's Taylor bound.
-/

@[expose] public section

open Filter Topology Polynomial
open scoped Matrix

namespace NumberField.YuPadic

/-! ### Section 1: Lech-Type Upper Bound on `length R_p (R ⧸ I^k)_p` -/

section LechUpperBound

private noncomputable def boundedExp (t B : ℕ) : Finset (Fin t →₀ ℕ) :=
  (Fintype.piFinset (fun _ : Fin t ↦ Finset.range (B + 1))).image Finsupp.equivFunOnFinite.symm
    |>.filter fun u ↦ (∑ i, u i) ≤ B

private theorem mem_boundedExp {t B : ℕ} {u : Fin t →₀ ℕ} :
    u ∈ boundedExp t B ↔ (∑ i, u i) ≤ B := by
  unfold boundedExp
  rw [Finset.mem_filter, and_iff_right_iff_imp]
  intro hsum
  rw [Finset.mem_image]
  refine ⟨fun i ↦ u i, Fintype.mem_piFinset.mpr fun i ↦ ?_, by ext i; simp⟩
  rw [Finset.mem_range]
  have hi : u i ≤ ∑ j, u j :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

private theorem card_boundedExp (t B : ℕ) :
    (boundedExp t B).card = (B + t).choose t := by
  induction t generalizing B with
  | zero =>
    have h : boundedExp 0 B = {0} := by
      ext u; simp [mem_boundedExp, Finsupp.ext_iff]
    simp [h]
  | succ t ih =>
    have hpart : (boundedExp (t + 1) B).card =
        ∑ k ∈ Finset.range (B + 1), (boundedExp t (B - k)).card := by
      let fib : ℕ → Finset (Fin (t + 1) →₀ ℕ) :=
        fun k ↦ (boundedExp (t + 1) B).filter fun u ↦ u (Fin.last t) = k
      have hbiUnion : boundedExp (t + 1) B = (Finset.range (B + 1)).biUnion fib := by
        ext u
        simp only [Finset.mem_biUnion, Finset.mem_range, fib, Finset.mem_filter]
        constructor
        · intro hu
          have hu' := mem_boundedExp.mp hu
          have hlast : u (Fin.last t) ≤ ∑ i, u i :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
          exact ⟨u (Fin.last t), by omega, hu, rfl⟩
        · rintro ⟨_, _, hu, _⟩; exact hu
      have hdisj : Set.PairwiseDisjoint (↑(Finset.range (B + 1)) : Set ℕ) fib := by
        intro k₁ _ k₂ _ hne
        change Disjoint (fib k₁) (fib k₂)
        rw [Finset.disjoint_left]
        intro u h1 h2
        simp only [fib, Finset.mem_filter] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
      rw [hbiUnion, Finset.card_biUnion hdisj]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ B := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      let f : (Fin (t + 1) →₀ ℕ) → (Fin t →₀ ℕ) :=
        fun u ↦ Finsupp.equivFunOnFinite.symm (fun i ↦ u i.castSucc)
      let g : (Fin t →₀ ℕ) → (Fin (t + 1) →₀ ℕ) :=
        fun v ↦ Finsupp.equivFunOnFinite.symm (Fin.snoc (fun i ↦ v i) k)
      refine Finset.card_nbij' f g ?_ ?_ ?_ ?_
      · intro u hu
        simp only [fib, Finset.mem_coe, Finset.mem_filter, mem_boundedExp] at hu ⊢
        have hsum : (∑ i : Fin t, f u i) + u (Fin.last t) = ∑ i : Fin (t + 1), u i := by
          rw [Fin.sum_univ_castSucc]; simp [f]
        omega
      · intro v hv
        simp only [fib, Finset.mem_coe, Finset.mem_filter, mem_boundedExp] at hv ⊢
        refine ⟨?_, by simp [g]⟩
        rw [Fin.sum_univ_castSucc]
        have h1 : ∑ i : Fin t, g v i.castSucc = ∑ i : Fin t, v i :=
          Finset.sum_congr rfl fun i _ ↦ by simp [g]
        have h2 : g v (Fin.last t) = k := by simp [g]
        omega
      · intro u hu
        simp only [fib, Finset.mem_coe, Finset.mem_filter] at hu
        ext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp [g, hu.2]
        · simp [g, f]
      · intro v _
        ext i; simp [f, g]
    rw [hpart]
    have hsum_eq : ∑ k ∈ Finset.range (B + 1), (boundedExp t (B - k)).card =
        ∑ j ∈ Finset.range (B + 1), (j + t).choose t := by
      refine Finset.sum_nbij' (fun k ↦ B - k) (fun j ↦ B - j) ?_ ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
      · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
      · intro k hk; rw [Finset.mem_range] at hk; omega
      · intro j hj; rw [Finset.mem_range] at hj; omega
      · intro k _; exact ih (B - k)
    rw [hsum_eq]
    clear hpart hsum_eq ih
    induction B with
    | zero => simp
    | succ B ihB =>
      rw [Finset.sum_range_succ, ihB]
      have h1 : B + 1 + (t + 1) = (B + (t + 1)) + 1 := by omega
      have h2 : B + 1 + t = B + (t + 1) := by omega
      rw [h1, Nat.choose_succ_succ, h2, add_comm]

private noncomputable def exactExp (c k : ℕ) : Finset (Fin c →₀ ℕ) :=
  (boundedExp c k).filter fun u ↦ (∑ i, u i) = k

private theorem mem_exactExp {c k : ℕ} {u : Fin c →₀ ℕ} :
    u ∈ exactExp c k ↔ (∑ i, u i) = k := by
  unfold exactExp
  rw [Finset.mem_filter, mem_boundedExp]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨le_of_eq h, h⟩⟩

private theorem card_exactExp_succ (c' k : ℕ) :
    (exactExp (c' + 1) k).card = (k + c').choose c' := by
  rw [← card_boundedExp c' k]
  let f : (Fin (c' + 1) →₀ ℕ) → (Fin c' →₀ ℕ) :=
    fun u ↦ Finsupp.equivFunOnFinite.symm (fun i ↦ u i.castSucc)
  let g : (Fin c' →₀ ℕ) → (Fin (c' + 1) →₀ ℕ) :=
    fun v ↦ Finsupp.equivFunOnFinite.symm (Fin.snoc (fun i ↦ v i) (k - ∑ i, v i))
  refine Finset.card_nbij' f g ?_ ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_coe, mem_exactExp] at hu
    rw [Finset.mem_coe, mem_boundedExp]
    have hsum : (∑ i : Fin c', f u i) + u (Fin.last c') = ∑ i : Fin (c' + 1), u i := by
      rw [Fin.sum_univ_castSucc]; simp [f]
    omega
  · intro v hv
    rw [Finset.mem_coe, mem_boundedExp] at hv
    rw [Finset.mem_coe, mem_exactExp, Fin.sum_univ_castSucc]
    have h1 : ∑ i : Fin c', g v i.castSucc = ∑ i : Fin c', v i :=
      Finset.sum_congr rfl fun i _ ↦ by simp [g]
    have h2 : g v (Fin.last c') = k - ∑ i : Fin c', v i := by simp [g]
    omega
  · intro u hu
    rw [Finset.mem_coe, mem_exactExp] at hu
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have hsum : (∑ j : Fin c', f u j) + u (Fin.last c') = k := by
        rw [← hu, Fin.sum_univ_castSucc]; simp [f]
      change Fin.snoc (α := fun _ ↦ ℕ) (fun i ↦ f u i) (k - ∑ i, f u i) (Fin.last c') =
        u (Fin.last c')
      rw [Fin.snoc_last]
      omega
    · simp [g, f]
  · intro v _
    ext i; simp [f, g]

private theorem pow_ideal_span_eq_span_monomials {R : Type*} [CommRing R]
    {c : ℕ} (g : Fin c → R) (k : ℕ) :
    Ideal.span (Set.range g) ^ k =
      Ideal.span (Set.range fun u : exactExp c k ↦ ∏ i : Fin c, g i ^ u.val i) := by
  classical
  set I := Ideal.span (Set.range g)
  induction k with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top]
    refine le_antisymm ?_ le_top
    rw [top_le_iff, Ideal.eq_top_iff_one]
    have h0 : (0 : Fin c →₀ ℕ) ∈ exactExp c 0 := by simp [mem_exactExp]
    have h1 : (1 : R) = ∏ i : Fin c, g i ^ (0 : Fin c →₀ ℕ) i := by simp
    rw [h1]
    exact Ideal.subset_span ⟨⟨0, h0⟩, rfl⟩
  | succ k ih =>
    apply le_antisymm
    · rw [pow_succ, ih]
      refine Ideal.mul_le.mpr fun a ha b hb ↦ ?_
      refine Submodule.span_induction ?_ (by simp)
        (fun x y _ _ hx hy ↦ by rw [add_mul]; exact Ideal.add_mem _ hx hy)
        (fun r x _ hx ↦ by rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ r hx) ha
      rintro _ ⟨⟨u, hu⟩, rfl⟩
      refine Submodule.span_induction ?_ (by simp)
        (fun x y _ _ hx hy ↦ by rw [mul_add]; exact Ideal.add_mem _ hx hy)
        (fun r x _ hx ↦ by rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ r hx) hb
      rintro _ ⟨i₀, rfl⟩
      set u' : Fin c →₀ ℕ := u + Finsupp.single i₀ 1
      have hu' : u' ∈ exactExp c (k + 1) := by
        rw [mem_exactExp] at hu ⊢
        simp [u', Finset.sum_add_distrib, hu]
      have hprod : (∏ i : Fin c, g i ^ u i) * g i₀ = ∏ i : Fin c, g i ^ u' i := by
        rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ g i ^ u i) (Finset.mem_univ i₀),
          ← Finset.mul_prod_erase Finset.univ (fun i ↦ g i ^ u' i) (Finset.mem_univ i₀)]
        have herase : ∏ i ∈ Finset.univ.erase i₀, g i ^ u i =
            ∏ i ∈ Finset.univ.erase i₀, g i ^ u' i := by
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
          simp [u', Finsupp.single_eq_of_ne hne]
        rw [herase]
        have hi₀ : u' i₀ = u i₀ + 1 := by simp [u']
        rw [hi₀, pow_succ]
        ring
      rw [hprod]
      exact Ideal.subset_span ⟨⟨u', hu'⟩, rfl⟩
    · rw [Ideal.span_le]
      rintro _ ⟨⟨u, hu⟩, rfl⟩
      dsimp only
      rw [mem_exactExp] at hu
      rw [← hu]
      have hmem : ∀ s : Finset (Fin c), (∏ i ∈ s, g i ^ u i) ∈ I ^ (∑ i ∈ s, u i) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s has ihs =>
          rw [Finset.prod_insert has, Finset.sum_insert has, pow_add]
          exact Ideal.mul_mem_mul
            (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self a)) (u a)) ihs
      exact hmem Finset.univ

private noncomputable def locMapOfLinear {R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (p : Ideal R) [p.IsPrime] (f : M →ₗ[R] N) :
    LocalizedModule p.primeCompl M →ₗ[Localization.AtPrime p] LocalizedModule p.primeCompl N where
  toFun x := LocalizedModule.liftOn x (fun a ↦ LocalizedModule.mk (f a.1) a.2) fun _ _ ⟨u, hu⟩ ↦ by
    rw [LocalizedModule.mk_eq]
    exact ⟨u, by simpa only [Submonoid.smul_def, map_smul] using congrArg f hu⟩
  map_add' x y := by
    induction x using LocalizedModule.induction_on with | h x₁ s₁ =>
    induction y using LocalizedModule.induction_on with | h x₂ s₂ =>
    rw [LocalizedModule.mk_add_mk, LocalizedModule.liftOn_mk, LocalizedModule.liftOn_mk,
      LocalizedModule.liftOn_mk, LocalizedModule.mk_add_mk, map_add, Submonoid.smul_def,
      Submonoid.smul_def, map_smul, map_smul]
    rfl
  map_smul' r x := by
    induction r using Localization.induction_on with | H rs =>
    rcases rs with ⟨r, s⟩
    induction x using LocalizedModule.induction_on with | h x t =>
    change LocalizedModule.liftOn (Localization.mk r s • LocalizedModule.mk x t) _ _ =
      Localization.mk r s • LocalizedModule.mk (f x) t
    rw [LocalizedModule.mk_smul_mk, LocalizedModule.liftOn_mk, LocalizedModule.mk_smul_mk, map_smul]

/-- **Lech-type power length bound**: for a `c`-generated ideal `I = span (range g)` in any
commutative ring `R`, a prime `p`, and any `k : ℕ`,
`length R_p (R ⧸ I^k)_p ≤ ((k + c - 1).choose c) * length R_p (R ⧸ I)_p`. -/
theorem length_localizedModule_pow_le
    {R : Type*} [CommRing R] (p : Ideal R) [p.IsPrime]
    {c : ℕ} (g : Fin c → R) (k : ℕ) :
    let I := Ideal.span (Set.range g)
    Module.length (Localization.AtPrime p) (LocalizedModule p.primeCompl (R ⧸ I ^ k)) ≤
      ((k + c - 1).choose c : ℕ∞) *
        Module.length (Localization.AtPrime p) (LocalizedModule p.primeCompl (R ⧸ I)) := by
  classical
  intro I
  set R_p := Localization.AtPrime p
  rcases c with _ | c'
  · -- Case `c = 0`: `I = ⊥`.
    have hI : I = ⊥ := by
      have hrange : Set.range g = ∅ := Set.range_eq_empty_iff.mpr inferInstance
      simp [I, hrange]
    rcases k with _ | k'
    · rw [pow_zero, Ideal.one_eq_top]
      have hsub : Subsingleton (LocalizedModule p.primeCompl (R ⧸ (⊤ : Ideal R))) := by
        refine ⟨fun x y ↦ ?_⟩
        induction x using LocalizedModule.induction_on with | h x s =>
        induction y using LocalizedModule.induction_on with | h y t =>
        rw [LocalizedModule.mk_eq]
        exact ⟨1, Subsingleton.elim _ _⟩
      rw [Module.length_eq_zero]
      exact zero_le
    · have hpow : I ^ (k' + 1) = I := by
        rw [hI, ← Ideal.zero_eq_bot, zero_pow (Nat.succ_ne_zero k'), Ideal.zero_eq_bot]
      rw [hpow]
      simp
  · -- Case `c = c' + 1 ≥ 1`: induction on `k`.
    induction k with
    | zero =>
      rw [pow_zero, Ideal.one_eq_top]
      have hsub : Subsingleton (LocalizedModule p.primeCompl (R ⧸ (⊤ : Ideal R))) := by
        refine ⟨fun x y ↦ ?_⟩
        induction x using LocalizedModule.induction_on with | h x s =>
        induction y using LocalizedModule.induction_on with | h y t =>
        rw [LocalizedModule.mk_eq]
        exact ⟨1, Subsingleton.elim _ _⟩
      rw [Module.length_eq_zero]
      exact zero_le
    | succ k ih =>
      -- Build the surjective `R_p`-linear map `π : (R ⧸ I^(k+1))_p → (R ⧸ I^k)_p`.
      have hle : I ^ (k + 1) ≤ I ^ k := Ideal.pow_le_pow_right (Nat.le_succ k)
      let q : (R ⧸ I ^ (k + 1)) →ₗ[R] (R ⧸ I ^ k) := Submodule.factor hle
      have hq_mk : ∀ r : R, q (Ideal.Quotient.mk (I ^ (k + 1)) r) = Ideal.Quotient.mk (I ^ k) r :=
        fun _ ↦ rfl
      have hq_surj : Function.Surjective q := Submodule.factor_surjective hle
      let π := locMapOfLinear p q
      have hπ_mk : ∀ x s, π (LocalizedModule.mk x s) = LocalizedModule.mk (q x) s :=
        fun _ _ ↦ rfl
      have hπ_surj : Function.Surjective π := by
        intro y
        induction y using LocalizedModule.induction_on with | h y s =>
        obtain ⟨x, rfl⟩ := hq_surj y
        exact ⟨LocalizedModule.mk x s, rfl⟩
      -- Exact sequence `0 → ker π → (R ⧸ I^(k+1))_p → (R ⧸ I^k)_p → 0`.
      have hlen_exact :
          Module.length R_p (LocalizedModule p.primeCompl (R ⧸ I ^ (k + 1))) =
            Module.length R_p (LinearMap.ker π) +
              Module.length R_p (LocalizedModule p.primeCompl (R ⧸ I ^ k)) :=
        Module.length_eq_add_of_exact (LinearMap.ker π).subtype π
          (Submodule.subtype_injective _) hπ_surj (LinearMap.exact_subtype_ker_map π)
      -- Surjection `Φ : (exactExp (c'+1) k → (R ⧸ I)_p) →ₗ[R_p] ker π`.
      let mon : exactExp (c' + 1) k → R := fun u ↦ ∏ i : Fin (c' + 1), g i ^ u.val i
      have hmon_mem : ∀ u, mon u ∈ I ^ k := by
        intro u
        rw [pow_ideal_span_eq_span_monomials]
        exact Ideal.subset_span ⟨u, rfl⟩
      let μ : exactExp (c' + 1) k → ((R ⧸ I) →ₗ[R] (R ⧸ I ^ (k + 1))) := fun u ↦
        Submodule.liftQ I
          ((Ideal.Quotient.mkₐ R (I ^ (k + 1))).toLinearMap.comp (LinearMap.mulLeft R (mon u)))
          (fun r hr ↦ by
            simp only [LinearMap.mem_ker, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
              Ideal.Quotient.mkₐ_eq_mk, LinearMap.mulLeft_apply, Ideal.Quotient.eq_zero_iff_mem]
            rw [pow_succ]
            exact Ideal.mul_mem_mul (hmon_mem u) hr)
      have hμ_mk : ∀ u (r : R),
          μ u (Ideal.Quotient.mk I r) = Ideal.Quotient.mk (I ^ (k + 1)) (mon u * r) :=
        fun _ _ ↦ rfl
      have hq_μ : ∀ u (x : R ⧸ I), q (μ u x) = 0 := by
        intro u x
        induction x using Quotient.inductionOn with | h r =>
        change q (Ideal.Quotient.mk (I ^ (k + 1)) (mon u * r)) = 0
        rw [hq_mk, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mul_mem_right r _ (hmon_mem u)
      let locμ : exactExp (c' + 1) k →
          (LocalizedModule p.primeCompl (R ⧸ I) →ₗ[R_p]
            LocalizedModule p.primeCompl (R ⧸ I ^ (k + 1))) := fun u ↦ locMapOfLinear p (μ u)
      have hπ_locμ : ∀ u x, π (locμ u x) = 0 := by
        intro u x
        induction x using LocalizedModule.induction_on with | h x s =>
        change LocalizedModule.mk (q (μ u x)) s = 0
        rw [hq_μ, LocalizedModule.zero_mk]
      let Φ : (exactExp (c' + 1) k → LocalizedModule p.primeCompl (R ⧸ I)) →ₗ[R_p]
          LinearMap.ker π :=
        { toFun := fun f ↦ ⟨∑ u, locμ u (f u), by
            rw [LinearMap.mem_ker, map_sum]
            exact Finset.sum_eq_zero fun u _ ↦ hπ_locμ u (f u)⟩
          map_add' := fun f₁ f₂ ↦ by
            apply Subtype.ext
            simp [map_add, Finset.sum_add_distrib]
          map_smul' := fun r f ↦ by
            apply Subtype.ext
            simp [map_smul, Finset.smul_sum] }
      have hΦ_surj : Function.Surjective Φ := by
        rintro ⟨z, hz⟩
        induction z using LocalizedModule.induction_on with | h x s =>
        induction x using Quotient.inductionOn with | h r =>
        rw [LinearMap.mem_ker, hπ_mk] at hz
        have hmk0 : LocalizedModule.mk (Ideal.Quotient.mk (I ^ k) r) s =
            LocalizedModule.mk (0 : R ⧸ I ^ k) 1 := by
          rw [LocalizedModule.zero_mk]
          exact hz
        rw [LocalizedModule.mk_eq] at hmk0
        rcases hmk0 with ⟨t, ht⟩
        simp only [one_smul, smul_zero, Submonoid.smul_def] at ht
        have htr_mem : (t : R) * r ∈ I ^ k := by
          have h1 : Ideal.Quotient.mk (I ^ k) ((t : R) * r) = 0 := by
            simpa [Algebra.smul_def] using ht
          exact Ideal.Quotient.eq_zero_iff_mem.mp h1
        rw [pow_ideal_span_eq_span_monomials, Ideal.mem_span_range_iff_exists_fun] at htr_mem
        rcases htr_mem with ⟨a, ha⟩
        refine ⟨fun u ↦ LocalizedModule.mk (Ideal.Quotient.mk I (a u)) (t * s), ?_⟩
        apply Subtype.ext
        change (∑ u, LocalizedModule.mk (μ u (Ideal.Quotient.mk I (a u))) (t * s)) =
          LocalizedModule.mk (Ideal.Quotient.mk (I ^ (k + 1)) r) s
        have hsum_mk : ∀ (S : Finset (exactExp (c' + 1) k)),
            (∑ u ∈ S, LocalizedModule.mk (Ideal.Quotient.mk (I ^ (k + 1)) (mon u * a u)) (t * s)) =
            LocalizedModule.mk
              (Ideal.Quotient.mk (I ^ (k + 1)) (∑ u ∈ S, mon u * a u)) (t * s) := by
          intro S
          induction S using Finset.induction_on with
          | empty => simp
          | @insert u S hu ihS =>
            rw [Finset.sum_insert hu, ihS, Finset.sum_insert hu, map_add,
              LocalizedModule.mk_add_mk, LocalizedModule.mk_eq]
            refine ⟨1, ?_⟩
            simp only [one_smul, Submonoid.smul_def, smul_add, mul_smul]
        simp_rw [hμ_mk]
        rw [hsum_mk Finset.univ]
        have hha : (∑ u : exactExp (c' + 1) k, mon u * a u) = (t : R) * r := by
          rw [← ha]
          refine Finset.sum_congr rfl fun u _ ↦ mul_comm _ _
        rw [hha, LocalizedModule.mk_eq]
        refine ⟨1, ?_⟩
        simp only [one_smul, Submonoid.smul_def, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
          Submonoid.coe_mul, map_mul]
        ring
      have hker_le : Module.length R_p (LinearMap.ker π) ≤
          ((k + c').choose c' : ℕ∞) *
            Module.length R_p (LocalizedModule p.primeCompl (R ⧸ I)) := by
        have h1 := Module.length_le_of_surjective Φ hΦ_surj
        rw [Module.length_pi_of_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
          card_exactExp_succ c' k, nsmul_eq_mul] at h1
        exact h1
      -- Combine via Pascal's identity.
      have hpascal : ((k + 1) + (c' + 1) - 1).choose (c' + 1) =
          (k + c').choose c' + (k + (c' + 1) - 1).choose (c' + 1) := by
        have h1 : (k + 1) + (c' + 1) - 1 = (k + c') + 1 := by omega
        have h2 : k + (c' + 1) - 1 = k + c' := by omega
        rw [h1, h2, Nat.choose_succ_succ]
      rw [hlen_exact, hpascal, Nat.cast_add, add_mul]
      exact add_le_add hker_le ih

end LechUpperBound

/-! ### Section 2: Power-Ideal Vanishing and Asymptotic Extraction -/

section PowerVanishing

/-- If `I` vanishes modulo `p` under all iterated derivations of order `< M`, then `I^m` vanishes
modulo `p` under all iterated derivations of order `< m * M`. -/
theorem iterDeriv_mem_of_pow
    {k R : Type*} [Field k] [CommRing R] [Algebra k R]
    (p I : Ideal R)
    {t M : ℕ} (D : Fin t → Derivation k R R)
    (hvan : ∀ x ∈ I, ∀ α : Fin t → ℕ, (∑ i, α i) < M → iterDeriv D α x ∈ p)
    (m : ℕ) {x : R} (hx : x ∈ I ^ m) (α : Fin t → ℕ) (hα : (∑ i, α i) < m * M) :
    iterDeriv D α x ∈ p := by
  induction m generalizing x α with
  | zero => simp at hα
  | succ m ih =>
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx (fun y hy z hz ↦ ?_)
      (fun y z hy hz ↦ by rw [map_add]; exact p.add_mem hy hz)
    rw [iterDeriv_mul]
    refine p.sum_mem fun β hβ ↦ ?_
    have hβle : ∀ i, β i ≤ α i := fun i ↦
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hβ i))
    have hsum_split : (∑ i, β i) + (∑ i, (α - β) i) = ∑ i, α i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.sub_apply]
      exact Nat.add_sub_of_le (hβle i)
    have hmul_eq : (m + 1) * M = m * M + M := by ring
    by_cases h1 : (∑ i, β i) < m * M
    · have hy' : iterDeriv D β y ∈ p := ih hy β h1
      exact p.mul_mem_right _ (p.mul_mem_left _ hy')
    · have h2 : (∑ i, (α - β) i) < M := by omega
      have hz' : iterDeriv D (α - β) z ∈ p := hvan z hz (α - β) h2
      exact p.mul_mem_left _ hz'

private theorem tendsto_choose_scaled (c M : ℕ) (hM : 1 ≤ M) :
    Tendsto (fun k : ℕ ↦ ((k * M - 1 + c).choose c : ℝ) / (k : ℝ) ^ c) atTop
      (nhds ((M : ℝ) ^ c / (c.factorial : ℝ))) := by
  have hcomp : Tendsto (fun k : ℕ ↦ (((k * M - 1) + c).choose c : ℝ) / ((k * M - 1 : ℕ) : ℝ) ^ c)
      atTop (nhds (1 / (c.factorial : ℝ))) := by
    have hmul : Tendsto (fun k : ℕ ↦ k * M - 1) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      refine ⟨b + 1, fun k hk ↦ ?_⟩
      have : k * M ≥ k * 1 := Nat.mul_le_mul_left k hM
      omega
    exact (tendsto_choose_add_div_pow c).comp hmul
  have hratio : Tendsto (fun k : ℕ ↦ (((k * M - 1 : ℕ) : ℝ) / (k : ℝ)) ^ c) atTop
      (nhds ((M : ℝ) ^ c)) := by
    have hbase : Tendsto (fun k : ℕ ↦ ((k * M - 1 : ℕ) : ℝ) / (k : ℝ)) atTop (nhds (M : ℝ)) := by
      have h1 : Tendsto (fun k : ℕ ↦ (M : ℝ) - 1 / (k : ℝ)) atTop (nhds ((M : ℝ) - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [sub_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hkm : 1 ≤ k * M := by nlinarith
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.cast_sub hkm, Nat.cast_mul, Nat.cast_one]
      field_simp [hk0]
    exact hbase.pow c
  have hprod := hcomp.mul hratio
  rw [one_div_mul_eq_div] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with k hk
  have hkm : 1 ≤ k * M - 1 := by
    have : 2 ≤ k * M := by nlinarith
    omega
  have hkm0 : (((k * M - 1 : ℕ) : ℝ)) ^ c ≠ 0 := pow_ne_zero c (Nat.cast_ne_zero.mpr (by omega))
  rw [div_pow, mul_div_assoc', div_mul_cancel₀ _ hkm0]

private theorem le_of_choose_asymp {c M L₀ : ℕ} (hM : 1 ≤ M) {C : ℕ} (hC : 1 ≤ C)
    (hineq : ∀ k : ℕ, 1 ≤ k →
      ((k * M - 1 + c).choose c : ℝ) ≤ (C : ℝ) * ((k + c - 1).choose c : ℝ) * (L₀ : ℝ)) :
    M ^ c ≤ C * L₀ := by
  have hL := tendsto_choose_scaled c M hM
  have hR1 := tendsto_choose_scaled c 1 le_rfl
  have hR : Tendsto (fun k : ℕ ↦
      (C : ℝ) * (((k + c - 1).choose c : ℝ) / (k : ℝ) ^ c) * (L₀ : ℝ)) atTop
      (nhds ((C : ℝ) * (1 / (c.factorial : ℝ)) * (L₀ : ℝ))) := by
    have hR2 := (hR1.const_mul (C : ℝ)).mul_const (L₀ : ℝ)
    simp only [Nat.cast_one, one_pow] at hR2
    refine hR2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have heq : k * 1 - 1 + c = k + c - 1 := by omega
    rw [heq]
  have hev : ∀ᶠ k : ℕ in atTop,
      ((k * M - 1 + c).choose c : ℝ) / (k : ℝ) ^ c ≤
        (C : ℝ) * (((k + c - 1).choose c : ℝ) / (k : ℝ) ^ c) * (L₀ : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hpow_pos : (0 : ℝ) < (k : ℝ) ^ c := pow_pos (Nat.cast_pos.mpr (by omega)) c
    have h := div_le_div_of_nonneg_right (hineq k hk) hpow_pos.le
    linarith [show (C : ℝ) * ((k + c - 1).choose c : ℝ) * (L₀ : ℝ) / (k : ℝ) ^ c =
      (C : ℝ) * (((k + c - 1).choose c : ℝ) / (k : ℝ) ^ c) * (L₀ : ℝ) by ring]
  have hlim := le_of_tendsto_of_tendsto hL hR hev
  have hfac_pos : (0 : ℝ) < (c.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos c)
  have hmul : (M : ℝ) ^ c ≤ (C : ℝ) * (L₀ : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hlim hfac_pos.le
    have hfac0 : (c.factorial : ℝ) ≠ 0 := hfac_pos.ne'
    have hL' : (M : ℝ) ^ c / (c.factorial : ℝ) * (c.factorial : ℝ) = (M : ℝ) ^ c :=
      div_mul_cancel₀ _ hfac0
    have hR' : (C : ℝ) * (1 / (c.factorial : ℝ)) * (L₀ : ℝ) * (c.factorial : ℝ) =
        (C : ℝ) * (L₀ : ℝ) := by
      field_simp [hfac0]
    linarith
  have _ := hC
  exact_mod_cast hmul

/-- **Case I (unweighted) local length lower bound**: if a `t`-generated ideal `I = span (range g)`
vanishes modulo `p` under all iterated derivations of order `≤ T₁` along `t` derivations `D`, and
`a : Fin t → R` in `p` has non-vanishing Jacobian determinant mod `p`, then
`((T₁ + 1)^t : ℕ∞) ≤ length R_p (R ⧸ I)_p`. -/
theorem length_localizedModule_ge_pow
    {k R : Type*} [Field k] [CharZero k] [CommRing R] [Algebra k R]
    (p : Ideal R) [p.IsPrime]
    {t T₁ : ℕ} (g : Fin t → R)
    (D : Fin t → Derivation k R R)
    (hvan : ∀ x ∈ Ideal.span (Set.range g), ∀ α : Fin t → ℕ, (∑ i, α i) ≤ T₁ →
      iterDeriv D α x ∈ p)
    (a : Fin t → R) (ha : ∀ j, a j ∈ p)
    (hdet : Matrix.det (fun j i : Fin t ↦ Ideal.Quotient.mk p (D i (a j))) ≠ 0) :
    (((T₁ + 1) ^ t : ℕ) : ℕ∞) ≤
      Module.length (Localization.AtPrime p)
        (LocalizedModule p.primeCompl (R ⧸ Ideal.span (Set.range g))) := by
  set I := Ideal.span (Set.range g)
  set M := T₁ + 1
  set L := Module.length (Localization.AtPrime p) (LocalizedModule p.primeCompl (R ⧸ I))
  cases hL : L with
  | top => exact le_top
  | coe L₀ =>
    suffices hnat : M ^ t ≤ 1 * L₀ by
      simpa only [one_mul, Nat.cast_le] using hnat
    refine le_of_choose_asymp (c := t) (M := M) (L₀ := L₀) (Nat.succ_pos T₁) le_rfl ?_
    intro m hm
    have hmM : 1 ≤ m * M := Nat.mul_pos hm (Nat.succ_pos T₁)
    have hvan_m : ∀ x ∈ I ^ m, ∀ α : Fin t → ℕ, (∑ i, α i) ≤ m * M - 1 →
        iterDeriv D α x ∈ p := by
      intro x hx α hα
      exact iterDeriv_mem_of_pow p I D
        (fun y hy β hβ ↦ hvan y hy β (Nat.lt_succ_iff.mp hβ)) m hx α
        (Nat.lt_of_le_of_lt hα (Nat.sub_lt hmM Nat.one_pos))
    have hlow := length_localizedModule_ge_choose p (I ^ m) D hvan_m a ha hdet
    have hupp := length_localizedModule_pow_le p g m
    change Module.length (Localization.AtPrime p) (LocalizedModule p.primeCompl (R ⧸ I ^ m)) ≤
      ((m + t - 1).choose t : ℕ∞) * L at hupp
    rw [hL] at hupp
    have hcomb := hlow.trans hupp
    norm_cast at hcomb
    have hreal : (((m * M - 1 + t).choose t : ℕ) : ℝ) ≤
        ((((m + t - 1).choose t * L₀ : ℕ) : ℝ)) := Nat.cast_le.mpr hcomb
    push_cast at hreal
    push_cast
    linarith

private theorem length_localizedModule_sup_pow_le {R : Type*} [CommRing R] (p : Ideal R)
    [p.IsPrime] (K : Ideal R) (x : R) (s : ℕ) :
    Module.length (Localization.AtPrime p)
        (LocalizedModule p.primeCompl (R ⧸ (K ⊔ Ideal.span {x ^ s}))) ≤
      (s : ℕ∞) * Module.length (Localization.AtPrime p)
        (LocalizedModule p.primeCompl (R ⧸ (K ⊔ Ideal.span {x}))) := by
  set R_p := Localization.AtPrime p
  induction s with
  | zero =>
    have htop : K ⊔ Ideal.span {(x : R) ^ 0} = ⊤ := by
      rw [pow_zero, Ideal.span_singleton_one, sup_top_eq]
    rw [htop, Nat.cast_zero, zero_mul]
    have hsub : Subsingleton (LocalizedModule p.primeCompl (R ⧸ (⊤ : Ideal R))) := by
      refine ⟨fun a b ↦ ?_⟩
      induction a using LocalizedModule.induction_on with | h a₁ sa =>
      induction b using LocalizedModule.induction_on with | h b₁ sb =>
      have ha0 : a₁ = 0 := Subsingleton.elim _ _
      have hb0 : b₁ = 0 := Subsingleton.elim _ _
      rw [ha0, hb0, LocalizedModule.zero_mk, LocalizedModule.zero_mk]
    exact le_of_eq (Module.length_eq_zero_iff.mpr hsub)
  | succ s ih =>
    set I_s := K ⊔ Ideal.span {x ^ s}
    set I_s1 := K ⊔ Ideal.span {x ^ (s + 1)}
    set I_1 := K ⊔ Ideal.span {x}
    have hle : I_s1 ≤ I_s := sup_le_sup_left
      (Ideal.span_singleton_le_span_singleton.mpr ⟨x, by rw [pow_succ]⟩) K
    let q : (R ⧸ I_s1) →ₗ[R] (R ⧸ I_s) := Submodule.factor hle
    let π := locMapOfLinear p q
    have hπ_surj : Function.Surjective π := fun y ↦ by
      induction y using LocalizedModule.induction_on with | h y u =>
      obtain ⟨z, rfl⟩ := Submodule.factor_surjective hle y
      exact ⟨LocalizedModule.mk z u, rfl⟩
    have hlen_exact :
        Module.length R_p (LocalizedModule p.primeCompl (R ⧸ I_s1)) =
          Module.length R_p (LinearMap.ker π) +
            Module.length R_p (LocalizedModule p.primeCompl (R ⧸ I_s)) :=
      Module.length_eq_add_of_exact (LinearMap.ker π).subtype π
        (Submodule.subtype_injective _) hπ_surj (LinearMap.exact_subtype_ker_map π)
    let μ : (R ⧸ I_1) →ₗ[R] (R ⧸ I_s1) :=
      Submodule.liftQ I_1
        ((Ideal.Quotient.mkₐ R I_s1).toLinearMap.comp (LinearMap.mulLeft R (x ^ s)))
        (fun r hr ↦ by
          simp only [LinearMap.mem_ker, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
            Ideal.Quotient.mkₐ_eq_mk, LinearMap.mulLeft_apply, Ideal.Quotient.eq_zero_iff_mem]
          rcases Submodule.mem_sup.mp hr with ⟨a, ha, b, hb, rfl⟩
          rw [mul_add]
          refine I_s1.add_mem (Ideal.mem_sup_left (K.mul_mem_left _ ha)) ?_
          rcases Ideal.mem_span_singleton.mp hb with ⟨c, rfl⟩
          rw [← mul_assoc, ← pow_succ]
          exact Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨c, rfl⟩))
    let Φ : LocalizedModule p.primeCompl (R ⧸ I_1) →ₗ[R_p] LinearMap.ker π :=
      { toFun := fun z ↦ ⟨locMapOfLinear p μ z, by
          induction z using LocalizedModule.induction_on with | h y u =>
          induction y using Quotient.inductionOn with | h r =>
          change LocalizedModule.mk (q (μ (Ideal.Quotient.mk I_1 r))) u = 0
          have h0 : q (μ (Ideal.Quotient.mk I_1 r)) = 0 := by
            change Ideal.Quotient.mk I_s (x ^ s * r) = 0
            exact Ideal.Quotient.eq_zero_iff_mem.mpr
              (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨r, rfl⟩))
          rw [h0, LocalizedModule.zero_mk]⟩
        map_add' := fun a b ↦ Subtype.ext (map_add _ a b)
        map_smul' := fun c a ↦ Subtype.ext (map_smul _ c a) }
    have hΦ_surj : Function.Surjective Φ := by
      rintro ⟨z, hz⟩
      induction z using LocalizedModule.induction_on with | h y u =>
      induction y using Quotient.inductionOn with | h r =>
      have hmk0 : LocalizedModule.mk (Ideal.Quotient.mk I_s r) u =
          LocalizedModule.mk (0 : R ⧸ I_s) 1 := by
        rw [LocalizedModule.zero_mk]; exact hz
      rcases LocalizedModule.mk_eq.mp hmk0 with ⟨w, hw⟩
      simp only [one_smul, smul_zero, Submonoid.smul_def] at hw
      have hwr : (w : R) * r ∈ I_s := Ideal.Quotient.eq_zero_iff_mem.mp (by
        simpa [Algebra.smul_def] using hw)
      rcases Submodule.mem_sup.mp hwr with ⟨a, ha, b, hb, hab⟩
      rcases Ideal.mem_span_singleton.mp hb with ⟨c, rfl⟩
      refine ⟨LocalizedModule.mk (Ideal.Quotient.mk I_1 c) (w * u), Subtype.ext ?_⟩
      change LocalizedModule.mk (Ideal.Quotient.mk I_s1 (x ^ s * c)) (w * u) =
        LocalizedModule.mk (Ideal.Quotient.mk I_s1 r) u
      rw [LocalizedModule.mk_eq]
      refine ⟨1, ?_⟩
      simp only [one_smul, Submonoid.smul_def, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
        Submonoid.coe_mul, ← map_mul, Ideal.Quotient.eq]
      have hdiff : (u : R) * (x ^ s * c) - (w : R) * (u : R) * r = -((u : R) * a) := by
        linear_combination (u : R) * hab
      rw [hdiff]
      exact I_s1.neg_mem (Ideal.mem_sup_left (K.mul_mem_left _ ha))
    have hker_le : Module.length R_p (LinearMap.ker π) ≤
        Module.length R_p (LocalizedModule p.primeCompl (R ⧸ I_1)) :=
      Module.length_le_of_surjective Φ hΦ_surj
    rw [hlen_exact, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    exact add_le_add ih hker_le

/-- **Mixed-order local length lower bound (Case I)**: if `g : Fin t → R` has `g i` vanishing to
order `< m i` (`1 ≤ m i`) modulo `p` along `t` derivations `D : Fin t → Derivation k R R` whose
`t × t` Jacobian determinant at `a : Fin t → R` (`a j ∈ p`) is nonzero mod `p`, then
`(∏ i, m i : ℕ∞) ≤ length R_p (R ⧸ span (range g))_p`. -/
theorem length_localizedModule_ge_prod
    {k R : Type*} [Field k] [CharZero k] [CommRing R] [Algebra k R]
    (p : Ideal R) [p.IsPrime]
    {t : ℕ} (g : Fin t → R) (m : Fin t → ℕ) (hm : ∀ i, 1 ≤ m i)
    (D : Fin t → Derivation k R R)
    (hvan : ∀ i : Fin t, ∀ α : Fin t → ℕ, (∑ j, α j) < m i → iterDeriv D α (g i) ∈ p)
    (a : Fin t → R) (ha : ∀ j, a j ∈ p)
    (hdet : Matrix.det (fun j i : Fin t ↦ Ideal.Quotient.mk p (D i (a j))) ≠ 0) :
    ((∏ i : Fin t, m i : ℕ) : ℕ∞) ≤
      Module.length (Localization.AtPrime p)
        (LocalizedModule p.primeCompl (R ⧸ Ideal.span (Set.range g))) := by
  classical
  set M := ∏ i : Fin t, m i
  have hM_pos : 1 ≤ M := Finset.one_le_prod fun i _ ↦ hm i
  set e : Fin t → ℕ := fun i ↦ M / m i
  have he_mul : ∀ i : Fin t, e i * m i = M := fun i ↦
    Nat.div_mul_cancel (Finset.dvd_prod_of_mem m (Finset.mem_univ i))
  have he_pos : ∀ i : Fin t, 1 ≤ e i := fun i ↦ by
    have : 0 < e i := Nat.pos_of_ne_zero fun h0 ↦ by
      have := he_mul i; rw [h0, zero_mul] at this; omega
    exact this
  let g' : Fin t → R := fun i ↦ g i ^ e i
  have hspan_van : ∀ (S : Set R) (N : ℕ),
      (∀ z ∈ S, ∀ α : Fin t → ℕ, (∑ j, α j) < N → iterDeriv D α z ∈ p) →
      ∀ x ∈ Ideal.span S, ∀ α : Fin t → ℕ, (∑ j, α j) < N → iterDeriv D α x ∈ p := by
    intro S N hS x hx
    refine Submodule.span_induction (fun z hz ↦ hS z hz)
      (fun α _ ↦ by rw [map_zero]; exact p.zero_mem)
      (fun y z _ _ hy hz α hα ↦ by rw [map_add]; exact p.add_mem (hy α hα) (hz α hα))
      (fun s y _ hy α hα ↦ by
        rw [smul_eq_mul, iterDeriv_mul]
        refine p.sum_mem fun β _ ↦ p.mul_mem_left _ (hy (α - β) (lt_of_le_of_lt
          (Finset.sum_le_sum fun j _ ↦ Nat.sub_le (α j) (β j)) hα))) hx
  have hvan_g' : ∀ x ∈ Ideal.span (Set.range g'), ∀ α : Fin t → ℕ, (∑ j, α j) ≤ M - 1 →
      iterDeriv D α x ∈ p := fun x hx α hα ↦
    hspan_van (Set.range g') M (by
      rintro _ ⟨i, rfl⟩ β hβ
      exact iterDeriv_mem_of_pow p (Ideal.span {g i}) D
        (hspan_van {g i} (m i) (by rintro _ rfl; exact hvan i))
        (e i) (Ideal.pow_mem_pow (Ideal.subset_span rfl) (e i)) β (by rw [he_mul i]; exact hβ))
      x hx α (by omega)
  have hlow := length_localizedModule_ge_pow p g' (T₁ := M - 1) D hvan_g' a ha hdet
  rw [Nat.sub_add_cancel hM_pos] at hlow
  -- Step-by-step generator replacement: `length (R ⧸ (g_i^{e_i}))_p ≤ (∏ e_i) * length`.
  have hstep : ∀ s : Finset (Fin t),
      Module.length (Localization.AtPrime p) (LocalizedModule p.primeCompl
        (R ⧸ Ideal.span (Set.range fun i : Fin t ↦ if i ∈ s then g i ^ e i else g i))) ≤
      ((∏ i ∈ s, e i : ℕ) : ℕ∞) *
        Module.length (Localization.AtPrime p)
          (LocalizedModule p.primeCompl (R ⧸ Ideal.span (Set.range g))) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Nat.cast_one, one_mul]
      exact le_rfl
    | @insert a s ha ih =>
      set K := Ideal.span (Set.range fun i : Fin t ↦
        if i = a then (0 : R) else if i ∈ s then g i ^ e i else g i)
      have hspan_eq : ∀ y : R,
          Ideal.span (Set.range fun i : Fin t ↦
            if i = a then y else if i ∈ s then g i ^ e i else g i) = K ⊔ Ideal.span {y} := by
        intro y
        refine le_antisymm ?_ ?_
        · rw [Ideal.span_le]
          rintro _ ⟨i, rfl⟩
          by_cases hia : i = a
          · subst hia; simp only [↓reduceIte]; exact Ideal.mem_sup_right (Ideal.subset_span rfl)
          · simp only [hia, ↓reduceIte]
            exact Ideal.mem_sup_left (Ideal.subset_span ⟨i, by simp [hia]⟩)
        · refine sup_le (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
          · rintro _ ⟨i, rfl⟩
            by_cases hia : i = a
            · subst hia; simp
            · simp only [hia, ↓reduceIte]
              exact Ideal.subset_span ⟨i, by simp [hia]⟩
          · rintro _ rfl; exact Ideal.subset_span ⟨a, by simp⟩
      have h1 : (fun i : Fin t ↦ if i ∈ insert a s then g i ^ e i else g i) =
          (fun i : Fin t ↦ if i = a then g a ^ e a else if i ∈ s then g i ^ e i else g i) := by
        ext i; by_cases hia : i = a <;> simp [hia]
      have h2 : (fun i : Fin t ↦ if i ∈ s then g i ^ e i else g i) =
          (fun i : Fin t ↦ if i = a then g a else if i ∈ s then g i ^ e i else g i) := by
        ext i; by_cases hia : i = a
        · subst hia; simp [ha]
        · simp [hia]
      rw [h1, hspan_eq (g a ^ e a), Finset.prod_insert ha, Nat.cast_mul, mul_assoc]
      refine (length_localizedModule_sup_pow_le p K (g a) (e a)).trans ?_
      rw [← hspan_eq (g a), ← h2]
      gcongr
  have hupp := hstep Finset.univ
  have hrange_eq : (fun i : Fin t ↦ if i ∈ (Finset.univ : Finset (Fin t)) then g i ^ e i else g i)
      = g' := by ext i; simp [g']
  rw [hrange_eq] at hupp
  have hcomb := hlow.trans hupp
  cases hL : Module.length (Localization.AtPrime p)
      (LocalizedModule p.primeCompl (R ⧸ Ideal.span (Set.range g))) with
  | top => exact le_top
  | coe L₀ =>
    rw [hL] at hcomb
    norm_cast at hcomb
    have hprod_eq : (∏ i : Fin t, e i) * M = M ^ t := by
      calc (∏ i : Fin t, e i) * M = ∏ i : Fin t, (e i * m i) := by rw [Finset.prod_mul_distrib]
        _ = ∏ _ : Fin t, M := Finset.prod_congr rfl fun i _ ↦ he_mul i
        _ = M ^ t := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hpe_pos : 0 < ∏ i : Fin t, e i := Finset.prod_pos fun i _ ↦ he_pos i
    rw [← hprod_eq] at hcomb
    exact Nat.cast_le.mpr (Nat.le_of_mul_le_mul_left hcomb hpe_pos)

end PowerVanishing

/-! ### Section 3: Weighted Local Length Lower Bound (Case II) via Radical Extension -/

section WeightedLength

private noncomputable def polyCoeffLift {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    (d : Derivation k R R) : Derivation k R[X] R[X] := by
  have hcoeff : ∀ (f : R[X]) (m : ℕ),
      (f.sum fun j r ↦ Polynomial.monomial j (d r)).coeff m = d (f.coeff m) := by
    intro f m
    simp only [Polynomial.sum_def, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply]
    rw [Finset.sum_ite_eq f.support m]
    by_cases hm : m ∈ f.support
    · simp [hm]
    · simp [hm, Polynomial.notMem_support_iff.mp hm]
  exact
    { toFun := fun f ↦ f.sum fun j r ↦ Polynomial.monomial j (d r)
      map_add' := fun f g ↦ by
        ext m
        change ((f + g).sum fun j r ↦ Polynomial.monomial j (d r)).coeff m =
          ((f.sum fun j r ↦ Polynomial.monomial j (d r)) +
            (g.sum fun j r ↦ Polynomial.monomial j (d r))).coeff m
        simp [hcoeff]
      map_smul' := fun c f ↦ by
        ext m
        change ((c • f).sum fun j r ↦ Polynomial.monomial j (d r)).coeff m =
          (c • (f.sum fun j r ↦ Polynomial.monomial j (d r))).coeff m
        simp [hcoeff, Derivation.map_smul]
      map_one_eq_zero' := by
        ext m
        change ((1 : R[X]).sum fun j r ↦ Polynomial.monomial j (d r)).coeff m = (0 : R[X]).coeff m
        rw [hcoeff, Polynomial.coeff_one, Polynomial.coeff_zero]
        split_ifs <;> simp [d.map_one_eq_zero]
      leibniz' := fun f g ↦ by
        ext m
        change ((f * g).sum fun j r ↦ Polynomial.monomial j (d r)).coeff m =
          (f * (g.sum fun j r ↦ Polynomial.monomial j (d r)) +
            g * (f.sum fun j r ↦ Polynomial.monomial j (d r))).coeff m
        simp only [hcoeff, Polynomial.coeff_add, Polynomial.coeff_mul, map_sum,
          Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
        congr 1; rw [← Finset.Nat.sum_antidiagonal_swap]; rfl }

private theorem polyCoeffLift_C {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    (d : Derivation k R R) (r : R) :
    polyCoeffLift d (Polynomial.C r) = Polynomial.C (d r) := by
  ext m
  change ((Polynomial.C r).sum fun j a ↦ Polynomial.monomial j (d a)).coeff m =
    (Polynomial.C (d r)).coeff m
  simp only [Polynomial.sum_def, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply,
    Polynomial.coeff_C]
  rw [Finset.sum_ite_eq]
  by_cases hm : m = 0
  · subst hm
    by_cases hr : r = 0
    · subst hr; simp
    · have hmem : (0 : ℕ) ∈ (Polynomial.C r).support := by
        rw [Polynomial.mem_support_iff, Polynomial.coeff_C_zero]; exact hr
      simp [hmem]
  · simp [hm]

private theorem polyCoeffLift_X {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    (d : Derivation k R R) :
    polyCoeffLift d (Polynomial.X : R[X]) = 0 := by
  ext m
  change ((Polynomial.X : R[X]).sum fun j a ↦ Polynomial.monomial j (d a)).coeff m = 0
  simp only [Polynomial.sum_def, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply]
  rw [Finset.sum_ite_eq]
  split_ifs with hm
  · rw [Polynomial.coeff_X]; split_ifs <;> simp [d.map_one_eq_zero]
  · rfl

private noncomputable def polyDerivX (k R : Type*) [CommRing k] [CommRing R] [Algebra k R] :
    Derivation k R[X] R[X] where
  toFun := Polynomial.derivative
  map_add' _ _ := Polynomial.derivative_add
  map_smul' c f := by
    have hc : algebraMap k R[X] c = Polynomial.C (algebraMap k R c) := rfl
    rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, hc, Polynomial.derivative_C_mul]
  map_one_eq_zero' := Polynomial.derivative_one
  leibniz' f g := by
    change Polynomial.derivative (f * g) =
      f • Polynomial.derivative g + g • Polynomial.derivative f
    simp only [Polynomial.derivative_mul, smul_eq_mul]
    ring

/-- **Mixed-order weighted local length lower bound (Case II)**: if a `(t + 1)`-generated ideal
`I = span (range g)` has `g j` vanishing modulo `p` under all iterated derivations of order
`< m j` (`1 ≤ m j ≤ m 0`) along `t` derivations `D : Fin t → Derivation k R R`,
`a : Fin (t + 1) → R` has all coordinates in `p`, every `D i` kills `a (Fin.last t)` identically,
`D_extra (a (Fin.last t)) ∉ p`, and the `t × t` Jacobian determinant
`det (D i (a j.castSucc) mod p)` is nonzero, then
`(∏ i : Fin t, m i.succ : ℕ∞) ≤ length R_p (R ⧸ I)_p`. -/
theorem length_localizedModule_ge_prod_weighted
    {k R : Type*} [Field k] [CharZero k] [CommRing R] [Algebra k R]
    (p : Ideal R) [p.IsPrime]
    {t : ℕ} (g : Fin (t + 1) → R) (m : Fin (t + 1) → ℕ)
    (hm : ∀ j, 1 ≤ m j) (hm0 : ∀ j, m j ≤ m 0)
    (D : Fin t → Derivation k R R)
    (D_extra : Derivation k R R)
    (hvan : ∀ j : Fin (t + 1), ∀ α : Fin t → ℕ, (∑ i, α i) < m j → iterDeriv D α (g j) ∈ p)
    (a : Fin (t + 1) → R) (ha : ∀ j, a j ∈ p)
    (hDa_last : ∀ i : Fin t, D i (a (Fin.last t)) = 0)
    (hDextra : D_extra (a (Fin.last t)) ∉ p)
    (hdet : Matrix.det (fun j i : Fin t ↦ Ideal.Quotient.mk p (D i (a j.castSucc))) ≠ 0) :
    ((∏ i : Fin t, m i.succ : ℕ) : ℕ∞) ≤
      Module.length (Localization.AtPrime p)
        (LocalizedModule p.primeCompl (R ⧸ Ideal.span (Set.range g))) := by
  classical
  set I := Ideal.span (Set.range g)
  set M := m 0
  have hM_pos : 1 ≤ M := hm 0
  have _ : Nontrivial R :=
    ⟨⟨0, 1, fun h01 ↦ (Ideal.IsPrime.ne_top inferInstance)
      (Ideal.eq_top_of_isUnit_mem p (h01 ▸ p.zero_mem) isUnit_one)⟩⟩
  set a_t : R := a (Fin.last t)
  have ha_t : a_t ∈ p := ha (Fin.last t)
  -- Step 1: Radical extension `S = AdjoinRoot (X^M - C a_t)` with `R`-basis `{1, Z, ..., Z^(M-1)}`.
  set f : R[X] := Polynomial.X ^ M - Polynomial.C a_t
  have hf_monic : f.Monic := by
    have hdeg : (Polynomial.C a_t).degree < (Polynomial.X ^ M : R[X]).degree := by
      have hX : (Polynomial.X ^ M : R[X]).degree = (M : WithBot ℕ) := Polynomial.degree_X_pow M
      rw [hX]
      exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr hM_pos)
    exact (Polynomial.monic_X_pow M).sub_of_left hdeg
  have hf_deg : f.natDegree = M := by
    rw [show f = Polynomial.X ^ M + Polynomial.C (-a_t) by
        dsimp only [f]; rw [sub_eq_add_neg, map_neg],
      Polynomial.natDegree_add_C, Polynomial.natDegree_X_pow]
  set S := AdjoinRoot f
  set Z : S := AdjoinRoot.root f
  have hZ_pow : Z ^ M = AdjoinRoot.of f a_t := by
    have h0 := AdjoinRoot.eval₂_root f
    simp only [f, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h0
    exact sub_eq_zero.mp h0
  let pb : PowerBasis R S := AdjoinRoot.powerBasis' hf_monic
  let b : Module.Basis (Fin M) R S := pb.basis.reindex (finCongr hf_deg)
  have hb_apply : ∀ i : Fin M, b i = Z ^ (i : ℕ) := fun i ↦ by
    simp only [b, Module.Basis.reindex_apply, pb.basis_eq_pow]
    rfl
  -- Step 2: Prime `q = ker (φ : S →+* R ⧸ p)` lying over `p` with `Z ∈ q`.
  have hfeval : Polynomial.eval₂ (Ideal.Quotient.mk p) (0 : R ⧸ p) f = 0 := by
    simp only [f, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
      zero_pow (Nat.ne_of_gt hM_pos), zero_sub, neg_eq_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ha_t
  let φ : S →+* R ⧸ p := AdjoinRoot.lift (Ideal.Quotient.mk p) 0 hfeval
  let q : Ideal S := RingHom.ker φ
  have hq_prime : q.IsPrime := RingHom.ker_isPrime φ
  have hZ_mem_q : Z ∈ q := by
    change φ Z = 0
    exact AdjoinRoot.lift_root hfeval
  have hof_mem_q : ∀ r : R, AdjoinRoot.of f r ∈ q ↔ r ∈ p := fun r ↦ by
    change φ (AdjoinRoot.of f r) = 0 ↔ r ∈ p
    rw [AdjoinRoot.lift_of hfeval, Ideal.Quotient.eq_zero_iff_mem]
  have hof_primeCompl : ∀ s ∈ p.primeCompl, AdjoinRoot.of f s ∈ q.primeCompl := fun s hs hsq ↦
    hs ((hof_mem_q s).mp hsq)
  -- Step 3: Lift derivations `D_0, …, D_{t-1}, Δ_t` to `S = AdjoinRoot f`.
  let mkS : R[X] →ₐ[k] S := (AdjoinRoot.mkₐ f).restrictScalars k
  have hmkS_surj : Function.Surjective mkS := AdjoinRoot.mk_surjective
  have hmkS_C : ∀ r : R, mkS (Polynomial.C r) = AdjoinRoot.of f r := fun _ ↦ rfl
  have hmkS_X : mkS Polynomial.X = Z := rfl
  have hmkS_f : mkS f = 0 := AdjoinRoot.mk_self
  have hkill_lift : ∀ d : Derivation k R[X] R[X], d f = 0 →
      ∀ h : R[X], mkS h = 0 → mkS (d h) = 0 := by
    intro d hdf h hh
    have hmem : h ∈ Ideal.span ({f} : Set R[X]) := Ideal.Quotient.eq_zero_iff_mem.mp hh
    rcases Ideal.mem_span_singleton.mp hmem with ⟨u, rfl⟩
    rw [d.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hmkS_f, hdf,
      map_zero, mul_zero, zero_mul, add_zero]
  let D' : Fin (t + 1) → Derivation k S S :=
    Fin.snoc
      (fun i : Fin t ↦
        Derivation.liftOfSurjective (f := mkS) hmkS_surj
          (hkill_lift (polyCoeffLift (D i)) (by
            simp only [f, map_sub, Derivation.leibniz_pow, polyCoeffLift_X, smul_zero,
              polyCoeffLift_C, hDa_last i, map_zero, sub_self])))
      (Derivation.liftOfSurjective (f := mkS) hmkS_surj
        (hkill_lift
          (((M : R[X]) * Polynomial.X ^ (M - 1)) • polyCoeffLift D_extra +
            Polynomial.C (D_extra a_t) • polyDerivX k R)
          (by
            change ((M : R[X]) * Polynomial.X ^ (M - 1)) * polyCoeffLift D_extra f +
              Polynomial.C (D_extra a_t) * polyDerivX k R f = 0
            have h1 : polyCoeffLift D_extra f = -Polynomial.C (D_extra a_t) := by
              simp [f, Derivation.leibniz_pow, polyCoeffLift_X, polyCoeffLift_C]
            have h2 : polyDerivX k R f = (M : R[X]) * Polynomial.X ^ (M - 1) := by
              change Polynomial.derivative (Polynomial.X ^ M - Polynomial.C a_t) = _
              rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C,
                sub_zero, map_natCast]
            rw [h1, h2]
            ring)))
  have hD'_cast_of : ∀ (i : Fin t) (r : R),
      D' i.castSucc (AdjoinRoot.of f r) = AdjoinRoot.of f (D i r) := fun i r ↦ by
    simp only [D', Fin.snoc_castSucc, ← hmkS_C, Derivation.liftOfSurjective_apply, polyCoeffLift_C]
  have hD'_cast_Z : ∀ i : Fin t, D' i.castSucc Z = 0 := fun i ↦ by
    simp only [D', Fin.snoc_castSucc, ← hmkS_X, Derivation.liftOfSurjective_apply, polyCoeffLift_X,
      map_zero]
  have hD'_last_of : ∀ r : R,
      D' (Fin.last t) (AdjoinRoot.of f r) =
        (M : S) * Z ^ (M - 1) * AdjoinRoot.of f (D_extra r) := fun r ↦ by
    simp only [D', Fin.snoc_last, ← hmkS_C, Derivation.liftOfSurjective_apply]
    change mkS (((M : R[X]) * Polynomial.X ^ (M - 1)) * polyCoeffLift D_extra (Polynomial.C r) +
      Polynomial.C (D_extra a_t) * Polynomial.derivative (Polynomial.C r)) = _
    rw [polyCoeffLift_C, Polynomial.derivative_C, mul_zero, add_zero, map_mul, map_mul,
      map_natCast, map_pow, hmkS_X, hmkS_C]
  have hD'_last_Z : D' (Fin.last t) Z = AdjoinRoot.of f (D_extra a_t) := by
    simp only [D', Fin.snoc_last, ← hmkS_X, Derivation.liftOfSurjective_apply]
    change mkS (((M : R[X]) * Polynomial.X ^ (M - 1)) * polyCoeffLift D_extra Polynomial.X +
      Polynomial.C (D_extra a_t) * Polynomial.derivative Polynomial.X) = _
    rw [polyCoeffLift_X, mul_zero, zero_add, Polynomial.derivative_X, mul_one, hmkS_C]
  -- Step 4: Non-vanishing `(t + 1) × (t + 1)` Jacobian mod `q` for `a' = snoc (of ∘ a) Z`.
  let a' : Fin (t + 1) → S := Fin.snoc (fun j : Fin t ↦ AdjoinRoot.of f (a j.castSucc)) Z
  have ha' : ∀ j : Fin (t + 1), a' j ∈ q := fun j ↦
    Fin.lastCases (by simpa [a'] using hZ_mem_q) (fun i ↦ by simpa [a', hof_mem_q] using ha _) j
  have hdet' : Matrix.det (fun j i : Fin (t + 1) ↦ Ideal.Quotient.mk q (D' i (a' j))) ≠ 0 := by
    set Jmat : Matrix (Fin (t + 1)) (Fin (t + 1)) (S ⧸ q) :=
      fun j i ↦ Ideal.Quotient.mk q (D' i (a' j))
    rw [Matrix.det_succ_row Jmat (Fin.last t)]
    have hrow : ∀ i : Fin (t + 1), i ≠ Fin.last t → Jmat (Fin.last t) i = 0 := fun i hi ↦ by
      obtain ⟨i₀, rfl⟩ := Fin.exists_castSucc_eq.mpr hi; simp [Jmat, a', hD'_cast_Z]
    rw [Finset.sum_eq_single (Fin.last t)
      (fun i _ hi ↦ by rw [hrow i hi, mul_zero, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    have hsign : (-1 : S ⧸ q) ^ ((Fin.last t : ℕ) + (Fin.last t : ℕ)) = 1 := by
      rw [← two_mul, pow_mul]; norm_num
    rw [hsign, one_mul]
    -- Lift `φ : S →+* R ⧸ p` to `φbar : S ⧸ q →+* R ⧸ p`.
    let φbar : (S ⧸ q) →+* (R ⧸ p) := Ideal.Quotient.lift q φ (fun _ hx ↦ hx)
    have hcorner_ne : Jmat (Fin.last t) (Fin.last t) ≠ 0 := by
      intro h0
      have hmem : D' (Fin.last t) (a' (Fin.last t)) ∈ q := Ideal.Quotient.eq_zero_iff_mem.mp h0
      simp only [a', Fin.snoc_last, hD'_last_Z, hof_mem_q] at hmem
      exact hDextra hmem
    have hsub_ne :
        Matrix.det (Jmat.submatrix (Fin.last t).succAbove (Fin.last t).succAbove) ≠ 0 := by
      intro h0
      have hmap0 := congrArg φbar h0
      rw [map_zero, RingHom.map_det] at hmap0
      change
        ((Jmat.submatrix (Fin.last t).succAbove (Fin.last t).succAbove).map φbar).det = 0 at hmap0
      have hmat_eq : (Jmat.submatrix (Fin.last t).succAbove (Fin.last t).succAbove).map φbar =
          fun j i : Fin t ↦ Ideal.Quotient.mk p (D i (a j.castSucc)) := by
        ext j i
        simp only [Matrix.map_apply, Matrix.submatrix_apply, Fin.succAbove_last]
        change φ (D' i.castSucc (a' j.castSucc)) = Ideal.Quotient.mk p (D i (a j.castSucc))
        simp only [a', Fin.snoc_castSucc, hD'_cast_of]
        exact AdjoinRoot.lift_of hfeval
      rw [hmat_eq] at hmap0
      exact hdet hmap0
    exact mul_ne_zero hcorner_ne hsub_ne
  -- Step 5: Vanishing of `J = I.map (of f)` under `iterDeriv D' α` for `∑ α < M`.
  set J : Ideal S := I.map (AdjoinRoot.of f)
  have hpow_Δ : ∀ (j : ℕ) (r : R), 1 ≤ j → j < M →
      powDeriv (D' (Fin.last t)) j (AdjoinRoot.of f r) ∈ Ideal.span ({Z ^ (M - j)} : Set S) := by
    intro j
    induction j with
    | zero => intro _ h; omega
    | succ j ih =>
      intro r _ hjlt
      rcases j with _ | j'
      · rw [powDeriv_one_apply, hD'_last_of]
        exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
      · have hprev := ih r (Nat.succ_pos j') (by omega)
        rcases Ideal.mem_span_singleton.mp hprev with ⟨u, hu⟩
        rw [powDeriv_succ, hu, (D' (Fin.last t)).leibniz, smul_eq_mul, smul_eq_mul,
          (D' (Fin.last t)).leibniz_pow, smul_eq_mul, nsmul_eq_mul]
        have hsub1 : M - (j' + 1) = (M - (j' + 2)) + 1 := by omega
        have hterm1 : Z ^ (M - (j' + 1)) * D' (Fin.last t) u ∈
            Ideal.span ({Z ^ (M - (j' + 2))} : Set S) := by
          rw [hsub1, pow_succ, mul_assoc]
          exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
        have hterm2 : u * (↑(M - (j' + 1)) * (Z ^ (M - (j' + 1) - 1) * D' (Fin.last t) Z)) ∈
            Ideal.span ({Z ^ (M - (j' + 2))} : Set S) := by
          have hexp : M - (j' + 1) - 1 = M - (j' + 2) := by omega
          rw [hexp]
          have hrew : u * (↑(M - (j' + 1)) * (Z ^ (M - (j' + 2)) * D' (Fin.last t) Z)) =
              Z ^ (M - (j' + 2)) * (u * ↑(M - (j' + 1)) * D' (Fin.last t) Z) := by ring
          rw [hrew]
          exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
        exact Ideal.add_mem _ hterm1 hterm2
  let g' : Fin (t + 1) → S := fun j ↦ AdjoinRoot.of f (g j)
  have hJ_span : J = Ideal.span (Set.range g') := by
    simp only [J, I, Ideal.map_span, g']; congr 1; ext x; simp
  have hvan_g' : ∀ j : Fin (t + 1), ∀ α : Fin (t + 1) → ℕ, (∑ i, α i) < m j →
      iterDeriv D' α (g' j) ∈ q := by
    intro j α hα
    rw [iterDeriv_succ]
    by_cases hlast : α (Fin.last t) = 0
    · rw [hlast, powDeriv_zero]
      let ofAlg : R →ₐ[k] S := { toRingHom := AdjoinRoot.of f, commutes' := fun _ ↦ rfl }
      have hcomm := iterDeriv_map_of_comm ofAlg D (fun i ↦ D' i.castSucc) hD'_cast_of
        (fun i ↦ α i.castSucc) (g j)
      change iterDeriv (fun i ↦ D' i.castSucc) (fun i ↦ α i.castSucc) (ofAlg (g j)) ∈ q
      rw [hcomm]
      change AdjoinRoot.of f (iterDeriv D (fun i ↦ α i.castSucc) (g j)) ∈ q
      rw [hof_mem_q]
      have hsum : (∑ i : Fin t, α i.castSucc) < m j := by
        have hcast := Fin.sum_univ_castSucc α; omega
      exact hvan j (fun i ↦ α i.castSucc) hsum
    · have h1 : 1 ≤ α (Fin.last t) := Nat.pos_of_ne_zero hlast
      have hlt : α (Fin.last t) < M := by
        have hle : α (Fin.last t) ≤ ∑ i, α i :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
        have hmle : m j ≤ M := hm0 j
        omega
      have hmemZ : powDeriv (D' (Fin.last t)) (α (Fin.last t)) (g' j) ∈
          Ideal.span ({Z} : Set S) := by
        have hmem := hpow_Δ (α (Fin.last t)) (g j) h1 hlt
        have hleZ : Ideal.span ({Z ^ (M - α (Fin.last t))} : Set S) ≤ Ideal.span ({Z} : Set S) := by
          rw [Ideal.span_singleton_le_span_singleton]
          exact dvd_pow_self Z (by omega)
        exact hleZ hmem
      have hpres : ∀ i : Fin t, ∀ y ∈ Ideal.span ({Z} : Set S),
          D' i.castSucc y ∈ Ideal.span ({Z} : Set S) := by
        intro i y hy
        rcases Ideal.mem_span_singleton.mp hy with ⟨u, rfl⟩
        rw [(D' i.castSucc).leibniz, hD'_cast_Z i, smul_zero, add_zero, smul_eq_mul]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
      have hres := iterDeriv_mem_of_mapsTo (fun i ↦ D' i.castSucc) (Ideal.span ({Z} : Set S))
        hpres (fun i ↦ α i.castSucc) hmemZ
      exact (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hZ_mem_q)) hres
  -- Step 6: Length comparison `length S_q (S ⧸ J)_q ≤ M * length R_p (R ⧸ I)_p`.
  set R_p := Localization.AtPrime p
  set S_q := Localization.AtPrime q
  let locMap : R_p →+* S_q := IsLocalization.map S_q (AdjoinRoot.of f)
    (show p.primeCompl ≤ q.primeCompl.comap (AdjoinRoot.of f) from fun s hs ↦ hof_primeCompl s hs)
  have hlen_ext :
      Module.length S_q (LocalizedModule q.primeCompl (S ⧸ J)) ≤
        (M : ℕ∞) * Module.length R_p (LocalizedModule p.primeCompl (R ⧸ I)) := by
    set M_q := LocalizedModule q.primeCompl (S ⧸ J)
    let _ : Algebra R_p S_q := RingHom.toAlgebra locMap
    let _ : Module R_p M_q := Module.compHom M_q locMap
    have _ : IsScalarTower R_p S_q M_q :=
      ⟨fun r s y ↦ by change (locMap r * s) • y = (locMap r) • (s • y); exact mul_smul _ _ _⟩
    -- (a) Restricting scalars from `S_q` to `R_p` can only increase length.
    have hstep_res : Module.length S_q M_q ≤ Module.length R_p M_q := by
      have h1 := Submodule.length_le_length_restrictScalars R_p (⊤ : Submodule S_q M_q)
      have htop_S : Module.length S_q (⊤ : Submodule S_q M_q) = Module.length S_q M_q :=
        LinearEquiv.length_eq (Submodule.topEquiv (R := S_q) (M := M_q))
      have htop_R : Module.length R_p ((⊤ : Submodule S_q M_q).restrictScalars R_p) =
          Module.length R_p M_q :=
        LinearEquiv.length_eq (Submodule.topEquiv (R := R_p) (M := M_q))
      rwa [htop_S, htop_R] at h1
    -- (b) Canonical `R_p`-linear surjection `ψ : (S ⧸ J)_p →ₗ[R_p] M_q`.
    have hR_smul : ∀ (r : R) (z : S ⧸ J), r • z = (AdjoinRoot.of f r) • z := fun r z ↦ by
      rw [Algebra.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply R S (S ⧸ J)]
      rfl
    have hof_eq : ∀ r : R, algebraMap R S r = AdjoinRoot.of f r := fun _ ↦ rfl
    let ψ : LocalizedModule p.primeCompl (S ⧸ J) →ₗ[R_p] M_q :=
      { toFun := fun x ↦ LocalizedModule.liftOn x
          (fun a ↦ LocalizedModule.mk a.1 ⟨AdjoinRoot.of f a.2.val, hof_primeCompl a.2.val
              a.2.property⟩)
          (fun a b hab ↦ by
            rcases hab with ⟨u, hu⟩
            rw [LocalizedModule.mk_eq]
            refine ⟨⟨AdjoinRoot.of f u.val, hof_primeCompl u.val u.property⟩, ?_⟩
            simpa only [Submonoid.smul_def, hR_smul] using hu)
        map_add' := fun x y ↦ by
          induction x using LocalizedModule.induction_on with | h x₁ s₁ =>
          induction y using LocalizedModule.induction_on with | h x₂ s₂ =>
          change LocalizedModule.liftOn (LocalizedModule.mk x₁ s₁ + LocalizedModule.mk x₂ s₂) _ _ =
            LocalizedModule.liftOn (LocalizedModule.mk x₁ s₁) _ _ +
            LocalizedModule.liftOn (LocalizedModule.mk x₂ s₂) _ _
          rw [LocalizedModule.mk_add_mk, LocalizedModule.liftOn_mk, LocalizedModule.liftOn_mk,
            LocalizedModule.liftOn_mk, LocalizedModule.mk_add_mk]
          congr 1
          · simp only [Submonoid.smul_def, hR_smul]
          · ext; simp [map_mul]
        map_smul' := fun r x ↦ by
          induction r using Localization.induction_on with | H rs =>
          rcases rs with ⟨r, s⟩
          induction x using LocalizedModule.induction_on with | h x t =>
          change LocalizedModule.liftOn (Localization.mk r s • LocalizedModule.mk x t) _ _ =
            locMap (Localization.mk r s) •
              LocalizedModule.mk x ⟨AdjoinRoot.of f t.val, hof_primeCompl t.val t.property⟩
          have hloc : locMap (Localization.mk r s) =
              Localization.mk (AdjoinRoot.of f r)
                ⟨AdjoinRoot.of f s.val, hof_primeCompl s.val s.property⟩ := by
            rw [Localization.mk_eq_mk'_apply, Localization.mk_eq_mk'_apply]
            exact IsLocalization.map_mk' _ r s
          rw [LocalizedModule.mk_smul_mk, LocalizedModule.liftOn_mk, hloc,
            LocalizedModule.mk_smul_mk]
          congr 1
          · exact hR_smul r x
          · ext; simp [map_mul] }
    have hsum_apply : ∀ (s : Finset (Fin M)) (F : Fin M → Fin M →₀ R) (i : Fin M),
        (∑ j ∈ s, F j) i = ∑ j ∈ s, F j i := fun s F i ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]
    have hψ_surj : Function.Surjective ψ := by
      intro z
      induction z using LocalizedModule.induction_on with | h y u =>
      rcases u with ⟨u, hu⟩
      let Au : Matrix (Fin M) (Fin M) R := LinearMap.toMatrix b b (Algebra.lmul R S u)
      let c : Fin M → R := fun ℓ ↦ b.repr u ℓ
      have hu_decomp : u = ∑ ℓ : Fin M, AdjoinRoot.of f (c ℓ) * Z ^ (ℓ : ℕ) := by
        have h := (b.sum_repr u).symm
        simpa only [hb_apply, Algebra.smul_def, hof_eq] using h
      have hAu_mul : ∀ j : Fin M, u * b j = ∑ i : Fin M, AdjoinRoot.of f (Au i j) * b i := by
        intro j
        have hcol : ∀ i : Fin M, b.repr (u * b j) i = Au i j := fun i ↦
          (LinearMap.toMatrix_apply b b (Algebra.lmul R S u) i j).symm
        calc u * b j = ∑ i : Fin M, b.repr (u * b j) i • b i := (b.sum_repr _).symm
          _ = ∑ i : Fin M, AdjoinRoot.of f (Au i j) * b i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hcol i, Algebra.smul_def, hof_eq]
      -- Modulo `p`, `Au` is lower-triangular with constant diagonal `mk p (c 0) ≠ 0`.
      have hAu_mod : ∀ i j : Fin M,
          Ideal.Quotient.mk p (Au i j) =
            if (i : ℕ) < (j : ℕ) then 0
            else if i = j then Ideal.Quotient.mk p (c ⟨0, hM_pos⟩)
            else Ideal.Quotient.mk p (Au i j) := by
        intro i j
        have hcol_eq : ∀ i' : Fin M, b.repr (u * b j) i' = Au i' j := fun i' ↦
          (LinearMap.toMatrix_apply b b (Algebra.lmul R S u) i' j).symm
        have hdecomp : u * b j =
            ∑ ℓ : Fin M,
              if hlt : (ℓ : ℕ) + (j : ℕ) < M then
                c ℓ • b ⟨(ℓ : ℕ) + (j : ℕ), hlt⟩
              else
                (c ℓ * a_t) • b ⟨(ℓ : ℕ) + (j : ℕ) - M, by omega⟩ := by
          rw [hu_decomp, Finset.sum_mul]
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          rw [hb_apply j, mul_assoc, ← pow_add]
          split_ifs with hlt
          · rw [hb_apply ⟨(ℓ : ℕ) + (j : ℕ), hlt⟩, Algebra.smul_def, hof_eq]
          · have hsplit : (ℓ : ℕ) + (j : ℕ) = M + ((ℓ : ℕ) + (j : ℕ) - M) := by omega
            conv_lhs => rw [hsplit, pow_add, hZ_pow]
            rw [hb_apply ⟨(ℓ : ℕ) + (j : ℕ) - M, by omega⟩, Algebra.smul_def, hof_eq, map_mul]
            ring
        have hAu_formula : Au i j =
            ∑ ℓ : Fin M,
              if hlt : (ℓ : ℕ) + (j : ℕ) < M then
                if (⟨(ℓ : ℕ) + (j : ℕ), hlt⟩ : Fin M) = i then c ℓ else 0
              else
                if (⟨(ℓ : ℕ) + (j : ℕ) - M, by omega⟩ : Fin M) = i then c ℓ * a_t else 0 := by
          rw [← hcol_eq i, hdecomp, map_sum, hsum_apply]
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          split_ifs with hlt heq1 heq2
          · subst heq1; simp [b.repr_self]
          · simp [b.repr_self, Finsupp.single_eq_of_ne (Ne.symm heq1)]
          · subst heq2; simp [b.repr_self]
          · simp [b.repr_self, Finsupp.single_eq_of_ne (Ne.symm heq2)]
        split_ifs with hij hjeq
        · rw [hAu_formula, map_sum]
          refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
          split_ifs with hlt heq
          · have : (ℓ : ℕ) + (j : ℕ) = (i : ℕ) := congrArg Fin.val heq
            omega
          · simp
          · rw [map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr ha_t, mul_zero]
          · simp
        · subst hjeq
          rw [hAu_formula, map_sum, Finset.sum_eq_single (⟨0, hM_pos⟩ : Fin M)]
          · simp
          · intro ℓ _ hℓ0
            have hℓpos : 0 < (ℓ : ℕ) := Nat.pos_of_ne_zero fun h0 ↦ hℓ0 (Fin.ext h0)
            split_ifs with hlt heq
            · have : (ℓ : ℕ) + (i : ℕ) = (i : ℕ) := congrArg Fin.val heq
              omega
            · simp
            · rw [map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr ha_t, mul_zero]
            · simp
          · intro h; exact absurd (Finset.mem_univ _) h
        · rfl
      have hc0_ne : Ideal.Quotient.mk p (c ⟨0, hM_pos⟩) ≠ 0 := by
        intro h0
        have hφu : φ u = Ideal.Quotient.mk p (c ⟨0, hM_pos⟩) := by
          rw [hu_decomp, map_sum, Finset.sum_eq_single (⟨0, hM_pos⟩ : Fin M)]
          · simp only [φ, pow_zero, mul_one]
            exact AdjoinRoot.lift_of hfeval
          · intro ℓ _ hℓ0
            have hℓpos : (ℓ : ℕ) ≠ 0 := fun h ↦ hℓ0 (Fin.ext h)
            rw [map_mul, map_pow, AdjoinRoot.lift_root hfeval, zero_pow hℓpos, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        exact hu (show φ u = 0 by rw [hφu, h0])
      set s : R := Au.det
      have hs : s ∈ p.primeCompl := by
        intro hsp
        have hdet0 : ((Ideal.Quotient.mk p).mapMatrix Au).det = 0 := by
          rw [← RingHom.map_det]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr hsp
        change (Au.map (Ideal.Quotient.mk p)).det = 0 at hdet0
        have htri : (Au.map (Ideal.Quotient.mk p)).IsLowerTriangular := by
          intro i j hij
          have hij' : (i : ℕ) < (j : ℕ) := hij
          change Ideal.Quotient.mk p (Au i j) = 0
          rw [hAu_mod i j]
          simp only [hij', ↓reduceIte]
        rw [Matrix.det_of_isLowerTriangular _ htri] at hdet0
        have hprod : ∏ i : Fin M, (Au.map (Ideal.Quotient.mk p)) i i =
            (Ideal.Quotient.mk p (c ⟨0, hM_pos⟩)) ^ M := by
          calc ∏ i : Fin M, (Au.map (Ideal.Quotient.mk p)) i i
              = ∏ _i : Fin M, Ideal.Quotient.mk p (c ⟨0, hM_pos⟩) := by
                refine Finset.prod_congr rfl fun i _ ↦ ?_
                simp only [Matrix.map_apply]
                rw [hAu_mod i i]
                simp
            _ = (Ideal.Quotient.mk p (c ⟨0, hM_pos⟩)) ^ M := by simp
        rw [hprod] at hdet0
        exact pow_ne_zero M hc0_ne hdet0
      set w : S := ∑ j : Fin M, AdjoinRoot.of f (Au.adjugate j ⟨0, hM_pos⟩) * b j
      have huw : u * w = AdjoinRoot.of f s := by
        calc u * w = ∑ j : Fin M, AdjoinRoot.of f (Au.adjugate j ⟨0, hM_pos⟩) * (u * b j) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = ∑ j : Fin M, AdjoinRoot.of f (Au.adjugate j ⟨0, hM_pos⟩) *
                ∑ i : Fin M, AdjoinRoot.of f (Au i j) * b i := by
              refine Finset.sum_congr rfl fun j _ ↦ by rw [hAu_mul j]
          _ = ∑ i : Fin M, (∑ j : Fin M,
                AdjoinRoot.of f (Au i j * Au.adjugate j ⟨0, hM_pos⟩)) * b i := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ ↦ by rw [map_mul]; ring
          _ = ∑ i : Fin M, AdjoinRoot.of f ((Au * Au.adjugate) i ⟨0, hM_pos⟩) * b i := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← map_sum, Matrix.mul_apply]
          _ = ∑ i : Fin M,
                AdjoinRoot.of f (Au.det • (1 : Matrix (Fin M) (Fin M) R) i ⟨0, hM_pos⟩) * b i := by
              rw [Matrix.mul_adjugate]
              rfl
          _ = AdjoinRoot.of f s := by
              rw [Finset.sum_eq_single (⟨0, hM_pos⟩ : Fin M)]
              · simp [s, hb_apply, Matrix.one_apply_eq]
              · intro i _ hi
                simp [Matrix.one_apply_ne hi]
              · intro h; exact absurd (Finset.mem_univ _) h
      refine ⟨LocalizedModule.mk (w • y) ⟨s, hs⟩, ?_⟩
      change LocalizedModule.mk (w • y) ⟨AdjoinRoot.of f s, hof_primeCompl s hs⟩ =
        LocalizedModule.mk y ⟨u, hu⟩
      rw [LocalizedModule.mk_eq]
      refine ⟨1, ?_⟩
      simp only [one_smul, Submonoid.smul_def, ← mul_smul, huw]
    have hstep_surj : Module.length R_p M_q ≤
        Module.length R_p (LocalizedModule p.primeCompl (S ⧸ J)) :=
      Module.length_le_of_surjective ψ hψ_surj
    -- (c) `R`-linear isomorphism `S ⧸ J ≃ₗ[R] (Fin M → R ⧸ I)`, localized to `R_p`.
    let toProd : S →ₗ[R] (Fin M → R ⧸ I) :=
      { toFun := fun x i ↦ Ideal.Quotient.mk I (b.repr x i)
        map_add' := fun x y ↦ by ext i; simp
        map_smul' := fun r x ↦ by
          ext i
          rw [map_smul, smul_apply, smul_eq_mul, map_mul]
          rfl }
    have htoProd_surj : Function.Surjective toProd := by
      intro v
      choose r hr using fun i ↦ Ideal.Quotient.mk_surjective (v i)
      refine ⟨∑ i : Fin M, r i • b i, ?_⟩
      ext i
      change Ideal.Quotient.mk I (b.repr (∑ j : Fin M, r j • b j) i) = v i
      rw [map_sum, hsum_apply, Finset.sum_eq_single i
        (fun j _ hj ↦ by
          rw [map_smul, b.repr_self, smul_apply, Finsupp.single_eq_of_ne hj.symm,
            smul_zero])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      rw [map_smul, b.repr_self, smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
      exact hr i
    have htoProd_ker : LinearMap.ker toProd = J.restrictScalars R := by
      ext x
      simp only [LinearMap.mem_ker, J]
      constructor
      · intro hx
        have hrepr : ∀ i : Fin M, b.repr x i ∈ I := fun i ↦
          Ideal.Quotient.eq_zero_iff_mem.mp (congrFun hx i)
        rw [← b.sum_repr x]
        refine Ideal.sum_mem _ fun i _ ↦ ?_
        rw [Algebra.smul_def, hof_eq]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hrepr i))
      · intro hx
        refine Submodule.span_induction ?_ (by simp)
          (fun y z _ _ hy hz ↦ by rw [map_add, hy, hz, add_zero])
          (fun s y _ hy ↦ ?_) hx
        · rintro _ ⟨r, hr, rfl⟩
          ext i
          have hof : AdjoinRoot.of f r = r • (1 : S) := by
            rw [Algebra.smul_def, hof_eq, mul_one]
          change Ideal.Quotient.mk I (b.repr (AdjoinRoot.of f r) i) = 0
          rw [hof, map_smul, smul_apply, smul_eq_mul, Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.mul_mem_right _ _ hr
        · ext i
          have hrepr_y : ∀ j : Fin M, b.repr y j ∈ I := fun j ↦
            Ideal.Quotient.eq_zero_iff_mem.mp (congrFun hy j)
          have hsy : s • y = ∑ j : Fin M, (b.repr y j) • (s * b j) := by
            conv_lhs => rw [smul_eq_mul, ← b.sum_repr y, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Algebra.smul_def, Algebra.smul_def]
            ring
          change Ideal.Quotient.mk I (b.repr (s • y) i) = 0
          rw [hsy, map_sum, hsum_apply, map_sum]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [map_smul, smul_apply, smul_eq_mul, Ideal.Quotient.eq_zero_iff_mem]
          exact Ideal.mul_mem_right _ _ (hrepr_y j)
    let eQuot : (S ⧸ J) ≃ₗ[R] (Fin M → R ⧸ I) :=
      (Submodule.quotEquivOfEq (J.restrictScalars R) (LinearMap.ker toProd)
        htoProd_ker.symm).trans (toProd.quotKerEquivOfSurjective htoProd_surj)
    -- Localize `eQuot` to an `R_p`-linear equiv `(S ⧸ J)_p ≃ₗ[R_p] (Fin M → (R ⧸ I)_p)`.
    let locFwd : LocalizedModule p.primeCompl (S ⧸ J) →ₗ[R_p]
        (Fin M → LocalizedModule p.primeCompl (R ⧸ I)) :=
      LinearMap.pi fun i ↦ locMapOfLinear p ((LinearMap.proj i).comp eQuot.toLinearMap)
    let locSingle : Fin M → (LocalizedModule p.primeCompl (R ⧸ I) →ₗ[R_p]
        LocalizedModule p.primeCompl (S ⧸ J)) := fun i ↦
      locMapOfLinear p (eQuot.symm.toLinearMap.comp
        (LinearMap.single R (fun _ : Fin M ↦ R ⧸ I) i))
    let locInv : (Fin M → LocalizedModule p.primeCompl (R ⧸ I)) →ₗ[R_p]
        LocalizedModule p.primeCompl (S ⧸ J) :=
      { toFun := fun v ↦ ∑ i : Fin M, locSingle i (v i)
        map_add' := fun v₁ v₂ ↦ by simp [map_add, Finset.sum_add_distrib]
        map_smul' := fun r v ↦ by simp [map_smul, Finset.smul_sum] }
    let eLoc : LocalizedModule p.primeCompl (S ⧸ J) ≃ₗ[R_p]
        (Fin M → LocalizedModule p.primeCompl (R ⧸ I)) :=
      LinearEquiv.ofLinearMap locFwd locInv
        (by
          apply LinearMap.ext; intro v; ext i
          simp only [LinearMap.comp_apply, LinearMap.id_apply, locInv, LinearMap.coe_mk,
            AddHom.coe_mk, map_sum, Finset.sum_apply]
          rw [Finset.sum_eq_single i]
          · generalize hv : v i = x
            induction x using LocalizedModule.induction_on with | h y s =>
            change LocalizedModule.mk (eQuot (eQuot.symm (Pi.single i y)) i) s =
              LocalizedModule.mk y s
            simp
          · intro j _ hji
            generalize hv : v j = x
            induction x using LocalizedModule.induction_on with | h y s =>
            change LocalizedModule.mk (eQuot (eQuot.symm (Pi.single j y)) i) s = 0
            simp [Pi.single_eq_of_ne (Ne.symm hji)]
          · intro h; exact absurd (Finset.mem_univ _) h)
        (by
          apply LinearMap.ext; intro x
          induction x using LocalizedModule.induction_on with | h y s =>
          simp only [LinearMap.comp_apply, LinearMap.id_apply]
          change (∑ i : Fin M, LocalizedModule.mk (eQuot.symm (Pi.single i (eQuot y i))) s) =
            LocalizedModule.mk y s
          have hsum : ∀ (U : Finset (Fin M)),
              (∑ i ∈ U, LocalizedModule.mk (eQuot.symm (Pi.single i (eQuot y i))) s) =
              LocalizedModule.mk (∑ i ∈ U, eQuot.symm (Pi.single i (eQuot y i))) s := by
            intro U
            induction U using Finset.induction_on with
            | empty => simp
            | @insert i U hi ihU =>
              rw [Finset.sum_insert hi, ihU, Finset.sum_insert hi, LocalizedModule.mk_add_mk,
                LocalizedModule.mk_eq]
              refine ⟨1, ?_⟩
              simp [Submonoid.smul_def, smul_add, mul_smul]
          rw [hsum Finset.univ, ← map_sum]
          have hpi : (∑ i : Fin M, Pi.single i (eQuot y i)) = eQuot y := by
            ext j
            rw [Finset.sum_apply, Finset.sum_eq_single j
              (fun i _ hij ↦ Pi.single_eq_of_ne (Ne.symm hij) _)
              (fun h ↦ absurd (Finset.mem_univ _) h), Pi.single_eq_same]
          rw [hpi, eQuot.symm_apply_apply])
    have hlen_prod : Module.length R_p (LocalizedModule p.primeCompl (S ⧸ J)) =
        (M : ℕ∞) * Module.length R_p (LocalizedModule p.primeCompl (R ⧸ I)) := by
      rw [LinearEquiv.length_eq eLoc, Module.length_pi_of_fintype, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact (hstep_res.trans hstep_surj).trans_eq hlen_prod
  -- Step 7: Combine mixed-order Case I in `(S, q, J)` with `hlen_ext` and divide by `M = m 0`.
  have hlow := length_localizedModule_ge_prod q g' m hm D' hvan_g' a' ha' hdet'
  rw [← hJ_span] at hlow
  have hcomb := hlow.trans hlen_ext
  cases hL : Module.length R_p (LocalizedModule p.primeCompl (R ⧸ I)) with
  | top => exact le_top
  | coe L₀ =>
    rw [hL] at hcomb
    norm_cast at hcomb
    rw [Fin.prod_univ_succ] at hcomb
    exact Nat.cast_le.mpr (Nat.le_of_mul_le_mul_left hcomb hM_pos)

/-- **Case II (weighted) local length lower bound**: uniform-order specialization of
`length_localizedModule_ge_prod_weighted`. -/
theorem length_localizedModule_ge_pow_weighted
    {k R : Type*} [Field k] [CharZero k] [CommRing R] [Algebra k R]
    (p : Ideal R) [p.IsPrime]
    {t T₁ : ℕ} (g : Fin (t + 1) → R)
    (D : Fin t → Derivation k R R)
    (D_extra : Derivation k R R)
    (hvan : ∀ x ∈ Ideal.span (Set.range g), ∀ α : Fin t → ℕ, (∑ i, α i) ≤ T₁ →
      iterDeriv D α x ∈ p)
    (a : Fin (t + 1) → R) (ha : ∀ j, a j ∈ p)
    (hDa_last : ∀ i : Fin t, D i (a (Fin.last t)) = 0)
    (hDextra : D_extra (a (Fin.last t)) ∉ p)
    (hdet : Matrix.det (fun j i : Fin t ↦ Ideal.Quotient.mk p (D i (a j.castSucc))) ≠ 0) :
    (((T₁ + 1) ^ t : ℕ) : ℕ∞) ≤
      Module.length (Localization.AtPrime p)
        (LocalizedModule p.primeCompl (R ⧸ Ideal.span (Set.range g))) := by
  have h := length_localizedModule_ge_prod_weighted p g (fun _ ↦ T₁ + 1)
    (fun _ ↦ Nat.succ_pos T₁) (fun _ ↦ le_rfl) D D_extra
    (fun j α hα ↦ hvan (g j) (Ideal.subset_span (Set.mem_range_self j)) α (Nat.lt_succ_iff.mp hα))
    a ha hDa_last hDextra hdet
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h

end WeightedLength

end NumberField.YuPadic
