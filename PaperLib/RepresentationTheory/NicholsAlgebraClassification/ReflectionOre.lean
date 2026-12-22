module

public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.NicholsTruncation
import Mathlib.Algebra.Module.Torsion.Field

/-!
# Coinvariant Subalgebra and Truncated Skew-Polynomial Ore Algebra

This file constructs the right-coinvariant subalgebra and the truncated skew-polynomial
Ore extension underlying the Heckenberger Weyl groupoid reflection on
`NicholsAlgebra (valMatrix q)`:

1. **Right-coinvariant subalgebra** `coinvSubalg q i = ker (∂_i^R)`:
   - Invariance under row/column twists, inverse twists, left skew-derivations, braided adjoints,
     and multi-degree projections.
   - Graded linear decomposition `nicholsEquivFinCoinv : B(q) ≃ₗ[K] (Fin N → coinvSubalg q i)`.
   - Generation by braided root vectors `coinvSubalg_eq_adjoin_rootVectors`, and vanishing of pure
     `i`-multi-degree components `coinvSubalg_multiDeg_self_eq_zero`.
2. **Truncated Ore extension** `oreAlgebra q i N ≤ Module.End K (Fin N → coinvSubalg q i)`:
   - Operators `oreMulLeft a` ($L_a$) and `oreZ = oreDelta + oreShift` ($L_z = \partial_i + S$).
   - Fundamental Ore relation `L_z * L_a = L_{T_i(a)} * L_z + L_{∂_i(a)}` and truncation
     `L_z ^ N = 0`.
   - Linear equivalence `oreEquivFinCoinv : oreAlgebra q i N ≃ₗ[K] (Fin N → coinvSubalg q i)` and
     `oreEquivNichols : oreAlgebra q i N ≃ₗ[K] NicholsAlgebra (valMatrix q)`.
-/

@[expose] public section

namespace NicholsAlgebra

open QAnalogue

section CoinvariantSubalgebra

variable {I K : Type*} [Field K]

theorem nichols_sum_mul {R α : Type*} [CommRing R] {q : Matrix I I R}
    (s : Finset α) (f : α → NicholsAlgebra q) (y : NicholsAlgebra q) :
    (∑ a ∈ s, f a) * y = ∑ a ∈ s, f a * y := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s h ih => rw [Finset.sum_cons, add_mul, ih, Finset.sum_cons]

theorem nichols_mul_sum {R α : Type*} [CommRing R] {q : Matrix I I R}
    (x : NicholsAlgebra q) (s : Finset α) (f : α → NicholsAlgebra q) :
    x * (∑ a ∈ s, f a) = ∑ a ∈ s, x * f a := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s h ih => rw [Finset.sum_cons, mul_add, ih, Finset.sum_cons]

private theorem iterate_zero_of_map_zero {M : Type*} [Zero M] {f : M → M}
    (hf : f 0 = 0) (n : ℕ) : f^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, hf]

private theorem iterate_sub_of_map_sub {M : Type*} [Sub M] {f : M → M}
    (hf : ∀ x y, f (x - y) = f x - f y) (n : ℕ) (x y : M) :
    f^[n] (x - y) = f^[n] x - f^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, hf]

private theorem iterate_sum_of_map_sum {α M : Type*} [AddCommMonoid M] {f : M → M}
    (h0 : f 0 = 0) (ha : ∀ x y, f (x + y) = f x + f y) (n : ℕ) (s : Finset α) (g : α → M) :
    f^[n] (∑ a ∈ s, g a) = ∑ a ∈ s, f^[n] (g a) := by
  induction s using Finset.cons_induction with
  | empty => simpa using iterate_zero_of_map_zero h0 n
  | cons a s h ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    have hadd : ∀ k (x y : M), f^[k] (x + y) = f^[k] x + f^[k] y := fun k ↦ by
      induction k with
      | zero => intro x y; rfl
      | succ k ihk =>
        intro x y
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          Function.iterate_succ_apply', ihk, ha]
    rw [hadd, ih]

private theorem basisFreeMonoid_mul {R : Type*} [CommRing R] (w₁ w₂ : FreeMonoid I) :
    FreeAlgebra.basisFreeMonoid R I w₁ * FreeAlgebra.basisFreeMonoid R I w₂ =
      FreeAlgebra.basisFreeMonoid R I (w₁ * w₂) := by
  rw [TauCeti.basisFreeMonoid_apply, TauCeti.basisFreeMonoid_apply,
    TauCeti.basisFreeMonoid_apply, FreeMonoid.toList_mul, List.map_append, List.prod_append]

/-- The right-coinvariant subalgebra `A_i = ker (∂_i^R) ≤ NicholsAlgebra (valMatrix q)`. -/
noncomputable def coinvSubalg (q : Matrix I I Kˣ) (i : I) :
    Subalgebra K (NicholsAlgebra (valMatrix q)) where
  carrier := { x | r3Nrsd (valMatrix q) i x = 0 }
  mul_mem' {a b} ha hb := by
    change r3Nrsd (valMatrix q) i (a * b) = 0
    rw [r3_nrsd_mul, ha, hb, mul_zero, zero_mul, add_zero]
  one_mem' := r3_nrsd_one (valMatrix q) i
  add_mem' {a b} ha hb := by
    change r3Nrsd (valMatrix q) i (a + b) = 0
    rw [map_add, ha, hb, add_zero]
  zero_mem' := map_zero _
  algebraMap_mem' r := r3_nrsd_algebraMap (valMatrix q) i r

@[simp] theorem mem_coinvSubalg_iff (q : Matrix I I Kˣ) (i : I)
    {x : NicholsAlgebra (valMatrix q)} :
    x ∈ coinvSubalg q i ↔ r3Nrsd (valMatrix q) i x = 0 := Iff.rfl

theorem nicholsRowTwist_mem_coinvSubalg (q : Matrix I I Kˣ) (i j : I)
    {x : NicholsAlgebra (valMatrix q)} (hx : x ∈ coinvSubalg q i) :
    nicholsRowTwist (valMatrix q) j x ∈ coinvSubalg q i := by
  rw [mem_coinvSubalg_iff, r3_nrsd_rowTwist, hx, map_zero, smul_zero]

theorem nicholsInvRowTwist_mem_coinvSubalg (q : Matrix I I Kˣ) (i j : I)
    {x : NicholsAlgebra (valMatrix q)} (hx : x ∈ coinvSubalg q i) :
    nicholsInvRowTwist q j x ∈ coinvSubalg q i := by
  rw [mem_coinvSubalg_iff, r3_nrsd_invRowTwist, hx, map_zero, smul_zero]

theorem nicholsColTwist_mem_coinvSubalg (q : Matrix I I Kˣ) (i j : I)
    {x : NicholsAlgebra (valMatrix q)} (hx : x ∈ coinvSubalg q i) :
    nicholsColTwist (valMatrix q) j x ∈ coinvSubalg q i := by
  rw [mem_coinvSubalg_iff, r3_nrsd_colTwist, hx, map_zero, smul_zero]

theorem nicholsInvColTwist_mem_coinvSubalg (q : Matrix I I Kˣ) (i j : I)
    {x : NicholsAlgebra (valMatrix q)} (hx : x ∈ coinvSubalg q i) :
    nicholsInvColTwist q j x ∈ coinvSubalg q i := by
  rw [mem_coinvSubalg_iff, r3_nrsd_invColTwist, hx, map_zero, smul_zero]

theorem nicholsSkewDeriv_mem_coinvSubalg (q : Matrix I I Kˣ) (i k : I)
    {x : NicholsAlgebra (valMatrix q)} (hx : x ∈ coinvSubalg q i) :
    nicholsSkewDeriv (valMatrix q) k x ∈ coinvSubalg q i := by
  rw [mem_coinvSubalg_iff, ← nicholsSkewDeriv_rightSkewDeriv_comm, hx, map_zero]

theorem nicholsBraidedAdjoint_mem_coinvSubalg (q : Matrix I I Kˣ) (i : I)
    {x : NicholsAlgebra (valMatrix q)} (hx : x ∈ coinvSubalg q i) :
    nicholsBraidedAdjoint (valMatrix q) i x ∈ coinvSubalg q i := by
  rw [mem_coinvSubalg_iff, nicholsBraidedAdjoint_apply, map_sub, r3_nrsd_mul,
    r3_nrsd_mul, hx, mul_zero, zero_add, r3_nrsd_ι_self, one_mul,
    r3_nrsd_rowTwist, hx, map_zero, smul_zero, zero_mul, add_zero, mul_one,
    sub_self]

theorem nicholsRootVector_mem_coinvSubalg (q : Matrix I I Kˣ) {i j : I} (hij : i ≠ j) (m : ℕ) :
    nicholsRootVector (valMatrix q) i j m ∈ coinvSubalg q i := by
  induction m with
  | zero =>
    rw [nicholsRootVector_zero, mem_coinvSubalg_iff]
    exact r3_nrsd_ι_of_ne (valMatrix q) hij.symm
  | succ m ih =>
    rw [nicholsRootVector_succ]
    exact nicholsBraidedAdjoint_mem_coinvSubalg q i ih

theorem nicholsMultiDegProj_mem_coinvSubalg (q : Matrix I I Kˣ) (i : I)
    (d : I →₀ ℕ) {x : NicholsAlgebra (valMatrix q)} (hx : x ∈ coinvSubalg q i) :
    nicholsMultiDegProj (valMatrix q) d x ∈ coinvSubalg q i := by
  classical
  rw [mem_coinvSubalg_iff]
  by_cases h0 : d i = 0
  · have hpos_list : ∀ l : List I, i ∈ l → 0 < wordMultiDeg (FreeMonoid.ofList l) i := by
      intro l
      induction l with
      | nil => intro h; cases h
      | cons a l' ih =>
        intro hmem
        rw [wordMultiDeg_ofList_cons, add_apply]
        rw [List.mem_cons] at hmem
        rcases hmem with rfl | hmem'
        · simp
        · exact Nat.add_pos_right _ (ih hmem')
    have hlist : ∀ l : List I, i ∉ l →
        r3Rsd (valMatrix q) i (l.map (FreeAlgebra.ι K)).prod = 0 := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a l ih =>
        intro hnot
        rw [List.mem_cons, not_or] at hnot
        simp only [List.map_cons, List.prod_cons, r3_rsd_mul,
          ih hnot.2, mul_zero, r3_rsd_ι_of_ne (valMatrix q) (Ne.symm hnot.1),
          zero_mul, add_zero]
    have hno : ∀ w : FreeMonoid I, wordMultiDeg w = d →
        r3Rsd (valMatrix q) i (FreeAlgebra.basisFreeMonoid K I w) = 0 := by
      intro w hw
      have hnot : i ∉ w.toList := by
        intro hmem
        have hpos := hpos_list w.toList hmem
        rw [FreeMonoid.ofList_toList, hw] at hpos
        omega
      rw [TauCeti.basisFreeMonoid_apply]
      exact hlist w.toList hnot
    rcases mk_surjective (valMatrix q) x with ⟨u, rfl⟩
    rw [nicholsMultiDegProj_mk, r3_nrsd_mk]
    have hu0 : r3Rsd (valMatrix q) i (multiDegProj K I d u) = 0 := by
      refine LinearMap.congr_fun
        (f := (r3Rsd (valMatrix q) i).comp (multiDegProj K I d))
        (g := 0) ((FreeAlgebra.basisFreeMonoid K I).ext fun w ↦ ?_) u
      simp only [LinearMap.comp_apply, LinearMap.zero_apply]
      by_cases hwd : wordMultiDeg w = d
      · rw [multiDegProj_basisFreeMonoid_of_eq K I hwd]; exact hno w hwd
      · rw [multiDegProj_basisFreeMonoid_of_ne K I hwd, map_zero]
    rw [hu0, map_zero]
  · let d' : I →₀ ℕ := d - Finsupp.single i 1
    have hd' : d' + Finsupp.single i 1 = d := by
      ext k
      simp only [d', add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hk : k = i
      · subst hk; simp only [↓reduceIte]; omega
      · simp only [hk, ↓reduceIte, Nat.sub_zero, add_zero]
    have hproj : nicholsMultiDegProj (valMatrix q) d'
        (r3Nrsd (valMatrix q) i x) = 0 := by
      rw [hx, map_zero]
    rw [nicholsMultiDegProj_rightSkewDeriv, hd'] at hproj
    have hdeg_eq : r3Nrsd (valMatrix q) i
        (nicholsMultiDegProj (valMatrix q) d x) ∈ nicholsMultiDegSubmodule (valMatrix q) d' := by
      rw [mem_nicholsMultiDegSubmodule_iff, nicholsMultiDegProj_rightSkewDeriv, hd',
        nicholsMultiDegProj_idempotent]
    rw [← (mem_nicholsMultiDegSubmodule_iff (valMatrix q)).mp hdeg_eq,
      nicholsMultiDegProj_rightSkewDeriv, hd', nicholsMultiDegProj_idempotent]
    exact hproj

/-- Restricted operators on `coinvSubalg q i`. -/
noncomputable def coinvRowTwist (q : Matrix I I Kˣ) (i j : I) :
    coinvSubalg q i →ₐ[K] coinvSubalg q i where
  toFun a := ⟨nicholsRowTwist
      (valMatrix q) j a.val, nicholsRowTwist_mem_coinvSubalg q i j a.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  commutes' r := Subtype.ext (AlgHom.commutes _ r)

@[simp] theorem coinvRowTwist_val (q : Matrix I I Kˣ) (i j : I) (a : coinvSubalg q i) :
    (coinvRowTwist q i j a).val = nicholsRowTwist (valMatrix q) j a.val := rfl

/-- Restricted inverse row-twist automorphism on `coinvSubalg q i`. -/
noncomputable def coinvInvRowTwist (q : Matrix I I Kˣ) (i j : I) :
    coinvSubalg q i →ₐ[K] coinvSubalg q i where
  toFun a := ⟨nicholsInvRowTwist q j a.val, nicholsInvRowTwist_mem_coinvSubalg q i j a.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  commutes' r := Subtype.ext (AlgHom.commutes _ r)

@[simp] theorem coinvInvRowTwist_val (q : Matrix I I Kˣ) (i j : I) (a : coinvSubalg q i) :
    (coinvInvRowTwist q i j a).val = nicholsInvRowTwist q j a.val := rfl

/-- Restricted column-twist automorphism on `coinvSubalg q i`. -/
noncomputable def coinvColTwist (q : Matrix I I Kˣ) (i j : I) :
    coinvSubalg q i →ₐ[K] coinvSubalg q i where
  toFun a := ⟨nicholsColTwist
      (valMatrix q) j a.val, nicholsColTwist_mem_coinvSubalg q i j a.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  commutes' r := Subtype.ext (AlgHom.commutes _ r)

/-- Restricted inverse column-twist automorphism on `coinvSubalg q i`. -/
noncomputable def coinvInvColTwist (q : Matrix I I Kˣ) (i j : I) :
    coinvSubalg q i →ₐ[K] coinvSubalg q i where
  toFun a := ⟨nicholsInvColTwist q j a.val, nicholsInvColTwist_mem_coinvSubalg q i j a.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  commutes' r := Subtype.ext (AlgHom.commutes _ r)

/-- Restricted left skew-derivation `∂_i` on `coinvSubalg q i`. -/
noncomputable def coinvSkewDeriv (q : Matrix I I Kˣ) (i : I) :
    coinvSubalg q i →ₗ[K] coinvSubalg q i where
  toFun a := ⟨nicholsSkewDeriv
      (valMatrix q) i a.val, nicholsSkewDeriv_mem_coinvSubalg q i i a.property⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

/-- Restricted braided adjoint `ad_c(x_i)` on `coinvSubalg q i`. -/
noncomputable def coinvBraidedAdjoint (q : Matrix I I Kˣ) (i : I) :
    coinvSubalg q i →ₗ[K] coinvSubalg q i where
  toFun a := ⟨nicholsBraidedAdjoint (valMatrix q) i a.val,
    nicholsBraidedAdjoint_mem_coinvSubalg q i a.property⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

theorem iterate_nicholsRightSkewDeriv_mul_of_mem_coinv (q : Matrix I I Kˣ) (i : I) (r : ℕ)
    {a : NicholsAlgebra (valMatrix q)} (ha : a ∈ coinvSubalg q i)
    (y : NicholsAlgebra (valMatrix q)) :
    (r3Nrsd (valMatrix q) i)^[r] (a * y) =
      a * (r3Nrsd (valMatrix q) i)^[r] y := by
  rw [r3_iter_nrsd_mul]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk0
    have hka : (r3Nrsd (valMatrix q) i)^[k] a = 0 := by
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      rw [Function.iterate_succ_apply, ha, iterate_zero_of_map_zero (map_zero _)]
    rw [hka, zero_mul, smul_zero]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos r)) h0

/-- The canonical expansion map `(Fin N → coinvSubalg q i) →ₗ[K] NicholsAlgebra (valMatrix q)`
sending `v ↦ ∑ r, (v r : B) * x_i ^ r`. -/
noncomputable def finCoinvToNichols (q : Matrix I I Kˣ) (i : I) (N : ℕ) :
    (Fin N → coinvSubalg q i) →ₗ[K] NicholsAlgebra (valMatrix q) where
  toFun v := ∑ r : Fin N, (v r).val * ι (valMatrix q) i ^ (r : ℕ)
  map_add' u v := by
    simp only [Pi.add_apply, Subalgebra.coe_add, add_mul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, SetLike.val_smul, Algebra.smul_mul_assoc, Finset.smul_sum,
      RingHom.id_apply]

theorem finCoinvToNichols_bijective (q : Matrix I I Kˣ) (i : I) {N : ℕ}
    (hN : quantumTruncOrder (q i i : K) = (N : ℕ∞)) :
    Function.Bijective (finCoinvToNichols q i N) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro v hv
    have hzero_from : ∀ d : ℕ, ∀ r : Fin N, N - d ≤ (r : ℕ) → v r = 0 := by
      intro d
      induction d with
      | zero => intro r hr; omega
      | succ d ih =>
        intro r hr
        by_cases hgt : N - d ≤ (r : ℕ)
        · exact ih r hgt
        · have hreq : (r : ℕ) = N - (d + 1) := by omega
          have happ := congrArg ((r3Nrsd (valMatrix q) i)^[(r : ℕ)]) hv
          rw [iterate_zero_of_map_zero (map_zero _)] at happ
          change (r3Nrsd (valMatrix q) i)^[(r : ℕ)]
            (∑ s : Fin N, (v s).val * ι (valMatrix q) i ^ (s : ℕ)) = 0 at happ
          rw [iterate_sum_of_map_sum (map_zero _)
            (fun a b ↦ map_add (r3Nrsd (valMatrix q) i) a b)] at happ
          rw [Finset.sum_eq_single r] at happ
          · rw [iterate_nicholsRightSkewDeriv_mul_of_mem_coinv q i (r : ℕ) (v r).property,
              iterate_nicholsRightSkewDeriv_ι_pow_self, Algebra.mul_smul_comm, mul_one] at happ
            have hfac_ne : qFactorial (valMatrix q i i) (r : ℕ) ≠ 0 :=
              qFactorial_ne_zero_of_lt_of_quantumTruncOrder_eq_coe hN r.isLt
            exact Subtype.ext ((smul_eq_zero.mp happ).resolve_left hfac_ne)
          · intro s _ hsr
            by_cases hslt : (s : ℕ) < (r : ℕ)
            · rw [iterate_nicholsRightSkewDeriv_mul_of_mem_coinv q i (r : ℕ) (v s).property,
                iterate_nicholsRightSkewDeriv_ι_pow_of_lt (valMatrix q) i hslt, mul_zero]
            · have hsgt : N - d ≤ (s : ℕ) := by
                have hne : (s : ℕ) ≠ (r : ℕ) := fun h ↦ hsr (Fin.ext h)
                omega
              rw [ih s hsgt, Subalgebra.coe_zero, zero_mul, iterate_zero_of_map_zero (map_zero _)]
          · intro hrnot; exact absurd (Finset.mem_univ r) hrnot
    funext r
    exact hzero_from N r (by omega)
  · intro x
    have hmem_of_iter : ∀ m : ℕ, m ≤ N →
        (r3Nrsd (valMatrix q) i)^[m] x = 0 →
        ∃ v : Fin N → coinvSubalg q i, finCoinvToNichols q i N v = x := by
      intro m
      induction m generalizing x with
      | zero =>
        intro _ hx
        exact ⟨0, by rw [map_zero]; exact hx.symm⟩
      | succ m ih =>
        intro hmN hx
        have hm_lt : m < N := by omega
        have hfac_ne : qFactorial (valMatrix q i i) m ≠ 0 :=
          qFactorial_ne_zero_of_lt_of_quantumTruncOrder_eq_coe hN hm_lt
        let a : NicholsAlgebra (valMatrix q) :=
          (qFactorial (valMatrix q i i) m)⁻¹ • (r3Nrsd (valMatrix q) i)^[m] x
        have ha : a ∈ coinvSubalg q i := by
          rw [mem_coinvSubalg_iff]
          change r3Nrsd (valMatrix q) i
            ((qFactorial (valMatrix q i i) m)⁻¹ •
              (r3Nrsd (valMatrix q) i)^[m] x) = 0
          rw [map_smul,
            ← Function.iterate_succ_apply' ⇑(r3Nrsd (valMatrix q) i) m x,
            hx, smul_zero]
        let x' : NicholsAlgebra (valMatrix q) := x - a * ι (valMatrix q) i ^ m
        have hx' : (r3Nrsd (valMatrix q) i)^[m] x' = 0 := by
          rw [iterate_sub_of_map_sub
            (fun y z ↦ map_sub (r3Nrsd (valMatrix q) i) y z),
            iterate_nicholsRightSkewDeriv_mul_of_mem_coinv q i m ha,
            iterate_nicholsRightSkewDeriv_ι_pow_self, Algebra.mul_smul_comm, mul_one]
          change (r3Nrsd (valMatrix q) i)^[m] x -
            qFactorial (valMatrix q i i) m •
              ((qFactorial (valMatrix q i i) m)⁻¹ •
                (r3Nrsd (valMatrix q) i)^[m] x) = 0
          rw [smul_smul, mul_inv_cancel₀ hfac_ne, one_smul, sub_self]
        rcases ih x' (by omega) hx' with ⟨v', hv'⟩
        let e : Fin N → coinvSubalg q i := fun r ↦ if r = ⟨m, hm_lt⟩ then ⟨a, ha⟩ else 0
        refine ⟨v' + e, ?_⟩
        rw [map_add, hv']
        have he : finCoinvToNichols q i N e = a * ι (valMatrix q) i ^ m := by
          change ∑ r : Fin N, (e r).val * ι (valMatrix q) i ^ (r : ℕ) = _
          rw [Finset.sum_eq_single ⟨m, hm_lt⟩]
          · simp [e]
          · intro r _ hr; simp [e, hr]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        rw [he]; simp [x']
    exact hmem_of_iter N le_rfl
      (iterate_nicholsRightSkewDeriv_eq_zero_of_quantumTruncOrder (valMatrix q) i hN x)

/-- Graded linear equivalence `NicholsAlgebra (valMatrix q) ≃ₗ[K] (Fin N → coinvSubalg q i)`. -/
noncomputable def nicholsEquivFinCoinv (q : Matrix I I Kˣ) (i : I) {N : ℕ}
    (hN : quantumTruncOrder (q i i : K) = (N : ℕ∞)) :
    NicholsAlgebra (valMatrix q) ≃ₗ[K] (Fin N → coinvSubalg q i) :=
  (LinearEquiv.ofBijective (finCoinvToNichols q i N) (finCoinvToNichols_bijective q i hN)).symm

theorem nicholsEquivFinCoinv_symm_apply (q : Matrix I I Kˣ) (i : I) {N : ℕ}
    (hN : quantumTruncOrder (q i i : K) = (N : ℕ∞)) (v : Fin N → coinvSubalg q i) :
    (nicholsEquivFinCoinv q i hN).symm v =
      ∑ r : Fin N, (v r).val * ι (valMatrix q) i ^ (r : ℕ) := rfl

theorem nicholsEquivFinCoinv_apply_coinv (q : Matrix I I Kˣ) (i : I) {N : ℕ}
    (hN : quantumTruncOrder (q i i : K) = (N : ℕ∞)) (a : coinvSubalg q i) :
    nicholsEquivFinCoinv q i hN a.val =
      fun r : Fin N ↦ if (r : ℕ) = 0 then a else 0 := by
  have hNpos : 0 < N := by have := two_le_of_quantumTruncOrder_eq_coe hN; omega
  apply (nicholsEquivFinCoinv q i hN).symm.injective
  rw [LinearEquiv.symm_apply_apply, nicholsEquivFinCoinv_symm_apply]
  rw [Finset.sum_eq_single ⟨0, hNpos⟩]
  · simp
  · intro r _ hr
    have hr0 : (r : ℕ) ≠ 0 := fun h ↦ hr (Fin.ext h)
    simp [hr0]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

theorem nicholsEquivFinCoinv_mul_ι_zero (q : Matrix I I Kˣ) (i : I) {N : ℕ}
    (hN : quantumTruncOrder (q i i : K) = (N : ℕ∞)) (x : NicholsAlgebra (valMatrix q)) :
    nicholsEquivFinCoinv q i hN (x * ι (valMatrix q) i)
      ⟨0, by have := two_le_of_quantumTruncOrder_eq_coe hN; omega⟩ = 0 := by
  have hNpos : 0 < N := by have := two_le_of_quantumTruncOrder_eq_coe hN; omega
  let v := nicholsEquivFinCoinv q i hN x
  have hv : x = ∑ r : Fin N, (v r).val * ι (valMatrix q) i ^ (r : ℕ) :=
    ((nicholsEquivFinCoinv q i hN).symm_apply_apply x).symm
  let w : Fin N → coinvSubalg q i := fun r ↦
    if h : 0 < (r : ℕ) then v ⟨(r : ℕ) - 1, by omega⟩ else 0
  have hxw : x * ι (valMatrix q) i = (nicholsEquivFinCoinv q i hN).symm w := by
    rw [hv, nichols_sum_mul, nicholsEquivFinCoinv_symm_apply]
    have hterm : ∀ r : Fin N,
        (v r).val * ι (valMatrix q) i ^ (r : ℕ) * ι (valMatrix q) i =
          (v r).val * ι (valMatrix q) i ^ ((r : ℕ) + 1) := fun r ↦ by
      rw [mul_assoc, ← pow_succ]
    simp_rw [hterm]
    have hL : ∑ r : Fin N, (v r).val * ι (valMatrix q) i ^ ((r : ℕ) + 1) =
        ∑ k ∈ Finset.range N, if h : k < N then
          (v ⟨k, h⟩).val * ι (valMatrix q) i ^ (k + 1) else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun r _ ↦ by simp [r.isLt]
    have hR : ∑ r : Fin N, (w r).val * ι (valMatrix q) i ^ (r : ℕ) =
        ∑ k ∈ Finset.range N, if h : k < N then
          (w ⟨k, h⟩).val * ι (valMatrix q) i ^ k else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun r _ ↦ by simp [r.isLt]
    rw [hL, hR]
    have hrange : Finset.range N = Finset.range ((N - 1) + 1) := by congr 1; omega
    rw [hrange, Finset.sum_range_succ, Finset.sum_range_succ']
    have hlast : (if h : N - 1 < N then
        (v ⟨N - 1, h⟩).val * ι (valMatrix q) i ^ (N - 1 + 1) else 0) = 0 := by
      have hlt : N - 1 < N := by omega
      simp only [hlt, ↓reduceDIte, show N - 1 + 1 = N by omega,
        ι_pow_eq_zero_of_quantumTruncOrder (valMatrix q) i hN, mul_zero]
    have hfirst : (if h : 0 < N then (w ⟨0, h⟩).val * ι (valMatrix q) i ^ 0 else 0) = 0 := by
      simp [hNpos, w]
    rw [hlast, add_zero, hfirst, add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hklt : k < N - 1 := Finset.mem_range.mp hk
    have hk1 : k + 1 < N := by omega
    have hk0 : k < N := by omega
    simp only [hk0, hk1, ↓reduceDIte, w, Nat.succ_pos, Nat.add_sub_cancel]
  rw [hxw, LinearEquiv.apply_symm_apply]
  simp [w]

theorem nicholsMultiDegProj_mul_ι_pow (q : Matrix I I K) (i : I)
    (d : I →₀ ℕ) (r : ℕ) (x : NicholsAlgebra q) :
    nicholsMultiDegProj q d (x * ι q i ^ r) =
      if r ≤ d i then
        nicholsMultiDegProj q (d - r • Finsupp.single i 1) x * ι q i ^ r
      else 0 := by
  classical
  rcases mk_surjective q x with ⟨u, rfl⟩
  rw [ι_def, ← map_pow, ← map_mul, nicholsMultiDegProj_mk]
  have hpow : ∀ m : ℕ, FreeAlgebra.ι K i ^ m =
      FreeAlgebra.basisFreeMonoid K I (FreeMonoid.of i ^ m) := fun m ↦ by
    rw [TauCeti.basisFreeMonoid_apply]
    induction m with
    | zero => simp [FreeMonoid.toList_one]
    | succ m ih =>
      rw [pow_succ', pow_succ', FreeMonoid.toList_mul, FreeMonoid.toList_of, List.map_append,
        List.prod_append, List.map_singleton, List.prod_singleton, ← ih]
  have hdeg_pow : ∀ m : ℕ, wordMultiDeg (FreeMonoid.of i ^ m) = m • Finsupp.single i 1 := fun m ↦ by
    induction m with
    | zero => simp [wordMultiDeg_one]
    | succ m ih =>
      rw [pow_succ', wordMultiDeg_mul, wordMultiDeg_of, ih, add_smul, one_smul, add_comm]
  let mulR : FreeAlgebra K I →ₗ[K] FreeAlgebra K I :=
    { toFun := fun z ↦ z * FreeAlgebra.ι K i ^ r
      map_add' := fun _ _ ↦ add_mul _ _ _
      map_smul' := fun c _ ↦ by simp [Algebra.smul_mul_assoc] }
  have hfree_eq : ((multiDegProj K I d).comp mulR) u =
      (if r ≤ d i then mulR.comp (multiDegProj K I (d - r • Finsupp.single i 1)) else 0) u := by
    refine LinearMap.congr_fun ((FreeAlgebra.basisFreeMonoid K I).ext fun w ↦ ?_) u
    simp only [LinearMap.comp_apply, mulR, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hpow r, basisFreeMonoid_mul]
    split_ifs with hle
    · simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
      have hsub : (d - r • Finsupp.single i 1) + r • Finsupp.single i 1 = d := by
        ext k
        simp only [add_apply, Finsupp.tsub_apply, smul_apply, smul_eq_mul,
          Finsupp.single_apply]
        by_cases hk : k = i
        · subst hk; simp only [↓reduceIte, mul_one]; omega
        · simp only [hk, ↓reduceIte, mul_zero, Nat.sub_zero, add_zero]
      by_cases hwd : wordMultiDeg w = d - r • Finsupp.single i 1
      · have hmul_deg : wordMultiDeg (w * FreeMonoid.of i ^ r) = d := by
          rw [wordMultiDeg_mul, hwd, hdeg_pow r, hsub]
        rw [multiDegProj_basisFreeMonoid_of_eq K I hmul_deg,
          multiDegProj_basisFreeMonoid_of_eq K I hwd, basisFreeMonoid_mul]
      · have hmul_ne : wordMultiDeg (w * FreeMonoid.of i ^ r) ≠ d := by
          intro h
          apply hwd
          rw [wordMultiDeg_mul, hdeg_pow r] at h
          rw [← h]; ext k; simp
        rw [multiDegProj_basisFreeMonoid_of_ne K I hmul_ne,
          multiDegProj_basisFreeMonoid_of_ne K I hwd, zero_mul]
    · simp only [LinearMap.zero_apply]
      have hmul_ne : wordMultiDeg (w * FreeMonoid.of i ^ r) ≠ d := by
        intro h
        have hi := congrArg (fun f : I →₀ ℕ ↦ f i) h
        rw [wordMultiDeg_mul, hdeg_pow r, add_apply, smul_apply, smul_eq_mul,
          Finsupp.single_eq_same, mul_one] at hi
        omega
      rw [multiDegProj_basisFreeMonoid_of_ne K I hmul_ne]
  have hfree : multiDegProj K I d (u * FreeAlgebra.ι K i ^ r) =
      if r ≤ d i then
        multiDegProj K I (d - r • Finsupp.single i 1) u * FreeAlgebra.ι K i ^ r
      else 0 := by
    split_ifs at hfree_eq ⊢
    · exact hfree_eq
    · exact hfree_eq
  rw [hfree]
  split_ifs
  · rw [map_mul, map_pow, nicholsMultiDegProj_mk, ← ι_def]
  · rw [map_zero]

theorem nicholsEquivFinCoinv_multiDegProj (q : Matrix I I Kˣ) (i : I) {N : ℕ}
    (hN : quantumTruncOrder (q i i : K) = (N : ℕ∞)) (d : I →₀ ℕ)
    (x : NicholsAlgebra (valMatrix q)) (r : Fin N) :
    (nicholsEquivFinCoinv q i hN (nicholsMultiDegProj (valMatrix q) d x) r).val =
      if (r : ℕ) ≤ d i then
        nicholsMultiDegProj (valMatrix q) (d - (r : ℕ) • Finsupp.single i 1)
          (nicholsEquivFinCoinv q i hN x r).val
      else 0 := by
  classical
  let v := nicholsEquivFinCoinv q i hN x
  let w : Fin N → coinvSubalg q i := fun s ↦
    if (s : ℕ) ≤ d i then
      ⟨nicholsMultiDegProj (valMatrix q) (d - (s : ℕ) • Finsupp.single i 1) (v s).val,
        nicholsMultiDegProj_mem_coinvSubalg q i _ (v s).property⟩
    else 0
  have hproj : nicholsMultiDegProj (valMatrix q) d x = (nicholsEquivFinCoinv q i hN).symm w := by
    have hv : x = ∑ s : Fin N, (v s).val * ι (valMatrix q) i ^ (s : ℕ) :=
      ((nicholsEquivFinCoinv q i hN).symm_apply_apply x).symm
    conv_lhs => rw [hv]
    rw [map_sum, nicholsEquivFinCoinv_symm_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [nicholsMultiDegProj_mul_ι_pow]
    dsimp only [w]
    split_ifs <;> simp
  rw [hproj, LinearEquiv.apply_symm_apply]
  dsimp only [w]
  split_ifs <;> rfl

theorem nicholsEquivFinCoinv_multiDegProj_zero (q : Matrix I I Kˣ) (i : I)
    {N : ℕ} (hN : quantumTruncOrder (q i i : K) = (N : ℕ∞)) (d : I →₀ ℕ)
    (x : NicholsAlgebra (valMatrix q)) :
    (nicholsEquivFinCoinv q i hN (nicholsMultiDegProj (valMatrix q) d x)
      ⟨0, by have := two_le_of_quantumTruncOrder_eq_coe hN; omega⟩).val =
      nicholsMultiDegProj (valMatrix q) d
        (nicholsEquivFinCoinv q i hN x
          ⟨0, by have := two_le_of_quantumTruncOrder_eq_coe hN; omega⟩).val := by
  simpa using nicholsEquivFinCoinv_multiDegProj q i hN d x
    ⟨0, by have := two_le_of_quantumTruncOrder_eq_coe hN; omega⟩

theorem coinvSubalg_eq_adjoin_rootVectors (q : Matrix I I Kˣ) (i : I) {N : ℕ}
    (hN : quantumTruncOrder (q i i : K) = (N : ℕ∞))
    (hadm : ∀ j : I, IsAdmissibleAt (valMatrix q) i j) :
    coinvSubalg q i = Algebra.adjoin K
      { a : NicholsAlgebra (valMatrix q) |
        ∃ j : I, i ≠ j ∧ ∃ m ≤ rootStringLen (valMatrix q) i j,
          a = nicholsRootVector (valMatrix q) i j m } := by
  let S_gen : Set (NicholsAlgebra (valMatrix q)) :=
    { a | ∃ j : I, i ≠ j ∧ ∃ m ≤ rootStringLen (valMatrix q) i j,
        a = nicholsRootVector (valMatrix q) i j m }
  let A₀ : Subalgebra K (NicholsAlgebra (valMatrix q)) := Algebra.adjoin K S_gen
  have hle : A₀ ≤ coinvSubalg q i := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨j, hij, m, _, rfl⟩
    exact nicholsRootVector_mem_coinvSubalg q hij m
  have hR_A0 : ∀ a ∈ A₀, nicholsRowTwist (valMatrix q) i a ∈ A₀ := by
    intro a ha
    refine Algebra.adjoin_induction (p := fun a _ ↦ nicholsRowTwist (valMatrix q) i a ∈ A₀)
      ?_ (fun r ↦ by rw [AlgHom.commutes]; exact A₀.algebraMap_mem r)
      (fun _ _ _ _ ih1 ih2 ↦ by rw [map_add]; exact A₀.add_mem ih1 ih2)
      (fun _ _ _ _ ih1 ih2 ↦ by rw [map_mul]; exact A₀.mul_mem ih1 ih2) ha
    rintro _ ⟨j, hij, m, hm, rfl⟩
    rw [nicholsRowTwist_nicholsRootVector]
    exact A₀.smul_mem (Algebra.subset_adjoin ⟨j, hij, m, hm, rfl⟩) _
  have had_A0 : ∀ a ∈ A₀, nicholsBraidedAdjoint (valMatrix q) i a ∈ A₀ := by
    intro a ha
    refine Algebra.adjoin_induction
      (p := fun a _ ↦ nicholsBraidedAdjoint (valMatrix q) i a ∈ A₀) ?_
      (fun r ↦ by
        rw [nicholsBraidedAdjoint_apply, AlgHom.commutes, Algebra.commutes, sub_self]
        exact A₀.zero_mem)
      (fun _ _ _ _ ih1 ih2 ↦ by rw [map_add]; exact A₀.add_mem ih1 ih2)
      (fun x y hx hy ihx ihy ↦ by
        have hmul : nicholsBraidedAdjoint (valMatrix q) i (x * y) =
            nicholsBraidedAdjoint (valMatrix q) i x * y +
              nicholsRowTwist (valMatrix q) i x * nicholsBraidedAdjoint (valMatrix q) i y := by
          simp only [nicholsBraidedAdjoint_apply, map_mul, mul_sub, sub_mul, mul_assoc]
          abel
        rw [hmul]
        exact A₀.add_mem (A₀.mul_mem ihx hy) (A₀.mul_mem (hR_A0 x hx) ihy)) ha
    rintro _ ⟨j, hij, m, hm, rfl⟩
    rw [← nicholsRootVector_succ]
    by_cases hlt : m < rootStringLen (valMatrix q) i j
    · exact Algebra.subset_adjoin ⟨j, hij, m + 1, by omega, rfl⟩
    · have heq : m = rootStringLen (valMatrix q) i j := by omega
      subst heq
      rw [nicholsRootVector_rootStringLen_succ_eq_zero hij (hadm j)]
      exact A₀.zero_mem
  let M : Submodule K (NicholsAlgebra (valMatrix q)) :=
    Submodule.span K { x | ∃ a ∈ A₀, ∃ r < N, x = a * ι (valMatrix q) i ^ r }
  have hNpos : 0 < N := by have := two_le_of_quantumTruncOrder_eq_coe hN; omega
  have h1M : (1 : NicholsAlgebra (valMatrix q)) ∈ M :=
    Submodule.subset_span ⟨1, A₀.one_mem, 0, hNpos, by simp⟩
  have hmul_gen : ∀ (k : I) {x : NicholsAlgebra (valMatrix q)},
      x ∈ M → ι (valMatrix q) k * x ∈ M := by
    intro k x hx
    refine Submodule.span_induction (p := fun x _ ↦ ι (valMatrix q) k * x ∈ M)
      ?_ (by rw [mul_zero]; exact M.zero_mem)
      (fun _ _ _ _ ih1 ih2 ↦ by rw [mul_add]; exact M.add_mem ih1 ih2)
      (fun c _ _ ih ↦ by rw [Algebra.mul_smul_comm]; exact M.smul_mem c ih) hx
    rintro _ ⟨a, ha, r, hr, rfl⟩
    by_cases hki : k = i
    · subst k
      have hcomm : ι (valMatrix q) i * a =
          nicholsBraidedAdjoint (valMatrix q) i a +
            nicholsRowTwist (valMatrix q) i a * ι (valMatrix q) i := by
        rw [nicholsBraidedAdjoint_apply]; abel
      rw [← mul_assoc, hcomm, add_mul, mul_assoc, ← pow_succ']
      refine M.add_mem (Submodule.subset_span ⟨_, had_A0 a ha, r, hr, rfl⟩) ?_
      by_cases hr1 : r + 1 < N
      · exact Submodule.subset_span ⟨_, hR_A0 a ha, r + 1, hr1, rfl⟩
      · have hreq : r + 1 = N := by omega
        rw [hreq, ι_pow_eq_zero_of_quantumTruncOrder (valMatrix q) i hN, mul_zero]
        exact M.zero_mem
    · have hxj : ι (valMatrix q) k ∈ A₀ := by
        have h0 : (0 : ℕ) ≤ rootStringLen (valMatrix q) i k := Nat.zero_le _
        exact Algebra.subset_adjoin ⟨k, Ne.symm hki, 0, h0, (nicholsRootVector_zero _ _ _).symm⟩
      rw [← mul_assoc]
      exact Submodule.subset_span ⟨ι (valMatrix q) k * a, A₀.mul_mem hxj ha, r, hr, rfl⟩
  have hM_top : ∀ x : NicholsAlgebra (valMatrix q), x ∈ M := by
    have hmul_all : ∀ (u : FreeAlgebra K I) {x : NicholsAlgebra (valMatrix q)},
        x ∈ M → mk (valMatrix q) u * x ∈ M := by
      intro u
      induction u using FreeAlgebra.induction with
      | grade0 r =>
        intro x hx
        rw [AlgHom.commutes, ← Algebra.smul_def]
        exact M.smul_mem r hx
      | grade1 k => intro x hx; rw [mk_ι]; exact hmul_gen k hx
      | mul u v ihu ihv => intro x hx; rw [map_mul, mul_assoc]; exact ihu (ihv hx)
      | add u v ihu ihv => intro x hx; rw [map_add, add_mul]; exact M.add_mem (ihu hx) (ihv hx)
    intro x
    rcases mk_surjective (valMatrix q) x with ⟨u, rfl⟩
    simpa using hmul_all u h1M
  have hA0_eq : ∀ x ∈ M, (nicholsEquivFinCoinv q i hN x ⟨0, hNpos⟩).val ∈ A₀ := by
    intro x hx
    refine Submodule.span_induction
      (p := fun x _ ↦ (nicholsEquivFinCoinv q i hN x ⟨0, hNpos⟩).val ∈ A₀)
      ?_ (by simp [A₀.zero_mem])
      (fun _ _ _ _ ih1 ih2 ↦ by
        simp only [map_add, Pi.add_apply, Subalgebra.coe_add]
        exact A₀.add_mem ih1 ih2)
      (fun c _ _ ih ↦ by
        simp only [map_smul, Pi.smul_apply, SetLike.val_smul]
        exact A₀.smul_mem ih c) hx
    rintro _ ⟨a, ha, r, hr, rfl⟩
    cases r with
    | zero =>
      rw [pow_zero, mul_one]
      have hcoe := congrArg (fun f : Fin N → coinvSubalg q i ↦ (f ⟨0, hNpos⟩).val)
        (nicholsEquivFinCoinv_apply_coinv q i hN ⟨a, hle ha⟩)
      simp only [↓reduceIte] at hcoe
      rwa [hcoe]
    | succ r =>
      rw [pow_succ, ← mul_assoc, nicholsEquivFinCoinv_mul_ι_zero q i hN]
      exact A₀.zero_mem
  refine le_antisymm ?_ hle
  intro a ha
  have h0 := hA0_eq a (hM_top a)
  have heq := congrArg (fun f : Fin N → coinvSubalg q i ↦ (f ⟨0, hNpos⟩).val)
    (nicholsEquivFinCoinv_apply_coinv q i hN ⟨a, ha⟩)
  simp only [↓reduceIte] at heq
  rwa [heq] at h0

theorem coinvSubalg_multiDeg_self_eq_zero (q : Matrix I I Kˣ) (i : I) {N : ℕ}
    (hN : quantumTruncOrder (q i i : K) = (N : ℕ∞))
    (hadm : ∀ j : I, IsAdmissibleAt (valMatrix q) i j)
    {s : ℕ} (hs : s ≠ 0) {a : NicholsAlgebra (valMatrix q)} (ha : a ∈ coinvSubalg q i) :
    nicholsMultiDegProj (valMatrix q) (s • Finsupp.single i 1) a = 0 := by
  classical
  rw [coinvSubalg_eq_adjoin_rootVectors q i hN hadm] at ha
  let P : Subalgebra K (NicholsAlgebra (valMatrix q)) :=
    { carrier := { x | ∀ d : I →₀ ℕ, d ≠ 0 → (∀ j : I, j ≠ i → d j = 0) →
        nicholsMultiDegProj (valMatrix q) d x = 0 }
      one_mem' := fun d hd _ ↦ by
        have h1 := one_mem_nicholsMultiDegSubmodule_zero (valMatrix q)
        rw [← (mem_nicholsMultiDegSubmodule_iff (valMatrix q)).mp h1,
          nicholsMultiDegProj_comp_of_ne (valMatrix q) hd]
      algebraMap_mem' := fun r d hd _ ↦ by
        rw [Algebra.algebraMap_eq_smul_one, map_smul]
        have h1 := one_mem_nicholsMultiDegSubmodule_zero (valMatrix q)
        rw [← (mem_nicholsMultiDegSubmodule_iff (valMatrix q)).mp h1,
          nicholsMultiDegProj_comp_of_ne (valMatrix q) hd, smul_zero]
      zero_mem' := fun _ _ _ ↦ map_zero _
      add_mem' := fun hx hy d hd h0 ↦ by rw [map_add, hx d hd h0, hy d hd h0, add_zero]
      mul_mem' := fun {x y} hx hy d hd h0 ↦ by
        rcases sum_nicholsMultiDegProj_eq (valMatrix q) x with ⟨sx, hsx⟩
        rcases sum_nicholsMultiDegProj_eq (valMatrix q) y with ⟨sy, hsy⟩
        conv_lhs => rw [← hsx, ← hsy]
        rw [nichols_sum_mul, map_sum]
        refine Finset.sum_eq_zero fun dx _ ↦ ?_
        rw [nichols_mul_sum, map_sum]
        refine Finset.sum_eq_zero fun dy _ ↦ ?_
        by_cases hsum : dx + dy = d
        · have hdx0 : ∀ j ≠ i, dx j = 0 := fun j hj ↦ by
            have := h0 j hj; rw [← hsum, add_apply] at this; omega
          have hdy0 : ∀ j ≠ i, dy j = 0 := fun j hj ↦ by
            have := h0 j hj; rw [← hsum, add_apply] at this; omega
          by_cases hdx : dx = 0
          · have hdy : dy ≠ 0 := by intro h; apply hd; rw [← hsum, hdx, h, add_zero]
            rw [hy dy hdy hdy0, mul_zero, map_zero]
          · rw [hx dx hdx hdx0, zero_mul, map_zero]
        · have hmul_mem : nicholsMultiDegProj (valMatrix q) dx x *
              nicholsMultiDegProj (valMatrix q) dy y ∈
              nicholsMultiDegSubmodule (valMatrix q) (dx + dy) :=
            nicholsMultiDegSubmodule_mul (valMatrix q) ⟨x, rfl⟩ ⟨y, rfl⟩
          rw [← (mem_nicholsMultiDegSubmodule_iff (valMatrix q)).mp hmul_mem,
            nicholsMultiDegProj_comp_of_ne (valMatrix q) (Ne.symm hsum)] }
  have hleP : Algebra.adjoin K
      { x : NicholsAlgebra (valMatrix q) |
        ∃ j : I, i ≠ j ∧ ∃ m ≤ rootStringLen (valMatrix q) i j,
          x = nicholsRootVector (valMatrix q) i j m } ≤ P := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨j, hij, m, _, rfl⟩ d _ h0
    have hmem := nicholsRootVector_mem_nicholsMultiDegSubmodule (valMatrix q) i j m
    have hne : d ≠ m • Finsupp.single i 1 + Finsupp.single j 1 := by
      intro heq
      have hj := congrArg (fun f : I →₀ ℕ ↦ f j) heq
      simp only [h0 j hij.symm, add_apply, smul_apply, smul_eq_mul,
        Finsupp.single_apply, hij.symm, ↓reduceIte, mul_zero, zero_add] at hj
      omega
    rw [← (mem_nicholsMultiDegSubmodule_iff (valMatrix q)).mp hmem,
      nicholsMultiDegProj_comp_of_ne (valMatrix q) hne]
  refine hleP ha (s • Finsupp.single i 1) ?_ ?_
  · intro h0
    have hi := congrArg (fun f : I →₀ ℕ ↦ f i) h0
    simp only [smul_apply, smul_eq_mul, Finsupp.single_eq_same, mul_one,
      zero_apply] at hi
    exact hs hi
  · intro j hj
    simp only [smul_apply, smul_eq_mul, Finsupp.single_apply, hj, ↓reduceIte,
      mul_zero]

end CoinvariantSubalgebra

section TruncatedOreAlgebra

variable {I K : Type*} [Field K]

/-- Left multiplication operator `L_a` on `Fin N → coinvSubalg q i` for `a : coinvSubalg q i`. -/
noncomputable def oreMulLeft (q : Matrix I I Kˣ) (i : I) (N : ℕ) (a : coinvSubalg q i) :
    Module.End K (Fin N → coinvSubalg q i) where
  toFun v r := a * v r
  map_add' _ _ := funext fun r ↦ mul_add _ _ _
  map_smul' c _ := funext fun r ↦ by simp [Algebra.mul_smul_comm]

@[simp] theorem oreMulLeft_apply (q : Matrix I I Kˣ) (i : I) (N : ℕ) (a : coinvSubalg q i)
    (v : Fin N → coinvSubalg q i) (r : Fin N) :
    oreMulLeft q i N a v r = a * v r := rfl

/-- `oreMulLeft` as a `K`-algebra homomorphism `coinvSubalg q i →ₐ[K] End_K (Fin N → A)`. -/
noncomputable def oreMulLeftHom (q : Matrix I I Kˣ) (i : I) (N : ℕ) :
    coinvSubalg q i →ₐ[K] Module.End K (Fin N → coinvSubalg q i) where
  toFun := oreMulLeft q i N
  map_one' := LinearMap.ext fun v ↦ funext fun r ↦ one_mul (v r)
  map_mul' a b := LinearMap.ext fun v ↦ funext fun r ↦ mul_assoc a b (v r)
  map_zero' := LinearMap.ext fun v ↦ funext fun r ↦ zero_mul (v r)
  map_add' a b := LinearMap.ext fun v ↦ funext fun r ↦ add_mul a b (v r)
  commutes' c := LinearMap.ext fun v ↦ funext fun r ↦ by
    change algebraMap K (coinvSubalg q i) c * v r = c • v r
    rw [Algebra.smul_def]

@[simp] theorem oreMulLeft_one (q : Matrix I I Kˣ) (i : I) (N : ℕ) :
    oreMulLeft q i N 1 = 1 := (oreMulLeftHom q i N).map_one

@[simp] theorem oreMulLeft_zero (q : Matrix I I Kˣ) (i : I) (N : ℕ) :
    oreMulLeft q i N 0 = 0 := (oreMulLeftHom q i N).map_zero

theorem oreMulLeft_mul (q : Matrix I I Kˣ) (i : I) (N : ℕ) (a b : coinvSubalg q i) :
    oreMulLeft q i N (a * b) = oreMulLeft q i N a * oreMulLeft q i N b :=
  (oreMulLeftHom q i N).map_mul a b

theorem oreMulLeft_add (q : Matrix I I Kˣ) (i : I) (N : ℕ) (a b : coinvSubalg q i) :
    oreMulLeft q i N (a + b) = oreMulLeft q i N a + oreMulLeft q i N b :=
  (oreMulLeftHom q i N).map_add a b

theorem oreMulLeft_smul (q : Matrix I I Kˣ) (i : I) (N : ℕ) (c : K) (a : coinvSubalg q i) :
    oreMulLeft q i N (c • a) = c • oreMulLeft q i N a :=
  LinearMap.ext fun v ↦ funext fun r ↦ Algebra.smul_mul_assoc c a (v r)

/-- Diagonal derivation part `Δ(v)_r = ∂_i(v_r)` of the Ore generator `oreZ`. -/
noncomputable def oreDelta (q : Matrix I I Kˣ) (i : I) (N : ℕ) :
    Module.End K (Fin N → coinvSubalg q i) where
  toFun v r := coinvSkewDeriv q i (v r)
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_smul' c _ := funext fun _ ↦ map_smul _ c _

/-- Shift-twist part `S(v)_0 = 0`, `S(v)_{r+1} = T_i(v_r)` of the Ore generator `oreZ`. -/
noncomputable def oreShift (q : Matrix I I Kˣ) (i : I) (N : ℕ) :
    Module.End K (Fin N → coinvSubalg q i) where
  toFun v r := if h : 0 < (r : ℕ) then coinvColTwist q i i (v ⟨(r : ℕ) - 1, by omega⟩) else 0
  map_add' u v := funext fun r ↦ by
    change (if h : 0 < (r : ℕ) then coinvColTwist q i i (u ⟨(r : ℕ) - 1, by omega⟩ +
      v ⟨(r : ℕ) - 1, by omega⟩) else 0) =
      (if h : 0 < (r : ℕ) then coinvColTwist q i i (u ⟨(r : ℕ) - 1, by omega⟩) else 0) +
      (if h : 0 < (r : ℕ) then coinvColTwist q i i (v ⟨(r : ℕ) - 1, by omega⟩) else 0)
    split_ifs with h
    · exact map_add _ _ _
    · exact (add_zero 0).symm
  map_smul' c v := funext fun r ↦ by
    change (if h : 0 < (r : ℕ) then coinvColTwist q i i (c • v ⟨(r : ℕ) - 1, by omega⟩) else 0) =
      c • (if h : 0 < (r : ℕ) then coinvColTwist q i i (v ⟨(r : ℕ) - 1, by omega⟩) else 0)
    split_ifs with h
    · exact map_smul _ c _
    · exact (smul_zero c).symm

/-- The Ore generator `L_z = Δ + S` on `Fin N → coinvSubalg q i`. -/
noncomputable def oreZ (q : Matrix I I Kˣ) (i : I) (N : ℕ) :
    Module.End K (Fin N → coinvSubalg q i) :=
  oreDelta q i N + oreShift q i N

theorem oreZ_apply (q : Matrix I I Kˣ) (i : I) (N : ℕ) (v : Fin N → coinvSubalg q i) (r : Fin N) :
    oreZ q i N v r = coinvSkewDeriv q i (v r) +
      if h : 0 < (r : ℕ) then coinvColTwist q i i (v ⟨(r : ℕ) - 1, by omega⟩) else 0 := rfl

/-- Fundamental Ore commutation relation `L_z * L_a = L_{T_i(a)} * L_z + L_{∂_i(a)}`. -/
theorem oreZ_mul_oreMulLeft (q : Matrix I I Kˣ) (i : I) (N : ℕ) (a : coinvSubalg q i) :
    oreZ q i N * oreMulLeft q i N a =
      oreMulLeft q i N (coinvColTwist q i i a) * oreZ q i N +
        oreMulLeft q i N (coinvSkewDeriv q i a) := by
  refine LinearMap.ext fun v ↦ funext fun r ↦ Subtype.ext ?_
  change (oreZ q i N (oreMulLeft q i N a v) r).val =
    ((coinvColTwist q i i a) * oreZ q i N v r + coinvSkewDeriv q i a * v r).val
  simp only [oreZ_apply, oreMulLeft_apply, Subalgebra.coe_add, Subalgebra.coe_mul]
  change nicholsSkewDeriv (valMatrix q) i (a.val * (v r).val) +
      (if h : 0 < (r : ℕ) then coinvColTwist q i i (a * v ⟨(r : ℕ) - 1, by omega⟩) else 0).val =
    nicholsColTwist (valMatrix q) i a.val *
      (nicholsSkewDeriv (valMatrix q) i (v r).val +
        (if h : 0 < (r : ℕ) then coinvColTwist q i i (v ⟨(r : ℕ) - 1, by omega⟩) else 0).val) +
    nicholsSkewDeriv (valMatrix q) i a.val * (v r).val
  rw [nicholsSkewDeriv_mul, mul_add]
  split_ifs with h
  · change nicholsSkewDeriv (valMatrix q) i a.val * (v r).val +
        nicholsColTwist (valMatrix q) i a.val * nicholsSkewDeriv (valMatrix q) i (v r).val +
        nicholsColTwist (valMatrix q) i (a.val * (v ⟨(r : ℕ) - 1, by omega⟩).val) = _
    rw [map_mul]; abel
  · simp only [Subalgebra.coe_zero, mul_zero, add_zero]; abel

theorem oreDelta_mul_oreShift (q : Matrix I I Kˣ) (i : I) (N : ℕ) :
    oreDelta q i N * oreShift q i N =
      (q i i : K) • (oreShift q i N * oreDelta q i N) := by
  refine LinearMap.ext fun v ↦ funext fun r ↦ Subtype.ext ?_
  change (coinvSkewDeriv q i (oreShift q i N v r)).val =
    (q i i : K) • (oreShift q i N (oreDelta q i N v) r).val
  dsimp only [oreShift, oreDelta, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with h
  · change nicholsSkewDeriv (valMatrix q) i
      (nicholsColTwist (valMatrix q) i (v ⟨(r : ℕ) - 1, by omega⟩).val) =
      (q i i : K) • nicholsColTwist (valMatrix q) i
        (nicholsSkewDeriv (valMatrix q) i (v ⟨(r : ℕ) - 1, by omega⟩).val)
    exact nicholsSkewDeriv_colTwist (valMatrix q) i i _
  · simp

theorem oreDelta_pow_eq_zero (q : Matrix I I Kˣ) (i : I) {N : ℕ}
    (hN : quantumTruncOrder (q i i : K) = (N : ℕ∞)) :
    oreDelta q i N ^ N = 0 := by
  have hpow : ∀ n v r, ((oreDelta q i N ^ n) v r).val =
      (nicholsSkewDeriv (valMatrix q) i)^[n] (v r).val := by
    intro n
    induction n with
    | zero => intro v r; rfl
    | succ n ih =>
      intro v r
      rw [pow_succ', Function.iterate_succ_apply']
      exact congrArg (nicholsSkewDeriv (valMatrix q) i) (ih v r)
  refine LinearMap.ext fun v ↦ funext fun r ↦ Subtype.ext ?_
  rw [hpow, iterate_nicholsSkewDeriv_eq_zero_of_quantumTruncOrder (valMatrix q) i hN]
  rfl

theorem oreShift_pow_eq_zero (q : Matrix I I Kˣ) (i : I) (N : ℕ) :
    oreShift q i N ^ N = 0 := by
  have hpow : ∀ (k : ℕ) (v : Fin N → coinvSubalg q i) (r : Fin N),
      (r : ℕ) < k → (oreShift q i N ^ k) v r = 0 := by
    intro k
    induction k with
    | zero => intro v r hr; omega
    | succ k ih =>
      intro v r hr
      rw [pow_succ']
      change (if h : 0 < (r : ℕ) then
        coinvColTwist q i i ((oreShift q i N ^ k) v ⟨(r : ℕ) - 1, by omega⟩) else 0) = 0
      split_ifs with h
      · have hlt : (⟨(r : ℕ) - 1, by omega⟩ : Fin N).val < k := by dsimp; omega
        rw [ih v ⟨(r : ℕ) - 1, by omega⟩ hlt, map_zero]
      · rfl
  refine LinearMap.ext fun v ↦ funext fun r ↦ hpow N v r r.isLt

/-- Nilpotency `L_z ^ N = 0` at the quantum truncation order `N`. -/
theorem oreZ_pow_eq_zero (q : Matrix I I Kˣ) (i : I) {N : ℕ}
    (hN : quantumTruncOrder (q i i : K) = (N : ℕ∞)) :
    oreZ q i N ^ N = 0 := by
  rw [oreZ, add_pow_of_qComm (oreDelta_mul_oreShift q i N) N]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  by_cases hk0 : k = 0
  · subst hk0; simp [oreDelta_pow_eq_zero q i hN]
  · by_cases hkeq : k = N
    · subst hkeq; simp [oreShift_pow_eq_zero q i k]
    · rw [r3_qBinom_eq_zero_trunc hN (by omega) (by omega), zero_smul]

/-- The truncated Ore extension `E = A[z; T_i, ∂_i]/(z^N)` realized as a `K`-subalgebra of
`Module.End K (Fin N → coinvSubalg q i)`. -/
noncomputable def oreAlgebra (q : Matrix I I Kˣ) (i : I) (N : ℕ) :
    Subalgebra K (Module.End K (Fin N → coinvSubalg q i)) :=
  Algebra.adjoin K (Set.range (oreMulLeft q i N) ∪ {oreZ q i N})

theorem oreMulLeft_mem_oreAlgebra (q : Matrix I I Kˣ) (i : I) (N : ℕ) (a : coinvSubalg q i) :
    oreMulLeft q i N a ∈ oreAlgebra q i N :=
  Algebra.subset_adjoin (Or.inl ⟨a, rfl⟩)

theorem oreZ_mem_oreAlgebra (q : Matrix I I Kˣ) (i : I) (N : ℕ) :
    oreZ q i N ∈ oreAlgebra q i N :=
  Algebra.subset_adjoin (Or.inr rfl)

theorem oreAlgebra_le_iff (q : Matrix I I Kˣ) (i : I) (N : ℕ)
    {R : Subalgebra K (Module.End K (Fin N → coinvSubalg q i))} :
    oreAlgebra q i N ≤ R ↔
      (∀ a : coinvSubalg q i, oreMulLeft q i N a ∈ R) ∧ oreZ q i N ∈ R := by
  rw [oreAlgebra, Algebra.adjoin_le_iff]
  constructor
  · intro h
    exact ⟨fun a ↦ h (Or.inl ⟨a, rfl⟩), h (Or.inr rfl)⟩
  · rintro ⟨hL, hZ⟩ _ (⟨a, rfl⟩ | rfl)
    · exact hL a
    · exact hZ

/-- Basis vector `e_r ∈ (Fin N → coinvSubalg q i)` with `1` at slot `r` and `0` elsewhere. -/
noncomputable def oreBasisVec (q : Matrix I I Kˣ) (i : I) (N : ℕ) (r : Fin N) :
    Fin N → coinvSubalg q i :=
  fun s ↦ if s = r then 1 else 0

@[simp] theorem oreBasisVec_apply_self (q : Matrix I I Kˣ) (i : I) (N : ℕ) (r : Fin N) :
    oreBasisVec q i N r r = 1 := by simp [oreBasisVec]

@[simp] theorem oreBasisVec_apply_of_ne (q : Matrix I I Kˣ) (i : I) (N : ℕ) {r s : Fin N}
    (h : s ≠ r) : oreBasisVec q i N r s = 0 := by simp [oreBasisVec, h]

theorem oreZ_pow_apply_e0 (q : Matrix I I Kˣ) (i : I) {N : ℕ} (hN : 0 < N) (r : Fin N) :
    (oreZ q i N ^ (r : ℕ)) (oreBasisVec q i N ⟨0, hN⟩) = oreBasisVec q i N r := by
  obtain ⟨m, hm⟩ := r
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show (⟨m + 1, hm⟩ : Fin N).val = m + 1 from rfl, pow_succ']
    change oreZ q i N ((oreZ q i N ^ m) (oreBasisVec q i N ⟨0, hN⟩)) = _
    rw [ih (by omega)]
    funext s
    rw [oreZ_apply]
    have hD : coinvSkewDeriv q i (oreBasisVec q i N ⟨m, by omega⟩ s) = 0 := by
      dsimp only [oreBasisVec]
      split_ifs
      · apply Subtype.ext
        change nicholsSkewDeriv (valMatrix q) i (algebraMap K _ 1) = 0
        exact nicholsSkewDeriv_algebraMap (valMatrix q) i 1
      · exact map_zero _
    rw [hD, zero_add]
    dsimp only [oreBasisVec]
    by_cases hs : s = ⟨m + 1, hm⟩
    · subst hs
      have hpos : 0 < (⟨m + 1, hm⟩ : Fin N).val := Nat.succ_pos m
      have hpred : (⟨(⟨m + 1, hm⟩ : Fin N).val - 1, by omega⟩ : Fin N) = ⟨m, by omega⟩ :=
        Fin.ext (by simp)
      simp only [hpos, ↓reduceDIte, hpred, ↓reduceIte, map_one]
    · simp only [hs, ↓reduceIte]
      by_cases hpos : 0 < (s : ℕ)
      · have hne : (⟨(s : ℕ) - 1, by omega⟩ : Fin N) ≠ ⟨m, by omega⟩ := by
          intro h; apply hs; apply Fin.ext
          have hv := congrArg Fin.val h; dsimp only at hv ⊢; omega
        simp only [hpos, ↓reduceDIte, hne, ↓reduceIte, map_zero]
      · simp only [hpos, ↓reduceDIte]

/-- Evaluation of an element of `oreAlgebra q i N` at the unit basis vector `e_0`. -/
noncomputable def oreEvalZero (q : Matrix I I Kˣ) (i : I) {N : ℕ} (hN : 0 < N) :
    oreAlgebra q i N →ₗ[K] (Fin N → coinvSubalg q i) where
  toFun f := f.val (oreBasisVec q i N ⟨0, hN⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Expansion map `(Fin N → coinvSubalg q i) →ₗ[K] oreAlgebra q i N` sending
`v ↦ ∑ r, L_{v r} * L_z ^ r`. -/
noncomputable def finCoinvToOre (q : Matrix I I Kˣ) (i : I) (N : ℕ) :
    (Fin N → coinvSubalg q i) →ₗ[K] oreAlgebra q i N where
  toFun v := ∑ r : Fin N,
    ⟨oreMulLeft q i N (v r), oreMulLeft_mem_oreAlgebra q i N (v r)⟩ *
      ⟨oreZ q i N, oreZ_mem_oreAlgebra q i N⟩ ^ (r : ℕ)
  map_add' u v := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    apply Subtype.ext
    simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Pi.add_apply, ← add_mul]
    congr 1
    exact oreMulLeft_add q i N (u r) (v r)
  map_smul' c v := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    apply Subtype.ext
    simp only [SetLike.val_smul, Subalgebra.coe_mul, Pi.smul_apply, ← Algebra.smul_mul_assoc]
    congr 1
    exact oreMulLeft_smul q i N c (v r)

theorem coe_finCoinvToOre (q : Matrix I I Kˣ) (i : I) (N : ℕ)
    (v : Fin N → coinvSubalg q i) :
    (finCoinvToOre q i N v).val =
      ∑ r : Fin N, oreMulLeft q i N (v r) * oreZ q i N ^ (r : ℕ) := by
  change (oreAlgebra q i N).val (∑ r : Fin N,
    (⟨oreMulLeft q i N (v r), oreMulLeft_mem_oreAlgebra q i N (v r)⟩ : oreAlgebra q i N) *
      ⟨oreZ q i N, oreZ_mem_oreAlgebra q i N⟩ ^ (r : ℕ)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_mul, map_pow]
  rfl

theorem oreEvalZero_finCoinvToOre (q : Matrix I I Kˣ) (i : I) {N : ℕ} (hN : 0 < N)
    (v : Fin N → coinvSubalg q i) :
    oreEvalZero q i hN (finCoinvToOre q i N v) = v := by
  funext s
  change ((finCoinvToOre q i N v).val (oreBasisVec q i N ⟨0, hN⟩)) s = v s
  rw [coe_finCoinvToOre, LinearMap.coe_sum, Finset.sum_apply, Finset.sum_apply,
    Finset.sum_eq_single s]
  · change oreMulLeft q i N (v s) ((oreZ q i N ^ (s : ℕ)) (oreBasisVec q i N ⟨0, hN⟩)) s = v s
    rw [oreZ_pow_apply_e0 q i hN s, oreMulLeft_apply]
    simp [oreBasisVec]
  · intro r _ hrs
    change oreMulLeft q i N (v r) ((oreZ q i N ^ (r : ℕ)) (oreBasisVec q i N ⟨0, hN⟩)) s = 0
    rw [oreZ_pow_apply_e0 q i hN r, oreMulLeft_apply]
    simp [oreBasisVec, Ne.symm hrs]
  · intro hnot; exact absurd (Finset.mem_univ s) hnot

theorem finCoinvToOre_surjective (q : Matrix I I Kˣ) (i : I) {N : ℕ}
    (hN : quantumTruncOrder (q i i : K) = (N : ℕ∞)) :
    Function.Surjective (finCoinvToOre q i N) := by
  have hNpos : 0 < N := by have := two_le_of_quantumTruncOrder_eq_coe hN; omega
  let M : Submodule K (Module.End K (Fin N → coinvSubalg q i)) :=
    Submodule.span K { f | ∃ a : coinvSubalg q i, ∃ r < N,
      f = oreMulLeft q i N a * oreZ q i N ^ r }
  have h1M : (1 : Module.End K (Fin N → coinvSubalg q i)) ∈ M :=
    Submodule.subset_span ⟨1, 0, hNpos, by rw [pow_zero, mul_one, oreMulLeft_one]⟩
  have hmul_L : ∀ (b : coinvSubalg q i) {f}, f ∈ M → oreMulLeft q i N b * f ∈ M := by
    intro b f hf
    refine Submodule.span_induction (p := fun f _ ↦ oreMulLeft q i N b * f ∈ M)
      ?_ (by rw [mul_zero]; exact M.zero_mem)
      (fun _ _ _ _ ih1 ih2 ↦ by rw [mul_add]; exact M.add_mem ih1 ih2)
      (fun c _ _ ih ↦ by rw [Algebra.mul_smul_comm]; exact M.smul_mem c ih) hf
    rintro _ ⟨a, r, hr, rfl⟩
    rw [← mul_assoc, ← oreMulLeft_mul]
    exact Submodule.subset_span ⟨b * a, r, hr, rfl⟩
  have hmul_Z : ∀ {f}, f ∈ M → oreZ q i N * f ∈ M := by
    intro f hf
    refine Submodule.span_induction (p := fun f _ ↦ oreZ q i N * f ∈ M)
      ?_ (by rw [mul_zero]; exact M.zero_mem)
      (fun _ _ _ _ ih1 ih2 ↦ by rw [mul_add]; exact M.add_mem ih1 ih2)
      (fun c _ _ ih ↦ by rw [Algebra.mul_smul_comm]; exact M.smul_mem c ih) hf
    rintro _ ⟨a, r, hr, rfl⟩
    rw [← mul_assoc, oreZ_mul_oreMulLeft, add_mul, mul_assoc, ← pow_succ']
    refine M.add_mem ?_ (Submodule.subset_span ⟨coinvSkewDeriv q i a, r, hr, rfl⟩)
    by_cases hr1 : r + 1 < N
    · exact Submodule.subset_span ⟨coinvColTwist q i i a, r + 1, hr1, rfl⟩
    · have hreq : r + 1 = N := by omega
      rw [hreq, oreZ_pow_eq_zero q i hN, mul_zero]; exact M.zero_mem
  have hmul_E : ∀ g ∈ oreAlgebra q i N, ∀ {f}, f ∈ M → g * f ∈ M := by
    intro g hg
    refine Algebra.adjoin_induction (p := fun g _ ↦ ∀ {f}, f ∈ M → g * f ∈ M) ?_
      (fun c f hf ↦ by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.smul_mul_assoc, one_mul]
        exact M.smul_mem c hf)
      (fun _ _ _ _ ih1 ih2 f hf ↦ by rw [add_mul]; exact M.add_mem (ih1 hf) (ih2 hf))
      (fun _ _ _ _ ih1 ih2 f hf ↦ by rw [mul_assoc]; exact ih1 (ih2 hf)) hg
    rintro _ (⟨a, rfl⟩ | rfl)
    · exact fun hf ↦ hmul_L a hf
    · exact fun hf ↦ hmul_Z hf
  have hM_range : ∀ f ∈ M, ∃ v : Fin N → coinvSubalg q i, (finCoinvToOre q i N v).val = f := by
    intro f hf
    refine Submodule.span_induction
      (p := fun f _ ↦ ∃ v : Fin N → coinvSubalg q i, (finCoinvToOre q i N v).val = f)
      ?_ ⟨0, by simp⟩
      (fun _ _ _ _ ⟨v1, hv1⟩ ⟨v2, hv2⟩ ↦
        ⟨v1 + v2, by rw [map_add, Subalgebra.coe_add, hv1, hv2]⟩)
      (fun c _ _ ⟨v, hv⟩ ↦ ⟨c • v, by rw [map_smul, SetLike.val_smul, hv]⟩) hf
    rintro _ ⟨a, r, hr, rfl⟩
    refine ⟨fun s ↦ if s = ⟨r, hr⟩ then a else 0, ?_⟩
    rw [coe_finCoinvToOre, Finset.sum_eq_single ⟨r, hr⟩]
    · simp
    · intro s _ hs
      simp only [hs, ↓reduceIte, oreMulLeft_zero, zero_mul]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  intro f
  rcases hM_range f.val (by simpa using hmul_E f.val f.property h1M) with ⟨v, hv⟩
  exact ⟨v, Subtype.ext hv⟩

/-- Linear equivalence `oreAlgebra q i N ≃ₗ[K] (Fin N → coinvSubalg q i)` given by evaluation at
the unit basis vector `e_0`. -/
noncomputable def oreEquivFinCoinv (q : Matrix I I Kˣ) (i : I) {N : ℕ}
    (hN : quantumTruncOrder (q i i : K) = (N : ℕ∞)) :
    oreAlgebra q i N ≃ₗ[K] (Fin N → coinvSubalg q i) :=
  (LinearEquiv.ofBijective (finCoinvToOre q i N)
    ⟨Function.HasLeftInverse.injective ⟨oreEvalZero q i
        (by have := two_le_of_quantumTruncOrder_eq_coe hN; omega),
      oreEvalZero_finCoinvToOre q i
        (by have := two_le_of_quantumTruncOrder_eq_coe hN; omega)⟩,
      finCoinvToOre_surjective q i hN⟩).symm

theorem oreEquivFinCoinv_apply (q : Matrix I I Kˣ) (i : I) {N : ℕ}
    (hN : quantumTruncOrder (q i i : K) = (N : ℕ∞)) (f : oreAlgebra q i N) :
    oreEquivFinCoinv q i hN f =
      f.val (oreBasisVec q i N ⟨0, by have := two_le_of_quantumTruncOrder_eq_coe hN; omega⟩) := by
  have hNpos : 0 < N := by have := two_le_of_quantumTruncOrder_eq_coe hN; omega
  obtain ⟨v, rfl⟩ := finCoinvToOre_surjective q i hN f
  have h1 : oreEquivFinCoinv q i hN (finCoinvToOre q i N v) = v :=
    LinearEquiv.symm_apply_apply _ v
  rw [h1]
  exact (oreEvalZero_finCoinvToOre q i hNpos v).symm

theorem oreEquivFinCoinv_symm_apply (q : Matrix I I Kˣ) (i : I) {N : ℕ}
    (hN : quantumTruncOrder (q i i : K) = (N : ℕ∞)) (v : Fin N → coinvSubalg q i) :
    ((oreEquivFinCoinv q i hN).symm v).val =
      ∑ r : Fin N, oreMulLeft q i N (v r) * oreZ q i N ^ (r : ℕ) :=
  coe_finCoinvToOre q i N v

/-- `oreAlgebra q i N` is linearly equivalent to `NicholsAlgebra (valMatrix q)`. -/
noncomputable def oreEquivNichols (q : Matrix I I Kˣ) (i : I) {N : ℕ}
    (hN : quantumTruncOrder (q i i : K) = (N : ℕ∞)) :
    oreAlgebra q i N ≃ₗ[K] NicholsAlgebra (valMatrix q) :=
  (oreEquivFinCoinv q i hN).trans (nicholsEquivFinCoinv q i hN).symm

end TruncatedOreAlgebra

end NicholsAlgebra
