module

public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.ReflectionOre

/-!
# Reflected Braiding Operators on the Truncated Ore Extension

This file constructs the generator surjection, counit, and diagonal conjugation twists on the
truncated Ore extension `oreAlgebra q i N` associated with the reflected braiding matrix
`reflMatrix q i = reflectBraiding i (braidedCartanInt (valMatrix q) i) q`:

1. **Generator surjection & counit**: `orePsi : FreeAlgebra K I →ₐ[K] oreAlgebra q i N`,
   `orePsi_surjective`, and the multiplicative counit `oreCounit : oreAlgebra q i N →ₐ[K] K`
   with `oreCounit_orePsi`.
2. **Diagonal conjugation twists**: `coinvTwistOp`, `oreDiagTwist`, and `oreConj` on
   `Module.End K (Fin N → coinvSubalg q i)`, intertwining `orePsiEnd` with
   `rowTwist (valMatrix (reflMatrix q i)) k` (`oreConj_orePsiEnd`).
-/

@[expose] public section

namespace NicholsAlgebra

open QAnalogue
open scoped TensorProduct

section OreGeneratorsAndCounit

variable {I K : Type*} [Field K]

/-- The reflected unit braiding matrix `R_i(q)` along the braided Cartan row `braidedCartanInt`. -/
noncomputable abbrev reflMatrix (q : Matrix I I Kˣ) (i : I) : Matrix I I Kˣ :=
  reflectBraiding i (braidedCartanInt (valMatrix q) i) q

theorem reflMatrix_self_self (q : Matrix I I Kˣ) (i : I) :
    reflMatrix q i i i = q i i :=
  reflectBraiding_self_self (braidedCartanInt_self (valMatrix q) i) q

theorem reflMatrix_self_left_of_ne (q : Matrix I I Kˣ) {i k : I} (hik : i ≠ k) :
    reflMatrix q i i k = (q i i ^ rootStringLen (valMatrix q) i k * q i k)⁻¹ := by
  rw [reflMatrix, reflectBraiding_self_left (braidedCartanInt_self (valMatrix q) i),
    braidedCartanInt_of_ne (valMatrix q) hik, zpow_neg, zpow_natCast, mul_inv]

theorem reflMatrix_self_right_of_ne (q : Matrix I I Kˣ) {i k : I} (hik : i ≠ k) :
    reflMatrix q i k i = (q i i ^ rootStringLen (valMatrix q) i k * q k i)⁻¹ := by
  rw [reflMatrix, reflectBraiding_self_right (braidedCartanInt_self (valMatrix q) i),
    braidedCartanInt_of_ne (valMatrix q) hik, zpow_neg, zpow_natCast, mul_inv]

theorem reflMatrix_of_ne_ne (q : Matrix I I Kˣ) {i k j : I} (hik : i ≠ k) (hij : i ≠ j) :
    reflMatrix q i k j =
      (q i i ^ rootStringLen (valMatrix q) i j * q i j) ^ rootStringLen (valMatrix q) i k *
        (q k i ^ rootStringLen (valMatrix q) i j * q k j) := by
  rw [reflMatrix, reflectBraiding_apply, braidedCartanInt_of_ne (valMatrix q) hik,
    braidedCartanInt_of_ne (valMatrix q) hij]
  simp only [neg_mul_neg, neg_neg, ← Nat.cast_mul, zpow_natCast, mul_pow, ← pow_mul]
  rw [mul_comm (rootStringLen (valMatrix q) i j) (rootStringLen (valMatrix q) i k)]
  simp only [mul_assoc, mul_left_comm, mul_comm]

/-- Canonical algebra homomorphism `FreeAlgebra K I →ₐ[K] oreAlgebra q i N` sending `i ↦ L_z`
and `j ≠ i ↦ L_{y_{j, m_{ij}}}`. -/
noncomputable def orePsi (q : Matrix I I Kˣ) (i : I) (N : ℕ) :
    FreeAlgebra K I →ₐ[K] oreAlgebra q i N := by
  classical
  exact FreeAlgebra.lift K fun a ↦
    if h : a = i then
      ⟨oreZ q i N, oreZ_mem_oreAlgebra q i N⟩
    else
      ⟨oreMulLeft q i N
          ⟨nicholsRootVector (valMatrix q) i a (rootStringLen (valMatrix q) i a),
            nicholsRootVector_mem_coinvSubalg q (Ne.symm h) _⟩,
        oreMulLeft_mem_oreAlgebra q i N _⟩

/-- Underlying endomorphism-valued homomorphism `(oreAlgebra q i N).val ∘ orePsi`. -/
noncomputable def orePsiEnd (q : Matrix I I Kˣ) (i : I) (N : ℕ) :
    FreeAlgebra K I →ₐ[K] Module.End K (Fin N → coinvSubalg q i) :=
  (oreAlgebra q i N).val.comp (orePsi q i N)

theorem orePsiEnd_ι_self (q : Matrix I I Kˣ) (i : I) (N : ℕ) :
    orePsiEnd q i N (FreeAlgebra.ι K i) = oreZ q i N := by
  classical
  simp [orePsiEnd, orePsi]

theorem orePsiEnd_ι_of_ne (q : Matrix I I Kˣ) {i a : I} (hai : a ≠ i) (N : ℕ) :
    orePsiEnd q i N (FreeAlgebra.ι K a) =
      oreMulLeft q i N
        ⟨nicholsRootVector (valMatrix q) i a (rootStringLen (valMatrix q) i a),
          nicholsRootVector_mem_coinvSubalg q (Ne.symm hai) _⟩ := by
  classical
  simp [orePsiEnd, orePsi, hai]

theorem orePsi_surjective (q : Matrix I I Kˣ) (i : I) {N : ℕ}
    (hN : quantumTruncOrder (q i i : K) = (N : ℕ∞))
    (hadm : ∀ j : I, IsAdmissibleAt (valMatrix q) i j) :
    Function.Surjective (orePsi q i N) := by
  classical
  let R : Subalgebra K (Module.End K (Fin N → coinvSubalg q i)) := (orePsiEnd q i N).range
  have hZ : oreZ q i N ∈ R := ⟨FreeAlgebra.ι K i, orePsiEnd_ι_self q i N⟩
  have hroot : ∀ (j : I) (hij : i ≠ j) (m : ℕ) (hm : m ≤ rootStringLen (valMatrix q) i j),
      oreMulLeft q i N ⟨nicholsRootVector (valMatrix q) i j m,
        nicholsRootVector_mem_coinvSubalg q hij m⟩ ∈ R := by
    intro j hij m hm
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm
    induction d generalizing m with
    | zero =>
      have hmeq : m = rootStringLen (valMatrix q) i j := by omega
      subst hmeq
      exact ⟨FreeAlgebra.ι K j, orePsiEnd_ι_of_ne q hij.symm N⟩
    | succ d ih =>
      have hm1 : m + 1 ≤ rootStringLen (valMatrix q) i j := by omega
      have hprev := ih (m + 1) hm1 (by omega)
      let y1 : coinvSubalg q i :=
        ⟨nicholsRootVector (valMatrix q) i j (m + 1),
          nicholsRootVector_mem_coinvSubalg q hij (m + 1)⟩
      let y0 : coinvSubalg q i :=
        ⟨nicholsRootVector (valMatrix q) i j m,
          nicholsRootVector_mem_coinvSubalg q hij m⟩
      have hrel := oreZ_mul_oreMulLeft q i N y1
      have hcol : coinvColTwist q i i y1 =
          (valMatrix q i i ^ (m + 1) * valMatrix q j i) • y1 :=
        Subtype.ext (nicholsColTwist_nicholsRootVector (valMatrix q) i i j (m + 1))
      have hder : coinvSkewDeriv q i y1 = serreFactor (valMatrix q) i j m • y0 :=
        Subtype.ext (nicholsSkewDeriv_nicholsRootVector_self_succ (valMatrix q) hij m)
      rw [hcol, hder, oreMulLeft_smul, oreMulLeft_smul, Algebra.smul_mul_assoc] at hrel
      have hsf_ne : serreFactor (valMatrix q) i j m ≠ 0 :=
        serreFactor_ne_zero_of_lt_rootStringLen (by omega)
      have hcomb : oreZ q i N * oreMulLeft q i N y1 -
          (valMatrix q i i ^ (m + 1) * valMatrix q j i) • (oreMulLeft q i N y1 * oreZ q i N) =
          serreFactor (valMatrix q) i j m • oreMulLeft q i N y0 := by
        rw [hrel]; abel
      have hmem_comb : serreFactor (valMatrix q) i j m • oreMulLeft q i N y0 ∈ R := by
        rw [← hcomb]
        exact R.sub_mem (R.mul_mem hZ hprev) (R.smul_mem (R.mul_mem hprev hZ) _)
      have hsmul := R.smul_mem hmem_comb (serreFactor (valMatrix q) i j m)⁻¹
      rw [smul_smul, inv_mul_cancel₀ hsf_ne, one_smul] at hsmul
      exact hsmul
  have hL : ∀ a : coinvSubalg q i, oreMulLeft q i N a ∈ R := by
    intro ⟨a, ha⟩
    have ha' := ha
    rw [coinvSubalg_eq_adjoin_rootVectors q i hN hadm] at ha'
    refine Algebra.adjoin_induction
      (p := fun x hx ↦ oreMulLeft q i N ⟨x, (coinvSubalg_eq_adjoin_rootVectors q i hN hadm).symm ▸
        hx⟩ ∈ R) ?_ ?_ ?_ ?_ ha'
    · rintro _ ⟨j, hij, m, hm, rfl⟩
      exact hroot j hij m hm
    · intro c
      have h1 : oreMulLeft q i N ⟨algebraMap K _ c, (coinvSubalg q i).algebraMap_mem c⟩ =
          algebraMap K _ c := (oreMulLeftHom q i N).commutes c
      rw [h1]; exact R.algebraMap_mem c
    · intro x y hx hy ihx ihy
      let hx' : x ∈ coinvSubalg q i := (coinvSubalg_eq_adjoin_rootVectors q i hN hadm).symm ▸ hx
      let hy' : y ∈ coinvSubalg q i := (coinvSubalg_eq_adjoin_rootVectors q i hN hadm).symm ▸ hy
      have hadd : oreMulLeft q i N ⟨x + y, (coinvSubalg q i).add_mem hx' hy'⟩ =
          oreMulLeft q i N ⟨x, hx'⟩ + oreMulLeft q i N ⟨y, hy'⟩ :=
        oreMulLeft_add q i N ⟨x, hx'⟩ ⟨y, hy'⟩
      rw [hadd]; exact R.add_mem ihx ihy
    · intro x y hx hy ihx ihy
      let hx' : x ∈ coinvSubalg q i := (coinvSubalg_eq_adjoin_rootVectors q i hN hadm).symm ▸ hx
      let hy' : y ∈ coinvSubalg q i := (coinvSubalg_eq_adjoin_rootVectors q i hN hadm).symm ▸ hy
      have hmul : oreMulLeft q i N ⟨x * y, (coinvSubalg q i).mul_mem hx' hy'⟩ =
          oreMulLeft q i N ⟨x, hx'⟩ * oreMulLeft q i N ⟨y, hy'⟩ :=
        oreMulLeft_mul q i N ⟨x, hx'⟩ ⟨y, hy'⟩
      rw [hmul]; exact R.mul_mem ihx ihy
  have hle : oreAlgebra q i N ≤ R := (oreAlgebra_le_iff q i N).mpr ⟨hL, hZ⟩
  intro f
  rcases hle f.property with ⟨u, hu⟩
  exact ⟨u, Subtype.ext hu⟩

/-- Multiplicative counit `oreAlgebra q i N →ₐ[K] K` given by `f ↦ counit (f e_0 0)`. -/
noncomputable def oreCounit (q : Matrix I I Kˣ) (i : I) {N : ℕ}
    (hN : quantumTruncOrder (q i i : K) = (N : ℕ∞)) :
    oreAlgebra q i N →ₐ[K] K := by
  have hNpos : 0 < N := by have := two_le_of_quantumTruncOrder_eq_coe hN; omega
  have hmult : ∀ f ∈ oreAlgebra q i N, ∀ v : Fin N → coinvSubalg q i,
      counit (valMatrix q) (f v ⟨0, hNpos⟩).val =
        counit (valMatrix q) (f (oreBasisVec q i N ⟨0, hNpos⟩) ⟨0, hNpos⟩).val *
          counit (valMatrix q) (v ⟨0, hNpos⟩).val := by
    intro f hf
    refine Algebra.adjoin_induction
      (p := fun f _ ↦ ∀ v : Fin N → coinvSubalg q i,
        counit (valMatrix q) (f v ⟨0, hNpos⟩).val =
          counit (valMatrix q) (f (oreBasisVec q i N ⟨0, hNpos⟩) ⟨0, hNpos⟩).val *
            counit (valMatrix q) (v ⟨0, hNpos⟩).val) ?_ ?_ ?_ ?_ hf
    · rintro _ (⟨a, rfl⟩ | rfl) v
      · simp only [oreMulLeft_apply, Subalgebra.coe_mul, oreBasisVec_apply_self, mul_one, map_mul]
      · have hzero : ∀ w : Fin N → coinvSubalg q i,
            counit (valMatrix q) (oreZ q i N w ⟨0, hNpos⟩).val = 0 := fun w ↦ by
          change counit (valMatrix q) (nicholsSkewDeriv (valMatrix q) i (w ⟨0, hNpos⟩).val + 0) = 0
          rw [add_zero, counit_nicholsSkewDeriv_eq_rightSkewDeriv,
              (w ⟨0, hNpos⟩).property, map_zero]
        rw [hzero v, hzero, zero_mul]
    · intro c v
      change counit (valMatrix q) (c • (v ⟨0, hNpos⟩).val) =
        counit (valMatrix q) (c • (1 : NicholsAlgebra (valMatrix q))) *
          counit (valMatrix q) (v ⟨0, hNpos⟩).val
      rw [map_smul, map_smul, map_one, smul_eq_mul, smul_eq_mul, mul_one]
    · intro f g _ _ ihf ihg v
      simp only [LinearMap.add_apply, Pi.add_apply, Subalgebra.coe_add, map_add, ihf v, ihg v,
        add_mul]
    · intro f g _ _ ihf ihg v
      have h1 : counit (valMatrix q) ((f * g) v ⟨0, hNpos⟩).val =
          counit (valMatrix q) (f (g v) ⟨0, hNpos⟩).val := rfl
      have h2 : counit (valMatrix q) ((f * g) (oreBasisVec q i N ⟨0, hNpos⟩) ⟨0, hNpos⟩).val =
          counit (valMatrix q) (f (g (oreBasisVec q i N ⟨0, hNpos⟩)) ⟨0, hNpos⟩).val := rfl
      rw [h1, h2, ihf (g v), ihg v, ihf (g (oreBasisVec q i N ⟨0, hNpos⟩)), mul_assoc]
  exact
    { toFun := fun f ↦ counit (valMatrix q) (f.val (oreBasisVec q i N ⟨0, hNpos⟩) ⟨0, hNpos⟩).val
      map_one' := by simp
      map_mul' := fun f g ↦ by
        have hm := hmult f.val f.property (g.val (oreBasisVec q i N ⟨0, hNpos⟩))
        exact hm
      map_zero' := by simp
      map_add' := fun f g ↦ by simp [map_add]
      commutes' := fun c ↦ by
        change counit (valMatrix q)
          (((algebraMap K (Module.End K (Fin N → coinvSubalg q i)) c)
            (oreBasisVec q i N ⟨0, hNpos⟩)) ⟨0, hNpos⟩).val = c
        simp [Algebra.algebraMap_eq_smul_one] }

theorem oreCounit_orePsi (q : Matrix I I Kˣ) (i : I) {N : ℕ}
    (hN : quantumTruncOrder (q i i : K) = (N : ℕ∞)) (u : FreeAlgebra K I) :
    oreCounit q i hN (orePsi q i N u) = FreeAlgebra.algebraMapInv u := by
  have hNpos : 0 < N := by have := two_le_of_quantumTruncOrder_eq_coe hN; omega
  induction u using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes, FreeAlgebra.algebraMap_leftInverse]
    rfl
  | grade1 a =>
    have hinv0 : FreeAlgebra.algebraMapInv (FreeAlgebra.ι K a) = 0 := by
      simp [FreeAlgebra.algebraMapInv]
    rw [hinv0]
    by_cases hai : a = i
    · subst hai
      change counit (valMatrix q)
        ((orePsiEnd q a N (FreeAlgebra.ι K a) (oreBasisVec q a N ⟨0, hNpos⟩)) ⟨0, hNpos⟩).val = 0
      rw [orePsiEnd_ι_self]
      change counit (valMatrix q)
        (nicholsSkewDeriv (valMatrix q) a (oreBasisVec q a N ⟨0, hNpos⟩ ⟨0, hNpos⟩).val + 0) = 0
      rw [add_zero, counit_nicholsSkewDeriv_eq_rightSkewDeriv,
        (oreBasisVec q a N ⟨0, hNpos⟩ ⟨0, hNpos⟩).property, map_zero]
    · change counit (valMatrix q)
        ((orePsiEnd q i N (FreeAlgebra.ι K a) (oreBasisVec q i N ⟨0, hNpos⟩)) ⟨0, hNpos⟩).val = 0
      rw [orePsiEnd_ι_of_ne q hai N]
      simp only [oreMulLeft_apply, oreBasisVec_apply_self, mul_one]
      have hmem := nicholsRootVector_mem_nicholsMultiDegSubmodule (valMatrix q) i a
        (rootStringLen (valMatrix q) i a)
      have hd_ne :
          rootStringLen (valMatrix q) i a • Finsupp.single i 1 + Finsupp.single a 1 ≠ 0 := by
        intro h0
        have ha := congrArg (fun f : I →₀ ℕ ↦ f a) h0
        simp only [add_apply, smul_apply, smul_eq_mul, Finsupp.single_eq_same,
          zero_apply] at ha
        omega
      rw [← (mem_nicholsMultiDegSubmodule_iff (valMatrix q)).mp hmem]
      exact counit_nicholsMultiDegProj_of_ne_zero (valMatrix q) hd_ne _
  | mul u v ihu ihv => rw [map_mul, map_mul, map_mul, ihu, ihv]
  | add u v ihu ihv => rw [map_add, map_add, map_add, ihu, ihv]

end OreGeneratorsAndCounit

section OreTwists

variable {I K : Type*} [Field K]

/-- `n`-fold composition of a `K`-algebra endomorphism. -/
noncomputable def iterAlgHom {A : Type*} [Ring A] [Algebra K A]
    (f : A →ₐ[K] A) : ℕ → A →ₐ[K] A
  | 0 => AlgHom.id K A
  | n + 1 => f.comp (iterAlgHom f n)

theorem iterAlgHom_apply {A : Type*} [Ring A] [Algebra K A]
    (f : A →ₐ[K] A) (n : ℕ) (x : A) :
    iterAlgHom f n x = f^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterAlgHom, AlgHom.comp_apply, ih, Function.iterate_succ_apply']

/-- Iterated `AlgHom` composition on `coinvSubalg q i`: `ρ_i = R_i⁻¹` and
`ρ_k = R_i^[m_k] ∘ R_k` for `k ≠ i`. -/
noncomputable def coinvTwistOp (q : Matrix I I Kˣ) (i k : I) :
    coinvSubalg q i →ₐ[K] coinvSubalg q i := by
  classical
  exact if k = i then
    coinvInvRowTwist q i i
  else
    (iterAlgHom (coinvRowTwist q i i) (rootStringLen (valMatrix q) i k)).comp
      (coinvRowTwist q i k)

/-- Inverse of `coinvTwistOp q i k`: `ρ_i⁻¹ = R_i` and `ρ_k⁻¹ = R_k⁻¹ ∘ (R_i⁻¹)^[m_k]`. -/
noncomputable def coinvInvTwistOp (q : Matrix I I Kˣ) (i k : I) :
    coinvSubalg q i →ₐ[K] coinvSubalg q i := by
  classical
  exact if k = i then
    coinvRowTwist q i i
  else
    (coinvInvRowTwist q i k).comp
      (iterAlgHom (coinvInvRowTwist q i i) (rootStringLen (valMatrix q) i k))

theorem coinvTwistOp_self_apply (q : Matrix I I Kˣ) (i : I) (a : coinvSubalg q i) :
    (coinvTwistOp q i i a).val = nicholsInvRowTwist q i a.val := by
  classical
  simp [coinvTwistOp]

theorem coinvInvTwistOp_self_apply (q : Matrix I I Kˣ) (i : I) (a : coinvSubalg q i) :
    (coinvInvTwistOp q i i a).val = nicholsRowTwist (valMatrix q) i a.val := by
  classical
  simp [coinvInvTwistOp]

theorem coinvTwistOp_ne_apply (q : Matrix I I Kˣ) {i k : I} (hki : k ≠ i) (a : coinvSubalg q i) :
    (coinvTwistOp q i k a).val =
      (nicholsRowTwist (valMatrix q) i)^[rootStringLen (valMatrix q) i k]
        (nicholsRowTwist (valMatrix q) k a.val) := by
  classical
  have hiter : ∀ m (b : coinvSubalg q i),
      (iterAlgHom (coinvRowTwist q i i) m b).val =
        (nicholsRowTwist (valMatrix q) i)^[m] b.val := by
    intro m
    induction m with
    | zero => intro b; rfl
    | succ m ih =>
      intro b
      change nicholsRowTwist (valMatrix q) i (iterAlgHom (coinvRowTwist q i i) m b).val = _
      rw [ih b, Function.iterate_succ_apply']
  simp only [coinvTwistOp, hki, ↓reduceIte, AlgHom.comp_apply]
  exact hiter (rootStringLen (valMatrix q) i k) (coinvRowTwist q i k a)

theorem coinvInvTwistOp_ne_apply (q : Matrix I I Kˣ) {i k : I} (hki : k ≠ i)
    (a : coinvSubalg q i) :
    (coinvInvTwistOp q i k a).val =
      nicholsInvRowTwist q k
        ((nicholsInvRowTwist q i)^[rootStringLen (valMatrix q) i k] a.val) := by
  classical
  have hiter : ∀ m (b : coinvSubalg q i),
      (iterAlgHom (coinvInvRowTwist q i i) m b).val =
        (nicholsInvRowTwist q i)^[m] b.val := by
    intro m
    induction m with
    | zero => intro b; rfl
    | succ m ih =>
      intro b
      change nicholsInvRowTwist q i (iterAlgHom (coinvInvRowTwist q i i) m b).val = _
      rw [ih b, Function.iterate_succ_apply']
  simp only [coinvInvTwistOp, hki, ↓reduceIte, AlgHom.comp_apply]
  change nicholsInvRowTwist q k _ = _
  rw [hiter]

theorem coinvTwistOp_inv (q : Matrix I I Kˣ) (i k : I) (a : coinvSubalg q i) :
    coinvTwistOp q i k (coinvInvTwistOp q i k a) = a := by
  apply Subtype.ext
  by_cases hki : k = i
  · subst hki
    rw [coinvTwistOp_self_apply, coinvInvTwistOp_self_apply, nicholsInvRowTwist_rowTwist]
  · rw [coinvTwistOp_ne_apply q hki, coinvInvTwistOp_ne_apply q hki, nicholsRowTwist_invRowTwist]
    have hcancel : ∀ m x,
        (nicholsRowTwist (valMatrix q) i)^[m] ((nicholsInvRowTwist q i)^[m] x) = x := by
      intro m
      induction m with
      | zero => intro x; rfl
      | succ m ih =>
        intro x
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
          nicholsRowTwist_invRowTwist, ih]
    exact hcancel _ _

theorem coinvInvTwistOp_self_inv (q : Matrix I I Kˣ) (i k : I) (a : coinvSubalg q i) :
    coinvInvTwistOp q i k (coinvTwistOp q i k a) = a := by
  apply Subtype.ext
  by_cases hki : k = i
  · subst hki
    rw [coinvInvTwistOp_self_apply, coinvTwistOp_self_apply, nicholsRowTwist_invRowTwist]
  · rw [coinvInvTwistOp_ne_apply q hki, coinvTwistOp_ne_apply q hki]
    have hcancel : ∀ m x,
        (nicholsInvRowTwist q i)^[m] ((nicholsRowTwist (valMatrix q) i)^[m] x) = x := by
      intro m
      induction m with
      | zero => intro x; rfl
      | succ m ih =>
        intro x
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
          nicholsInvRowTwist_rowTwist, ih]
    rw [hcancel, nicholsInvRowTwist_rowTwist]

theorem coinvTwistOp_colTwist_comm (q : Matrix I I Kˣ) (i k : I) (a : coinvSubalg q i) :
    coinvTwistOp q i k (coinvColTwist q i i a) =
      coinvColTwist q i i (coinvTwistOp q i k a) := by
  apply Subtype.ext
  by_cases hki : k = i
  · subst hki
    rw [coinvTwistOp_self_apply]
    change nicholsInvRowTwist q k (nicholsColTwist (valMatrix q) k a.val) =
      nicholsColTwist (valMatrix q) k (coinvTwistOp q k k a).val
    rw [coinvTwistOp_self_apply, nicholsInvRowTwist_colTwist_comm]
  · rw [coinvTwistOp_ne_apply q hki]
    change (nicholsRowTwist (valMatrix q) i)^[rootStringLen (valMatrix q) i k]
      (nicholsRowTwist (valMatrix q) k (nicholsColTwist (valMatrix q) i a.val)) =
      nicholsColTwist (valMatrix q) i (coinvTwistOp q i k a).val
    rw [coinvTwistOp_ne_apply q hki, nicholsRowTwist_colTwist_comm]
    have hcomm : ∀ m x,
        (nicholsRowTwist (valMatrix q) i)^[m] (nicholsColTwist (valMatrix q) i x) =
          nicholsColTwist (valMatrix q) i ((nicholsRowTwist (valMatrix q) i)^[m] x) := by
      intro m
      induction m with
      | zero => intro x; rfl
      | succ m ih =>
        intro x
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
          nicholsRowTwist_colTwist_comm]
    exact hcomm _ _

theorem coinvInvTwistOp_colTwist_comm (q : Matrix I I Kˣ) (i k : I) (a : coinvSubalg q i) :
    coinvInvTwistOp q i k (coinvColTwist q i i a) =
      coinvColTwist q i i (coinvInvTwistOp q i k a) := by
  have h := congrArg (coinvInvTwistOp q i k)
    (coinvTwistOp_colTwist_comm q i k (coinvInvTwistOp q i k a))
  rw [coinvTwistOp_inv, coinvInvTwistOp_self_inv] at h
  exact h.symm

theorem coinvSkewDeriv_invTwistOp (q : Matrix I I Kˣ) (i k : I) (a : coinvSubalg q i) :
    coinvSkewDeriv q i (coinvInvTwistOp q i k a) =
      (reflMatrix q i k i : K) • coinvInvTwistOp q i k (coinvSkewDeriv q i a) := by
  apply Subtype.ext
  by_cases hki : k = i
  · subst hki
    change nicholsSkewDeriv (valMatrix q) k (coinvInvTwistOp q k k a).val =
      (reflMatrix q k k k : K) • (coinvInvTwistOp q k k (coinvSkewDeriv q k a)).val
    rw [coinvInvTwistOp_self_apply, coinvInvTwistOp_self_apply, reflMatrix_self_self,
      nicholsSkewDeriv_rowTwist]
    rfl
  · change nicholsSkewDeriv (valMatrix q) i (coinvInvTwistOp q i k a).val =
      (reflMatrix q i k i : K) • (coinvInvTwistOp q i k (coinvSkewDeriv q i a)).val
    rw [coinvInvTwistOp_ne_apply q hki, coinvInvTwistOp_ne_apply q hki,
      nicholsSkewDeriv_invRowTwist]
    have hiter : ∀ m x,
        nicholsSkewDeriv (valMatrix q) i ((nicholsInvRowTwist q i)^[m] x) =
          ((q i i)⁻¹ : Kˣ).val ^ m • (nicholsInvRowTwist q i)^[m]
            (nicholsSkewDeriv (valMatrix q) i x) := by
      intro m
      induction m with
      | zero => intro x; simp
      | succ m ih =>
        intro x
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          nicholsSkewDeriv_invRowTwist, ih, map_smul, smul_smul, pow_succ']
    rw [hiter, map_smul, smul_smul, reflMatrix_self_right_of_ne q (Ne.symm hki), mul_inv]
    congr 1
    rw [Units.val_mul, ← Units.val_pow_eq_pow_val, inv_pow, mul_comm]

theorem coinvTwistOp_skewDeriv_inv (q : Matrix I I Kˣ) (i k : I) (a : coinvSubalg q i) :
    coinvTwistOp q i k (coinvSkewDeriv q i (coinvInvTwistOp q i k a)) =
      (reflMatrix q i k i : K) • coinvSkewDeriv q i a := by
  rw [coinvSkewDeriv_invTwistOp, map_smul, coinvTwistOp_inv]

theorem coinvTwistOp_rootVector (q : Matrix I I Kˣ) {i j : I} (hij : i ≠ j) (k : I) :
    coinvTwistOp q i k
        ⟨nicholsRootVector (valMatrix q) i j (rootStringLen (valMatrix q) i j),
          nicholsRootVector_mem_coinvSubalg q hij _⟩ =
      (reflMatrix q i k j : K) •
        ⟨nicholsRootVector (valMatrix q) i j (rootStringLen (valMatrix q) i j),
          nicholsRootVector_mem_coinvSubalg q hij _⟩ := by
  apply Subtype.ext
  let m := rootStringLen (valMatrix q) i j
  let y := nicholsRootVector (valMatrix q) i j m
  by_cases hki : k = i
  · subst hki
    rw [coinvTwistOp_self_apply]
    change nicholsInvRowTwist q k y = (reflMatrix q k k j : K) • y
    have hR : nicholsRowTwist (valMatrix q) k y =
        (q k k ^ m * q k j : Kˣ).val • y := by
      simp [y, m, Units.val_mul, Units.val_pow_eq_pow_val]
    have hinv := congrArg (fun z ↦ ((q k k ^ m * q k j)⁻¹ : Kˣ).val • nicholsInvRowTwist q k z) hR
    simp only [nicholsInvRowTwist_rowTwist, map_smul, smul_smul, Units.inv_mul, one_smul] at hinv
    rw [reflMatrix_self_left_of_ne q hij]
    exact hinv.symm
  · rw [coinvTwistOp_ne_apply q hki]
    change (nicholsRowTwist (valMatrix q) i)^[rootStringLen (valMatrix q) i k]
        (nicholsRowTwist (valMatrix q) k y) = (reflMatrix q i k j : K) • y
    rw [nicholsRowTwist_nicholsRootVector]
    have hiter : ∀ s : ℕ,
        (nicholsRowTwist (valMatrix q) i)^[s] y =
          (valMatrix q i i ^ m * valMatrix q i j) ^ s • y := fun s ↦ by
      induction s with
      | zero => simp
      | succ s ih =>
        rw [Function.iterate_succ_apply', ih, map_smul, nicholsRowTwist_nicholsRootVector,
          smul_smul, pow_succ]
    have hlin : ∀ s (c : K) z,
        (nicholsRowTwist (valMatrix q) i)^[s] (c • z) =
          c • (nicholsRowTwist (valMatrix q) i)^[s] z := fun s c z ↦ by
      induction s with
      | zero => rfl
      | succ s ih =>
        rw [Function.iterate_succ_apply', ih, map_smul, Function.iterate_succ_apply']
    rw [hlin, hiter, smul_smul, reflMatrix_of_ne_ne q (Ne.symm hki) hij]
    congr 1
    dsimp only [m]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, valMatrix_apply]
    ring

theorem mk_bicharTwistHom_eq_coinvTwistOp (q : Matrix I I Kˣ) {i k : I} (hki : k ≠ i)
    (u : FreeAlgebra K I) (ha : mk (valMatrix q) u ∈ coinvSubalg q i) :
    mk (valMatrix q) (bicharTwistHom (valMatrix q)
        (rootStringLen (valMatrix q) i k • Finsupp.single i 1 + Finsupp.single k 1) u) =
      (coinvTwistOp q i k ⟨mk (valMatrix q) u, ha⟩).val := by
  classical
  rw [coinvTwistOp_ne_apply q hki]
  let d := rootStringLen (valMatrix q) i k • Finsupp.single i 1 + Finsupp.single k 1
  have hiter_mk : ∀ m v,
      (nicholsRowTwist (valMatrix q) i)^[m] (mk (valMatrix q) v) =
        mk (valMatrix q) ((rowTwist (valMatrix q) i)^[m] v) := fun m v ↦ by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, nicholsRowTwist_mk, Function.iterate_succ_apply']
  rw [nicholsRowTwist_mk, hiter_mk]
  congr 1
  let f : FreeAlgebra K I →ₐ[K] FreeAlgebra K I :=
    (iterAlgHom (rowTwist (valMatrix q) i) (rootStringLen (valMatrix q) i k)).comp
      (rowTwist (valMatrix q) k)
  have hf_eq : ∀ v, f v =
      (rowTwist (valMatrix q) i)^[rootStringLen (valMatrix q) i k]
        (rowTwist (valMatrix q) k v) := fun v ↦
    iterAlgHom_apply (rowTwist (valMatrix q) i) _ _
  rw [← hf_eq u]
  refine LinearMap.congr_fun
    (f := (bicharTwistHom (valMatrix q) d).toLinearMap) (g := f.toLinearMap)
    ((FreeAlgebra.basisFreeMonoid K I).ext fun w ↦ ?_) u
  simp only [AlgHom.toLinearMap_apply, bicharTwistHom_basis]
  have hf_ι : ∀ a : I, f (FreeAlgebra.ι K a) =
      bichar (valMatrix q) d (Finsupp.single a 1) • FreeAlgebra.ι K a := fun a ↦ by
    have hiter_ι : ∀ m, (rowTwist (valMatrix q) i)^[m] (FreeAlgebra.ι K a) =
        valMatrix q i a ^ m • FreeAlgebra.ι K a := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Function.iterate_succ_apply', ih, map_smul, rowTwist_ι, smul_smul, pow_succ]
    have hlin : ∀ m (c : K) v, (rowTwist (valMatrix q) i)^[m] (c • v) =
        c • (rowTwist (valMatrix q) i)^[m] v := fun m c v ↦ by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply', ih, map_smul, Function.iterate_succ_apply']
    rw [hf_eq, rowTwist_ι, hlin, hiter_ι, smul_smul]
    congr 1
    simp only [d, bichar_add_left, bichar_smul_left, bichar_single_single, mul_comm]
  have hf_list : ∀ l : List I,
      f (l.map (FreeAlgebra.ι K)).prod =
        bichar (valMatrix q) d (wordMultiDeg (FreeMonoid.ofList l)) •
          (l.map (FreeAlgebra.ι K)).prod := fun l ↦ by
    induction l with
    | nil => simp [wordMultiDeg_one]
    | cons a l ih =>
      rw [List.map_cons, List.prod_cons, map_mul, hf_ι, ih, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, smul_smul, wordMultiDeg_ofList_cons, bichar_add_right]
  rw [TauCeti.basisFreeMonoid_apply, hf_list, FreeMonoid.ofList_toList]

/-- Diagonal twist operator `V_k` on `Fin N → coinvSubalg q i`:
`(V_k v) r = (q' k i)^r • ρ_k (v r)`. -/
noncomputable def oreDiagTwist (q : Matrix I I Kˣ) (i k : I) (N : ℕ) :
    Module.End K (Fin N → coinvSubalg q i) where
  toFun v r := (reflMatrix q i k i : K) ^ (r : ℕ) • coinvTwistOp q i k (v r)
  map_add' _ _ := funext fun r ↦ by rw [Pi.add_apply, map_add, smul_add]; rfl
  map_smul' c _ := funext fun r ↦ by
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_comm c]

/-- Inverse diagonal twist operator `V_k⁻¹` on `Fin N → coinvSubalg q i`. -/
noncomputable def oreInvDiagTwist (q : Matrix I I Kˣ) (i k : I) (N : ℕ) :
    Module.End K (Fin N → coinvSubalg q i) where
  toFun v r := ((reflMatrix q i k i)⁻¹ : Kˣ).val ^ (r : ℕ) • coinvInvTwistOp q i k (v r)
  map_add' _ _ := funext fun r ↦ by rw [Pi.add_apply, map_add, smul_add]; rfl
  map_smul' c _ := funext fun r ↦ by
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_comm c]

@[simp] theorem oreDiagTwist_mul_inv (q : Matrix I I Kˣ) (i k : I) (N : ℕ) :
    oreDiagTwist q i k N * oreInvDiagTwist q i k N = 1 := by
  refine LinearMap.ext fun v ↦ funext fun r ↦ ?_
  change (reflMatrix q i k i : K) ^ (r : ℕ) •
    coinvTwistOp q i k (((reflMatrix q i k i)⁻¹ : Kˣ).val ^ (r : ℕ) •
      coinvInvTwistOp q i k (v r)) = v r
  rw [map_smul, coinvTwistOp_inv, smul_smul, ← mul_pow, Units.mul_inv, one_pow, one_smul]

@[simp] theorem oreInvDiagTwist_mul (q : Matrix I I Kˣ) (i k : I) (N : ℕ) :
    oreInvDiagTwist q i k N * oreDiagTwist q i k N = 1 := by
  refine LinearMap.ext fun v ↦ funext fun r ↦ ?_
  change ((reflMatrix q i k i)⁻¹ : Kˣ).val ^ (r : ℕ) •
    coinvInvTwistOp q i k ((reflMatrix q i k i : K) ^ (r : ℕ) •
      coinvTwistOp q i k (v r)) = v r
  rw [map_smul, coinvInvTwistOp_self_inv, smul_smul, ← mul_pow, Units.inv_mul, one_pow, one_smul]

/-- Conjugation endomorphism `f ↦ V_k * f * V_k⁻¹` realizing `rowTwist Q' k`
on `End_K(Fin N → A)`. -/
noncomputable def oreConj (q : Matrix I I Kˣ) (i k : I) (N : ℕ)
    (f : Module.End K (Fin N → coinvSubalg q i)) :
    Module.End K (Fin N → coinvSubalg q i) :=
  oreDiagTwist q i k N * f * oreInvDiagTwist q i k N

@[simp] theorem oreConj_zero (q : Matrix I I Kˣ) (i k : I) (N : ℕ) :
    oreConj q i k N 0 = 0 := by
  simp [oreConj]

@[simp] theorem oreConj_one (q : Matrix I I Kˣ) (i k : I) (N : ℕ) :
    oreConj q i k N 1 = 1 := by
  rw [oreConj, mul_one, oreDiagTwist_mul_inv]

theorem oreConj_mul (q : Matrix I I Kˣ) (i k : I) (N : ℕ)
    (f g : Module.End K (Fin N → coinvSubalg q i)) :
    oreConj q i k N (f * g) = oreConj q i k N f * oreConj q i k N g := by
  simp only [oreConj, mul_assoc]
  rw [← mul_assoc (oreInvDiagTwist q i k N) (oreDiagTwist q i k N),
    oreInvDiagTwist_mul, one_mul]

theorem oreConj_add (q : Matrix I I Kˣ) (i k : I) (N : ℕ)
    (f g : Module.End K (Fin N → coinvSubalg q i)) :
    oreConj q i k N (f + g) = oreConj q i k N f + oreConj q i k N g := by
  simp only [oreConj, mul_add, add_mul]

theorem oreConj_smul (q : Matrix I I Kˣ) (i k : I) (N : ℕ) (c : K)
    (f : Module.End K (Fin N → coinvSubalg q i)) :
    oreConj q i k N (c • f) = c • oreConj q i k N f := by
  simp only [oreConj, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]

theorem oreConj_oreMulLeft (q : Matrix I I Kˣ) (i k : I) (N : ℕ) (a : coinvSubalg q i) :
    oreConj q i k N (oreMulLeft q i N a) = oreMulLeft q i N (coinvTwistOp q i k a) := by
  refine LinearMap.ext fun v ↦ funext fun r ↦ ?_
  change (reflMatrix q i k i : K) ^ (r : ℕ) •
    coinvTwistOp q i k (a * (((reflMatrix q i k i)⁻¹ : Kˣ).val ^ (r : ℕ) •
      coinvInvTwistOp q i k (v r))) = coinvTwistOp q i k a * v r
  rw [Algebra.mul_smul_comm, map_smul, map_mul, coinvTwistOp_inv, smul_smul, ← mul_pow,
    Units.mul_inv, one_pow, one_smul]

theorem oreConj_oreZ (q : Matrix I I Kˣ) (i k : I) (N : ℕ) :
    oreConj q i k N (oreZ q i N) = (reflMatrix q i k i : K) • oreZ q i N := by
  refine LinearMap.ext fun v ↦ funext fun r ↦ ?_
  let lam : Kˣ := reflMatrix q i k i
  change (lam : K) ^ (r : ℕ) • coinvTwistOp q i k
      (coinvSkewDeriv q i ((lam⁻¹ : Kˣ).val ^ (r : ℕ) • coinvInvTwistOp q i k (v r)) +
        if h : 0 < (r : ℕ) then
          coinvColTwist q i i ((lam⁻¹ : Kˣ).val ^ ((r : ℕ) - 1) •
            coinvInvTwistOp q i k (v ⟨(r : ℕ) - 1, by omega⟩))
        else 0) =
    (lam : K) • (coinvSkewDeriv q i (v r) +
      if h : 0 < (r : ℕ) then coinvColTwist q i i (v ⟨(r : ℕ) - 1, by omega⟩) else 0)
  rw [map_add, smul_add, smul_add, map_smul, map_smul, coinvTwistOp_skewDeriv_inv, smul_smul,
    smul_smul]
  have h1 : (lam : K) ^ (r : ℕ) * (lam⁻¹ : Kˣ).val ^ (r : ℕ) * (reflMatrix q i k i : K) =
      (lam : K) := by
    rw [← mul_pow, Units.mul_inv, one_pow, one_mul]
  rw [h1]
  congr 1
  split_ifs with h
  · rw [map_smul, map_smul, coinvTwistOp_colTwist_comm, coinvTwistOp_inv, smul_smul]
    have hpow : (lam : K) ^ (r : ℕ) * (lam⁻¹ : Kˣ).val ^ ((r : ℕ) - 1) = (lam : K) := by
      calc (lam : K) ^ (r : ℕ) * (lam⁻¹ : Kˣ).val ^ ((r : ℕ) - 1)
          = (lam : K) * ((lam : K) ^ ((r : ℕ) - 1) * (lam⁻¹ : Kˣ).val ^ ((r : ℕ) - 1)) := by
            rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel h]
        _ = (lam : K) := by rw [← mul_pow, Units.mul_inv, one_pow, mul_one]
    rw [hpow]
  · simp

theorem oreConj_orePsiEnd (q : Matrix I I Kˣ) (i k : I) (N : ℕ) (u : FreeAlgebra K I) :
    oreConj q i k N (orePsiEnd q i N u) =
      orePsiEnd q i N (rowTwist (valMatrix (reflMatrix q i)) k u) := by
  induction u using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      oreConj_smul, oreConj_one]
  | grade1 a =>
    rw [rowTwist_ι, map_smul]
    by_cases hai : a = i
    · subst hai
      rw [orePsiEnd_ι_self, oreConj_oreZ, valMatrix_apply]
    · rw [orePsiEnd_ι_of_ne q hai N, oreConj_oreMulLeft,
        coinvTwistOp_rootVector q (Ne.symm hai) k, oreMulLeft_smul, valMatrix_apply]
  | mul u v ihu ihv =>
    rw [map_mul, map_mul, map_mul, oreConj_mul, ihu, ihv]
  | add u v ihu ihv =>
    rw [map_add, map_add, map_add, oreConj_add, ihu, ihv]

end OreTwists

end NicholsAlgebra
