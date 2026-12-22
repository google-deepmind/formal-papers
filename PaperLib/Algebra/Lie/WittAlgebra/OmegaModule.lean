module

public import PaperLib.Algebra.Lie.WittAlgebraExt
public import PaperLib.RepresentationTheory.Lie.EnvelopingFree
public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# The `Ω(λ, α)` Family of Rank-One Enveloping-Free Witt Modules

Construction and algebraic structure of the polynomial shift-differential representations
`OmegaModule K lam α hlam` (`Ω(λ, α)` for `λ ∈ Kˣ`, `α ∈ K`) of the centerless Witt Lie algebra
`LieAlgebra.Witt K` over a field `K`:

1. **Cartan subalgebra `cartanSubalgebra K`**: the degree-`0` abelian Lie subalgebra `K ∙ L 0`
   of `Witt K`, equipped with the single-element basis `cartanSubalgebraBasis K` sending `()` to
   `-L 0`.
2. **Polynomial shift and differential-difference generators**: `shiftLinear c` (`f ↦ f(X - c)`),
   leading-subleading coefficient shift `coeff_sub_one_comp_X_sub`, and the generator operators
   `dGenEnd lam α i : f ↦ λ^i (X - i α) f(X - i)` satisfying the negated Witt commutator relation
   `[dGenEnd lam α i, dGenEnd lam α j] = (j - i) dGenEnd lam α (i + j)`.
3. **Lie module lift `wittModuleMap` and `OmegaModule K lam α hlam`**: linear lift from generator
   endomorphisms to `Witt K →ₗ[K] Module.End K M` and its Lie homomorphism criterion, yielding
   the `Witt K`-module `OmegaModule K lam α hlam` on `K[X]` where `-L 0` acts by multiplication by
   `X`.
4. **Rank-one `U(h)`-freeness**: identification with `MvPolynomial Unit K` shows that
   `OmegaModule K lam α hlam` is free of rank `1` over
   `UniversalEnvelopingAlgebra K (cartanSubalgebra K)`.
5. **Reducibility at `α = 0`**: the nontrivial proper `Witt K`-submodule
   `OmegaModule.tSubmodule lam hlam = {v | X ∣ v.toPoly}` when `α = 0`, and a non-degenerate
   witness over `ℚ`.

## References

* Chunguang Xia, Tianyu Ma, Xiao Dong, Mingjing Zhang, *Representations of non-finitely graded
  Lie algebras related to Virasoro algebra*, arXiv:2403.04213 (2024) (source licensed under CC
  BY 4.0).
-/

public section

namespace LieAlgebra.Witt

/-! ### 1. The Cartan Subalgebra `K ∙ L 0` of `Witt K` -/

section CartanSubalgebra

variable (K : Type*) [CommRing K]

/-- The Cartan subalgebra `K ∙ L 0` of `Witt K`, given by the degree-`0` homogeneous piece
`grading K 0`. -/
noncomputable def cartanSubalgebra : LieSubalgebra K (Witt K) where
  toSubmodule := grading K 0
  lie_mem' {x y} hx hy := by
    change x ∈ grading K 0 at hx
    change y ∈ grading K 0 at hy
    rw [mem_grading_iff] at hx hy
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    change ⁅a • (L 0 : Witt K), b • (L 0 : Witt K)⁆ ∈ grading K 0
    rw [mem_grading_iff]
    refine ⟨0, ?_⟩
    simp [smul_lie, lie_smul]

/-- Definitional equality `(cartanSubalgebra K).toSubmodule = grading K 0`. -/
theorem cartanSubalgebra_toSubmodule :
    (cartanSubalgebra K).toSubmodule = grading K 0 := by
  rfl

/-- Membership in `cartanSubalgebra K` coincides with membership in `grading K 0`. -/
@[simp]
theorem mem_cartanSubalgebra_iff {x : Witt K} :
    x ∈ cartanSubalgebra K ↔ x ∈ grading K 0 := by
  rfl

/-- The degree-`0` generator `L 0` belongs to `cartanSubalgebra K`. -/
theorem L_zero_mem_cartanSubalgebra : (L 0 : Witt K) ∈ cartanSubalgebra K :=
  L_mem_grading 0

/-- The Euler element `-L 0` belongs to `cartanSubalgebra K`. -/
theorem neg_L_zero_mem_cartanSubalgebra : -(L 0 : Witt K) ∈ cartanSubalgebra K :=
  (cartanSubalgebra K).neg_mem (L_zero_mem_cartanSubalgebra K)

/-- `cartanSubalgebra K` is an abelian Lie subalgebra of `Witt K`. -/
instance instIsLieAbelianCartanSubalgebra : IsLieAbelian (cartanSubalgebra K) where
  trivial x y := Subtype.ext <| by
    have hx := (mem_cartanSubalgebra_iff K).mp x.property
    have hy := (mem_cartanSubalgebra_iff K).mp y.property
    rw [mem_grading_iff] at hx hy
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    change ⁅(x : Witt K), (y : Witt K)⁆ = 0
    rw [← ha, ← hb, smul_lie, lie_smul, lie_L_L, sub_self, Int.cast_zero, zero_smul,
      smul_zero, smul_zero]

/-- `Unit`-indexed `K`-basis of `cartanSubalgebra K` sending `()` to `-L 0`. -/
noncomputable def cartanSubalgebraBasis : Module.Basis Unit K (cartanSubalgebra K) :=
  Module.Basis.ofEquivFun
    { toFun := fun x _ ↦ -x.val.toFinsupp 0
      map_add' := fun _ _ ↦ by ext _; simp [add_comm]
      map_smul' := fun _ _ ↦ by ext _; simp
      invFun := fun f ↦ f () • ⟨-(L 0 : Witt K), neg_L_zero_mem_cartanSubalgebra K⟩
      left_inv := fun x ↦ Subtype.ext <| by
        have hx := (mem_cartanSubalgebra_iff K).mp x.property
        obtain ⟨r, hr⟩ := mem_grading_iff.mp hx
        have hcoord : x.val.toFinsupp 0 = r := by
          rw [← hr, smul_toFinsupp, toFinsupp_L, Finsupp.smul_single, smul_eq_mul, mul_one,
            Finsupp.single_eq_same]
        change (-x.val.toFinsupp 0) • (-(L 0 : Witt K)) = x.val
        rw [hcoord, smul_neg, neg_smul, neg_neg, hr]
      right_inv := fun f ↦ by
        ext u
        cases u
        change -((f () • (-(L 0 : Witt K))).toFinsupp 0) = f ()
        simp }

/-- The unique basis vector `cartanSubalgebraBasis K ()` coerces to `-(L 0 : Witt K)`. -/
@[simp]
theorem cartanSubalgebraBasis_apply :
    (cartanSubalgebraBasis K () : Witt K) = -(L 0 : Witt K) := by
  have h : cartanSubalgebraBasis K () =
      ⟨-(L 0 : Witt K), neg_L_zero_mem_cartanSubalgebra K⟩ := by
    simp [cartanSubalgebraBasis, Module.Basis.coe_ofEquivFun]
  exact congrArg Subtype.val h

end CartanSubalgebra

/-! ### 2. Polynomial Shift Operator -/

section ShiftLinear

variable {K : Type*} [CommRing K]

/-- Linear shift operator `f(X) ↦ f(X - C c)` on `Polynomial K`. -/
@[expose] noncomputable def shiftLinear (c : K) : Polynomial K →ₗ[K] Polynomial K where
  toFun f := f.comp (Polynomial.X - Polynomial.C c)
  map_add' f g := Polynomial.add_comp
  map_smul' r f := by
    simp only [Polynomial.smul_eq_C_mul, Polynomial.mul_comp, Polynomial.C_comp,
      RingHom.id_apply]

/-- Evaluation of `shiftLinear c` on a polynomial `f`. -/
@[simp]
theorem shiftLinear_apply (c : K) (f : Polynomial K) :
    shiftLinear c f = f.comp (Polynomial.X - Polynomial.C c) :=
  rfl

/-- `shiftLinear c` sends `X ^ n` to `(X - C c) ^ n`. -/
theorem shiftLinear_X_pow (c : K) (n : ℕ) :
    shiftLinear c (Polynomial.X ^ n) = (Polynomial.X - Polynomial.C c) ^ n := by
  simp

/-- `shiftLinear c` is multiplicative. -/
theorem shiftLinear_mul (c : K) (f g : Polynomial K) :
    shiftLinear c (f * g) = shiftLinear c f * shiftLinear c g := by
  simp [Polynomial.mul_comp]

/-- Composition of polynomial shifts is additive in the shift parameter. -/
theorem shiftLinear_shiftLinear (c d : K) (f : Polynomial K) :
    shiftLinear c (shiftLinear d f) = shiftLinear (c + d) f := by
  simp only [shiftLinear_apply, Polynomial.comp_assoc]
  congr 1
  simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_add]
  ring

private theorem coeff_sub_one_X_sub_C_pow (c : K) (n : ℕ) (hn : 1 ≤ n) :
    ((Polynomial.X - Polynomial.C c) ^ n).coeff (n - 1) = -((n : K) * c) := by
  rcases subsingleton_or_nontrivial K with hsub | hnt
  · exact Subsingleton.elim _ _
  · induction n with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => simp
      | succ k =>
        have hk : 1 ≤ k + 1 := Nat.succ_pos k
        have hih := ih hk
        have hmon : (Polynomial.X - Polynomial.C c : Polynomial K).Monic :=
          Polynomial.monic_X_sub_C c
        have hdeg : ((Polynomial.X - Polynomial.C c) ^ (k + 1)).natDegree = k + 1 := by
          rw [hmon.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
        have hlead : ((Polynomial.X - Polynomial.C c) ^ (k + 1)).coeff (k + 1) = 1 := by
          have hlc := (hmon.pow (k + 1)).leadingCoeff
          rwa [Polynomial.leadingCoeff, hdeg] at hlc
        simp only [Nat.add_sub_cancel] at hih ⊢
        rw [pow_succ, mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_C,
          Polynomial.coeff_mul_X, hih, hlead]
        push_cast
        ring

/-- Subleading coefficient formula under `f ↦ f(X - C c)` over any commutative ring `K`: for
`1 ≤ f.natDegree`, `(f.comp (X - C c)).coeff (f.natDegree - 1)` shifts by
`-f.natDegree * c * f.leadingCoeff`. -/
theorem coeff_sub_one_comp_X_sub (c : K) (f : Polynomial K) (hf : 1 ≤ f.natDegree) :
    (f.comp (Polynomial.X - Polynomial.C c)).coeff (f.natDegree - 1) =
      f.coeff (f.natDegree - 1) - (f.natDegree : K) * c * f.leadingCoeff := by
  rcases subsingleton_or_nontrivial K with hsub | hnt
  · exact Subsingleton.elim _ _
  · set n := f.natDegree
    have hcomp : f.comp (Polynomial.X - Polynomial.C c) =
        ∑ i ∈ Finset.range (n + 1),
          Polynomial.C (f.coeff i) * (Polynomial.X - Polynomial.C c) ^ i := by
      conv_lhs => rw [Polynomial.as_sum_range' f (n + 1) (Nat.lt_succ_self n), Polynomial.sum_comp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.X_pow_comp]
    rw [hcomp, Polynomial.finsetSum_coeff]
    have hterm : ∀ i ∈ Finset.range (n + 1),
        (Polynomial.C (f.coeff i) * (Polynomial.X - Polynomial.C c) ^ i).coeff (n - 1) =
          f.coeff i * ((Polynomial.X - Polynomial.C c) ^ i).coeff (n - 1) := by
      intro i _
      rw [Polynomial.coeff_C_mul]
    rw [Finset.sum_congr rfl hterm]
    have hlow : ∀ i ∈ Finset.range (n - 1),
        f.coeff i * ((Polynomial.X - Polynomial.C c) ^ i).coeff (n - 1) = 0 := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hdeg : ((Polynomial.X - Polynomial.C c) ^ i).natDegree < n - 1 := by
        calc
          ((Polynomial.X - Polynomial.C c) ^ i).natDegree
              ≤ i * (Polynomial.X - Polynomial.C c).natDegree := Polynomial.natDegree_pow_le
          _ ≤ i * 1 := Nat.mul_le_mul_left i (Polynomial.natDegree_X_sub_C_le c)
          _ = i := mul_one i
          _ < n - 1 := hi
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]
    have hsplit_sum :
        ∑ i ∈ Finset.range (n + 1),
            f.coeff i * ((Polynomial.X - Polynomial.C c) ^ i).coeff (n - 1) =
          f.coeff (n - 1) * ((Polynomial.X - Polynomial.C c) ^ (n - 1)).coeff (n - 1) +
            f.coeff n * ((Polynomial.X - Polynomial.C c) ^ n).coeff (n - 1) := by
      have hsub : n - 1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
      have htop : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
      have hne : n - 1 ≠ n := by omega
      rw [← Finset.add_sum_erase _ _ htop]
      have hsub' : n - 1 ∈ (Finset.range (n + 1)).erase n := Finset.mem_erase.mpr ⟨hne, hsub⟩
      rw [← Finset.add_sum_erase _ _ hsub']
      have hrest : ∑ x ∈ ((Finset.range (n + 1)).erase n).erase (n - 1),
          f.coeff x * ((Polynomial.X - Polynomial.C c) ^ x).coeff (n - 1) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        simp only [Finset.mem_erase, Finset.mem_range] at hi
        exact hlow i (Finset.mem_range.mpr (by omega))
      rw [hrest, add_zero, add_comm]
    rw [hsplit_sum]
    have hmon_sub : ((Polynomial.X - Polynomial.C c) ^ (n - 1)).coeff (n - 1) = 1 := by
      have hmon : ((Polynomial.X - Polynomial.C c : Polynomial K) ^ (n - 1)).Monic :=
        (Polynomial.monic_X_sub_C c).pow (n - 1)
      have hdeg :
          ((Polynomial.X - Polynomial.C c : Polynomial K) ^ (n - 1)).natDegree = n - 1 := by
        rw [(Polynomial.monic_X_sub_C c).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      have hlc := hmon.leadingCoeff
      rwa [Polynomial.leadingCoeff, hdeg] at hlc
    rw [hmon_sub, mul_one, coeff_sub_one_X_sub_C_pow c n hf, Polynomial.leadingCoeff]
    ring

end ShiftLinear

/-! ### 3. Shift-Differential Generators `dGenEnd` -/

section Generators

variable {K : Type*} [Field K]

/-- The `i`-th shift-differential operator on `K[X]` for parameters `λ, α ∈ K`:
`f(X) ↦ λ^i (X - i α) f(X - i)`. -/
@[expose] noncomputable def dGenEnd (lam α : K) (i : ℤ) : Module.End K (Polynomial K) :=
  (lam ^ i) •
    (LinearMap.mulLeft K (Polynomial.X - Polynomial.C ((i : K) * α))).comp
      (shiftLinear (i : K))

/-- Evaluation of `dGenEnd lam α i` on a polynomial `f`. -/
@[simp]
theorem dGenEnd_apply (lam α : K) (i : ℤ) (f : Polynomial K) :
    dGenEnd lam α i f =
      (lam ^ i) • ((Polynomial.X - Polynomial.C ((i : K) * α)) * shiftLinear (i : K) f) :=
  rfl

/-- Evaluation of `dGenEnd lam α i` on `X ^ n`. -/
theorem dGenEnd_X_pow (lam α : K) (i : ℤ) (n : ℕ) :
    dGenEnd lam α i (Polynomial.X ^ n) =
      (lam ^ i) •
        ((Polynomial.X - Polynomial.C ((i : K) * α)) * (Polynomial.X - Polynomial.C (i : K)) ^ n) :=
  by simp

/-- Commutator identity for the generator operators `dGenEnd`:
`[dGenEnd lam α i, dGenEnd lam α j] = (j - i) • dGenEnd lam α (i + j)` whenever `lam ≠ 0`. -/
theorem dGenEnd_bracket {lam : K} (hlam : lam ≠ 0) (α : K) (i j : ℤ) :
    dGenEnd lam α i ∘ₗ dGenEnd lam α j - dGenEnd lam α j ∘ₗ dGenEnd lam α i =
      ((j - i : ℤ) : K) • dGenEnd lam α (i + j) := by
  refine LinearMap.ext fun f ↦ ?_
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, dGenEnd_apply]
  have hcomp (a b : ℤ) :
      (lam ^ a) • ((Polynomial.X - Polynomial.C ((a : K) * α)) *
        shiftLinear (a : K)
          ((lam ^ b) • ((Polynomial.X - Polynomial.C ((b : K) * α)) *
            shiftLinear (b : K) f))) =
      (lam ^ (a + b)) •
        (((Polynomial.X - Polynomial.C ((a : K) * α)) *
          (Polynomial.X - Polynomial.C ((a : K) + (b : K) * α))) *
          shiftLinear ((a + b : ℤ) : K) f) := by
    rw [map_smul, shiftLinear_mul, shiftLinear_shiftLinear, mul_smul_comm, smul_smul,
      ← zpow_add₀ hlam a b]
    have hs : shiftLinear (a : K) (Polynomial.X - Polynomial.C ((b : K) * α)) =
        Polynomial.X - Polynomial.C ((a : K) + (b : K) * α) := by
      simp only [shiftLinear_apply, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp,
        map_add]
      ring
    rw [hs, mul_assoc, Int.cast_add]
  rw [hcomp i j, hcomp j i, add_comm j i, ← smul_sub, ← sub_mul, ← mul_smul_comm]
  have hpoly :
      (Polynomial.X - Polynomial.C ((i : K) * α)) *
          (Polynomial.X - Polynomial.C ((i : K) + (j : K) * α)) -
        (Polynomial.X - Polynomial.C ((j : K) * α)) *
          (Polynomial.X - Polynomial.C ((j : K) + (i : K) * α)) =
        Polynomial.C ((j - i : ℤ) : K) *
          (Polynomial.X - Polynomial.C (((i + j : ℤ) : K) * α)) := by
    simp only [Int.cast_sub, Int.cast_add, map_sub, map_add, map_mul]
    ring
  rw [hpoly, mul_assoc, ← Polynomial.smul_eq_C_mul, mul_smul_comm, smul_comm]

end Generators

/-! ### 4. Linear Lift from Witt Generators to Endomorphisms -/

section WittModuleMap

variable {K : Type*} [CommRing K]

/-- Linear map `Witt K →ₗ[K] Module.End K M` sending each basis generator `L i` to `T i`. -/
noncomputable def wittModuleMap (M : Type*) [AddCommGroup M] [Module K M]
    (T : ℤ → Module.End K M) : Witt K →ₗ[K] Module.End K M :=
  (basis K).constr K T

/-- Evaluation of `wittModuleMap M T` on the generator `L i`. -/
@[simp]
theorem wittModuleMap_L (M : Type*) [AddCommGroup M] [Module K M]
    (T : ℤ → Module.End K M) (i : ℤ) :
    wittModuleMap M T (L i) = T i := by
  rw [wittModuleMap, ← basis_apply (R := K) i, Module.Basis.constr_basis]

/-- If `T : ℤ → Module.End K M` satisfies `[T i, T j] = (i - j) • T (i + j)`, then
`wittModuleMap M T` preserves the Lie bracket into the commutator bracket on `Module.End K M`. -/
theorem wittModuleMap_lie (M : Type*) [AddCommGroup M] [Module K M]
    (T : ℤ → Module.End K M)
    (hT : ∀ i j : ℤ, T i ∘ₗ T j - T j ∘ₗ T i = ((i - j : ℤ) : K) • T (i + j))
    (x y : Witt K) :
    wittModuleMap M T ⁅x, y⁆ =
      wittModuleMap M T x ∘ₗ wittModuleMap M T y -
        wittModuleMap M T y ∘ₗ wittModuleMap M T x := by
  let lhs : Witt K →ₗ[K] Witt K →ₗ[K] Module.End K M :=
    LinearMap.mk₂ K (fun a b ↦ wittModuleMap M T ⁅a, b⁆)
      (fun _ _ _ ↦ by simp [add_lie]) (fun _ _ _ ↦ by simp [smul_lie])
      (fun _ _ _ ↦ by simp [lie_add]) (fun _ _ _ ↦ by simp [lie_smul])
  let rhs : Witt K →ₗ[K] Witt K →ₗ[K] Module.End K M :=
    LinearMap.mk₂ K (fun a b ↦ wittModuleMap M T a ∘ₗ wittModuleMap M T b -
        wittModuleMap M T b ∘ₗ wittModuleMap M T a)
      (fun _ _ _ ↦ by ext _; simp; abel)
      (fun _ _ _ ↦ by ext _; simp [smul_sub])
      (fun _ _ _ ↦ by ext _; simp; abel)
      (fun _ _ _ ↦ by ext _; simp [smul_sub])
  have heq : lhs = rhs := by
    refine linearMap_ext fun i ↦ linearMap_ext fun j ↦ ?_
    change wittModuleMap M T ⁅(L i : Witt K), (L j : Witt K)⁆ =
      wittModuleMap M T (L i) ∘ₗ wittModuleMap M T (L j) -
        wittModuleMap M T (L j) ∘ₗ wittModuleMap M T (L i)
    simp only [lie_L_L, map_smul, wittModuleMap_L, hT i j]
  exact DFunLike.congr_fun (DFunLike.congr_fun heq x) y

end WittModuleMap

/-! ### 5. The `Ω(λ, α)` Witt Module `OmegaModule` -/

/-- The polynomial shift-differential representation `Ω(λ, α)` of `Witt K` over a field `K` for
`λ ≠ 0` and `α ∈ K`, carried by `K[X]` with `-L i` acting as `dGenEnd lam α i`. -/
@[ext]
structure OmegaModule (K : Type*) [Field K] (lam α : K) (hlam : lam ≠ 0) where
  /-- Underlying polynomial in `K[X]`. -/
  toPoly : Polynomial K

namespace OmegaModule

section Basic

variable {K : Type*} [Field K] {lam α : K} {hlam : lam ≠ 0}

/-- Construct an element of `OmegaModule K lam α hlam` from a polynomial in `K[X]`. -/
@[expose] def ofPoly (p : Polynomial K) : OmegaModule K lam α hlam := ⟨p⟩

/-- Extracting `toPoly` after `ofPoly` recovers the polynomial. -/
@[simp]
theorem toPoly_ofPoly (p : Polynomial K) : (ofPoly p : OmegaModule K lam α hlam).toPoly = p :=
  rfl

/-- Applying `ofPoly` to `v.toPoly` recovers `v`. -/
@[simp]
theorem ofPoly_toPoly (v : OmegaModule K lam α hlam) : ofPoly v.toPoly = v :=
  rfl

/-- Additive commutative group structure on `OmegaModule K lam α hlam`. -/
noncomputable instance instAddCommGroup : AddCommGroup (OmegaModule K lam α hlam) where
  zero := ⟨0⟩
  add u v := ⟨u.toPoly + v.toPoly⟩
  neg u := ⟨-u.toPoly⟩
  sub u v := ⟨u.toPoly - v.toPoly⟩
  nsmul n u := ⟨n • u.toPoly⟩
  zsmul n u := ⟨n • u.toPoly⟩
  add_assoc _ _ _ := OmegaModule.ext (add_assoc _ _ _)
  zero_add _ := OmegaModule.ext (zero_add _)
  add_zero _ := OmegaModule.ext (add_zero _)
  nsmul_zero _ := OmegaModule.ext (zero_nsmul _)
  nsmul_succ _ _ := OmegaModule.ext (succ_nsmul _ _)
  zsmul_zero' _ := OmegaModule.ext (zero_zsmul _)
  zsmul_succ' _ _ := OmegaModule.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := OmegaModule.ext (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := OmegaModule.ext (neg_add_cancel _)
  add_comm _ _ := OmegaModule.ext (add_comm _ _)
  sub_eq_add_neg _ _ := OmegaModule.ext (sub_eq_add_neg _ _)

/-- `K`-module structure on `OmegaModule K lam α hlam`. -/
noncomputable instance instModule : Module K (OmegaModule K lam α hlam) where
  smul c v := ⟨c • v.toPoly⟩
  one_smul _ := OmegaModule.ext (one_smul _ _)
  mul_smul _ _ _ := OmegaModule.ext (mul_smul _ _ _)
  smul_zero _ := OmegaModule.ext (smul_zero _)
  smul_add _ _ _ := OmegaModule.ext (smul_add _ _ _)
  add_smul _ _ _ := OmegaModule.ext (add_smul _ _ _)
  zero_smul _ := OmegaModule.ext (zero_smul _ _)

/-- `toPoly` sends `0` to `0`. -/
@[simp] theorem toPoly_zero : (0 : OmegaModule K lam α hlam).toPoly = 0 := rfl

/-- `toPoly` preserves addition. -/
@[simp] theorem toPoly_add (u v : OmegaModule K lam α hlam) :
    (u + v).toPoly = u.toPoly + v.toPoly := rfl

/-- `toPoly` preserves negation. -/
@[simp] theorem toPoly_neg (u : OmegaModule K lam α hlam) : (-u).toPoly = -u.toPoly := rfl

/-- `toPoly` preserves subtraction. -/
@[simp] theorem toPoly_sub (u v : OmegaModule K lam α hlam) :
    (u - v).toPoly = u.toPoly - v.toPoly := rfl

/-- `toPoly` preserves `ℕ`-scalar multiplication. -/
@[simp] theorem toPoly_nsmul (n : ℕ) (u : OmegaModule K lam α hlam) :
    (n • u).toPoly = n • u.toPoly := rfl

/-- `toPoly` preserves `ℤ`-scalar multiplication. -/
@[simp] theorem toPoly_zsmul (n : ℤ) (u : OmegaModule K lam α hlam) :
    (n • u).toPoly = n • u.toPoly := rfl

/-- `toPoly` preserves `K`-scalar multiplication. -/
@[simp] theorem toPoly_smul (c : K) (u : OmegaModule K lam α hlam) :
    (c • u).toPoly = c • u.toPoly := rfl

variable (K lam α hlam) in
/-- Canonical `K`-linear equivalence `OmegaModule K lam α hlam ≃ₗ[K] Polynomial K`. -/
@[expose] noncomputable def toPolyLinearEquiv :
    OmegaModule K lam α hlam ≃ₗ[K] Polynomial K where
  toFun := toPoly
  invFun := ofPoly
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `toPolyLinearEquiv`. -/
@[simp]
theorem toPolyLinearEquiv_apply (v : OmegaModule K lam α hlam) :
    toPolyLinearEquiv K lam α hlam v = v.toPoly :=
  rfl

/-- Evaluation of the inverse of `toPolyLinearEquiv`. -/
@[simp]
theorem toPolyLinearEquiv_symm_apply (p : Polynomial K) :
    (toPolyLinearEquiv K lam α hlam).symm p = ofPoly p :=
  rfl

/-- `OmegaModule K lam α hlam` is nontrivial. -/
instance instNontrivial : Nontrivial (OmegaModule K lam α hlam) :=
  (toPolyLinearEquiv K lam α hlam).symm.injective.nontrivial

/-- Lie action bracket of `Witt K` on `OmegaModule K lam α hlam`, defined on generators by
`⁅L i, v⁆.toPoly = -(dGenEnd lam α i v.toPoly)`. -/
noncomputable instance instBracket : Bracket (Witt K) (OmegaModule K lam α hlam) :=
  ⟨fun x v ↦ ofPoly (wittModuleMap (Polynomial K) (fun i ↦ -dGenEnd lam α i) x v.toPoly)⟩

/-- Polynomial formula for the Witt bracket on `OmegaModule K lam α hlam`. -/
@[simp]
theorem toPoly_bracket (x : Witt K) (v : OmegaModule K lam α hlam) :
    ⁅x, v⁆.toPoly = wittModuleMap (Polynomial K) (fun i ↦ -dGenEnd lam α i) x v.toPoly := by
  rfl

/-- Action of a basis generator `L i` on `OmegaModule K lam α hlam`. -/
theorem toPoly_bracket_L (i : ℤ) (v : OmegaModule K lam α hlam) :
    ⁅(L i : Witt K), v⁆.toPoly = -(dGenEnd lam α i v.toPoly) := by
  simp

private theorem neg_dGenEnd_bracket (hlam : lam ≠ 0) (i j : ℤ) :
    (-dGenEnd lam α i) ∘ₗ (-dGenEnd lam α j) - (-dGenEnd lam α j) ∘ₗ (-dGenEnd lam α i) =
      ((i - j : ℤ) : K) • (-dGenEnd lam α (i + j)) := by
  have h := dGenEnd_bracket (K := K) hlam α i j
  have hneg : ((j - i : ℤ) : K) = -((i - j : ℤ) : K) := by push_cast; ring
  rw [LinearMap.neg_comp, LinearMap.comp_neg, neg_neg, LinearMap.comp_neg,
    LinearMap.neg_comp, neg_neg, h, hneg, neg_smul, smul_neg]

/-- `LieRingModule (Witt K)` instance on `OmegaModule K lam α hlam`. -/
noncomputable instance instLieRingModule :
    LieRingModule (Witt K) (OmegaModule K lam α hlam) where
  add_lie x y v := OmegaModule.ext <| by simp
  lie_add x u v := OmegaModule.ext <| by simp
  leibniz_lie x y v := OmegaModule.ext <| by
    have hlie := wittModuleMap_lie (Polynomial K) (fun i ↦ -dGenEnd lam α i)
      (neg_dGenEnd_bracket hlam) x y
    have h := LinearMap.congr_fun hlie v.toPoly
    simp only [toPoly_add, toPoly_bracket, LinearMap.sub_apply, LinearMap.comp_apply] at h ⊢
    exact eq_add_of_sub_eq h.symm

/-- `LieModule K (Witt K)` instance on `OmegaModule K lam α hlam`. -/
noncomputable instance instLieModule :
    LieModule K (Witt K) (OmegaModule K lam α hlam) where
  smul_lie c x v := OmegaModule.ext <| by simp
  lie_smul c x v := OmegaModule.ext <| by simp

/-- Action of the negated generator `-L i` on `OmegaModule K lam α hlam`. -/
theorem toPoly_bracket_neg_L (i : ℤ) (v : OmegaModule K lam α hlam) :
    ⁅-(L i : Witt K), v⁆.toPoly = dGenEnd lam α i v.toPoly := by
  simp

/-- Explicit action of `-L i` on the monomial `ofPoly (X ^ n)` in `OmegaModule K lam α hlam`. -/
theorem toPoly_bracket_neg_L_X_pow (i : ℤ) (n : ℕ) :
    (⁅-(L i : Witt K), ofPoly (Polynomial.X ^ n)⁆ : OmegaModule K lam α hlam).toPoly =
      (lam ^ i) •
        ((Polynomial.X - Polynomial.C ((i : K) * α)) * (Polynomial.X - Polynomial.C (i : K)) ^ n) :=
  by rw [toPoly_bracket_neg_L, toPoly_ofPoly, dGenEnd_X_pow]

end Basic

section EnvelopingFree

variable (K : Type*) [Field K] (lam α : K) (hlam : lam ≠ 0)

private noncomputable def equivMvPolynomial :
    OmegaModule K lam α hlam ≃ₗ[K] MvPolynomial Unit K :=
  (toPolyLinearEquiv K lam α hlam).trans
    (MvPolynomial.uniqueAlgEquiv K Unit).symm.toLinearEquiv

private theorem equivMvPolynomial_lie_cartan (k : Unit) (v : OmegaModule K lam α hlam) :
    equivMvPolynomial K lam α hlam
        ⁅((cartanSubalgebraBasis K k : cartanSubalgebra K) : Witt K), v⁆ =
      MvPolynomial.X k * equivMvPolynomial K lam α hlam v := by
  cases k
  have hX : (MvPolynomial.uniqueAlgEquiv K Unit).symm Polynomial.X = MvPolynomial.X () := by
    apply (MvPolynomial.uniqueAlgEquiv K Unit).injective
    simp
  have hzero : dGenEnd lam α 0 v.toPoly = Polynomial.X * v.toPoly := by
    simp [dGenEnd_apply, shiftLinear_apply]
  change (MvPolynomial.uniqueAlgEquiv K Unit).symm
      (⁅((cartanSubalgebraBasis K () : cartanSubalgebra K) : Witt K), v⁆.toPoly) =
    MvPolynomial.X () * (MvPolynomial.uniqueAlgEquiv K Unit).symm v.toPoly
  rw [cartanSubalgebraBasis_apply, toPoly_bracket_neg_L, hzero, map_mul, hX]

/-- `OmegaModule K lam α hlam` is a free module over the universal enveloping algebra
`UniversalEnvelopingAlgebra K (cartanSubalgebra K)`. -/
theorem isFree_cartanSubalgebra :
    let _ : Module (UniversalEnvelopingAlgebra K (cartanSubalgebra K))
        (OmegaModule K lam α hlam) :=
      TauCeti.UniversalEnvelopingAlgebra.asModule K (cartanSubalgebra K)
        (OmegaModule K lam α hlam)
    Module.Free (UniversalEnvelopingAlgebra K (cartanSubalgebra K))
      (OmegaModule K lam α hlam) := by
  let _ := TauCeti.UniversalEnvelopingAlgebra.asModule K (cartanSubalgebra K)
    (OmegaModule K lam α hlam)
  let _ := TauCeti.UniversalEnvelopingAlgebra.isScalarTower_asModule K (cartanSubalgebra K)
    (OmegaModule K lam α hlam)
  exact (LieModule.free_and_finrank_eq_one_of_mvPolynomial_equiv
    (cartanSubalgebraBasis K) (equivMvPolynomial K lam α hlam)
    (equivMvPolynomial_lie_cartan K lam α hlam)).1

/-- `OmegaModule K lam α hlam` has `finrank` equal to `1` over
`UniversalEnvelopingAlgebra K (cartanSubalgebra K)`. -/
theorem finrank_cartanSubalgebra :
    let _ : Module (UniversalEnvelopingAlgebra K (cartanSubalgebra K))
        (OmegaModule K lam α hlam) :=
      TauCeti.UniversalEnvelopingAlgebra.asModule K (cartanSubalgebra K)
        (OmegaModule K lam α hlam)
    Module.finrank (UniversalEnvelopingAlgebra K (cartanSubalgebra K))
      (OmegaModule K lam α hlam) = 1 := by
  let _ := TauCeti.UniversalEnvelopingAlgebra.asModule K (cartanSubalgebra K)
    (OmegaModule K lam α hlam)
  let _ := TauCeti.UniversalEnvelopingAlgebra.isScalarTower_asModule K (cartanSubalgebra K)
    (OmegaModule K lam α hlam)
  exact (LieModule.free_and_finrank_eq_one_of_mvPolynomial_equiv
    (cartanSubalgebraBasis K) (equivMvPolynomial K lam α hlam)
    (equivMvPolynomial_lie_cartan K lam α hlam)).2

/-- `OmegaModule K lam α hlam` has `rank` equal to `1` over
`UniversalEnvelopingAlgebra K (cartanSubalgebra K)`. -/
theorem rank_cartanSubalgebra :
    let _ : Module (UniversalEnvelopingAlgebra K (cartanSubalgebra K))
        (OmegaModule K lam α hlam) :=
      TauCeti.UniversalEnvelopingAlgebra.asModule K (cartanSubalgebra K)
        (OmegaModule K lam α hlam)
    Module.rank (UniversalEnvelopingAlgebra K (cartanSubalgebra K))
      (OmegaModule K lam α hlam) = 1 := by
  let _ := TauCeti.UniversalEnvelopingAlgebra.asModule K (cartanSubalgebra K)
    (OmegaModule K lam α hlam)
  let _ := TauCeti.UniversalEnvelopingAlgebra.isScalarTower_asModule K (cartanSubalgebra K)
    (OmegaModule K lam α hlam)
  have e := LieModule.linearEquivOfMvPolynomialEquiv
    (cartanSubalgebraBasis K) (equivMvPolynomial K lam α hlam)
    (equivMvPolynomial_lie_cartan K lam α hlam)
  have hnt : Nontrivial (UniversalEnvelopingAlgebra K (cartanSubalgebra K)) :=
    UniversalEnvelopingAlgebra.instNontrivial
  dsimp only
  rw [← e.rank_eq, Module.rank_self]

end EnvelopingFree

/-! ### 6. The Proper Nontrivial Submodule at `α = 0` -/

section ReducibleZero

variable {K : Type*} [Field K] (lam : K) (hlam : lam ≠ 0)

/-- At `α = 0`, the subspace `{v | Polynomial.X ∣ v.toPoly}` is a `Witt K`-Lie submodule of
`OmegaModule K lam 0 hlam`. -/
noncomputable def tSubmodule :
    LieSubmodule K (Witt K) (OmegaModule K lam 0 hlam) where
  carrier := {v | Polynomial.X ∣ v.toPoly}
  zero_mem' := dvd_zero Polynomial.X
  add_mem' {u v} hu hv := dvd_add hu hv
  smul_mem' c {v} hv := by
    change Polynomial.X ∣ c • v.toPoly
    rw [Polynomial.smul_eq_C_mul]
    exact dvd_mul_of_dvd_right hv _
  lie_mem {x v} _ := by
    let S : Submodule K (Polynomial K) :=
      { carrier := {f | Polynomial.X ∣ f}
        zero_mem' := dvd_zero Polynomial.X
        add_mem' := fun ha hb ↦ dvd_add ha hb
        smul_mem' := fun c f ha ↦ by
          change Polynomial.X ∣ c • f
          rw [Polynomial.smul_eq_C_mul]
          exact dvd_mul_of_dvd_right ha _ }
    let g : Witt K →ₗ[K] Polynomial K :=
      { toFun := fun y ↦ wittModuleMap (Polynomial K) (fun i ↦ -dGenEnd lam 0 i) y v.toPoly
        map_add' := fun y₁ y₂ ↦ by simp
        map_smul' := fun c y ↦ by simp }
    have hg : g x ∈ S := by
      rw [← sum_L_eq x, map_finsuppSum]
      refine Submodule.sum_mem S fun i _ ↦ ?_
      dsimp only
      rw [map_smul]
      refine S.smul_mem _ ?_
      change Polynomial.X ∣ g (L i)
      simp only [g, LinearMap.coe_mk, AddHom.coe_mk, wittModuleMap_L, LinearMap.neg_apply,
        dGenEnd_apply, mul_zero, Polynomial.C_0, sub_zero, Polynomial.smul_eq_C_mul]
      exact dvd_neg.mpr (dvd_mul_of_dvd_right (dvd_mul_right Polynomial.X _) _)
    exact hg

/-- Membership in `OmegaModule.tSubmodule lam hlam` means `Polynomial.X ∣ v.toPoly`. -/
@[simp]
theorem mem_tSubmodule_iff {v : OmegaModule K lam 0 hlam} :
    v ∈ tSubmodule lam hlam ↔ Polynomial.X ∣ v.toPoly := by
  rfl

/-- `OmegaModule.tSubmodule lam hlam` is nonzero (`ofPoly X` lies in it). -/
theorem tSubmodule_ne_bot : tSubmodule lam hlam ≠ ⊥ := by
  intro hbot
  have hmem : (ofPoly Polynomial.X : OmegaModule K lam 0 hlam) ∈ tSubmodule lam hlam :=
    dvd_refl Polynomial.X
  rw [hbot, LieSubmodule.mem_bot] at hmem
  have hX := congrArg toPoly hmem
  simp only [toPoly_ofPoly, toPoly_zero] at hX
  exact Polynomial.X_ne_zero hX

/-- `OmegaModule.tSubmodule lam hlam` is proper (`ofPoly 1` does not lie in it). -/
theorem tSubmodule_ne_top : tSubmodule lam hlam ≠ ⊤ := by
  intro htop
  have hmem : (ofPoly 1 : OmegaModule K lam 0 hlam) ∈ tSubmodule lam hlam := by
    rw [htop]
    trivial
  rw [mem_tSubmodule_iff, toPoly_ofPoly] at hmem
  obtain ⟨q, hq⟩ := hmem
  have hev := congrArg (Polynomial.eval 0) hq
  simp at hev

end ReducibleZero

end OmegaModule

/-! ### 7. Non-Degenerate Rational Witness -/

/-- Non-degenerate concrete witness over `ℚ`: for `(λ, α) = (2, 3)` and `(2, 0)`,
`OmegaModule` is free of rank `1` and `finrank = 1` over `U(cartanSubalgebra ℚ)`, has nontrivial
`Witt ℚ`-action (`⁅-L 1, X⁆ = 2 (X - 3)(X - 1) ≠ 0`), and at `α = 0` possesses the proper nonzero
submodule `OmegaModule.tSubmodule 2 _`. -/
theorem omegaModule_rat_witness :
    let h2 : (2 : ℚ) ≠ 0 := by norm_num;
    (let _ := TauCeti.UniversalEnvelopingAlgebra.asModule ℚ (cartanSubalgebra ℚ)
        (OmegaModule ℚ 2 3 h2);
      Module.Free (UniversalEnvelopingAlgebra ℚ (cartanSubalgebra ℚ))
        (OmegaModule ℚ 2 3 h2) ∧
      Module.finrank (UniversalEnvelopingAlgebra ℚ (cartanSubalgebra ℚ))
        (OmegaModule ℚ 2 3 h2) = 1 ∧
      Module.rank (UniversalEnvelopingAlgebra ℚ (cartanSubalgebra ℚ))
        (OmegaModule ℚ 2 3 h2) = 1) ∧
    (⁅-(L 1 : Witt ℚ),
        (OmegaModule.ofPoly Polynomial.X : OmegaModule ℚ 2 3 h2)⁆ ≠ 0) ∧
    (OmegaModule.tSubmodule (2 : ℚ) h2 ≠ ⊥ ∧
      OmegaModule.tSubmodule (2 : ℚ) h2 ≠ ⊤) := by
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  refine ⟨⟨OmegaModule.isFree_cartanSubalgebra ℚ 2 3 h2,
      OmegaModule.finrank_cartanSubalgebra ℚ 2 3 h2,
      OmegaModule.rank_cartanSubalgebra ℚ 2 3 h2⟩, ?_,
    OmegaModule.tSubmodule_ne_bot 2 h2, OmegaModule.tSubmodule_ne_top 2 h2⟩
  intro hzero
  have hev := congrArg (fun v : OmegaModule ℚ 2 3 h2 ↦ v.toPoly.eval 0) hzero
  simp only [OmegaModule.toPoly_bracket_neg_L, dGenEnd_apply, OmegaModule.toPoly_ofPoly,
    shiftLinear_apply, Polynomial.X_comp, OmegaModule.toPoly_zero, Polynomial.eval_zero] at hev
  norm_num at hev

end LieAlgebra.Witt
