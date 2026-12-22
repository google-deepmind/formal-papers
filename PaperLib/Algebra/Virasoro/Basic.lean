module

public import Mathlib.Algebra.Lie.Solvable

/-!
# The Virasoro Lie Algebra and Its Triangular Decomposition

Constructs `LieAlgebra.Virasoro K` as a `K`-module over any commutative ring `K` and as a Lie
algebra over any `ℚ`-algebra `K`, together with its generators, canonical basis, center,
perfectness, triangular decomposition, subalgebra bases, and Lie generation.

## Main declarations

* `LieAlgebra.Virasoro`, `d`, `c`, `L`, `ofFinsuppLinearEquiv`, `basis`, `instModuleFree`,
  `eq_sum_d_add_smul_c`, `linearMap_ext_d_c`: carrier `(ℤ →₀ K) × K`, generators, and basis.
* `centralCoeff`, `centralCoeff_neg`, `centralCoeff_jacobi`, `instLieRing`, `instLieAlgebra`,
  `lie_d`, `lie_L`, `mem_center_iff`, `c_mem_center`, `derivedSeries_one_eq_top`: Virasoro
  2-cocycle, Lie algebra structure, center, and perfectness.
* `negSubalgebra`, `zeroSubalgebra`, `posSubalgebra`, `borelSubalgebra`,
  `instIsLieAbelianZeroSubalgebra`, `borelSubalgebra_toSubmodule`,
  `disjoint_zeroSubalgebra_posSubalgebra`, `isCompl_negSubalgebra_borelSubalgebra`,
  `bracket_borel_mem_pos`: triangular decomposition.
* `zeroSubalgebraBasis`, `negSubalgebraBasis`, `posSubalgebraBasis`, `borelSubalgebraBasis`,
  `posSubalgebra_eq_lieSpan_one_two`, `negSubalgebra_eq_lieSpan_neg_one_neg_two`,
  `zeroSubalgebra_toSubmodule_eq_span`: subalgebra bases, freeness, and generation.

## References

* Priyanshu Chakraborty, Punita Batra, *A class of irreducible modules for loop-Virasoro
  algebras*, arXiv:2112.13525 (2021) (source licensed under CC0 1.0).
-/

public section

namespace LieAlgebra

/-- The Virasoro algebra over a commutative ring `K`, realized as `(ℤ →₀ K) × K`, where `mode n`
is the coefficient of the Witt mode `d_n` and `central` is the coefficient of `C`. -/
@[ext]
structure Virasoro (K : Type*) [CommRing K] where
  /-- Coefficient function on the Witt modes `d_n` (`n ∈ ℤ`). -/
  mode : ℤ →₀ K
  /-- Coefficient of the central element `C`. -/
  central : K

namespace Virasoro

/-! ### 1. Carrier, Module Structure, Generators, and Canonical Basis -/

section LinearStructure

variable {K : Type*} [CommRing K]

/-- Componentwise additive commutative group structure on `LieAlgebra.Virasoro K`. -/
noncomputable instance instAddCommGroup : AddCommGroup (Virasoro K) where
  zero := ⟨0, 0⟩; add x y := ⟨x.mode + y.mode, x.central + y.central⟩
  neg x := ⟨-x.mode, -x.central⟩; sub x y := ⟨x.mode - y.mode, x.central - y.central⟩
  nsmul n x := ⟨n • x.mode, n • x.central⟩; zsmul z x := ⟨z • x.mode, z • x.central⟩
  add_assoc _ _ _ := Virasoro.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := Virasoro.ext (zero_add _) (zero_add _)
  add_zero _ := Virasoro.ext (add_zero _) (add_zero _)
  nsmul_zero _ := Virasoro.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := Virasoro.ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' _ := Virasoro.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' _ _ := Virasoro.ext (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := Virasoro.ext (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := Virasoro.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := Virasoro.ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := Virasoro.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

/-- Inhabited instance on `LieAlgebra.Virasoro K`, given by `0`. -/
noncomputable instance instInhabited : Inhabited (Virasoro K) := ⟨0⟩

/-- Componentwise `K`-module structure on `LieAlgebra.Virasoro K`. -/
noncomputable instance instModule : Module K (Virasoro K) where
  smul r x := ⟨r • x.mode, r • x.central⟩
  one_smul _ := Virasoro.ext (one_smul _ _) (one_smul _ _)
  mul_smul _ _ _ := Virasoro.ext (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := Virasoro.ext (smul_zero _) (smul_zero _)
  smul_add _ _ _ := Virasoro.ext (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := Virasoro.ext (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := Virasoro.ext (zero_smul _ _) (zero_smul _ _)

@[simp, grind =] theorem zero_mode : (0 : Virasoro K).mode = 0 := by rfl

@[simp, grind =] theorem zero_central : (0 : Virasoro K).central = 0 := by rfl

@[simp, grind =] theorem add_mode (x y : Virasoro K) : (x + y).mode = x.mode + y.mode := by rfl

@[simp, grind =] theorem add_central (x y : Virasoro K) :
    (x + y).central = x.central + y.central := by rfl

@[simp, grind =] theorem neg_mode (x : Virasoro K) : (-x).mode = -x.mode := by rfl

@[simp, grind =] theorem neg_central (x : Virasoro K) : (-x).central = -x.central := by rfl

@[simp, grind =] theorem sub_mode (x y : Virasoro K) : (x - y).mode = x.mode - y.mode := by rfl

@[simp, grind =] theorem sub_central (x y : Virasoro K) :
    (x - y).central = x.central - y.central := by rfl

@[simp, grind =] theorem smul_mode (r : K) (x : Virasoro K) : (r • x).mode = r • x.mode := by rfl

@[simp, grind =] theorem smul_central (r : K) (x : Virasoro K) :
    (r • x).central = r • x.central := by rfl

@[simp, grind =] theorem nsmul_mode (n : ℕ) (x : Virasoro K) : (n • x).mode = n • x.mode := by rfl

@[simp, grind =] theorem nsmul_central (n : ℕ) (x : Virasoro K) :
    (n • x).central = n • x.central := by rfl

@[simp, grind =] theorem zsmul_mode (z : ℤ) (x : Virasoro K) : (z • x).mode = z • x.mode := by rfl

@[simp, grind =] theorem zsmul_central (z : ℤ) (x : Virasoro K) :
    (z • x).central = z • x.central := by rfl

variable (K)

/-- The `n`-th Witt mode generator `d_n` (`n ∈ ℤ`) of `LieAlgebra.Virasoro K`. -/
noncomputable def d (n : ℤ) : Virasoro K := ⟨Finsupp.single n 1, 0⟩

/-- Definitional formula for `LieAlgebra.Virasoro.d`. -/
theorem d_def (n : ℤ) : d K n = ⟨Finsupp.single n 1, 0⟩ := by rfl

@[simp, grind =] theorem d_mode (n : ℤ) : (d K n).mode = Finsupp.single n 1 := by rfl

@[simp, grind =] theorem d_central (n : ℤ) : (d K n).central = 0 := by rfl

/-- The canonical central element `C` of `LieAlgebra.Virasoro K`. -/
def c : Virasoro K := ⟨0, 1⟩

/-- Definitional formula for `LieAlgebra.Virasoro.c`. -/
theorem c_def : c K = ⟨0, 1⟩ := by rfl

@[simp, grind =] theorem c_mode : (c K).mode = 0 := by rfl

@[simp, grind =] theorem c_central : (c K).central = 1 := by rfl

/-- The physics-convention Virasoro generator `L_n = -d_n` (`n ∈ ℤ`). -/
noncomputable def L (n : ℤ) : Virasoro K := -d K n

/-- Definitional formula `L K n = -d K n`. -/
theorem L_def (n : ℤ) : L K n = -d K n := by rfl

@[simp, grind =] theorem L_mode (n : ℤ) : (L K n).mode = -Finsupp.single n 1 := by rfl

@[simp, grind =] theorem L_central (n : ℤ) : (L K n).central = 0 := by
  rw [L_def, neg_central, d_central, neg_zero]

@[simp, grind =] theorem neg_L (n : ℤ) : -L K n = d K n := by rw [L_def, neg_neg]

/-- Canonical `K`-linear equivalence `((ℤ →₀ K) × K) ≃ₗ[K] Virasoro K`. -/
def ofFinsuppLinearEquiv : ((ℤ →₀ K) × K) ≃ₗ[K] Virasoro K where
  toFun p := ⟨p.1, p.2⟩; invFun x := (x.mode, x.central)
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp, grind =] theorem ofFinsuppLinearEquiv_apply (p : (ℤ →₀ K) × K) :
    ofFinsuppLinearEquiv K p = ⟨p.1, p.2⟩ := by rfl

@[simp, grind =] theorem ofFinsuppLinearEquiv_symm_apply (x : Virasoro K) :
    (ofFinsuppLinearEquiv K).symm x = (x.mode, x.central) := by rfl

private noncomputable def prodOptionBasis (α : Type*) : Module.Basis (Option α) K ((α →₀ K) × K) :=
  ((Finsupp.basisSingleOne (R := K) (ι := α)).prod
    (Module.Basis.singleton Unit K)).reindex (Equiv.optionEquivSumPUnit.{0} α).symm

/-- Canonical `K`-basis of `LieAlgebra.Virasoro K` indexed by `Option ℤ`, sending `some n ↦ d K n`
and `none ↦ c K`. -/
noncomputable def basis : Module.Basis (Option ℤ) K (Virasoro K) :=
  (prodOptionBasis K ℤ).map (ofFinsuppLinearEquiv K)

@[simp, grind =] theorem basis_some (n : ℤ) : basis K (some n) = d K n := by
  simp [basis, prodOptionBasis, d_def]

@[simp, grind =] theorem basis_none : basis K none = c K := by
  simp [basis, prodOptionBasis, c_def]

@[simp, grind =] theorem basis_repr_some (x : Virasoro K) (n : ℤ) :
    (basis K).repr x (some n) = x.mode n := by simp [basis, prodOptionBasis]

@[simp, grind =] theorem basis_repr_none (x : Virasoro K) :
    (basis K).repr x none = x.central := by simp [basis, prodOptionBasis]

/-- `LieAlgebra.Virasoro K` is a free `K`-module. -/
instance instModuleFree : Module.Free K (Virasoro K) := Module.Free.of_basis (basis K)

/-- `LieAlgebra.Virasoro K` is nontrivial whenever `K` is nontrivial. -/
instance instNontrivial [Nontrivial K] : Nontrivial (Virasoro K) :=
  ⟨⟨c K, 0, fun h ↦ one_ne_zero (congrArg Virasoro.central h)⟩⟩

variable {K}

private lemma mode_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Virasoro K) :
    (∑ i ∈ s, f i).mode = ∑ i ∈ s, (f i).mode :=
  map_sum ((LinearMap.fst K (ℤ →₀ K) K).toAddMonoidHom.comp
    (ofFinsuppLinearEquiv K).symm.toAddMonoidHom) f s

private lemma central_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Virasoro K) :
    (∑ i ∈ s, f i).central = ∑ i ∈ s, (f i).central :=
  map_sum ((LinearMap.snd K (ℤ →₀ K) K).toAddMonoidHom.comp
    (ofFinsuppLinearEquiv K).symm.toAddMonoidHom) f s

private lemma eq_mode_zero_smul_d_add_central_smul_c {x : Virasoro K}
    (hx : ∀ n : ℤ, n ≠ 0 → x.mode n = 0) :
    x = x.mode 0 • d K 0 + x.central • c K := by
  refine Virasoro.ext (Finsupp.ext fun n ↦ ?_) (by simp)
  by_cases hn : n = 0
  · subst hn; simp
  · simp [hx n hn, Finsupp.single_eq_of_ne hn]

/-- Every element `x : Virasoro K` decomposes uniquely as a finite `K`-linear combination of Witt
modes `d K n` plus `x.central • c K`. -/
theorem eq_sum_d_add_smul_c (x : Virasoro K) :
    x = x.mode.sum (fun n r ↦ r • d K n) + x.central • c K := by
  refine Virasoro.ext ?_ ?_
  · rw [add_mode, smul_mode, c_mode, smul_zero, add_zero, Finsupp.sum, mode_finset_sum]
    conv_lhs => rw [← Finsupp.sum_single x.mode, Finsupp.sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [smul_mode, d_mode, Finsupp.smul_single, smul_eq_mul, mul_one]
  · rw [add_central, smul_central, c_central, smul_eq_mul, mul_one, Finsupp.sum,
      central_finset_sum]; simp

/-- Two `K`-linear maps out of `LieAlgebra.Virasoro K` are equal if they agree on every Witt mode
`d K n` and on the central element `c K`. -/
theorem linearMap_ext_d_c {M : Type*} [AddCommMonoid M] [Module K M] {f g : Virasoro K →ₗ[K] M}
    (hd : ∀ n : ℤ, f (d K n) = g (d K n)) (hc : f (c K) = g (c K)) : f = g := by
  apply (basis K).ext; rintro (_ | n) <;> simp [*]

end LinearStructure

/-! ### 2. Rational Virasoro 2-Cocycle and Lie Algebra Structure -/

section CentralCoeff

/-- The rational Virasoro central-extension 2-cocycle scalar `(m^3 - m) / 12`. -/
def centralCoeff (m : ℤ) : ℚ := ((m : ℚ) ^ 3 - m) / 12

/-- Definitional formula for `LieAlgebra.Virasoro.centralCoeff`. -/
theorem centralCoeff_def (m : ℤ) : centralCoeff m = ((m : ℚ) ^ 3 - m) / 12 := by rfl

@[simp, grind =] theorem centralCoeff_zero : centralCoeff 0 = 0 := by
  rw [centralCoeff_def]; norm_num

@[simp, grind =] theorem centralCoeff_one : centralCoeff 1 = 0 := by
  rw [centralCoeff_def]; norm_num

@[simp, grind =] theorem centralCoeff_neg_one : centralCoeff (-1) = 0 := by
  rw [centralCoeff_def]; norm_num

@[simp, grind =] theorem centralCoeff_two : centralCoeff 2 = 1 / 2 := by
  rw [centralCoeff_def]; norm_num

@[simp, grind =] theorem centralCoeff_neg_two : centralCoeff (-2) = -(1 / 2) := by
  rw [centralCoeff_def]; norm_num

/-- Antisymmetry of the Virasoro 2-cocycle scalar: `centralCoeff (-m) = -centralCoeff m`. -/
theorem centralCoeff_neg (m : ℤ) : centralCoeff (-m) = -centralCoeff m := by
  rw [centralCoeff_def, centralCoeff_def]; push_cast; ring

/-- Cyclic 2-cocycle (Jacobi) identity for `centralCoeff`: whenever `m + n + k = 0`,
`(n - k) * centralCoeff m + (k - m) * centralCoeff n + (m - n) * centralCoeff k = 0`. -/
theorem centralCoeff_jacobi {m n k : ℤ} (h : m + n + k = 0) :
    (n - k : ℚ) * centralCoeff m + (k - m : ℚ) * centralCoeff n +
      (m - n : ℚ) * centralCoeff k = 0 := by
  have hk : (k : ℚ) = -m - n := by exact_mod_cast (show k = -m - n by omega)
  rw [centralCoeff_def, centralCoeff_def, centralCoeff_def, hk]; ring

end CentralCoeff

section LieStructure

variable {K : Type*} [CommRing K] [Algebra ℚ K]

private lemma inv_rat_smul_int_smul {M : Type*} [AddCommGroup M] [Module K M]
    {a : ℤ} (ha : a ≠ 0) (v : M) : algebraMap ℚ K ((a : ℚ)⁻¹) • (a • v) = v := by
  rw [← Int.cast_smul_eq_zsmul K a v, smul_smul, ← map_intCast (algebraMap ℚ K) a,
    ← map_mul, inv_mul_cancel₀ (Int.cast_ne_zero.mpr ha), map_one, one_smul]

/-- The Virasoro Lie bracket on `LieAlgebra.Virasoro K` over any `ℚ`-algebra `K`. -/
noncomputable instance instBracket : Bracket (Virasoro K) (Virasoro K) where
  bracket x y :=
    ⟨x.mode.sum fun m a ↦
        y.mode.sum fun n b ↦ ((n - m : ℤ) • (a * b)) • Finsupp.single (m + n) 1,
      x.mode.sum fun m a ↦ (a * y.mode (-m)) * algebraMap ℚ K (centralCoeff m)⟩

/-- Mode component of the Virasoro Lie bracket `⁅x, y⁆`. -/
theorem lie_mode (x y : Virasoro K) :
    (⁅x, y⁆).mode =
      x.mode.sum fun m a ↦
        y.mode.sum fun n b ↦ ((n - m : ℤ) • (a * b)) • Finsupp.single (m + n) 1 := by rfl

/-- Central component of the Virasoro Lie bracket `⁅x, y⁆`. -/
theorem lie_central (x y : Virasoro K) :
    (⁅x, y⁆).central =
      x.mode.sum fun m a ↦ (a * y.mode (-m)) * algebraMap ℚ K (centralCoeff m) := by rfl

private lemma bracket_add_left (x y z : Virasoro K) : ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆ := by
  refine Virasoro.ext ?_ ?_
  · rw [lie_mode, add_mode, add_mode, lie_mode, lie_mode]
    refine Finsupp.sum_add_index' (fun _ ↦ by simp) fun _ _ _ ↦ ?_
    rw [← Finsupp.sum_add]
    exact Finsupp.sum_congr fun _ _ ↦ by rw [add_mul, smul_add, add_smul]
  · rw [lie_central, add_mode, add_central, lie_central, lie_central]
    exact Finsupp.sum_add_index' (fun _ ↦ by simp) fun _ _ _ ↦ by ring

private lemma bracket_add_right (x y z : Virasoro K) : ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆ := by
  refine Virasoro.ext ?_ ?_
  · rw [lie_mode, add_mode, add_mode, lie_mode, lie_mode, ← Finsupp.sum_add]
    exact Finsupp.sum_congr fun _ _ ↦ Finsupp.sum_add_index' (fun _ ↦ by simp) fun _ _ _ ↦ by
      rw [mul_add, smul_add, add_smul]
  · rw [lie_central, add_mode, add_central, lie_central, lie_central, ← Finsupp.sum_add]
    exact Finsupp.sum_congr fun _ _ ↦ by rw [add_apply]; ring

private lemma bracket_smul_left (r : K) (x y : Virasoro K) : ⁅r • x, y⁆ = r • ⁅x, y⁆ := by
  refine Virasoro.ext ?_ ?_
  · rw [lie_mode, smul_mode, smul_mode, lie_mode, Finsupp.smul_sum,
      Finsupp.sum_smul_index' (g := x.mode) (fun _ ↦ by simp)]
    refine Finsupp.sum_congr fun m _ ↦ ?_; rw [Finsupp.smul_sum]
    exact Finsupp.sum_congr fun n _ ↦ by
      rw [smul_eq_mul, mul_assoc, ← smul_eq_mul r, smul_comm (n - m : ℤ) r, smul_assoc]
  · rw [lie_central, smul_mode, smul_central, lie_central, Finsupp.smul_sum,
      Finsupp.sum_smul_index' (g := x.mode) (fun _ ↦ by simp)]
    exact Finsupp.sum_congr fun _ _ ↦ by simp only [smul_eq_mul]; ring

private lemma bracket_smul_right (r : K) (x y : Virasoro K) : ⁅x, r • y⁆ = r • ⁅x, y⁆ := by
  refine Virasoro.ext ?_ ?_
  · rw [lie_mode, smul_mode, smul_mode, lie_mode, Finsupp.smul_sum]
    refine Finsupp.sum_congr fun m _ ↦ ?_
    rw [Finsupp.smul_sum, Finsupp.sum_smul_index' (g := y.mode) (fun _ ↦ by simp)]
    exact Finsupp.sum_congr fun n _ ↦ by
      rw [smul_eq_mul, ← mul_left_comm r (x.mode m) (y.mode n), ← smul_eq_mul r,
        smul_comm (n - m : ℤ) r, smul_assoc]
  · rw [lie_central, smul_mode, smul_central, lie_central, Finsupp.smul_sum]
    exact Finsupp.sum_congr fun _ _ ↦ by simp only [smul_apply, smul_eq_mul]; ring

private noncomputable def adLeft (x : Virasoro K) : Virasoro K →ₗ[K] Virasoro K where
  toFun y := ⁅x, y⁆; map_add' := bracket_add_right x; map_smul' r y := bracket_smul_right r x y

private noncomputable def adRight (y : Virasoro K) : Virasoro K →ₗ[K] Virasoro K where
  toFun x := ⁅x, y⁆
  map_add' x₁ x₂ := bracket_add_left x₁ x₂ y; map_smul' r x := bracket_smul_left r x y

private lemma bracket_zero_left (y : Virasoro K) : ⁅(0 : Virasoro K), y⁆ = 0 :=
  (adRight y).map_zero

private lemma bracket_zero_right (x : Virasoro K) : ⁅x, (0 : Virasoro K)⁆ = 0 :=
  (adLeft x).map_zero

private lemma bracket_d_d (m n : ℤ) :
    ⁅d K m, d K n⁆ = (n - m) • d K (m + n) +
      if m + n = 0 then algebraMap ℚ K (centralCoeff m) • c K else 0 := by
  refine Virasoro.ext ?_ ?_
  · rw [lie_mode, d_mode, d_mode, Finsupp.sum_single_index (by simp),
      Finsupp.sum_single_index (by simp), mul_one, add_mode, zsmul_mode, d_mode,
      show (if m + n = 0 then algebraMap ℚ K (centralCoeff m) • c K else 0).mode = 0 by
        split_ifs <;> simp, add_zero, smul_assoc, one_smul]
  · rw [lie_central, d_mode, d_mode, Finsupp.sum_single_index (by simp), one_mul, add_central,
      zsmul_central, d_central, smul_zero, zero_add]
    by_cases hmn : m + n = 0
    · simp [show n = -m by omega]
    · simp [hmn, Finsupp.single_eq_of_ne (show -m ≠ n by omega)]

private lemma bracket_c_left (x : Virasoro K) : ⁅c K, x⁆ = 0 :=
  Virasoro.ext (by rw [lie_mode, c_mode, Finsupp.sum_zero_index, zero_mode])
    (by rw [lie_central, c_mode, Finsupp.sum_zero_index, zero_central])

private lemma bracket_c_right (x : Virasoro K) : ⁅x, c K⁆ = 0 :=
  Virasoro.ext
    (by rw [lie_mode, c_mode, zero_mode, Finsupp.sum]
        exact Finset.sum_eq_zero fun _ _ ↦ Finsupp.sum_zero_index)
    (by rw [lie_central, c_mode, zero_central, Finsupp.sum]
        exact Finset.sum_eq_zero fun _ _ ↦ by simp)

private lemma bracket_skew (x y : Virasoro K) : ⁅x, y⁆ = -⁅y, x⁆ := by
  suffices adRight y = -adLeft y from LinearMap.congr_fun this x
  refine linearMap_ext_d_c (fun m ↦ ?_)
    (by change ⁅c K, y⁆ = -⁅y, c K⁆; simp [bracket_c_left, bracket_c_right])
  suffices adLeft (d K m) = -adRight (d K m) from LinearMap.congr_fun this y
  refine linearMap_ext_d_c (fun n ↦ ?_)
    (by change ⁅d K m, c K⁆ = -⁅c K, d K m⁆; simp [bracket_c_left, bracket_c_right])
  change ⁅d K m, d K n⁆ = -⁅d K n, d K m⁆
  rw [bracket_d_d, bracket_d_d, neg_add, add_comm n m]
  congr 1
  · rw [← neg_smul, neg_sub]
  · by_cases hmn : m + n = 0
    · simp [show n = -m by omega, centralCoeff_neg]
    · simp [hmn]

private lemma bracket_self (x : Virasoro K) : ⁅x, x⁆ = 0 := by
  have h2 : (2 : ℤ) • ⁅x, x⁆ = 0 := by
    rw [two_zsmul]; conv_rhs => rw [← add_neg_cancel ⁅x, x⁆]
    exact congrArg (⁅x, x⁆ + ·) (bracket_skew x x)
  rw [← inv_rat_smul_int_smul (K := K) (by norm_num : (2 : ℤ) ≠ 0) ⁅x, x⁆, h2, smul_zero]

private lemma bracket_d_d_d (m n k : ℤ) :
    ⁅d K m, ⁅d K n, d K k⁆⁆ = ⁅⁅d K m, d K n⁆, d K k⁆ + ⁅d K n, ⁅d K m, d K k⁆⁆ := by
  have hzL : ∀ (a : ℤ) (u v : Virasoro K), ⁅a • u, v⁆ = a • ⁅u, v⁆ := fun a u v ↦ by
    rw [← Int.cast_smul_eq_zsmul K, bracket_smul_left, Int.cast_smul_eq_zsmul]
  have hzR : ∀ (a : ℤ) (u v : Virasoro K), ⁅u, a • v⁆ = a • ⁅u, v⁆ := fun a u v ↦ by
    rw [← Int.cast_smul_eq_zsmul K, bracket_smul_right, Int.cast_smul_eq_zsmul]
  have hcR : ∀ (p : Prop) [Decidable p] (q : ℚ) (u : Virasoro K),
      ⁅u, if p then algebraMap ℚ K q • c K else 0⁆ = 0 := fun _ _ _ _ ↦ by
    split_ifs <;> simp [bracket_smul_right, bracket_c_right, bracket_zero_right]
  have hcL : ∀ (p : Prop) [Decidable p] (q : ℚ) (u : Virasoro K),
      ⁅if p then algebraMap ℚ K q • c K else 0, u⁆ = 0 := fun _ _ _ _ ↦ by
    split_ifs <;> simp [bracket_smul_left, bracket_c_left, bracket_zero_left]
  rw [bracket_d_d n k, bracket_add_right, hcR, add_zero, hzR, bracket_d_d m (n + k),
    bracket_d_d m n, bracket_add_left, hcL, add_zero, hzL, bracket_d_d (m + n) k,
    bracket_d_d m k, bracket_add_right, hcR, add_zero, hzR, bracket_d_d n (m + k),
    smul_add, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
    show m + (n + k) = m + n + k by omega, show n + (m + k) = m + n + k by omega,
    add_add_add_comm, ← add_smul]
  congr 1
  · congr 1; ring
  · by_cases hsum : m + n + k = 0
    · simp only [hsum, ↓reduceIte]
      have hrat : ∀ (a : ℤ) (q : ℚ),
          a • (algebraMap ℚ K q • c K) = algebraMap ℚ K ((a : ℚ) * q) • c K := fun a q ↦ by
        rw [← Int.cast_smul_eq_zsmul K, smul_smul, ← map_intCast (algebraMap ℚ K) a, ← map_mul]
      rw [hrat, hrat, hrat, ← add_smul, ← map_add]; congr 2
      have hjac := centralCoeff_jacobi hsum
      rw [show m + n = -k by omega, centralCoeff_neg]; push_cast; linarith
    · simp [hsum]

private lemma bracket_leibniz (x y z : Virasoro K) :
    ⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆ := by
  suffices adRight ⁅y, z⁆ = (adRight z).comp (adRight y) + (adLeft y).comp (adRight z) from
    LinearMap.congr_fun this x
  refine linearMap_ext_d_c (fun m ↦ ?_) (by
    change ⁅c K, ⁅y, z⁆⁆ = ⁅⁅c K, y⁆, z⁆ + ⁅y, ⁅c K, z⁆⁆
    rw [bracket_c_left, bracket_c_left, bracket_c_left, bracket_zero_left, bracket_zero_right,
      add_zero])
  suffices (adLeft (d K m)).comp (adRight z) =
      (adRight z).comp (adLeft (d K m)) + adRight ⁅d K m, z⁆ from LinearMap.congr_fun this y
  refine linearMap_ext_d_c (fun n ↦ ?_) (by
    change ⁅d K m, ⁅c K, z⁆⁆ = ⁅⁅d K m, c K⁆, z⁆ + ⁅c K, ⁅d K m, z⁆⁆
    rw [bracket_c_left, bracket_c_right, bracket_c_left, bracket_zero_right, bracket_zero_left,
      add_zero])
  suffices (adLeft (d K m)).comp (adLeft (d K n)) =
      adLeft ⁅d K m, d K n⁆ + (adLeft (d K n)).comp (adLeft (d K m)) from LinearMap.congr_fun this z
  refine linearMap_ext_d_c (fun k ↦ bracket_d_d_d m n k) (by
    change ⁅d K m, ⁅d K n, c K⁆⁆ = ⁅⁅d K m, d K n⁆, c K⁆ + ⁅d K n, ⁅d K m, c K⁆⁆
    rw [bracket_c_right, bracket_c_right, bracket_c_right, bracket_zero_right, bracket_zero_right,
      add_zero])

/-- `LieRing` structure on `LieAlgebra.Virasoro K` over any `ℚ`-algebra `K`. -/
noncomputable instance instLieRing : LieRing (Virasoro K) where
  add_lie x y z := by exact bracket_add_left x y z
  lie_add x y z := by exact bracket_add_right x y z
  lie_self x := by exact bracket_self x
  leibniz_lie x y z := by exact bracket_leibniz x y z

/-- `LieAlgebra K` structure on `LieAlgebra.Virasoro K` over any `ℚ`-algebra `K`. -/
noncomputable instance instLieAlgebra : LieAlgebra K (Virasoro K) where
  lie_smul r x y := by exact bracket_smul_right r x y

@[simp, grind =] theorem lie_c_left (x : Virasoro K) : ⁅c K, x⁆ = 0 := bracket_c_left x

@[simp, grind =] theorem lie_c_right (x : Virasoro K) : ⁅x, c K⁆ = 0 := bracket_c_right x

variable (K)

/-- Commutation relation of Witt generators `d_m` and `d_n` in `LieAlgebra.Virasoro K`. -/
@[simp, grind =] theorem lie_d (m n : ℤ) :
    ⁅d K m, d K n⁆ = (n - m) • d K (m + n) +
      if m + n = 0 then algebraMap ℚ K (centralCoeff m) • c K else 0 := bracket_d_d m n

/-- Commutation relation of Witt generators `d_m` and `d_n` when `m + n ≠ 0`. -/
theorem lie_d_of_add_ne_zero {m n : ℤ} (h : m + n ≠ 0) :
    ⁅d K m, d K n⁆ = (n - m) • d K (m + n) := by simp [lie_d, h]

/-- Commutation relation of opposite Witt generators `d_m` and `d_{-m}`. -/
@[grind =] theorem lie_d_neg (m : ℤ) :
    ⁅d K m, d K (-m)⁆ = (-2 * m) • d K 0 + algebraMap ℚ K (centralCoeff m) • c K := by
  rw [lie_d]; simp only [add_neg_cancel, ↓reduceIte]; congr 2; ring

/-- `d_0` acts on `d_n` with eigenvalue `n`. -/
@[grind =] theorem lie_d_zero_d (n : ℤ) : ⁅d K 0, d K n⁆ = n • d K n := by
  rw [lie_d, sub_zero, zero_add, centralCoeff_zero, map_zero, zero_smul, ite_self, add_zero]

/-- Every Witt generator `d_n` commutes on the left with the central element `C`. -/
@[grind =] theorem lie_d_c (n : ℤ) : ⁅d K n, c K⁆ = 0 := lie_c_right (d K n)

/-- Every Witt generator `d_n` commutes on the right with the central element `C`. -/
@[grind =] theorem lie_c_d (n : ℤ) : ⁅c K, d K n⁆ = 0 := lie_c_left (d K n)

/-- Physics-convention Virasoro commutation relation for `L_m = -d_m` and `L_n = -d_n`. -/
@[simp, grind =] theorem lie_L (m n : ℤ) :
    ⁅L K m, L K n⁆ = (m - n) • L K (m + n) +
      if m + n = 0 then algebraMap ℚ K (centralCoeff m) • c K else 0 := by
  rw [L_def, L_def, L_def, neg_lie, lie_neg, neg_neg, lie_d]
  congr 1; rw [smul_neg, ← neg_smul, neg_sub]

variable {K}

private lemma mode_lie_d_zero (x : Virasoro K) (n : ℤ) :
    (⁅d K 0, x⁆).mode n = n • x.mode n := by
  rw [lie_mode, d_mode, Finsupp.sum_single_index (by simp), Finsupp.sum_apply,
    Finsupp.sum_eq_single n]
  · simp
  · intro _ _ hkn; rw [smul_apply, zero_add, Finsupp.single_eq_of_ne hkn.symm, smul_zero]
  · intro _; simp

/-- An element of `LieAlgebra.Virasoro K` lies in the center if and only if its mode component
vanishes. -/
theorem mem_center_iff {x : Virasoro K} :
    x ∈ LieAlgebra.center K (Virasoro K) ↔ x.mode = 0 := by
  rw [LieModule.mem_maxTrivSubmodule]
  refine ⟨fun hx ↦ Finsupp.ext fun n ↦ ?_, fun hx _ ↦ ?_⟩
  · have hsupp : ∀ m : ℤ, m ≠ 0 → x.mode m = 0 := fun m hm ↦ by
      have h0 : m • x.mode m = 0 := by
        rw [← mode_lie_d_zero x m, hx (d K 0), zero_mode, zero_apply]
      rw [← inv_rat_smul_int_smul (K := K) hm (x.mode m), h0, smul_zero]
    by_cases hn : n = 0
    · subst hn
      have h1 : ⁅d K 1, x⁆ = -(x.mode 0) • d K 1 := by
        rw [eq_mode_zero_smul_d_add_central_smul_c hsupp, lie_add, lie_smul, lie_smul, lie_d_c,
          smul_zero, add_zero, lie_d_of_add_ne_zero K (by omega)]; simp
      have hm1 := congrArg (fun v : Virasoro K ↦ v.mode 1) (hx (d K 1))
      simpa [h1] using hm1
    · exact hsupp n hn
  · have hxc : x = x.central • c K := Virasoro.ext (by simp [hx]) (by simp)
    rw [hxc, lie_smul, lie_c_right, smul_zero]

variable (K)

/-- The central element `c K` belongs to the center of `LieAlgebra.Virasoro K`. -/
theorem c_mem_center : c K ∈ LieAlgebra.center K (Virasoro K) :=
  mem_center_iff.mpr (c_mode K)

/-- The Virasoro Lie algebra is perfect: its derived ideal equals `⊤`. -/
theorem derivedSeries_one_eq_top : LieAlgebra.derivedSeries K (Virasoro K) 1 = ⊤ := by
  rw [eq_top_iff]; intro x _
  set D := LieAlgebra.derivedSeries K (Virasoro K) 1
  have hlie : ∀ u v : Virasoro K, ⁅u, v⁆ ∈ D :=
    fun u v ↦ LieSubmodule.lie_mem_lie (LieSubmodule.mem_top u) (LieSubmodule.mem_top v)
  have hd_mem : ∀ n : ℤ, d K n ∈ D := fun n ↦ by
    by_cases hn : n = 0
    · subst hn
      have hbr : ⁅d K (-1), d K 1⁆ = (2 : ℤ) • d K 0 := by
        rw [lie_d]; simp only [neg_add_cancel, ↓reduceIte, centralCoeff_neg_one, map_zero,
          zero_smul, add_zero]; norm_num
      rw [← inv_rat_smul_int_smul (K := K) (by norm_num : (2 : ℤ) ≠ 0) (d K 0), ← hbr]
      exact D.smul_mem _ (hlie _ _)
    · rw [← inv_rat_smul_int_smul (K := K) hn (d K n), ← lie_d_zero_d K n]
      exact D.smul_mem _ (hlie _ _)
  have hc_mem : c K ∈ D := by
    have hbr : ⁅d K 2, d K (-2)⁆ + (4 : ℤ) • d K 0 = algebraMap ℚ K (1 / 2) • c K := by
      rw [lie_d_neg, centralCoeff_two, add_right_comm, ← add_smul,
        show (-2 * 2 + 4 : ℤ) = 0 by norm_num, zero_smul, zero_add]
    have hc_eq : algebraMap ℚ K 2 • (algebraMap ℚ K (1 / 2) • c K) = c K := by
      rw [smul_smul, ← map_mul, show (2 : ℚ) * (1 / 2) = 1 by norm_num, map_one, one_smul]
    exact hc_eq ▸ D.smul_mem _ (hbr ▸ add_mem (hlie _ _) (zsmul_mem (hd_mem 0) 4))
  rw [eq_sum_d_add_smul_c x, Finsupp.sum]
  exact add_mem (sum_mem fun n _ ↦ D.smul_mem _ (hd_mem n)) (D.smul_mem _ hc_mem)

end LieStructure

/-! ### 3. Triangular Decomposition, Subalgebra Bases, and Generation -/

section Triangular

variable {K : Type*} [CommRing K] [Algebra ℚ K]

private lemma lie_mode_apply_eq_zero {x y : Virasoro K} {k : ℤ}
    (h : ∀ m ∈ x.mode.support, ∀ n ∈ y.mode.support, m + n ≠ k ∨ n = m) :
    (⁅x, y⁆).mode k = 0 := by
  rw [lie_mode, Finsupp.sum_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun m hm ↦ ?_; rw [Finsupp.sum_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun n hn ↦ ?_
  rcases h m hm n hn with hne | rfl
  · rw [smul_apply, Finsupp.single_eq_of_ne (Ne.symm hne), smul_zero]
  · simp

private lemma lie_central_eq_zero {x y : Virasoro K}
    (h : ∀ m ∈ x.mode.support, m = 0 ∨ y.mode (-m) = 0) : (⁅x, y⁆).central = 0 := by
  rw [lie_central, Finsupp.sum]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  rcases h m hm with rfl | hy
  · simp
  · rw [hy, mul_zero, zero_mul]

private lemma bracket_eq_zero_of_mode_eq_zero_ne_zero {x y : Virasoro K}
    (hx : ∀ n : ℤ, n ≠ 0 → x.mode n = 0) (hy : ∀ n : ℤ, n ≠ 0 → y.mode n = 0) :
    ⁅x, y⁆ = 0 :=
  Virasoro.ext (Finsupp.ext fun _ ↦ lie_mode_apply_eq_zero fun m hm n hn ↦ Or.inr <| by
    have hm0 : m = 0 := by_contra fun h ↦ (Finsupp.mem_support_iff.mp hm) (hx m h)
    have hn0 : n = 0 := by_contra fun h ↦ (Finsupp.mem_support_iff.mp hn) (hy n h)
    omega) (lie_central_eq_zero fun m hm ↦ Or.inl <|
    by_contra fun h ↦ (Finsupp.mem_support_iff.mp hm) (hx m h))

private lemma bracket_mode_and_central_of_nonneg {x y : Virasoro K}
    (hx : ∀ n : ℤ, n < 0 → x.mode n = 0) (hy : ∀ n : ℤ, n < 0 → y.mode n = 0) :
    (∀ k : ℤ, k ≤ 0 → (⁅x, y⁆).mode k = 0) ∧ (⁅x, y⁆).central = 0 := by
  refine ⟨fun k hk ↦ lie_mode_apply_eq_zero fun m hm n hn ↦ ?_, lie_central_eq_zero fun m hm ↦ ?_⟩
  · have : 0 ≤ m := by_contra fun h ↦ (Finsupp.mem_support_iff.mp hm) (hx m (by omega))
    have : 0 ≤ n := by_contra fun h ↦ (Finsupp.mem_support_iff.mp hn) (hy n (by omega))
    by_cases hmn : m + n = k
    · exact Or.inr (by omega)
    · exact Or.inl hmn
  · have hm0 : 0 ≤ m := by_contra fun h ↦ (Finsupp.mem_support_iff.mp hm) (hx m (by omega))
    rcases eq_or_lt_of_le hm0 with rfl | _
    · exact Or.inl rfl
    · exact Or.inr (hy (-m) (by omega))

variable (K)

/-- The negative triangular Lie subalgebra `⨁_{n < 0} K d_n` of `LieAlgebra.Virasoro K`. -/
noncomputable def negSubalgebra : LieSubalgebra K (Virasoro K) where
  carrier := {x | (∀ n : ℤ, 0 ≤ n → x.mode n = 0) ∧ x.central = 0}
  zero_mem' := ⟨fun _ _ ↦ rfl, rfl⟩
  add_mem' hx hy := ⟨fun n hn ↦ by simp [hx.1 n hn, hy.1 n hn], by simp [hx.2, hy.2]⟩
  smul_mem' _ {_} hx := ⟨fun n hn ↦ by simp [hx.1 n hn], by simp [hx.2]⟩
  lie_mem' hx hy :=
    ⟨fun k hk ↦ lie_mode_apply_eq_zero fun m hm n hn ↦ Or.inl <| by
      have : m < 0 := by_contra fun h ↦ (Finsupp.mem_support_iff.mp hm) (hx.1 m (by omega))
      have : n < 0 := by_contra fun h ↦ (Finsupp.mem_support_iff.mp hn) (hy.1 n (by omega))
      omega,
    lie_central_eq_zero fun m hm ↦ Or.inr <|
      hy.1 (-m) (by have : m < 0 := by_contra fun h ↦ (Finsupp.mem_support_iff.mp hm)
                      (hx.1 m (by omega)); omega)⟩

/-- The degree-zero Cartan Lie subalgebra `K d_0 ⊕ K C` of `LieAlgebra.Virasoro K`. -/
noncomputable def zeroSubalgebra : LieSubalgebra K (Virasoro K) where
  carrier := {x | ∀ n : ℤ, n ≠ 0 → x.mode n = 0}
  zero_mem' _ _ := rfl
  add_mem' hx hy n hn := by simp [hx n hn, hy n hn]
  smul_mem' _ {_} hx n hn := by simp [hx n hn]
  lie_mem' hx hy := by rw [bracket_eq_zero_of_mode_eq_zero_ne_zero hx hy]; intro _ _; rfl

/-- The positive triangular Lie subalgebra `⨁_{n > 0} K d_n` of `LieAlgebra.Virasoro K`. -/
noncomputable def posSubalgebra : LieSubalgebra K (Virasoro K) where
  carrier := {x | (∀ n : ℤ, n ≤ 0 → x.mode n = 0) ∧ x.central = 0}
  zero_mem' := ⟨fun _ _ ↦ rfl, rfl⟩
  add_mem' hx hy := ⟨fun n hn ↦ by simp [hx.1 n hn, hy.1 n hn], by simp [hx.2, hy.2]⟩
  smul_mem' _ {_} hx := ⟨fun n hn ↦ by simp [hx.1 n hn], by simp [hx.2]⟩
  lie_mem' hx hy := bracket_mode_and_central_of_nonneg (fun n hn ↦ hx.1 n (le_of_lt hn))
    (fun n hn ↦ hy.1 n (le_of_lt hn))

/-- The nonnegative Borel Lie subalgebra `K C ⊕ ⨁_{n ≥ 0} K d_n` of `LieAlgebra.Virasoro K`. -/
noncomputable def borelSubalgebra : LieSubalgebra K (Virasoro K) where
  carrier := {x | ∀ n : ℤ, n < 0 → x.mode n = 0}
  zero_mem' _ _ := rfl
  add_mem' hx hy n hn := by simp [hx n hn, hy n hn]
  smul_mem' _ {_} hx n hn := by simp [hx n hn]
  lie_mem' hx hy n hn := (bracket_mode_and_central_of_nonneg hx hy).1 n (le_of_lt hn)

variable {K}

@[grind =] theorem mem_negSubalgebra {x : Virasoro K} :
    x ∈ negSubalgebra K ↔ (∀ n : ℤ, 0 ≤ n → x.mode n = 0) ∧ x.central = 0 := by rfl

@[grind =] theorem mem_zeroSubalgebra {x : Virasoro K} :
    x ∈ zeroSubalgebra K ↔ ∀ n : ℤ, n ≠ 0 → x.mode n = 0 := by rfl

@[grind =] theorem mem_posSubalgebra {x : Virasoro K} :
    x ∈ posSubalgebra K ↔ (∀ n : ℤ, n ≤ 0 → x.mode n = 0) ∧ x.central = 0 := by rfl

@[grind =] theorem mem_borelSubalgebra {x : Virasoro K} :
    x ∈ borelSubalgebra K ↔ ∀ n : ℤ, n < 0 → x.mode n = 0 := by rfl

variable (K)

/-- `d K n` lies in `negSubalgebra K` whenever `n < 0`. -/
theorem d_mem_negSubalgebra {n : ℤ} (hn : n < 0) : d K n ∈ negSubalgebra K :=
  ⟨fun _ _ ↦ by rw [d_mode, Finsupp.single_eq_of_ne (by omega)], d_central K n⟩

@[simp, grind =] theorem d_mem_negSubalgebra_iff [Nontrivial K] (n : ℤ) :
    d K n ∈ negSubalgebra K ↔ n < 0 :=
  ⟨fun h ↦ by_contra fun hn ↦
    (one_ne_zero : (1 : K) ≠ 0) (by simpa [d_mode] using h.1 n (by omega)), d_mem_negSubalgebra K⟩

/-- `d K n` lies in `posSubalgebra K` whenever `0 < n`. -/
theorem d_mem_posSubalgebra {n : ℤ} (hn : 0 < n) : d K n ∈ posSubalgebra K :=
  ⟨fun _ _ ↦ by rw [d_mode, Finsupp.single_eq_of_ne (by omega)], d_central K n⟩

@[simp, grind =] theorem d_mem_posSubalgebra_iff [Nontrivial K] (n : ℤ) :
    d K n ∈ posSubalgebra K ↔ 0 < n :=
  ⟨fun h ↦ by_contra fun hn ↦
    (one_ne_zero : (1 : K) ≠ 0) (by simpa [d_mode] using h.1 n (by omega)), d_mem_posSubalgebra K⟩

/-- `d K n` lies in `borelSubalgebra K` whenever `0 ≤ n`. -/
theorem d_mem_borelSubalgebra {n : ℤ} (hn : 0 ≤ n) : d K n ∈ borelSubalgebra K :=
  fun _ _ ↦ by rw [d_mode, Finsupp.single_eq_of_ne (by omega)]

@[simp, grind =] theorem d_mem_borelSubalgebra_iff [Nontrivial K] (n : ℤ) :
    d K n ∈ borelSubalgebra K ↔ 0 ≤ n :=
  ⟨fun h ↦ by_contra fun hn ↦
    (one_ne_zero : (1 : K) ≠ 0) (by simpa [d_mode] using h n (by omega)), d_mem_borelSubalgebra K⟩

@[simp] theorem d_zero_mem_zeroSubalgebra : d K 0 ∈ zeroSubalgebra K :=
  fun _ hm ↦ by rw [d_mode, Finsupp.single_eq_of_ne hm]

@[simp] theorem c_mem_zeroSubalgebra : c K ∈ zeroSubalgebra K :=
  fun _ _ ↦ by rw [c_mode, zero_apply]

@[simp] theorem c_mem_borelSubalgebra : c K ∈ borelSubalgebra K :=
  fun _ _ ↦ by rw [c_mode, zero_apply]

@[simp] theorem zeroSubalgebra_le_borelSubalgebra : zeroSubalgebra K ≤ borelSubalgebra K :=
  fun _ hx n hn ↦ hx n (ne_of_lt hn)

@[simp] theorem posSubalgebra_le_borelSubalgebra : posSubalgebra K ≤ borelSubalgebra K :=
  fun _ hx n hn ↦ hx.1 n (le_of_lt hn)

/-- The degree-zero Cartan subalgebra `zeroSubalgebra K` is abelian. -/
instance instIsLieAbelianZeroSubalgebra : IsLieAbelian (zeroSubalgebra K) where
  trivial x y :=
    by exact Subtype.ext (bracket_eq_zero_of_mode_eq_zero_ne_zero x.property y.property)

/-- As `K`-submodules, `borelSubalgebra K = zeroSubalgebra K ⊔ posSubalgebra K`. -/
theorem borelSubalgebra_toSubmodule :
    (borelSubalgebra K : Submodule K (Virasoro K)) =
      (zeroSubalgebra K : Submodule K (Virasoro K)) ⊔
        (posSubalgebra K : Submodule K (Virasoro K)) := by
  refine le_antisymm ?_ (sup_le (zeroSubalgebra_le_borelSubalgebra K)
    (posSubalgebra_le_borelSubalgebra K))
  intro x hx
  let xZero : Virasoro K := x.mode 0 • d K 0 + x.central • c K
  refine Submodule.mem_sup.mpr ⟨xZero,
    add_mem (Submodule.smul_mem _ _ (d_zero_mem_zeroSubalgebra K))
      (Submodule.smul_mem _ _ (c_mem_zeroSubalgebra K)),
    x - xZero, ⟨fun n hn ↦ ?_, by simp [xZero]⟩, add_sub_cancel xZero x⟩
  by_cases hn0 : n = 0
  · subst hn0; simp [xZero]
  · simp [xZero, hx n (by omega), Finsupp.single_eq_of_ne hn0]

/-- The submodules `zeroSubalgebra K` and `posSubalgebra K` are disjoint. -/
theorem disjoint_zeroSubalgebra_posSubalgebra :
    Disjoint (zeroSubalgebra K : Submodule K (Virasoro K))
      (posSubalgebra K : Submodule K (Virasoro K)) := by
  rw [Submodule.disjoint_def]; intro x hxZero hxPos
  refine Virasoro.ext (Finsupp.ext fun n ↦ ?_) hxPos.2
  by_cases hn : n = 0
  · subst hn; exact hxPos.1 0 le_rfl
  · exact hxZero n hn

/-- `negSubalgebra K` and `borelSubalgebra K` are complementary `K`-submodules of `Virasoro K`. -/
theorem isCompl_negSubalgebra_borelSubalgebra :
    IsCompl (negSubalgebra K : Submodule K (Virasoro K))
      (borelSubalgebra K : Submodule K (Virasoro K)) := by
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]; intro x hxn hxb
    refine Virasoro.ext (Finsupp.ext fun n ↦ ?_) hxn.2
    by_cases hn : n < 0
    · exact hxb n hn
    · exact hxn.1 n (by omega)
  · rw [codisjoint_iff, eq_top_iff]; intro x _
    let xneg : Virasoro K := ⟨x.mode.filter (· < 0), 0⟩
    refine Submodule.mem_sup.mpr ⟨xneg,
      ⟨fun _ hn ↦ Finsupp.filter_apply_neg (· < 0) x.mode (by omega), rfl⟩, x - xneg,
      fun n hn ↦ by
        rw [sub_mode, sub_apply]
        change x.mode n - x.mode.filter (· < 0) n = 0
        rw [Finsupp.filter_apply_pos (· < 0) x.mode hn, sub_self], add_sub_cancel xneg x⟩

variable {K} in
/-- The derived bracket of the Borel subalgebra lands in the positive subalgebra. -/
theorem bracket_borel_mem_pos {x y : Virasoro K}
    (hx : x ∈ borelSubalgebra K) (hy : y ∈ borelSubalgebra K) :
    ⁅x, y⁆ ∈ posSubalgebra K :=
  bracket_mode_and_central_of_nonneg hx hy

/-! #### Explicit Bases and Freeness of the Triangular Subalgebras -/

private noncomputable def zeroSubalgebraEquiv : zeroSubalgebra K ≃ₗ[K] (Fin 2 → K) where
  toFun x i := if i = 0 then x.val.mode 0 else x.val.central
  invFun f := ⟨f 0 • d K 0 + f 1 • c K,
    add_mem (Submodule.smul_mem _ _ (d_zero_mem_zeroSubalgebra K))
      (Submodule.smul_mem _ _ (c_mem_zeroSubalgebra K))⟩
  left_inv x :=
    Subtype.ext (by simpa using (eq_mode_zero_smul_d_add_central_smul_c x.property).symm)
  right_inv _ := funext fun i ↦ by fin_cases i <;> simp
  map_add' _ _ := funext fun i ↦ by fin_cases i <;> simp
  map_smul' _ _ := funext fun i ↦ by fin_cases i <;> simp

/-- Explicit `Fin 2`-indexed `K`-basis of `zeroSubalgebra K`, sending `0 ↦ d_0` and `1 ↦ C`. -/
noncomputable def zeroSubalgebraBasis : Module.Basis (Fin 2) K (zeroSubalgebra K) :=
  Module.Basis.ofEquivFun (zeroSubalgebraEquiv K)

@[simp, grind =] theorem zeroSubalgebraBasis_zero :
    (zeroSubalgebraBasis K 0 : Virasoro K) = d K 0 := by
  simp [zeroSubalgebraBasis, zeroSubalgebraEquiv]

@[simp, grind =] theorem zeroSubalgebraBasis_one :
    (zeroSubalgebraBasis K 1 : Virasoro K) = c K := by
  simp [zeroSubalgebraBasis, zeroSubalgebraEquiv]

@[simp, grind =] theorem zeroSubalgebraBasis_repr_zero (x : zeroSubalgebra K) :
    (zeroSubalgebraBasis K).repr x 0 = x.val.mode 0 := by
  simp [zeroSubalgebraBasis, zeroSubalgebraEquiv]

@[simp, grind =] theorem zeroSubalgebraBasis_repr_one (x : zeroSubalgebra K) :
    (zeroSubalgebraBasis K).repr x 1 = x.val.central := by
  simp [zeroSubalgebraBasis, zeroSubalgebraEquiv]

/-- `zeroSubalgebra K` is a free `K`-module. -/
instance instModuleFreeZeroSubalgebra : Module.Free K (zeroSubalgebra K) :=
  Module.Free.of_basis (zeroSubalgebraBasis K)

private noncomputable def modeSubtypeRepr (p : ℤ → Prop) [DecidablePred p]
    (S : LieSubalgebra K (Virasoro K))
    (hS : ∀ x, x ∈ S ↔ (∀ n : ℤ, ¬p n → x.mode n = 0) ∧ x.central = 0) :
    S ≃ₗ[K] ({n : ℤ // p n} →₀ K) where
  toFun x := x.val.mode.comapDomain Subtype.val Subtype.val_injective.injOn
  invFun f := ⟨⟨f.embDomain (Function.Embedding.subtype p), 0⟩,
    (hS _).mpr ⟨fun _ hn ↦ Finsupp.embDomain_of_notMem_range _ _ _
      (by rintro ⟨⟨_, hm⟩, h⟩; dsimp at h; exact hn (h ▸ hm)), rfl⟩⟩
  left_inv x := by
    refine Subtype.ext (Virasoro.ext (Finsupp.ext fun n ↦ ?_) ((hS x.val).mp x.property).2.symm)
    by_cases hn : p n
    · exact Finsupp.embDomain_apply_self (Function.Embedding.subtype p) _ ⟨n, hn⟩
    · rw [Finsupp.embDomain_of_notMem_range _ _ _
        (by rintro ⟨⟨_, hm⟩, h⟩; dsimp at h; exact hn (h ▸ hm)), ((hS x.val).mp x.property).1 n hn]
  right_inv f := Finsupp.ext fun i ↦ by
    rw [Finsupp.comapDomain_apply]; exact Finsupp.embDomain_apply_self _ f i
  map_add' _ _ := Finsupp.ext fun _ ↦ rfl
  map_smul' _ _ := Finsupp.ext fun _ ↦ rfl

private lemma modeSubtypeBasis_apply (p : ℤ → Prop) [DecidablePred p]
    (S : LieSubalgebra K (Virasoro K))
    (hS : ∀ x, x ∈ S ↔ (∀ n : ℤ, ¬p n → x.mode n = 0) ∧ x.central = 0) (i : {n : ℤ // p n}) :
    ((Module.Basis.ofRepr (modeSubtypeRepr K p S hS)) i : Virasoro K) = d K i.val :=
  Virasoro.ext (by simp [modeSubtypeRepr, d_mode,
    Finsupp.embDomain_single]) (d_central K i.val).symm

/-- Explicit `K`-basis of `negSubalgebra K` indexed by `{n : ℤ // n < 0}`, sending `n ↦ d_n`. -/
noncomputable def negSubalgebraBasis : Module.Basis {n : ℤ // n < 0} K (negSubalgebra K) :=
  Module.Basis.ofRepr (modeSubtypeRepr K (· < 0) (negSubalgebra K)
    (fun _ ↦ by simp [mem_negSubalgebra]))

@[simp, grind =] theorem negSubalgebraBasis_apply (i : {n : ℤ // n < 0}) :
    (negSubalgebraBasis K i : Virasoro K) = d K i.val :=
  modeSubtypeBasis_apply K (· < 0) (negSubalgebra K) _ i

@[simp, grind =] theorem negSubalgebraBasis_repr_apply (x : negSubalgebra K)
    (i : {n : ℤ // n < 0}) : (negSubalgebraBasis K).repr x i = x.val.mode i.val := by rfl

/-- `negSubalgebra K` is a free `K`-module. -/
instance instModuleFreeNegSubalgebra : Module.Free K (negSubalgebra K) :=
  Module.Free.of_basis (negSubalgebraBasis K)

/-- Explicit `K`-basis of `posSubalgebra K` indexed by `{n : ℤ // 0 < n}`, sending `n ↦ d_n`. -/
noncomputable def posSubalgebraBasis : Module.Basis {n : ℤ // 0 < n} K (posSubalgebra K) :=
  Module.Basis.ofRepr (modeSubtypeRepr K (0 < ·) (posSubalgebra K)
    (fun _ ↦ by simp [mem_posSubalgebra]))

@[simp, grind =] theorem posSubalgebraBasis_apply (i : {n : ℤ // 0 < n}) :
    (posSubalgebraBasis K i : Virasoro K) = d K i.val :=
  modeSubtypeBasis_apply K (0 < ·) (posSubalgebra K) _ i

@[simp, grind =] theorem posSubalgebraBasis_repr_apply (x : posSubalgebra K)
    (i : {n : ℤ // 0 < n}) : (posSubalgebraBasis K).repr x i = x.val.mode i.val := by rfl

/-- `posSubalgebra K` is a free `K`-module. -/
instance instModuleFreePosSubalgebra : Module.Free K (posSubalgebra K) :=
  Module.Free.of_basis (posSubalgebraBasis K)

private def natCastEmb : ℕ ↪ ℤ := ⟨Nat.cast, Nat.cast_injective⟩

private lemma neg_notMem_range_natCastEmb {n : ℤ} (hn : n < 0) : n ∉ Set.range natCastEmb := by
  rintro ⟨_, h⟩; dsimp [natCastEmb] at h; omega

private noncomputable def borelSubalgebraEquiv : borelSubalgebra K ≃ₗ[K] ((ℕ →₀ K) × K) where
  toFun x := (x.val.mode.comapDomain Nat.cast Nat.cast_injective.injOn, x.val.central)
  invFun p := ⟨⟨p.1.embDomain natCastEmb, p.2⟩, fun _ hn ↦
    Finsupp.embDomain_of_notMem_range _ _ _ (neg_notMem_range_natCastEmb hn)⟩
  left_inv x := by
    refine Subtype.ext (Virasoro.ext (Finsupp.ext fun n ↦ ?_) rfl)
    by_cases hn : 0 ≤ n
    · lift n to ℕ using hn; exact Finsupp.embDomain_apply_self natCastEmb _ n
    · rw [Finsupp.embDomain_of_notMem_range _ _ _ (neg_notMem_range_natCastEmb (by omega)),
        x.property n (by omega)]
  right_inv p := Prod.ext (Finsupp.ext fun n ↦ by
    rw [Finsupp.comapDomain_apply]; exact Finsupp.embDomain_apply_self natCastEmb p.1 n) rfl
  map_add' _ _ := Prod.ext (Finsupp.ext fun _ ↦ rfl) rfl
  map_smul' _ _ := Prod.ext (Finsupp.ext fun _ ↦ rfl) rfl

/-- Explicit `Option ℕ`-indexed `K`-basis of `borelSubalgebra K`, sending `some n ↦ d_n` and
`none ↦ C`. -/
noncomputable def borelSubalgebraBasis : Module.Basis (Option ℕ) K (borelSubalgebra K) :=
  (prodOptionBasis K ℕ).map (borelSubalgebraEquiv K).symm

@[simp, grind =] theorem borelSubalgebraBasis_some (n : ℕ) :
    (borelSubalgebraBasis K (some n) : Virasoro K) = d K n := by
  simp [borelSubalgebraBasis, prodOptionBasis, borelSubalgebraEquiv, d_def,
    Finsupp.embDomain_single, natCastEmb]

@[simp, grind =] theorem borelSubalgebraBasis_none :
    (borelSubalgebraBasis K none : Virasoro K) = c K := by
  simp [borelSubalgebraBasis, prodOptionBasis, borelSubalgebraEquiv, c_def]

@[simp, grind =] theorem borelSubalgebraBasis_repr_some (x : borelSubalgebra K) (n : ℕ) :
    (borelSubalgebraBasis K).repr x (some n) = x.val.mode n := by
  simp [borelSubalgebraBasis, prodOptionBasis, borelSubalgebraEquiv]

@[simp, grind =] theorem borelSubalgebraBasis_repr_none (x : borelSubalgebra K) :
    (borelSubalgebraBasis K).repr x none = x.val.central := by
  simp [borelSubalgebraBasis, prodOptionBasis, borelSubalgebraEquiv]

/-- `borelSubalgebra K` is a free `K`-module. -/
instance instModuleFreeBorelSubalgebra : Module.Free K (borelSubalgebra K) :=
  Module.Free.of_basis (borelSubalgebraBasis K)

/-! #### Generation of the Triangular Subalgebras -/

private lemma d_signed_mem_lieSpan (s : ℤ) (hs : s = 1 ∨ s = -1) :
    ∀ n : ℕ, d K (s * ((n : ℤ) + 1)) ∈
      LieSubalgebra.lieSpan K (Virasoro K) {d K s, d K (2 * s)} := by
  set S := LieSubalgebra.lieSpan K (Virasoro K) {d K s, d K (2 * s)}
  have h1 : d K s ∈ S := LieSubalgebra.subset_lieSpan (by simp)
  have h2 : d K (2 * s) ∈ S := LieSubalgebra.subset_lieSpan (by simp)
  intro n; induction n with
  | zero => simpa using h1
  | succ n ih =>
    cases n with
    | zero => simpa [mul_comm] using h2
    | succ k =>
      have hne : s + s * ((k : ℤ) + 2) ≠ 0 := by rcases hs with rfl | rfl <;> omega
      have hnz : s * ((k : ℤ) + 1) ≠ 0 := by rcases hs with rfl | rfl <;> omega
      have hbr : ⁅d K s, d K (s * ((k : ℤ) + 2))⁆ =
          (s * ((k : ℤ) + 1)) • d K (s * ((k : ℤ) + 3)) := by
        rw [lie_d_of_add_ne_zero K hne, show s * ((k : ℤ) + 2) - s = s * ((k : ℤ) + 1) by ring,
          show s + s * ((k : ℤ) + 2) = s * ((k : ℤ) + 3) by ring]
      have hmem : d K (s * ((k : ℤ) + 3)) ∈ S := by
        rw [← inv_rat_smul_int_smul (K := K) hnz (d K (s * ((k : ℤ) + 3))), ← hbr]
        exact S.smul_mem _ (S.lie_mem h1 (by simpa [add_assoc] using ih))
      simpa [add_assoc] using hmem

/-- The positive subalgebra is generated as a Lie subalgebra by `{d_1, d_2}`. -/
theorem posSubalgebra_eq_lieSpan_one_two :
    posSubalgebra K = LieSubalgebra.lieSpan K (Virasoro K) {d K 1, d K 2} := by
  refine le_antisymm ?_ (LieSubalgebra.lieSpan_le.mpr ?_)
  · intro x hx
    rw [eq_sum_d_add_smul_c x, hx.2, zero_smul, add_zero, Finsupp.sum]
    refine sum_mem fun m hm ↦ LieSubalgebra.smul_mem _ _ ?_
    have hm_pos : 0 < m := by_contra fun h ↦ (Finsupp.mem_support_iff.mp hm) (hx.1 m (by omega))
    rw [show m = (1 : ℤ) * (((m - 1).toNat : ℤ) + 1) by omega]
    exact d_signed_mem_lieSpan K 1 (Or.inl rfl) (m - 1).toNat
  · rintro _ (rfl | rfl) <;> exact d_mem_posSubalgebra K (by omega)

/-- The negative subalgebra is generated as a Lie subalgebra by `{d_{-1}, d_{-2}}`. -/
theorem negSubalgebra_eq_lieSpan_neg_one_neg_two :
    negSubalgebra K = LieSubalgebra.lieSpan K (Virasoro K) {d K (-1), d K (-2)} := by
  refine le_antisymm ?_ (LieSubalgebra.lieSpan_le.mpr ?_)
  · intro x hx
    rw [eq_sum_d_add_smul_c x, hx.2, zero_smul, add_zero, Finsupp.sum]
    refine sum_mem fun m hm ↦ LieSubalgebra.smul_mem _ _ ?_
    have hm_neg : m < 0 := by_contra fun h ↦ (Finsupp.mem_support_iff.mp hm) (hx.1 m (by omega))
    rw [show m = (-1 : ℤ) * (((-m - 1).toNat : ℤ) + 1) by omega]
    simpa only [mul_neg_one] using d_signed_mem_lieSpan K (-1) (Or.inr rfl) (-m - 1).toNat
  · rintro _ (rfl | rfl) <;> exact d_mem_negSubalgebra K (by omega)

/-- As a `K`-submodule, `zeroSubalgebra K` is the linear span of `{d_0, C}`. -/
theorem zeroSubalgebra_toSubmodule_eq_span :
    (zeroSubalgebra K : Submodule K (Virasoro K)) = Submodule.span K {d K 0, c K} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro x hx
    rw [eq_mode_zero_smul_d_add_central_smul_c hx]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rintro _ (rfl | rfl)
    · exact d_zero_mem_zeroSubalgebra K
    · exact c_mem_zeroSubalgebra K

end Triangular

end Virasoro

end LieAlgebra
