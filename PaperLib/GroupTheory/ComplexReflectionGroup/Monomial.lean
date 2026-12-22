module

public import PaperLib.GroupTheory.ComplexReflectionGroup.RootReflection
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.RepresentationTheory.Irreducible
public import TauCeti.LinearAlgebra.Monomial

import Mathlib.LinearAlgebra.Matrix.Permutation
import TauCeti.RepresentationTheory.Symmetric.Standard

/-!
# Imprimitive Monomial Reflection Groups and Type $A$ Hyperplane Actions

Coordinate monomial automorphisms, the Shephard–Todd imprimitive groups $G(de, e, \iota)$, and Type
$A_{|\iota|-1}$ quotient and zero-sum hyperplane actions, bridged to `TauCeti.monomialGroup`,
`TauCeti.standardRepresentation`, and `Representation.IsIrreducible`.

## Main declarations

- `monomialLinearEquiv`, `diagLinearEquiv`, `permLinearEquiv`, `coordScaleLinearEquiv`,
  `monomialSwapLinearEquiv`, `monomialWreathMulAut`, `monomialSemidirectHom`, `imprimitiveGroupG1`,
  `imprimitiveGroupG`, `monomialSemidirectMulEquiv`, `imprimitiveDiagDetChar`.
- `det_monomialLinearEquiv`, `isReflectionGroup_imprimitiveGroupG`,
  `imprimitiveGroupG_le_unitarySubgroup`, `isIrreducible_imprimitiveGroupG1_complex`,
  `isIrreducible_imprimitiveGroupG_complex`, `not_isIrreducible_imprimitiveGroupG_two_two_two`.
- `diagOneSubspace`, `zeroSumHyperplane`, `permQuotientLinearEquiv`, `permZeroSumLinearEquiv`,
  `permZeroSumRepresentation`, `zeroSumQuotientLinearEquiv`, `det_one_add_smul_permLinearEquiv`,
  `fixedSubmodule_permutationGroup`, `isIrreducible_permZeroSumRepresentation`.

## References

* Emmanuel Breuillard, *An exposition of Jordan's original proof of his theorem on finite
  subgroups of $\GL_n(\C)$*, arXiv:2305.00722 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ComplexReflectionGroup
section MonomialSemiring
variable {R ι : Type*} [CommSemiring R]
/-- Monomial $R$-linear equivalence $M(c, \sigma)(v)_i = c_i v_{\sigma^{-1}(i)}$. -/
def monomialLinearEquiv (c : ι → Rˣ) (σ : Equiv.Perm ι) : (ι → R) ≃ₗ[R] (ι → R) :=
  { toFun := fun v i ↦ (c i : R) * v (σ⁻¹ i), invFun := fun v i ↦ ((c (σ i))⁻¹ : Rˣ) * v (σ i),
    map_add' := fun _ _ ↦ (by ext; simp [mul_add]),
    map_smul' := fun _ _ ↦ (by ext; simp [mul_left_comm]),
    left_inv := fun _ ↦ by ext; simp [← mul_assoc],
    right_inv := fun _ ↦ by ext; simp [← mul_assoc] }

@[simp, grind =] theorem monomialLinearEquiv_apply (c : ι → Rˣ) (σ : Equiv.Perm ι) (v : ι → R)
    (i : ι) : monomialLinearEquiv c σ v i = (c i : R) * v (σ⁻¹ i) := rfl

@[simp, grind =] theorem monomialLinearEquiv_symm_apply (c : ι → Rˣ) (σ : Equiv.Perm ι) (v : ι → R)
    (i : ι) : (monomialLinearEquiv c σ).symm v i = ((c (σ i))⁻¹ : Rˣ) * v (σ i) := rfl

/-- **TauCeti Bridge**: `monomialLinearEquiv c σ = TauCeti.monomialEquiv (c ∘ σ) σ`. -/
theorem monomialLinearEquiv_eq_tauCeti_monomialEquiv (c : ι → Rˣ) (σ : Equiv.Perm ι) :
    monomialLinearEquiv c σ = TauCeti.monomialEquiv (c ∘ σ) σ := by ext; simp [Equiv.Perm.inv_def]

/-- **TauCeti Bridge**: every `monomialLinearEquiv c σ` lies in `TauCeti.monomialGroup R ι`. -/
theorem monomialLinearEquiv_mem_monomialGroup (c : ι → Rˣ) (σ : Equiv.Perm ι) :
    monomialLinearEquiv c σ ∈ TauCeti.monomialGroup R ι :=
  monomialLinearEquiv_eq_tauCeti_monomialEquiv c σ ▸ TauCeti.monomialEquiv_mem_monomialGroup _ σ

@[simp, grind =] theorem monomialLinearEquiv_one :
    monomialLinearEquiv (1 : ι → Rˣ) (1 : Equiv.Perm ι) = 1 := by ext; simp

/-- Group multiplication law for `monomialLinearEquiv`. -/
theorem monomialLinearEquiv_mul (c₁ c₂ : ι → Rˣ) (σ₁ σ₂ : Equiv.Perm ι) :
    monomialLinearEquiv c₁ σ₁ * monomialLinearEquiv c₂ σ₂ =
      monomialLinearEquiv (fun i ↦ c₁ i * c₂ (σ₁⁻¹ i)) (σ₁ * σ₂) := by ext; simp [mul_assoc]

/-- Inversion formula $M(c, \sigma)^{-1} = M(i \mapsto c_{\sigma(i)}^{-1}, \sigma^{-1})$. -/
theorem monomialLinearEquiv_inv (c : ι → Rˣ) (σ : Equiv.Perm ι) :
    (monomialLinearEquiv c σ)⁻¹ = monomialLinearEquiv (fun i ↦ (c (σ i))⁻¹) σ⁻¹ := by
  apply mul_left_cancel (a := monomialLinearEquiv c σ)
  rw [mul_inv_cancel, monomialLinearEquiv_mul]; ext; simp

/-- Diagonal $R$-linear equivalence $\mathrm{diag}(c) = M(c, 1)$ on $\iota \to R$. -/
def diagLinearEquiv (c : ι → Rˣ) : (ι → R) ≃ₗ[R] (ι → R) := monomialLinearEquiv c 1

theorem diagLinearEquiv_def (c : ι → Rˣ) : diagLinearEquiv c = monomialLinearEquiv c 1 := rfl

@[simp, grind =] theorem diagLinearEquiv_apply (c : ι → Rˣ) (v : ι → R) (i : ι) :
    diagLinearEquiv c v i = (c i : R) * v i := rfl

@[simp, grind =] theorem diagLinearEquiv_symm_apply (c : ι → Rˣ) (v : ι → R) (i : ι) :
    (diagLinearEquiv c).symm v i = ((c i)⁻¹ : Rˣ) * v i := rfl

/-- Homomorphism $(\iota \to R^\times) \to^* \mathrm{GL}_R(\iota \to R)$, $c \mapsto M(c, 1)$. -/
def diagLinearEquivHom : (ι → Rˣ) →* ((ι → R) ≃ₗ[R] (ι → R)) :=
  { toFun := diagLinearEquiv, map_one' := monomialLinearEquiv_one,
    map_mul' := fun _ _ ↦ (by ext; simp [mul_assoc]) }

@[simp, grind =] theorem diagLinearEquivHom_apply (c : ι → Rˣ) :
    diagLinearEquivHom c = diagLinearEquiv c := rfl

/-- Coordinate-permutation homomorphism $P_\sigma = M(1, \sigma)$ on $\iota \to R$. -/
def permLinearEquiv : Equiv.Perm ι →* ((ι → R) ≃ₗ[R] (ι → R)) :=
  { toFun := monomialLinearEquiv 1, map_one' := monomialLinearEquiv_one,
    map_mul' := fun _ _ ↦ (by ext; simp [monomialLinearEquiv_mul]) }

theorem permLinearEquiv_def (σ : Equiv.Perm ι) :
    permLinearEquiv (R := R) σ = monomialLinearEquiv 1 σ := rfl

@[simp, grind =] theorem permLinearEquiv_apply (σ : Equiv.Perm ι) (v : ι → R) (i : ι) :
    permLinearEquiv (R := R) σ v i = v (σ⁻¹ i) := by simp [permLinearEquiv]

@[simp, grind =] theorem permLinearEquiv_symm_apply (σ : Equiv.Perm ι) (v : ι → R) (i : ι) :
    (permLinearEquiv (R := R) σ).symm v i = v (σ i) := by simp [permLinearEquiv]

/-- **TauCeti Bridge**: `(permLinearEquiv).range = TauCeti.permutationGroup R ι`. -/
theorem permLinearEquiv_range_eq_permutationGroup :
    (permLinearEquiv (R := R) (ι := ι)).range = TauCeti.permutationGroup R ι := by
  ext f; rw [MonoidHom.mem_range, TauCeti.mem_permutationGroup]
  exact exists_congr fun σ ↦ by
    rw [permLinearEquiv_def, (monomialLinearEquiv_eq_tauCeti_monomialEquiv 1 σ).trans
      (TauCeti.monomialEquiv_one σ)]

/-- **TauCeti Bridge**: `Set.range permLinearEquiv = TauCeti.permutationGroup R ι`. -/
theorem range_permLinearEquiv_eq_permutationGroup : Set.range (permLinearEquiv (R := R) (ι := ι)) =
      (TauCeti.permutationGroup R ι : Set ((ι → R) ≃ₗ[R] (ι → R))) :=
  congr_arg SetLike.coe (permLinearEquiv_range_eq_permutationGroup (R := R) (ι := ι))

/-- Factorization $\mathrm{diag}(c) P_\sigma = M(c, \sigma)$. -/
theorem diagLinearEquiv_mul_permLinearEquiv (c : ι → Rˣ) (σ : Equiv.Perm ι) :
    diagLinearEquiv c * permLinearEquiv (R := R) σ = monomialLinearEquiv c σ := by
  simp [diagLinearEquiv, permLinearEquiv, monomialLinearEquiv_mul]

@[simp] theorem monomialLinearEquiv_single [DecidableEq ι] (c : ι → Rˣ) (σ : Equiv.Perm ι) (j : ι)
    (r : R) : monomialLinearEquiv c σ (Pi.single j r) = Pi.single (σ j) ((c (σ j) : R) * r) := by
  ext i; rcases eq_or_ne i (σ j) with rfl | hi; · simp
  have hne : σ.symm i ≠ j := fun h ↦ hi (by rw [← h]; exact (σ.apply_symm_apply i).symm)
  rw [monomialLinearEquiv_apply, Equiv.Perm.inv_def, Pi.single_eq_of_ne hne, mul_zero,
    Pi.single_eq_of_ne hi]

/-- Over a nontrivial commutative semiring $R$, $(c, \sigma) \mapsto M(c, \sigma)$ is injective. -/
theorem monomialLinearEquiv_injective [Nontrivial R] :
    Function.Injective (fun p : (ι → Rˣ) × Equiv.Perm ι ↦ monomialLinearEquiv p.1 p.2) := by
  classical
  rintro ⟨c₁, σ₁⟩ ⟨c₂, σ₂⟩ h; dsimp only at h
  have hσ : σ₁ = σ₂ := Equiv.ext fun j ↦ Decidable.byContradiction fun hne ↦ by
    have hj := congr_fun (LinearEquiv.congr_fun h (Pi.single j 1)) (σ₁ j)
    rw [monomialLinearEquiv_single, monomialLinearEquiv_single, Pi.single_eq_same, mul_one,
      Pi.single_eq_of_ne hne] at hj; exact (c₁ (σ₁ j)).ne_zero hj
  subst hσ; refine Prod.ext (funext fun i ↦ Units.ext ?_) rfl
  simpa using congr_fun (LinearEquiv.congr_fun h (Pi.single (σ₁⁻¹ i) 1)) i

/-- Over a nontrivial commutative semiring $R$, `permLinearEquiv` is injective. -/
theorem permLinearEquiv_injective [Nontrivial R] :
    Function.Injective (permLinearEquiv (R := R) (ι := ι)) := fun σ₁ σ₂ h ↦
  congr_arg Prod.snd (monomialLinearEquiv_injective (R := R) (ι := ι) (a₁ := (1, σ₁))
    (a₂ := (1, σ₂)) h)

/-- Coordinate-shift action $(\sigma \cdot u)_i = u_{\sigma^{-1}(i)}$ on $\iota \to \mu_m(R)$. -/
def monomialWreathMulAut (m : ℕ) : Equiv.Perm ι →* MulAut (ι → rootsOfUnity m R) :=
  { toFun := fun σ ↦ ⟨⟨fun u i ↦ u (σ⁻¹ i), fun u i ↦ u (σ i),
      fun _ ↦ by ext; simp, fun _ ↦ by ext; simp⟩, fun _ _ ↦ rfl⟩,
    map_one' := by ext; simp, map_mul' := fun _ _ ↦ by ext; simp }

@[simp, grind =] theorem monomialWreathMulAut_apply (m : ℕ) (σ : Equiv.Perm ι)
    (u : ι → rootsOfUnity m R) (i : ι) : monomialWreathMulAut m σ u i = u (σ⁻¹ i) := rfl

@[simp, grind =] theorem monomialWreathMulAut_symm_apply (m : ℕ) (σ : Equiv.Perm ι)
    (u : ι → rootsOfUnity m R) (i : ι) : (monomialWreathMulAut m σ).symm u i = u (σ i) := rfl

/-- Wreath semidirect homomorphism $\Phi_m(u, \sigma) = M(u, \sigma)$. -/
def monomialSemidirectHom (m : ℕ) :
    ((ι → rootsOfUnity m R) ⋊[monomialWreathMulAut (R := R) (ι := ι) m] Equiv.Perm ι) →*
      ((ι → R) ≃ₗ[R] (ι → R)) :=
  { toFun := fun x ↦ monomialLinearEquiv (fun i ↦ (x.left i : Rˣ)) x.right,
    map_one' := monomialLinearEquiv_one,
    map_mul' := fun _ _ ↦ (by rw [monomialLinearEquiv_mul]; rfl) }

theorem monomialSemidirectHom_def (m : ℕ)
    (x : (ι → rootsOfUnity m R) ⋊[monomialWreathMulAut (R := R) (ι := ι) m] Equiv.Perm ι) :
    monomialSemidirectHom m x = monomialLinearEquiv (fun i ↦ (x.left i : Rˣ)) x.right := rfl

@[simp, grind =] theorem monomialSemidirectHom_apply (m : ℕ)
    (x : (ι → rootsOfUnity m R) ⋊[monomialWreathMulAut (R := R) (ι := ι) m] Equiv.Perm ι)
    (v : ι → R) (i : ι) :
    monomialSemidirectHom m x v i = ((x.left i : Rˣ) : R) * v (x.right⁻¹ i) := rfl

variable (R ι) in
/-- The full monomial group $G(m, 1, \iota) \le \mathrm{GL}_R(\iota \to R)$. -/
def imprimitiveGroupG1 (m : ℕ) : Subgroup ((ι → R) ≃ₗ[R] (ι → R)) :=
  (monomialSemidirectHom (R := R) (ι := ι) m).range

theorem imprimitiveGroupG1_def (m : ℕ) :
    imprimitiveGroupG1 R ι m = (monomialSemidirectHom (R := R) (ι := ι) m).range := rfl

@[simp, grind =] theorem mem_imprimitiveGroupG1_iff {m : ℕ} {g : (ι → R) ≃ₗ[R] (ι → R)} :
    g ∈ imprimitiveGroupG1 R ι m ↔ ∃ (u : ι → rootsOfUnity m R) (σ : Equiv.Perm ι),
      monomialLinearEquiv (fun i ↦ (u i : Rˣ)) σ = g :=
  ⟨fun ⟨x, hx⟩ ↦ ⟨x.left, x.right, hx⟩, fun ⟨u, σ, h⟩ ↦ ⟨⟨u, σ⟩, h⟩⟩

/-- **TauCeti Bridge**: $G(m, 1, \iota) \le \mathrm{monomialGroup}(R, \iota)$. -/
theorem imprimitiveGroupG1_le_monomialGroup (m : ℕ) :
    imprimitiveGroupG1 R ι m ≤ TauCeti.monomialGroup R ι := by
  rintro g ⟨x, rfl⟩; exact monomialLinearEquiv_mem_monomialGroup _ _

/-- **TauCeti Bridge**: $G(1, 1, \iota) = \mathrm{permutationGroup}(R, \iota)$. -/
theorem imprimitiveGroupG1_one_eq_permutationGroup :
    imprimitiveGroupG1 R ι 1 = TauCeti.permutationGroup R ι := by
  rw [← permLinearEquiv_range_eq_permutationGroup]; ext g
  rw [mem_imprimitiveGroupG1_iff, MonoidHom.mem_range]
  refine ⟨?_, fun ⟨σ, hσ⟩ ↦ ⟨1, σ, by rw [← hσ, permLinearEquiv_def]; rfl⟩⟩
  rintro ⟨u, σ, rfl⟩
  have hu : (fun i ↦ (u i : Rˣ)) = 1 := funext fun i ↦ by
    simpa using (mem_rootsOfUnity 1 (u i : Rˣ)).mp (u i).property
  exact ⟨σ, by rw [hu, ← permLinearEquiv_def]⟩

/-- Over a nontrivial commutative semiring $R$, `monomialSemidirectHom m` is injective. -/
theorem monomialSemidirectHom_injective [Nontrivial R] (m : ℕ) :
    Function.Injective (monomialSemidirectHom (R := R) (ι := ι) m) := fun x y h ↦ by
  have hpair := monomialLinearEquiv_injective (R := R) (ι := ι)
    (a₁ := (fun i ↦ (x.left i : Rˣ), x.right)) (a₂ := (fun i ↦ (y.left i : Rˣ), y.right)) h
  have hl : x.left = y.left := funext fun i ↦ Subtype.ext (congr_fun (congr_arg Prod.fst hpair) i)
  have hr : x.right = y.right := congr_arg Prod.snd hpair
  cases x; cases y; simp only at hl hr; subst hl hr; rfl

/-- Wreath semidirect isomorphism onto $G(m, 1, \iota)$ over nontrivial $R$. -/
noncomputable def monomialSemidirectMulEquiv [Nontrivial R] (m : ℕ) :
    ((ι → rootsOfUnity m R) ⋊[monomialWreathMulAut (R := R) (ι := ι) m] Equiv.Perm ι) ≃*
      imprimitiveGroupG1 R ι m :=
  MulEquiv.ofBijective (monomialSemidirectHom (R := R) (ι := ι) m).rangeRestrict
    ⟨fun _ _ h ↦ monomialSemidirectHom_injective m (congr_arg Subtype.val h),
      (monomialSemidirectHom (R := R) (ι := ι) m).rangeRestrict_surjective⟩

@[simp, grind =] theorem coe_monomialSemidirectMulEquiv_apply [Nontrivial R] (m : ℕ)
    (x : (ι → rootsOfUnity m R) ⋊[monomialWreathMulAut (R := R) (ι := ι) m] Equiv.Perm ι) :
    (monomialSemidirectMulEquiv m x : (ι → R) ≃ₗ[R] (ι → R)) =
      monomialLinearEquiv (fun i ↦ (x.left i : Rˣ)) x.right := rfl

/-- The inverse of `monomialSemidirectMulEquiv m` maps $M(u, \sigma)$ back to $(u, \sigma)$. -/
theorem monomialSemidirectMulEquiv_symm_monomialLinearEquiv [Nontrivial R] (m : ℕ)
    (u : ι → rootsOfUnity m R) (σ : Equiv.Perm ι) :
    (monomialSemidirectMulEquiv m).symm
      ⟨monomialLinearEquiv (fun i ↦ (u i : Rˣ)) σ, mem_imprimitiveGroupG1_iff.mpr ⟨u, σ, rfl⟩⟩ =
      ⟨u, σ⟩ := (monomialSemidirectMulEquiv m).symm_apply_apply ⟨u, σ⟩
end MonomialSemiring
section CoordScaleAndMonomialSwap
variable {R ι : Type*} [CommSemiring R] [DecidableEq ι]
/-- Single-coordinate diagonal scaling $D_{i, a}$ scaling coordinate $i$ by $a \in R^\times$. -/
def coordScaleLinearEquiv (i : ι) (a : Rˣ) : (ι → R) ≃ₗ[R] (ι → R) :=
  diagLinearEquiv (Pi.mulSingle i a)

theorem coordScaleLinearEquiv_def (i : ι) (a : Rˣ) :
    coordScaleLinearEquiv i a = diagLinearEquiv (Pi.mulSingle i a) := rfl

@[simp, grind =] theorem coordScaleLinearEquiv_apply (i : ι) (a : Rˣ) (v : ι → R) (j : ι) :
    coordScaleLinearEquiv i a v j = (if j = i then (a : R) else 1) * v j := by
  by_cases hj : j = i <;> simp [coordScaleLinearEquiv, hj]

@[simp, grind =] theorem coordScaleLinearEquiv_symm_apply (i : ι) (a : Rˣ) (v : ι → R) (j : ι) :
    (coordScaleLinearEquiv i a).symm v j = (if j = i then ((a⁻¹ : Rˣ) : R) else 1) * v j := by
  by_cases hj : j = i <;> simp [coordScaleLinearEquiv, hj]

@[simp] theorem coordScaleLinearEquiv_mul_same (i : ι) (a b : Rˣ) :
    coordScaleLinearEquiv i a * coordScaleLinearEquiv i b = coordScaleLinearEquiv i (a * b) := by
  ext v j; by_cases hj : j = i <;> simp [hj, mul_assoc]

/-- Monomial transposition $T_{i, j, a}$ swapping $i, j$ with weights $a, a^{-1}$. -/
def monomialSwapLinearEquiv (i j : ι) (a : Rˣ) : (ι → R) ≃ₗ[R] (ι → R) :=
  monomialLinearEquiv (Function.update (Function.update 1 i a) j a⁻¹) (Equiv.swap i j)

theorem monomialSwapLinearEquiv_def (i j : ι) (a : Rˣ) : monomialSwapLinearEquiv i j a =
      monomialLinearEquiv (Function.update (Function.update 1 i a) j a⁻¹) (Equiv.swap i j) := rfl

@[simp, grind =] theorem monomialSwapLinearEquiv_apply (i j : ι) (a : Rˣ) (v : ι → R) (k : ι) :
    monomialSwapLinearEquiv i j a v k =
      if k = j then ((a⁻¹ : Rˣ) : R) * v i else if k = i then (a : R) * v j else v k := by
  rcases eq_or_ne k j with rfl | hkj; · simp [monomialSwapLinearEquiv]
  rcases eq_or_ne k i with rfl | hki <;>
    simp [monomialSwapLinearEquiv, *, Equiv.swap_apply_of_ne_of_ne]

@[simp, grind =] theorem monomialSwapLinearEquiv_symm_apply (i j : ι) (a : Rˣ) (v : ι → R) (k : ι) :
    (monomialSwapLinearEquiv i j a).symm v k =
      if k = i then (a : R) * v j else if k = j then ((a⁻¹ : Rˣ) : R) * v i else v k := by
  rcases eq_or_ne k i with rfl | hki; · simp [monomialSwapLinearEquiv]
  rcases eq_or_ne k j with rfl | hkj <;>
    simp [monomialSwapLinearEquiv, *, Ne.symm hki, Equiv.swap_apply_of_ne_of_ne]

/-- Coordinate evaluation of $T_{i, j, a}$ when $i \neq j$, testing $k = i$ before $k = j$. -/
@[grind =] theorem monomialSwapLinearEquiv_apply_of_ne {i j : ι} (hij : i ≠ j) (a : Rˣ) (v : ι → R)
    (k : ι) : monomialSwapLinearEquiv i j a v k =
      if k = i then (a : R) * v j else if k = j then ((a⁻¹ : Rˣ) : R) * v i else v k := by
  rw [monomialSwapLinearEquiv_apply]; rcases eq_or_ne k i with rfl | hki <;> simp [*]

/-- At $a = 1$ with $i \neq j$, $T_{i, j, 1} = P_{(i\, j)}$. -/
theorem monomialSwapLinearEquiv_one {i j : ι} (hij : i ≠ j) :
    monomialSwapLinearEquiv i j (1 : Rˣ) = permLinearEquiv (R := R) (Equiv.swap i j) := by
  ext v k; rw [monomialSwapLinearEquiv_apply_of_ne hij]; rcases eq_or_ne k i with rfl | hki; · simp
  rcases eq_or_ne k j with rfl | hkj <;> simp [*, Equiv.swap_apply_of_ne_of_ne]
end CoordScaleAndMonomialSwap
section DiagonalCharacterAndImprimitiveSubgroups
variable {R ι : Type*} [CommSemiring R] [Fintype ι]
/-- Diagonal product homomorphism $\tilde{\epsilon}_m(u, \sigma) = \prod_{i \in \iota} u_i$. -/
def monomialSemidirectDiagDetHom (m : ℕ) :
    ((ι → rootsOfUnity m R) ⋊[monomialWreathMulAut (R := R) (ι := ι) m] Equiv.Perm ι) →* Rˣ where
  toFun x := ∏ i : ι, (x.left i : Rˣ)
  map_one' := by simp
  map_mul' x y := by
    simp only [SemidirectProduct.mul_left, Pi.mul_apply, Subgroup.coe_mul, Finset.prod_mul_distrib]
    exact congr_arg _ (Fintype.prod_equiv x.right⁻¹ _ _ fun _ ↦ rfl)

@[simp, grind =] theorem monomialSemidirectDiagDetHom_apply (m : ℕ)
    (x : (ι → rootsOfUnity m R) ⋊[monomialWreathMulAut (R := R) (ι := ι) m] Equiv.Perm ι) :
    monomialSemidirectDiagDetHom m x = ∏ i : ι, (x.left i : Rˣ) := rfl

variable (R ι) in
/-- Shephard–Todd imprimitive monomial group $G(de, e, \iota) \le \mathrm{GL}_R(\iota \to R)$. -/
def imprimitiveGroupG (d e : ℕ) : Subgroup ((ι → R) ≃ₗ[R] (ι → R)) :=
  ((powMonoidHom d).comp (monomialSemidirectDiagDetHom (R := R) (ι := ι) (d * e))).ker.map
    (monomialSemidirectHom (R := R) (ι := ι) (d * e))

theorem imprimitiveGroupG_def (d e : ℕ) : imprimitiveGroupG R ι d e =
      ((powMonoidHom d).comp (monomialSemidirectDiagDetHom (R := R) (ι := ι) (d * e))).ker.map
        (monomialSemidirectHom (R := R) (ι := ι) (d * e)) := rfl

@[simp, grind =] theorem mem_imprimitiveGroupG_iff {d e : ℕ} {g : (ι → R) ≃ₗ[R] (ι → R)} :
    g ∈ imprimitiveGroupG R ι d e ↔ ∃ (u : ι → rootsOfUnity (d * e) R) (σ : Equiv.Perm ι),
      (∏ i : ι, (u i : Rˣ)) ^ d = 1 ∧ monomialLinearEquiv (fun i ↦ (u i : Rˣ)) σ = g := by
  rw [imprimitiveGroupG_def, Subgroup.mem_map]
  exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x.left, x.right, hx, h⟩, fun ⟨u, σ, hu, h⟩ ↦ ⟨⟨u, σ⟩, hu, h⟩⟩

/-- Inclusion $G(de, e, \iota) \le G(de, 1, \iota)$. -/
theorem imprimitiveGroupG_le_imprimitiveGroupG1 (d e : ℕ) :
    imprimitiveGroupG R ι d e ≤ imprimitiveGroupG1 R ι (d * e) := fun _ hg ↦
  let ⟨u, σ, _, h⟩ := mem_imprimitiveGroupG_iff.mp hg; mem_imprimitiveGroupG1_iff.mpr ⟨u, σ, h⟩

/-- **TauCeti Bridge**: $G(de, e, \iota) \le \mathrm{monomialGroup}(R, \iota)$. -/
theorem imprimitiveGroupG_le_monomialGroup (d e : ℕ) :
    imprimitiveGroupG R ι d e ≤ TauCeti.monomialGroup R ι :=
  (imprimitiveGroupG_le_imprimitiveGroupG1 d e).trans (imprimitiveGroupG1_le_monomialGroup _)

/-- Inclusion $G(d, 1, \iota) \le G(de, e, \iota)$. -/
theorem imprimitiveGroupG1_le_imprimitiveGroupG (d e : ℕ) :
    imprimitiveGroupG1 R ι d ≤ imprimitiveGroupG R ι d e := by
  intro g hg; rcases mem_imprimitiveGroupG1_iff.mp hg with ⟨u, σ, rfl⟩
  refine mem_imprimitiveGroupG_iff.mpr ⟨fun i ↦ ⟨(u i : Rˣ), ?_⟩, σ, ?_, rfl⟩
  · rw [mem_rootsOfUnity, pow_mul, (mem_rootsOfUnity d (u i : Rˣ)).mp (u i).property, one_pow]
  · rw [← Finset.prod_pow]
    exact Finset.prod_eq_one fun i _ ↦ (mem_rootsOfUnity d (u i : Rˣ)).mp (u i).property

/-- At $e = 1$, $G(d, 1, \iota) = \mathrm{imprimitiveGroupG1}(R, \iota, d)$. -/
@[simp] theorem imprimitiveGroupG_one (d : ℕ) :
    imprimitiveGroupG R ι d 1 = imprimitiveGroupG1 R ι d :=
  le_antisymm (by simpa using imprimitiveGroupG_le_imprimitiveGroupG1 (R := R) (ι := ι) d 1)
    (imprimitiveGroupG1_le_imprimitiveGroupG d 1)

/-- Diagonal product character $\epsilon_m : G(m, 1, \iota) \to^* R^\times$. -/
noncomputable def imprimitiveDiagDetChar [Nontrivial R] (m : ℕ) : imprimitiveGroupG1 R ι m →* Rˣ :=
  (monomialSemidirectDiagDetHom (R := R) (ι := ι) m).comp
    (monomialSemidirectMulEquiv (R := R) (ι := ι) m).symm.toMonoidHom

theorem imprimitiveDiagDetChar_def [Nontrivial R] (m : ℕ) :
    imprimitiveDiagDetChar (R := R) (ι := ι) m =
      (monomialSemidirectDiagDetHom (R := R) (ι := ι) m).comp
        (monomialSemidirectMulEquiv (R := R) (ι := ι) m).symm.toMonoidHom := rfl

@[simp, grind =] theorem imprimitiveDiagDetChar_monomialSemidirectMulEquiv [Nontrivial R] (m : ℕ)
    (x : (ι → rootsOfUnity m R) ⋊[monomialWreathMulAut (R := R) (ι := ι) m] Equiv.Perm ι) :
    imprimitiveDiagDetChar m (monomialSemidirectMulEquiv m x) = ∏ i : ι, (x.left i : Rˣ) := by
  rw [imprimitiveDiagDetChar_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_apply, monomialSemidirectDiagDetHom_apply]

/-- On $M(u, \sigma) \in G(m, 1, \iota)$, `imprimitiveDiagDetChar m` returns $\prod_i u_i$. -/
theorem imprimitiveDiagDetChar_monomialLinearEquiv [Nontrivial R] (m : ℕ)
    (u : ι → rootsOfUnity m R) (σ : Equiv.Perm ι) :
    imprimitiveDiagDetChar m
      ⟨monomialLinearEquiv (fun i ↦ (u i : Rˣ)) σ, mem_imprimitiveGroupG1_iff.mpr ⟨u, σ, rfl⟩⟩ =
      ∏ i : ι, (u i : Rˣ) := imprimitiveDiagDetChar_monomialSemidirectMulEquiv m ⟨u, σ⟩

/-- Inside $G(de, 1, \iota)$, $G(de, e, \iota) = \ker(\epsilon_{de}^{\, d})$. -/
theorem imprimitiveGroupG_eq_ker_pow_imprimitiveDiagDetChar [Nontrivial R] (d e : ℕ) :
    (imprimitiveGroupG R ι d e).subgroupOf (imprimitiveGroupG1 R ι (d * e)) =
      ((powMonoidHom d).comp (imprimitiveDiagDetChar (R := R) (ι := ι) (d * e))).ker := by
  ext ⟨g, hg⟩; rcases mem_imprimitiveGroupG1_iff.mp hg with ⟨u, σ, rfl⟩
  simp only [Subgroup.mem_subgroupOf, mem_imprimitiveGroupG_iff, MonoidHom.mem_ker,
    MonoidHom.comp_apply, powMonoidHom_apply, imprimitiveDiagDetChar_monomialLinearEquiv]
  refine ⟨fun ⟨u', σ', hu', heq⟩ ↦ ?_, fun hu ↦ ⟨u, σ, hu, rfl⟩⟩
  have hfun : (fun i ↦ (u' i : Rˣ)) = (fun i ↦ (u i : Rˣ)) := congr_arg Prod.fst
    (monomialLinearEquiv_injective (R := R) (ι := ι)
      (a₁ := (fun i ↦ (u' i : Rˣ), σ')) (a₂ := (fun i ↦ (u i : Rˣ), σ)) heq)
  rwa [← Finset.prod_congr rfl fun i _ ↦ congr_fun hfun i]
end DiagonalCharacterAndImprimitiveSubgroups
section MonomialDeterminantAndFiniteness
variable {R ι : Type*} [CommRing R]
section Determinant
variable [Fintype ι]
private theorem toLinearMap_monomialLinearEquiv_eq_mulVecLin [DecidableEq ι] (c : ι → Rˣ)
    (σ : Equiv.Perm ι) : (monomialLinearEquiv c σ).toLinearMap =
      Matrix.mulVecLin (Matrix.diagonal (fun i ↦ (c i : R)) * Equiv.Perm.permMatrix R σ⁻¹) := by
  ext j i; simp [Matrix.mulVec_diagonal, Equiv.Perm.inv_def, Pi.single_apply]

/-- Determinant $\det M(c, \sigma) = \mathrm{sgn}(\sigma) \prod_{i \in \iota} c_i$ in $R$. -/
theorem coe_det_monomialLinearEquiv [DecidableEq ι] (c : ι → Rˣ) (σ : Equiv.Perm ι) :
    ((monomialLinearEquiv c σ).det : R) = (Equiv.Perm.sign σ : R) * ∏ i, (c i : R) := by
  rw [LinearEquiv.coe_det, toLinearMap_monomialLinearEquiv_eq_mulVecLin, Matrix.det_mulVecLin,
    Matrix.det_mul, Matrix.det_diagonal, Matrix.det_permutation, Equiv.Perm.sign_inv, mul_comm]

/-- Unit-valued determinant formula for `monomialLinearEquiv c σ`. -/
@[simp] theorem det_monomialLinearEquiv [DecidableEq ι] (c : ι → Rˣ) (σ : Equiv.Perm ι) :
    (monomialLinearEquiv c σ).det =
      Units.map (Int.castRingHom R).toMonoidHom (Equiv.Perm.sign σ) * ∏ i, c i :=
  Units.ext <| by rw [coe_det_monomialLinearEquiv, Units.val_mul, Units.coe_map,
    ← Units.coeHom_apply (∏ i, c i), map_prod]; rfl

@[simp] theorem det_diagLinearEquiv (c : ι → Rˣ) : (diagLinearEquiv c).det = ∏ i, c i := by
  classical simp [diagLinearEquiv]

/-- In $R$, the determinant of `permLinearEquiv σ` equals `Equiv.Perm.sign σ`. -/
theorem coe_det_permLinearEquiv [DecidableEq ι] (σ : Equiv.Perm ι) :
    ((permLinearEquiv (R := R) σ).det : R) = Equiv.Perm.sign σ := by simp [permLinearEquiv]

@[simp] theorem det_toLinearMap_permLinearEquiv [DecidableEq ι] (σ : Equiv.Perm ι) :
    LinearMap.det (permLinearEquiv (R := R) σ).toLinearMap = Equiv.Perm.sign σ := by
  rw [← LinearEquiv.coe_det, coe_det_permLinearEquiv]
end Determinant
section Finiteness
variable [IsDomain R]
/-- Over an integral domain $R$ with finite $\iota$ and $m \neq 0$, $G(m, 1, \iota)$ is finite. -/
instance instFiniteImprimitiveGroupG1 [Finite ι] {m : ℕ} [NeZero m] :
    Finite (imprimitiveGroupG1 R ι m) :=
  Finite.of_surjective (fun p : (ι → rootsOfUnity m R) × Equiv.Perm ι ↦
    (monomialSemidirectHom (R := R) (ι := ι) m).rangeRestrict ⟨p.1, p.2⟩)
    fun ⟨_, hg⟩ ↦ let ⟨u, σ, h⟩ := mem_imprimitiveGroupG1_iff.mp hg; ⟨(u, σ), Subtype.ext h⟩

/-- Over an integral domain $R$ with finite $\iota$ and $1 \le m$, $G(m, 1, \iota)$ is finite. -/
theorem finite_imprimitiveGroupG1 [Finite ι] {m : ℕ} (hm : 1 ≤ m) :
    Finite (imprimitiveGroupG1 R ι m) := have : NeZero m := ⟨by omega⟩; inferInstance

/-- Over a domain $R$ with finite $\iota$ and $d e \neq 0$, $G(de, e, \iota)$ is finite. -/
instance instFiniteImprimitiveGroupG [Fintype ι] {d e : ℕ} [NeZero (d * e)] :
    Finite (imprimitiveGroupG R ι d e) :=
  Finite.of_injective (Subgroup.inclusion (imprimitiveGroupG_le_imprimitiveGroupG1 d e))
    (Subgroup.inclusion_injective _)

/-- Over a domain $R$ with finite $\iota$ and $1 \le d e$, $G(de, e, \iota)$ is finite. -/
theorem finite_imprimitiveGroupG [Fintype ι] {d e : ℕ} (hde : 1 ≤ d * e) :
    Finite (imprimitiveGroupG R ι d e) := have : NeZero (d * e) := ⟨by omega⟩; inferInstance
end Finiteness
end MonomialDeterminantAndFiniteness
section UnitaryAndReflections
/-- On $\mathbb{C}^n$, $M(u, \sigma)$ with $u_i \in \mu_m(\mathbb{C})$ ($1 \le m$) is unitary. -/
theorem isUnitary_monomialLinearEquiv_of_mem_rootsOfUnity {m n : ℕ} (hm : 1 ≤ m)
    (u : Fin n → rootsOfUnity m ℂ) (σ : Equiv.Perm (Fin n)) :
    (monomialLinearEquiv (fun i ↦ (u i : ℂˣ)) σ).IsUnitary := by
  rw [LinearEquiv.isUnitary_iff]; intro x y; rw [inner_fin_apply, inner_fin_apply]
  simp only [monomialLinearEquiv_apply, star_mul]
  have hunit : ∀ i : Fin n, star ((u i : ℂˣ) : ℂ) * ((u i : ℂˣ) : ℂ) = 1 := fun i ↦ by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.norm_eq_one_of_pow_eq_one (n := m) (by rw [← Units.val_pow_eq_pow_val,
        (mem_rootsOfUnity m (u i : ℂˣ)).mp (u i).property, Units.val_one]) (by omega),
      one_pow, Complex.ofReal_one]
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans
    (Fintype.sum_equiv σ⁻¹ (fun i ↦ star (x (σ⁻¹ i)) * y (σ⁻¹ i))
      (fun j ↦ star (x j) * y j) fun _ ↦ rfl)
  rw [show (star (x (σ⁻¹ i)) * star ((u i : ℂˣ) : ℂ)) * (((u i : ℂˣ) : ℂ) * y (σ⁻¹ i)) =
    (star ((u i : ℂˣ) : ℂ) * ((u i : ℂˣ) : ℂ)) * (star (x (σ⁻¹ i)) * y (σ⁻¹ i)) by ring,
    hunit i, one_mul]

/-- For $1 \le m$, $G(m, 1, n) \le \mathrm{U}_n(\mathbb{C})$. -/
theorem imprimitiveGroupG1_le_unitarySubgroup {m n : ℕ} (hm : 1 ≤ m) :
    imprimitiveGroupG1 ℂ (Fin n) m ≤ LinearEquiv.unitarySubgroup ℂ (Fin n → ℂ) := fun _ hg ↦
  let ⟨u, σ, h⟩ := mem_imprimitiveGroupG1_iff.mp hg; h ▸ LinearEquiv.mem_unitarySubgroup_iff.mpr
    (isUnitary_monomialLinearEquiv_of_mem_rootsOfUnity hm u σ)

/-- For $1 \le m$, every element of $G(m, 1, n)$ on $\mathbb{C}^n$ is unitary. -/
theorem isUnitary_of_mem_imprimitiveGroupG1 {m n : ℕ} (hm : 1 ≤ m)
    {g : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)} (hg : g ∈ imprimitiveGroupG1 ℂ (Fin n) m) : g.IsUnitary :=
  LinearEquiv.mem_unitarySubgroup_iff.mp (imprimitiveGroupG1_le_unitarySubgroup hm hg)

/-- For $1 \le d e$, $G(de, e, n) \le \mathrm{U}_n(\mathbb{C})$. -/
theorem imprimitiveGroupG_le_unitarySubgroup {d e n : ℕ} (hde : 1 ≤ d * e) :
    imprimitiveGroupG ℂ (Fin n) d e ≤ LinearEquiv.unitarySubgroup ℂ (Fin n → ℂ) :=
  (imprimitiveGroupG_le_imprimitiveGroupG1 d e).trans (imprimitiveGroupG1_le_unitarySubgroup hde)

/-- For $1 \le d e$, every element of $G(de, e, n)$ on $\mathbb{C}^n$ is unitary. -/
theorem isUnitary_of_mem_imprimitiveGroupG {d e n : ℕ} (hde : 1 ≤ d * e)
    {g : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)} (hg : g ∈ imprimitiveGroupG ℂ (Fin n) d e) : g.IsUnitary :=
  LinearEquiv.mem_unitarySubgroup_iff.mp (imprimitiveGroupG_le_unitarySubgroup hde hg)
section FieldReflections
variable {K ι : Type*} [Field K] [DecidableEq ι]
private lemma isReflection_of_span {V : Type*} [AddCommGroup V] [Module K V] {g : V ≃ₗ[K] V}
    (r u : V) (hr : r ≠ 0) (hf : ∀ v, v - g v ∈ K ∙ r) (hu : u - g u = r) : g.IsReflection := by
  rw [LinearEquiv.isReflection_iff, show LinearMap.range (LinearMap.id - g.toLinearMap) = K ∙ r from
    le_antisymm (by rintro _ ⟨v, rfl⟩; exact hf v)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr ⟨u, hu⟩)]
  exact finrank_span_singleton hr

/-- Over a field $K$, $D_{i, a}$ ($a \neq 1$) is a linear reflection on $\iota \to K$. -/
theorem isReflection_coordScaleLinearEquiv {i : ι} {a : Kˣ} (ha : a ≠ 1) :
    (coordScaleLinearEquiv i a).IsReflection := by
  have ha0 : (1 : K) - (a : K) ≠ 0 := fun h ↦ ha (Units.ext (sub_eq_zero.mp h).symm)
  refine isReflection_of_span (Pi.single i (1 : K)) (Pi.single i (1 - (a : K))⁻¹)
    (Pi.single_ne_zero_iff.mpr one_ne_zero) (fun v ↦ ?_) ?_
  · rw [show v - coordScaleLinearEquiv i a v = ((1 - (a : K)) * v i) • Pi.single i (1 : K) by
      ext j; rcases eq_or_ne j i with rfl | hj; · simp; ring
      · simp [hj]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · ext j; rcases eq_or_ne j i with rfl | hj
    · simp only [Pi.sub_apply, Pi.single_eq_same, coordScaleLinearEquiv_apply, ↓reduceIte]
      linear_combination mul_inv_cancel₀ ha0
    · simp [hj]

/-- Over a field $K$, $T_{i, j, a}$ ($i \neq j$) is a linear reflection on $\iota \to K$. -/
theorem isReflection_monomialSwapLinearEquiv {i j : ι} (hij : i ≠ j) (a : Kˣ) :
    (monomialSwapLinearEquiv i j a).IsReflection := by
  set r : ι → K := Pi.single i (1 : K) - ((a⁻¹ : Kˣ) : K) • Pi.single j (1 : K)
  refine isReflection_of_span r (Pi.single i (1 : K))
    (fun h ↦ by simpa [r, hij] using congr_fun h i) (fun v ↦ ?_) ?_
  · rw [show v - monomialSwapLinearEquiv i j a v = (v i - (a : K) * v j) • r by
      ext k; simp only [Pi.sub_apply, monomialSwapLinearEquiv_apply_of_ne hij, Pi.smul_apply, r,
        smul_eq_mul]
      rcases eq_or_ne k i with rfl | hki; · simp [hij]
      rcases eq_or_ne k j with rfl | hkj
      · simp only [hki, ↓reduceIte, Pi.single_eq_of_ne hki, Pi.single_eq_same, mul_one, zero_sub,
          mul_neg]; linear_combination -v k * Units.inv_mul a
      · simp [hki, hkj]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · ext k; simp only [Pi.sub_apply, monomialSwapLinearEquiv_apply_of_ne hij]
    rcases eq_or_ne k i with rfl | hki; · simp [r, hij]
    rcases eq_or_ne k j with rfl | hkj <;> simp [r, *]

/-- Every transposition $P_{(i\, j)}$ ($i \neq j$) is a linear reflection on $\iota \to K$. -/
theorem isReflection_permLinearEquiv_swap {i j : ι} (hij : i ≠ j) :
    (permLinearEquiv (R := K) (Equiv.swap i j)).IsReflection :=
  monomialSwapLinearEquiv_one (R := K) hij ▸ isReflection_monomialSwapLinearEquiv hij 1
end FieldReflections
private lemma prod_pi_mulSingle_univ {ι M : Type*} [CommMonoid M] [Fintype ι] [DecidableEq ι]
    (i : ι) (a : M) : (∏ k : ι, Pi.mulSingle i a k) = a := by
  rw [Finset.prod_eq_single i]; · simp
  · intro k _ hki; exact Pi.mulSingle_eq_of_ne (M := fun _ : ι ↦ M) hki a
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma prod_mulSingle_telescoping {ι M : Type*} [CommGroup M] [Fintype ι] [DecidableEq ι]
    (c : ι → M) (i₀ : ι) : (∏ i ∈ Finset.univ.erase i₀,
      (Pi.mulSingle i (c i) * Pi.mulSingle i₀ (c i)⁻¹)) * Pi.mulSingle i₀ (∏ i, c i) = c := by
  ext j; rcases eq_or_ne j i₀ with rfl | hj
  · simp only [Pi.mul_apply, Finset.prod_apply, Pi.mulSingle_eq_same]
    rw [Finset.prod_congr rfl fun x hx ↦ by
      rw [Pi.mulSingle_eq_of_ne (Finset.ne_of_mem_erase hx).symm, one_mul],
      Finset.prod_inv_distrib, ← Finset.mul_prod_erase Finset.univ c (Finset.mem_univ j),
      mul_comm (c j), inv_mul_cancel_left]
  · simp only [Pi.mul_apply, Finset.prod_apply, Pi.mulSingle_eq_of_ne hj, mul_one]
    rw [Finset.prod_eq_single j]; · simp
    · intro x _ hxj; exact Pi.mulSingle_eq_of_ne (M := fun _ : ι ↦ M) hxj.symm (c x)
    · intro hj_mem; exact absurd (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩) hj_mem

private lemma coe_mulSingle_pair {R ι : Type*} [CommSemiring R] [DecidableEq ι] {m : ℕ}
    (i j : ι) (ξ : rootsOfUnity m R) :
    (fun k ↦ (((Pi.mulSingle i ξ * Pi.mulSingle j ξ⁻¹ : ι → rootsOfUnity m R) k) : Rˣ)) =
      Pi.mulSingle i (ξ : Rˣ) * Pi.mulSingle j (ξ : Rˣ)⁻¹ := by
  ext k; simp only [Pi.mul_apply, Pi.mulSingle_apply]; split_ifs <;> rfl

private lemma oppPairScale_apply {R ι : Type*} [CommSemiring R] [DecidableEq ι] {i j : ι}
    (hij : i ≠ j) (ζ : Rˣ) (v : ι → R) (k : ι) :
    (coordScaleLinearEquiv i ζ * coordScaleLinearEquiv j ζ⁻¹) v k =
      if k = i then (ζ : R) * v k else if k = j then ((ζ⁻¹ : Rˣ) : R) * v k else v k := by
  simp only [mul_apply_eq_comp, coordScaleLinearEquiv_apply]
  rcases eq_or_ne k i with rfl | hki; · simp [hij]
  rcases eq_or_ne k j with rfl | hkj <;> simp [*]

private lemma monomialSwap_mul_swap {R ι : Type*} [CommSemiring R] [DecidableEq ι] {i j : ι}
    (hij : i ≠ j) (ζ : Rˣ) :
    monomialSwapLinearEquiv i j ζ * permLinearEquiv (R := R) (Equiv.swap i j) =
      coordScaleLinearEquiv i ζ * coordScaleLinearEquiv j ζ⁻¹ := by
  ext v k; rw [oppPairScale_apply hij]
  simp only [mul_apply_eq_comp, permLinearEquiv_apply, Equiv.Perm.inv_def, Equiv.symm_swap,
    monomialSwapLinearEquiv_apply_of_ne hij]
  rcases eq_or_ne k i with rfl | hki; · simp
  rcases eq_or_ne k j with rfl | hkj <;> simp [*, Equiv.swap_apply_of_ne_of_ne]

private lemma oppPairScale_mem_imprimitiveGroupG {R ι : Type*} [CommSemiring R] [Fintype ι]
    [DecidableEq ι] {d e : ℕ} {i j : ι} (hij : i ≠ j) (ξ : rootsOfUnity (d * e) R) :
    coordScaleLinearEquiv i (ξ : Rˣ) * coordScaleLinearEquiv j (ξ : Rˣ)⁻¹ ∈
      imprimitiveGroupG R ι d e := by
  refine mem_imprimitiveGroupG_iff.mpr ⟨Pi.mulSingle i ξ * Pi.mulSingle j ξ⁻¹, 1, ?_, ?_⟩
  · rw [coe_mulSingle_pair, Pi.mul_def, Finset.prod_mul_distrib, prod_pi_mulSingle_univ,
      prod_pi_mulSingle_univ, mul_inv_cancel, one_pow]
  · ext w k; rw [coe_mulSingle_pair, oppPairScale_apply hij]
    simp only [monomialLinearEquiv_apply, Equiv.Perm.one_apply, inv_one, Pi.mul_apply]
    rcases eq_or_ne k i with rfl | hki; · simp [hij]
    rcases eq_or_ne k j with rfl | hkj <;> simp [*]

/-- Over any field $K$ and finite index type $\iota$, $G(de, e, \iota)$ is a reflection group. -/
theorem isReflectionGroup_imprimitiveGroupG {K ι : Type*} [Field K] [Fintype ι] (d e : ℕ) :
    (imprimitiveGroupG K ι d e).IsReflectionGroup := by classical
  rw [Subgroup.isReflectionGroup_iff]; set G := imprimitiveGroupG K ι d e
  refine le_antisymm G.reflectionSubgroup_le ?_; rw [Subgroup.reflectionSubgroup_def]
  set H := Subgroup.closure G.reflections
  have hperm_mem : ∀ σ : Equiv.Perm ι, permLinearEquiv (R := K) σ ∈ H := fun σ ↦ by
    have hmem : σ ∈ Subgroup.closure {τ : Equiv.Perm ι | τ.IsSwap} := by
      rw [Equiv.Perm.closure_isSwap]; trivial
    refine Subgroup.closure_induction ?_ (by rw [map_one]; exact H.one_mem)
      (fun _ _ _ _ h1 h2 ↦ by rw [map_mul]; exact H.mul_mem h1 h2)
      (fun _ _ h1 ↦ by rw [map_inv]; exact H.inv_mem h1) hmem
    rintro τ ⟨i, j, hij, rfl⟩
    exact Subgroup.subset_closure (Subgroup.mem_reflections_iff.mpr
      ⟨mem_imprimitiveGroupG_iff.mpr ⟨1, Equiv.swap i j, by simp, by ext; simp⟩,
        isReflection_permLinearEquiv_swap hij⟩)
  have hcoord_d : ∀ (i : ι) (ζ : Kˣ), ζ ^ (d * e) = 1 → ζ ^ d = 1 →
      coordScaleLinearEquiv i ζ ∈ H := fun i ζ hde hd_pow ↦ by
    rcases eq_or_ne ζ 1 with rfl | hζ1
    · rw [show coordScaleLinearEquiv i (1 : Kˣ) = 1 by ext; simp]; exact H.one_mem
    · refine Subgroup.subset_closure (Subgroup.mem_reflections_iff.mpr
        ⟨?_, isReflection_coordScaleLinearEquiv hζ1⟩)
      let u : ι → rootsOfUnity (d * e) K := Pi.mulSingle i ⟨ζ, (mem_rootsOfUnity _ _).mpr hde⟩
      have hcoe : (fun k ↦ (u k : Kˣ)) = Pi.mulSingle i ζ := by
        ext k; by_cases hk : k = i <;> simp [u, hk]
      exact mem_imprimitiveGroupG_iff.mpr ⟨_, 1, by rwa [hcoe, prod_pi_mulSingle_univ],
        by rw [coordScaleLinearEquiv_def, diagLinearEquiv_def, hcoe]⟩
  have hpair : ∀ {i j : ι}, i ≠ j → ∀ ξ : rootsOfUnity (d * e) K,
      coordScaleLinearEquiv i (ξ : Kˣ) * coordScaleLinearEquiv j (ξ : Kˣ)⁻¹ ∈ H := by
    intro i j hij ξ; have hswapG : monomialSwapLinearEquiv i j (ξ : Kˣ) ∈ G := by
      have hm := G.mul_mem (oppPairScale_mem_imprimitiveGroupG hij ξ)
        (G.reflectionSubgroup_le (hperm_mem (Equiv.swap i j)))
      rwa [← monomialSwap_mul_swap hij, mul_assoc, ← map_mul, Equiv.swap_mul_self, map_one, mul_one]
        at hm
    exact monomialSwap_mul_swap hij (ξ : Kˣ) ▸ H.mul_mem
      (Subgroup.subset_closure (Subgroup.mem_reflections_iff.mpr
        ⟨hswapG, isReflection_monomialSwapLinearEquiv hij (ξ : Kˣ)⟩))
      (hperm_mem (Equiv.swap i j))
  intro g hg; rcases mem_imprimitiveGroupG_iff.mp hg with ⟨u, σ, hu_pow, rfl⟩
  rw [← diagLinearEquiv_mul_permLinearEquiv]; refine H.mul_mem ?_ (hperm_mem σ)
  rcases isEmpty_or_nonempty ι with h0 | ⟨⟨i₀⟩⟩
  · rw [show diagLinearEquiv (fun i : ι ↦ (u i : Kˣ)) = 1 by ext v i; exact h0.elim i]
    exact H.one_mem
  · let Hc : Subgroup (ι → Kˣ) := H.comap (diagLinearEquivHom (R := K) (ι := ι))
    suffices hmem_c : (fun i ↦ (u i : Kˣ)) ∈ Hc by simpa [Hc] using hmem_c
    rw [← prod_mulSingle_telescoping (fun i ↦ (u i : Kˣ)) i₀]
    refine Hc.mul_mem (Subgroup.prod_mem Hc fun i hi ↦ ?_) ?_
    · simpa [Hc, map_mul, ← coordScaleLinearEquiv_def] using
        hpair (Finset.ne_of_mem_erase hi) (u i)
    · simpa [Hc, ← coordScaleLinearEquiv_def] using hcoord_d i₀ (∏ i, (u i : Kˣ))
        ((Finset.prod_pow Finset.univ (d * e) _).symm.trans
          (Finset.prod_eq_one fun i _ ↦ (mem_rootsOfUnity (d * e) (u i : Kˣ)).mp
              (u i).property)) hu_pow

/-- Over any field $K$ and finite index type $\iota$, $G(m, 1, \iota)$ is a reflection group. -/
theorem isReflectionGroup_imprimitiveGroupG1 {K ι : Type*} [Field K] [Finite ι] (m : ℕ) :
    (imprimitiveGroupG1 K ι m).IsReflectionGroup := by
  cases nonempty_fintype ι
  exact imprimitiveGroupG_one (R := K) (ι := ι) m ▸ isReflectionGroup_imprimitiveGroupG m 1

/-- Monotonicity of irreducibility of `Subgroup.linearRepresentation` along subgroup inclusions. -/
theorem isIrreducible_linearRepresentation_mono {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {H G : Subgroup (V ≃ₗ[K] V)} (hle : H ≤ G)
    (hH : H.linearRepresentation.IsIrreducible) : G.linearRepresentation.IsIrreducible := by
  have : H.linearRepresentation.IsIrreducible := hH; have : Nontrivial V := hH.nontrivial
  refine ⟨fun S ↦ (eq_bot_or_eq_top (⟨S.toSubmodule, fun g _ hv ↦
    S.apply_mem_toSubmodule ⟨g.val, hle g.property⟩ hv⟩ : Subrepresentation
        H.linearRepresentation)).imp
    (fun hb ↦ Subrepresentation.toSubmodule_injective (by simpa using congr_arg (·.toSubmodule) hb))
    fun ht ↦ Subrepresentation.toSubmodule_injective (by simpa using congr_arg (·.toSubmodule) ht)⟩

private lemma isIrreducible_of_perm_mem {K ι : Type*} [Field K] [Finite ι] [Nonempty ι]
    [DecidableEq ι] {G : Subgroup ((ι → K) ≃ₗ[K] (ι → K))}
    (hperm : ∀ σ : Equiv.Perm ι, permLinearEquiv (R := K) σ ∈ G)
    (hsingle : ∀ (W : Submodule K (ι → K)), (∀ g ∈ G, ∀ u ∈ W, g u ∈ W) →
      ∀ {v : ι → K}, v ∈ W → ∀ {i₀ : ι}, v i₀ ≠ 0 →
        ∃ c : K, c ≠ 0 ∧ c • Pi.single i₀ (1 : K) ∈ W) :
    G.linearRepresentation.IsIrreducible := by classical
  cases nonempty_fintype ι; refine ⟨fun S ↦ ?_⟩
  by_cases hbot : S.toSubmodule = ⊥
  · exact Or.inl (Subrepresentation.toSubmodule_injective
      (hbot.trans Subrepresentation.toSubmodule_bot.symm))
  · right; refine Subrepresentation.toSubmodule_injective (eq_top_iff.mpr fun x _ ↦ ?_)
    obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    obtain ⟨i₀, hvi₀⟩ : ∃ i₀ : ι, v i₀ ≠ 0 := by
      by_contra h_all; exact hv0 (funext fun i ↦ Decidable.byContradiction fun hi ↦ h_all ⟨i, hi⟩)
    have hinv : ∀ g ∈ G, ∀ u ∈ S.toSubmodule, g u ∈ S.toSubmodule :=
      fun g hg _ hu ↦ S.apply_mem_toSubmodule ⟨g, hg⟩ hu
    obtain ⟨c, hc, hcm⟩ := hsingle S.toSubmodule hinv hvW hvi₀
    have he : Pi.single i₀ (1 : K) ∈ S.toSubmodule := by
      simpa [smul_smul, inv_mul_cancel₀ hc] using S.toSubmodule.smul_mem c⁻¹ hcm
    have he_all : ∀ j : ι, Pi.single j (1 : K) ∈ S.toSubmodule := fun j ↦ by
      have himg := hinv _ (hperm (Equiv.swap i₀ j)) _ he
      rwa [permLinearEquiv_def, monomialLinearEquiv_single, Pi.one_apply, Units.val_one, one_mul,
        Equiv.swap_apply_left] at himg
    rw [show x = ∑ j : ι, x j • Pi.single j (1 : K) by ext k; simp [Pi.single_apply]]
    exact S.toSubmodule.sum_mem fun j _ ↦ S.toSubmodule.smul_mem (x j) (he_all j)

/-- Over $\mathbb{C}$ on nonempty finite $\iota$, $G(d, 1, \iota)$ is irreducible for $2 \le d$. -/
theorem isIrreducible_imprimitiveGroupG1_complex {ι : Type*} [Finite ι] [Nonempty ι] {d : ℕ}
    (hd : 2 ≤ d) : (imprimitiveGroupG1 ℂ ι d).linearRepresentation.IsIrreducible := by
  classical
  refine isIrreducible_of_perm_mem (fun σ ↦ mem_imprimitiveGroupG1_iff.mpr ⟨1, σ, by ext; simp⟩)
    fun W hW v hvW i₀ hvi₀ ↦ ?_
  have hprim := isPrimitiveRoot_primRootUnits (m := d) (by omega); let ζu : ℂˣ := primRootUnits d
  have hζ1 : (1 : ℂ) - (ζu : ℂ) ≠ 0 := fun h ↦ hprim.ne_one hd (Units.ext (sub_eq_zero.mp h).symm)
  have hg_mem : coordScaleLinearEquiv i₀ ζu ∈ imprimitiveGroupG1 ℂ ι d :=
    mem_imprimitiveGroupG1_iff.mpr ⟨Pi.mulSingle i₀ ⟨ζu, (mem_rootsOfUnity d ζu).mpr
      hprim.pow_eq_one⟩, 1, by ext w k; by_cases hk : k = i₀ <;> simp [hk]⟩
  refine ⟨(1 - (ζu : ℂ)) * v i₀, mul_ne_zero hζ1 hvi₀, ?_⟩
  rw [show ((1 - (ζu : ℂ)) * v i₀) • Pi.single i₀ (1 : ℂ) = v - coordScaleLinearEquiv i₀ ζu v by
    ext k; rcases eq_or_ne k i₀ with rfl | hk <;> simp [*]; ring]
  exact W.sub_mem hvW (hW _ hg_mem v hvW)

/-- Over $\mathbb{C}$ on nonempty finite $\iota$, $G(de, e, \iota)$ is irreducible for $2 \le d$. -/
theorem isIrreducible_imprimitiveGroupG_of_two_le_left {ι : Type*} [Fintype ι] [Nonempty ι]
    {d : ℕ} (hd : 2 ≤ d) (e : ℕ) :
    (imprimitiveGroupG ℂ ι d e).linearRepresentation.IsIrreducible :=
  isIrreducible_linearRepresentation_mono (imprimitiveGroupG1_le_imprimitiveGroupG d e)
    (isIrreducible_imprimitiveGroupG1_complex hd)

/-- Over $\mathbb{C}$ on finite $\iota$, $G(de, e, \iota)$ is irreducible whenever $2 \le d e$,
$2 \le |\iota|$, and $(de, e, |\iota|) \neq (2, 2, 2)$. -/
theorem isIrreducible_imprimitiveGroupG_complex {ι : Type*} [Fintype ι] {d e : ℕ}
    (hde : 2 ≤ d * e) (hcard : 2 ≤ Fintype.card ι)
    (hne222 : (d * e, e, Fintype.card ι) ≠ (2, 2, 2)) :
    (imprimitiveGroupG ℂ ι d e).linearRepresentation.IsIrreducible := by classical
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr fun h ↦ by simp [h] at hde
  by_cases hd2 : 2 ≤ d; · exact isIrreducible_imprimitiveGroupG_of_two_le_left hd2 e
  obtain rfl : d = 1 := by omega
  have he2 : 2 ≤ e := by simpa using hde
  refine isIrreducible_of_perm_mem (fun σ ↦ mem_imprimitiveGroupG_iff.mpr
    ⟨1, σ, by simp, by ext; simp⟩) fun W hW v hvW i₀ hvi₀ ↦ ?_
  obtain ⟨j, hj_mem⟩ := Finset.card_pos.mp (show 0 < (Finset.univ.erase i₀).card by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ]; omega)
  have hij : i₀ ≠ j := (Finset.ne_of_mem_erase hj_mem).symm; by_cases he3 : 3 ≤ e
  · have hprim := isPrimitiveRoot_primRootUnits (m := e) (by omega)
    let ζu : ℂˣ := primRootUnits e; set ζc : ℂ := (ζu : ℂ)
    have h1_sub_ζ : (1 : ℂ) - ζc ≠ 0 := fun h ↦ hprim.ne_one he2 (Units.ext (sub_eq_zero.mp h).symm)
    have hζ_sub_inv : ζc - ζc⁻¹ ≠ 0 := fun hsub ↦ by
      have hsq : ζc ^ 2 = 1 := by
        rw [sq]; nth_rw 2 [sub_eq_zero.mp hsub]; exact mul_inv_cancel₀ ζu.ne_zero
      have := Nat.le_of_dvd (by decide) (hprim.dvd_of_pow_eq_one 2
        (Units.ext (by rw [Units.val_pow_eq_pow_val, hsq, Units.val_one]))); omega
    set g := coordScaleLinearEquiv i₀ ζu * coordScaleLinearEquiv j ζu⁻¹
    have hg_mem : g ∈ imprimitiveGroupG ℂ ι 1 e := oppPairScale_mem_imprimitiveGroupG hij
      ⟨ζu, (mem_rootsOfUnity (1 * e) ζu).mpr (by simpa using hprim.pow_eq_one)⟩
    let w : ι → ℂ := v - g v; have hw_mem : w ∈ W := W.sub_mem hvW (hW g hg_mem v hvW)
    refine ⟨(ζc - ζc⁻¹) * (1 - ζc) * v i₀, mul_ne_zero (mul_ne_zero hζ_sub_inv h1_sub_ζ) hvi₀, ?_⟩
    rw [show ((ζc - ζc⁻¹) * (1 - ζc) * v i₀) • Pi.single i₀ (1 : ℂ) = g w - ζc⁻¹ • w by
      ext k; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, w, g, ζc, oppPairScale_apply hij]
      rcases eq_or_ne k i₀ with rfl | hki; · simp; ring
      rcases eq_or_ne k j with rfl | hkj <;> simp [*, Units.val_inv_eq_inv_val]]
    exact W.sub_mem (hW g hg_mem w hw_mem) (W.smul_mem ζc⁻¹ hw_mem)
  · obtain rfl : e = 2 := by omega
    have hcard3 : 3 ≤ Fintype.card ι := by
      by_contra hlt; exact hne222 (by simp [show Fintype.card ι = 2 by omega])
    obtain ⟨j₂, hj₂_mem⟩ := Finset.card_pos.mp (show 0 < ((Finset.univ.erase i₀).erase j).card by
      rw [Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ i₀),
        Finset.card_univ]; omega)
    have hj₂j : j₂ ≠ j := (Finset.mem_erase.mp hj₂_mem).1
    have hij₂ : i₀ ≠ j₂ := (Finset.ne_of_mem_erase (Finset.mem_erase.mp hj₂_mem).2).symm
    let ξneg : rootsOfUnity (1 * 2) ℂ := ⟨-1, (mem_rootsOfUnity _ _).mpr (by ext; norm_num)⟩
    set g₁ := coordScaleLinearEquiv i₀ (-1 : ℂˣ) * coordScaleLinearEquiv j (-1 : ℂˣ)⁻¹
    set g₂ := coordScaleLinearEquiv i₀ (-1 : ℂˣ) * coordScaleLinearEquiv j₂ (-1 : ℂˣ)⁻¹
    let w : ι → ℂ := v - g₁ v; have hw_mem : w ∈ W := W.sub_mem hvW
      (hW g₁ (oppPairScale_mem_imprimitiveGroupG hij ξneg) v hvW)
    refine ⟨4 * v i₀, mul_ne_zero (by norm_num) hvi₀, ?_⟩
    rw [show (4 * v i₀) • Pi.single i₀ (1 : ℂ) = w - g₂ w by
      ext k; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, w, g₁, g₂,
        oppPairScale_apply hij, oppPairScale_apply hij₂]
      rcases eq_or_ne k i₀ with rfl | hki; · simp; ring
      rcases eq_or_ne k j₂ with rfl | hkj₂; · simp [hki, hj₂j]
      rcases eq_or_ne k j with rfl | hkj <;> simp [*]]
    exact W.sub_mem hw_mem (hW g₂ (oppPairScale_mem_imprimitiveGroupG hij₂ ξneg) w hw_mem)
end UnitaryAndReflections
section TypeASemiringSubmodules
variable {R ι : Type*} [Semiring R]
variable (R ι) in
/-- The all-ones diagonal submodule $R \cdot \mathbf{1} \le (\iota \to R)$. -/
def diagOneSubspace : Submodule R (ι → R) := Submodule.span R {(1 : ι → R)}

variable (R ι) in
theorem diagOneSubspace_def : diagOneSubspace R ι = Submodule.span R {(1 : ι → R)} := rfl

@[simp, grind =] theorem mem_diagOneSubspace_iff {v : ι → R} :
    v ∈ diagOneSubspace R ι ↔ ∃ r : R, r • (1 : ι → R) = v := Submodule.mem_span_singleton

variable (R ι) in
/-- The zero-sum reflection hyperplane $H_0(R, \iota) = \{v \mid \sum_{i \in \iota} v_i = 0\}$. -/
def zeroSumHyperplane [Fintype ι] : Submodule R (ι → R) :=
  LinearMap.ker (Fintype.linearCombination R (fun _ : ι ↦ (1 : R)))

variable (R ι) in
theorem zeroSumHyperplane_def [Fintype ι] :
    zeroSumHyperplane R ι = LinearMap.ker (Fintype.linearCombination R (fun _ : ι ↦ (1 : R))) := rfl

@[simp, grind =] theorem mem_zeroSumHyperplane_iff [Fintype ι] {v : ι → R} :
    v ∈ zeroSumHyperplane R ι ↔ ∑ i : ι, v i = 0 := by
  simp [zeroSumHyperplane, Fintype.linearCombination_apply]
end TypeASemiringSubmodules
/-- Sharpness witness: $G(2, 2, 2) = G(1 \cdot 2, 2, \mathrm{Fin}\, 2)$ is reducible on
$\mathbb{C}^2$. -/
theorem not_isIrreducible_imprimitiveGroupG_two_two_two :
    ¬ (imprimitiveGroupG ℂ (Fin 2) 1 2).linearRepresentation.IsIrreducible := fun hirr ↦ by
  have : (imprimitiveGroupG ℂ (Fin 2) 1 2).linearRepresentation.IsIrreducible := hirr
  let S : Subrepresentation (imprimitiveGroupG ℂ (Fin 2) 1 2).linearRepresentation :=
    { toSubmodule := diagOneSubspace ℂ (Fin 2)
      apply_mem_toSubmodule := by
        rintro ⟨g, hg⟩ v hv; rcases mem_imprimitiveGroupG_iff.mp hg with ⟨u, σ, hprod, rfl⟩
        rcases mem_diagOneSubspace_iff.mp hv with ⟨r, rfl⟩; rw [Fin.prod_univ_two, pow_one] at hprod
        have hu0_sq : (u 0 : ℂˣ) * (u 0 : ℂˣ) = 1 := by
          simpa [sq] using (mem_rootsOfUnity (1 * 2) (u 0 : ℂˣ)).mp (u 0).property
        have hu01 : (u 1 : ℂˣ) = (u 0 : ℂˣ) := mul_left_cancel (hprod.trans hu0_sq.symm)
        exact mem_diagOneSubspace_iff.mpr ⟨((u 0 : ℂˣ) : ℂ) * r,
          fin2_ext (by simp [mul_comm]) (by simp [hu01, mul_comm])⟩ }
  rcases eq_bot_or_eq_top S with hbot | htop
  · have h1 : (1 : Fin 2 → ℂ) ∈ S.toSubmodule := mem_diagOneSubspace_iff.mpr ⟨1, one_smul _ _⟩
    rw [hbot, Subrepresentation.toSubmodule_bot] at h1
    exact one_ne_zero (congr_fun (Submodule.mem_bot ℂ |>.mp h1) 0)
  · rcases mem_diagOneSubspace_iff.mp (show (![1, 0] : Fin 2 → ℂ) ∈ S.toSubmodule by
      rw [htop, Subrepresentation.toSubmodule_top]; trivial) with ⟨r, hr⟩
    exact one_ne_zero ((by simpa using congr_fun hr 0 : r = 1).symm.trans
      (by simpa using congr_fun hr 1 : r = 0))
section TypeAQuotientAndHyperplane
variable {R ι : Type*} [CommRing R]
@[simp] theorem permLinearEquiv_one_vec (σ : Equiv.Perm ι) :
    permLinearEquiv (R := R) σ (1 : ι → R) = 1 := by ext; simp

/-- Every coordinate permutation $P_\sigma$ preserves `diagOneSubspace R ι`. -/
theorem map_permLinearEquiv_diagOneSubspace (σ : Equiv.Perm ι) :
    (diagOneSubspace R ι).map (permLinearEquiv (R := R) σ).toLinearMap = diagOneSubspace R ι := by
  refine le_antisymm ?_ fun x hx ↦ ?_
  · rw [diagOneSubspace_def, Submodule.map_span_le]
    rintro _ ⟨rfl⟩; exact Submodule.subset_span (by simp)
  · rcases mem_diagOneSubspace_iff.mp hx with ⟨r, rfl⟩
    exact ⟨r • 1, mem_diagOneSubspace_iff.mpr ⟨r, rfl⟩, by simp⟩

/-- Induced Type $A_{|\iota|-1}$ quotient action $\bar{P}_\sigma$ on
$(\iota \to R) / (R \cdot \mathbf{1})$. -/
def permQuotientLinearEquiv :
    Equiv.Perm ι →* (((ι → R) ⧸ diagOneSubspace R ι) ≃ₗ[R] ((ι → R) ⧸ diagOneSubspace R ι)) where
  toFun σ := Submodule.Quotient.equiv _ _ (permLinearEquiv (R := R) σ)
    (map_permLinearEquiv_diagOneSubspace σ)
  map_one' := LinearEquiv.ext fun q ↦ Submodule.Quotient.induction_on _ q fun _ ↦ by simp
  map_mul' _ _ := LinearEquiv.ext fun q ↦ Submodule.Quotient.induction_on _ q fun _ ↦ by simp

theorem permQuotientLinearEquiv_def (σ : Equiv.Perm ι) : permQuotientLinearEquiv (R := R) σ =
    Submodule.Quotient.equiv _ _ (permLinearEquiv _) (map_permLinearEquiv_diagOneSubspace σ) := rfl

@[simp, grind =] theorem permQuotientLinearEquiv_mk (σ : Equiv.Perm ι) (v : ι → R) :
    permQuotientLinearEquiv (R := R) σ (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (permLinearEquiv (R := R) σ v) := rfl

@[simp, grind =] theorem permQuotientLinearEquiv_symm_mk (σ : Equiv.Perm ι) (v : ι → R) :
    (permQuotientLinearEquiv (R := R) σ).symm (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk ((permLinearEquiv (R := R) σ).symm v) := rfl

/-- Every coordinate permutation $P_\sigma$ preserves `zeroSumHyperplane R ι`. -/
theorem permLinearEquiv_mem_zeroSumHyperplane [Fintype ι] (σ : Equiv.Perm ι) {v : ι → R}
    (hv : v ∈ zeroSumHyperplane R ι) : permLinearEquiv (R := R) σ v ∈ zeroSumHyperplane R ι := by
  rw [mem_zeroSumHyperplane_iff] at hv ⊢; simp only [permLinearEquiv_apply]
  exact (Fintype.sum_equiv σ⁻¹ (fun i ↦ v (σ⁻¹ i)) (fun j ↦ v j) fun _ ↦ rfl).trans hv

/-- Restriction $P_\sigma|_{H_0}$ of `permLinearEquiv` to `zeroSumHyperplane R ι`. -/
def permZeroSumLinearEquiv [Fintype ι] :
    Equiv.Perm ι →* (zeroSumHyperplane R ι ≃ₗ[R] zeroSumHyperplane R ι) :=
  { toFun := fun σ ↦ ⟨⟨⟨fun v ↦ ⟨permLinearEquiv (R := R) σ v.val,
        permLinearEquiv_mem_zeroSumHyperplane σ v.property⟩,
      fun u v ↦ Subtype.ext (map_add (permLinearEquiv (R := R) σ) u.val v.val)⟩,
      fun r v ↦ Subtype.ext (map_smul (permLinearEquiv (R := R) σ) r v.val)⟩,
      fun v ↦ ⟨permLinearEquiv (R :=
          R) σ⁻¹ v.val, permLinearEquiv_mem_zeroSumHyperplane σ⁻¹ v.property⟩,
      fun _ ↦ Subtype.ext (by ext; simp), fun _ ↦ Subtype.ext (by ext; simp)⟩,
    map_one' := by ext; simp, map_mul' := fun _ _ ↦ by ext; simp }

@[simp, grind =] theorem coe_permZeroSumLinearEquiv_apply [Fintype ι] (σ : Equiv.Perm ι)
    (v : zeroSumHyperplane R ι) :
    (permZeroSumLinearEquiv σ v : ι → R) = permLinearEquiv σ v.val := rfl

@[simp, grind =] theorem coe_permZeroSumLinearEquiv_symm_apply [Fintype ι] (σ : Equiv.Perm ι)
    (v : zeroSumHyperplane R ι) :
    ((permZeroSumLinearEquiv σ).symm v : ι → R) = permLinearEquiv σ⁻¹ v.val := rfl

variable (R ι) in
/-- The $R$-linear representation of $\mathrm{Perm}(\iota)$ on $H_0(R, \iota)$. -/
def permZeroSumRepresentation [Fintype ι] :
    Representation R (Equiv.Perm ι) (zeroSumHyperplane R ι) :=
  ⟨⟨fun σ ↦ (permZeroSumLinearEquiv σ).toLinearMap, by ext; simp⟩, fun _ _ ↦ by ext; simp⟩

theorem permZeroSumRepresentation_def [Fintype ι] (σ : Equiv.Perm ι) :
    permZeroSumRepresentation R ι σ = (permZeroSumLinearEquiv (R := R) σ).toLinearMap := rfl

@[simp, grind =] theorem permZeroSumRepresentation_apply [Fintype ι] (σ : Equiv.Perm ι)
    (v : zeroSumHyperplane R ι) :
    permZeroSumRepresentation R ι σ v = permZeroSumLinearEquiv σ v := rfl

private lemma sub_mean_mem_zeroSumHyperplane [Fintype ι] (hcard : IsUnit (Fintype.card ι : R))
    (x : ι → R) : x - ((↑hcard.unit⁻¹ : R) * ∑ i, x i) • (1 : ι → R) ∈ zeroSumHyperplane R ι := by
  rw [mem_zeroSumHyperplane_iff]
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    IsUnit.mul_val_inv hcard, one_mul, sub_self]

/-- When $(|\iota| : R) \in R^\times$, $R \cdot \mathbf{1}$ complements $H_0(R, \iota)$. -/
theorem isCompl_diagOneSubspace_zeroSumHyperplane [Fintype ι]
    (hcard : IsUnit (Fintype.card ι : R)) :
    IsCompl (diagOneSubspace R ι) (zeroSumHyperplane R ι) := by
  refine ⟨Submodule.disjoint_def.mpr fun x hx₁ hx₂ ↦ ?_, codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩
  · rcases mem_diagOneSubspace_iff.mp hx₁ with ⟨r, rfl⟩; rw [mem_zeroSumHyperplane_iff] at hx₂
    simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] at hx₂; simp [hcard.mul_right_eq_zero.mp hx₂]
  · intro x _; simpa only [add_sub_cancel] using Submodule.add_mem_sup
      (mem_diagOneSubspace_iff.mpr ⟨(↑hcard.unit⁻¹ : R) * ∑ i : ι, x i, rfl⟩)
      (sub_mean_mem_zeroSumHyperplane hcard x)

/-- Equivariant isomorphism $H_0(R, \iota) \simeq_R (\iota \to R) / (R \cdot \mathbf{1})$ when
$(|\iota| : R) \in R^\times$. -/
noncomputable def zeroSumQuotientLinearEquiv [Fintype ι] (hcard : IsUnit (Fintype.card ι : R)) :
    zeroSumHyperplane R ι ≃ₗ[R] ((ι → R) ⧸ diagOneSubspace R ι) :=
  (Submodule.quotientEquivOfIsCompl _ _ (isCompl_diagOneSubspace_zeroSumHyperplane hcard)).symm

theorem zeroSumQuotientLinearEquiv_def [Fintype ι] (hcard : IsUnit (Fintype.card ι : R)) :
    zeroSumQuotientLinearEquiv hcard = (Submodule.quotientEquivOfIsCompl _ _
      (isCompl_diagOneSubspace_zeroSumHyperplane hcard)).symm := rfl

@[simp, grind =] theorem zeroSumQuotientLinearEquiv_apply [Fintype ι]
    (hcard : IsUnit (Fintype.card ι : R)) (v : zeroSumHyperplane R ι) :
    zeroSumQuotientLinearEquiv hcard v = Submodule.Quotient.mk v.val := rfl

@[simp, grind =] theorem coe_zeroSumQuotientLinearEquiv_symm_apply [Fintype ι]
    (hcard : IsUnit (Fintype.card ι : R)) (x : ι → R) :
    ((zeroSumQuotientLinearEquiv hcard).symm (Submodule.Quotient.mk x) : ι → R) =
      x - ((↑hcard.unit⁻¹ : R) * ∑ i : ι, x i) • (1 : ι → R) := by
  let c : R := (↑hcard.unit⁻¹ : R) * ∑ i : ι, x i
  suffices h : (zeroSumQuotientLinearEquiv hcard).symm (Submodule.Quotient.mk x) =
      ⟨x - c • (1 : ι → R), sub_mean_mem_zeroSumHyperplane hcard x⟩ from congr_arg Subtype.val h
  apply (zeroSumQuotientLinearEquiv hcard).injective
  rw [LinearEquiv.apply_symm_apply, zeroSumQuotientLinearEquiv_apply, Submodule.Quotient.eq]
  exact mem_diagOneSubspace_iff.mpr ⟨c, by ext; simp⟩

/-- $\mathrm{Perm}(\iota)$-equivariance of `zeroSumQuotientLinearEquiv`. -/
theorem permQuotientLinearEquiv_zeroSumQuotientLinearEquiv [Fintype ι]
    (hcard : IsUnit (Fintype.card ι : R)) (σ : Equiv.Perm ι) (v : zeroSumHyperplane R ι) :
    permQuotientLinearEquiv (R := R) σ (zeroSumQuotientLinearEquiv hcard v) =
      zeroSumQuotientLinearEquiv hcard (permZeroSumLinearEquiv (R := R) σ v) := rfl

private def diagOneScalarLinearEquiv (i₀ : ι) : diagOneSubspace R ι ≃ₗ[R] R :=
  { toFun := fun u ↦ u.val i₀, invFun := fun r ↦ ⟨r • 1, mem_diagOneSubspace_iff.mpr ⟨r, rfl⟩⟩,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, right_inv := fun _ ↦ (by simp),
    left_inv := fun u ↦ Subtype.ext <| by
      rcases mem_diagOneSubspace_iff.mp u.property with ⟨r, hr⟩
      dsimp only; rw [show u.val i₀ = r by simpa using congr_fun hr.symm i₀, hr] }

private def quotDiagOneLinearEquiv [DecidableEq ι] (i₀ : ι) :
    ((ι → R) ⧸ diagOneSubspace R ι) ≃ₗ[R] ({i : ι // i ≠ i₀} → R) :=
  let φ : (ι → R) →ₗ[R] ({i : ι // i ≠ i₀} → R) :=
    { toFun := fun v j ↦ v j.val - v i₀, map_add' := fun _ _ ↦ (by ext; simp; ring),
      map_smul' := fun _ _ ↦ (by ext; simp; ring) }
  let ψ : ({i : ι // i ≠ i₀} → R) →ₗ[R] (ι → R) :=
    { toFun := fun c k ↦ if hk : k = i₀ then 0 else c ⟨k, hk⟩,
      map_add' := fun _ _ ↦ funext fun k ↦ (by by_cases hk : k = i₀ <;> simp [hk]),
      map_smul' := fun _ _ ↦ funext fun k ↦ (by by_cases hk : k = i₀ <;> simp [hk]) }
  LinearEquiv.ofLinearMap ((diagOneSubspace R ι).liftQ φ ((diagOneSubspace_def R ι).symm ▸
      (Submodule.span_singleton_le_iff_mem _ _).mpr (LinearMap.mem_ker.mpr (by ext; simp [φ]))))
    ((diagOneSubspace R ι).mkQ ∘ₗ ψ)
    (LinearMap.ext fun c ↦ funext fun j ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.liftQ_apply]
      simp [φ, ψ, j.property])
    (LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun v ↦ by
      rw [LinearMap.comp_apply, Submodule.liftQ_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
        LinearMap.id_apply, Submodule.Quotient.eq]
      exact mem_diagOneSubspace_iff.mpr ⟨-v i₀, funext fun k ↦ by
        by_cases hk : k = i₀ <;> simp [φ, ψ, hk]⟩)

/-- Factorization $\det(\mathrm{id} + t P_\sigma) = (1 + t) \det(\mathrm{id} + t \bar{P}_\sigma)$
when $(|\iota| : R) \in R^\times$. -/
theorem det_one_add_smul_permLinearEquiv [Fintype ι] (hcard : IsUnit (Fintype.card ι : R))
    (σ : Equiv.Perm ι) (t : R) :
    LinearMap.det (LinearMap.id + t • (permLinearEquiv (R := R) σ).toLinearMap) = (1 + t) *
      LinearMap.det (LinearMap.id + t • (permQuotientLinearEquiv (R := R) σ).toLinearMap) := by
  classical
  by_cases hR : Nontrivial R
  · have : Nontrivial R := hR
    obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero fun h0 ↦
      not_isUnit_zero (by rwa [h0, Nat.cast_zero] at hcard))
    let bDiag := (Module.Basis.singleton Unit R).map (diagOneScalarLinearEquiv (R := R) i₀).symm
    have : Module.Free R (diagOneSubspace R ι) := Module.Free.of_basis bDiag
    have : Module.Finite R (diagOneSubspace R ι) := Module.Finite.of_basis bDiag
    have : Module.Free R ((ι → R) ⧸ diagOneSubspace R ι) := Module.Free.of_basis
      ((Pi.basisFun R {i : ι // i ≠ i₀}).map (quotDiagOneLinearEquiv (R := R) i₀).symm)
    set f : (ι → R) →ₗ[R] (ι → R) := LinearMap.id + t • (permLinearEquiv (R := R) σ).toLinearMap
    have hf : ∀ x ∈ diagOneSubspace R ι, f x ∈ diagOneSubspace R ι := fun _ hx ↦
      let ⟨r, hr⟩ := mem_diagOneSubspace_iff.mp hx
      mem_diagOneSubspace_iff.mpr ⟨(1 + t) * r, by rw [← hr]; ext; simp [f]; ring⟩
    rw [LinearMap.det_eq_det_mul_det (diagOneSubspace R ι) f hf,
      show f.restrict hf = (1 + t) • LinearMap.id by
        ext ⟨_, hu⟩ i; rcases mem_diagOneSubspace_iff.mp hu with ⟨r, rfl⟩; simp [f]; ring,
      show (diagOneSubspace R ι).mapQ (diagOneSubspace R ι) f hf =
        LinearMap.id + t • (permQuotientLinearEquiv (R := R) σ).toLinearMap from
        LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun _ ↦ rfl,
      LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_eq_card_basis bDiag,
      Fintype.card_unit, pow_one]
  · rw [not_nontrivial_iff_subsingleton] at hR; exact Subsingleton.elim _ _

/-- Factorization $\det(\mathrm{id} - t P_\sigma) = (1 - t) \det(\mathrm{id} - t \bar{P}_\sigma)$
when $(|\iota| : R) \in R^\times$. -/
theorem det_one_sub_smul_permLinearEquiv [Fintype ι] (hcard : IsUnit (Fintype.card ι : R))
    (σ : Equiv.Perm ι) (t : R) :
    LinearMap.det (LinearMap.id - t • (permLinearEquiv (R := R) σ).toLinearMap) = (1 - t) *
      LinearMap.det (LinearMap.id - t • (permQuotientLinearEquiv (R := R) σ).toLinearMap) := by
  rw [show LinearMap.id - t • (permLinearEquiv (R := R) σ).toLinearMap =
      LinearMap.id + (-t) • (permLinearEquiv (R := R) σ).toLinearMap by ext; simp [sub_eq_add_neg],
    show LinearMap.id - t • (permQuotientLinearEquiv (R := R) σ).toLinearMap =
      LinearMap.id + (-t) • (permQuotientLinearEquiv (R := R) σ).toLinearMap by
      ext x; simp [sub_eq_add_neg], sub_eq_add_neg (1 : R) t]
  exact det_one_add_smul_permLinearEquiv hcard σ (-t)
end TypeAQuotientAndHyperplane
section FieldFixedSpaceAndIrreducibility
/-- Over any division ring $K$ and nonempty $\iota$, the fixed submodule of
`TauCeti.permutationGroup K ι` on $\iota \to K$ is $K \cdot \mathbf{1}$. -/
@[simp] theorem fixedSubmodule_permutationGroup {K ι : Type*} [DivisionRing K] [Nonempty ι] :
    (TauCeti.permutationGroup K ι).fixedSubmodule = diagOneSubspace K ι := by classical
  ext v; rw [Subgroup.mem_fixedSubmodule_iff, mem_diagOneSubspace_iff]
  refine ⟨fun hv ↦ ?_, ?_⟩
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    refine ⟨v i₀, funext fun i ↦ ?_⟩
    simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    have hmem := TauCeti.funCongrLeft_mem_permutationGroup (R := K) (Equiv.swap i₀ i)
    simpa [LinearEquiv.funCongrLeft_apply] using congr_fun (hv _ hmem) i
  · rintro ⟨c, rfl⟩ g hg; rcases TauCeti.mem_permutationGroup.mp hg with ⟨e, rfl⟩
    ext; simp [LinearEquiv.funCongrLeft_apply]
variable {K ι : Type*} [Field K]
/-- Over a field $K$ and nonempty $\iota$, $(G(1, 1, \iota))^{\mathrm{fix}} = K \cdot 1$. -/
theorem fixedSubmodule_imprimitiveGroupG1_one [Nonempty ι] :
    (imprimitiveGroupG1 K ι 1).fixedSubmodule = diagOneSubspace K ι := by
  rw [imprimitiveGroupG1_one_eq_permutationGroup, fixedSubmodule_permutationGroup]

private noncomputable def augmentationEquivZeroSum [Fintype ι] :
    (TauCeti.augmentationSubrepresentation K (Equiv.Perm ι) ι).toSubmodule ≃ₗ[K]
      zeroSumHyperplane K ι :=
  { toFun := fun v ↦ ⟨fun i ↦ v.val.coeff i, by
      have hv := TauCeti.mem_augmentationSubrepresentation_iff.mp v.property
      rw [Module.Basis.coe_sumCoords_of_fintype] at hv; simpa [mem_zeroSumHyperplane_iff] using hv⟩,
    invFun := fun w ↦ ⟨MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm w.val), by
      rw [Subrepresentation.mem_toSubmodule, TauCeti.mem_augmentationSubrepresentation_iff,
        Module.Basis.coe_sumCoords_of_fintype]
      simpa using (mem_zeroSumHyperplane_iff (v := w.val)).mp w.property⟩,
    map_add' := fun _ _ ↦ (by ext; simp), map_smul' := fun _ _ ↦ (by ext; simp),
    left_inv := fun _ ↦ Subtype.ext <| MonoidAlgebra.coeff_inj.mp <| Finsupp.ext fun _ ↦ (by simp),
    right_inv := fun _ ↦ Subtype.ext <| funext fun _ ↦ (by simp) }

/-- Over any field $K$ with finite $\iota$, $2 \le |\iota|$, and $(|\iota| : K) \neq 0$, the
representation of $\mathrm{Perm}(\iota)$ on $H_0(K, \iota)$ is irreducible. -/
theorem isIrreducible_permZeroSumRepresentation [Fintype ι] (hcard2 : 2 ≤ Fintype.card ι)
    (hchar : (Fintype.card ι : K) ≠ 0) : (permZeroSumRepresentation K ι).IsIrreducible := by
  classical
  refine Representation.isIrreducible_of_linearEquiv (augmentationEquivZeroSum (K := K) (ι := ι))
    (fun σ v ↦ Subtype.ext (funext fun i ↦ ?_))
    (TauCeti.isIrreducible_standardRepresentation hcard2 (Or.inr hchar))
  rw [permZeroSumRepresentation_apply, coe_permZeroSumLinearEquiv_apply, permLinearEquiv_apply]
  change ((TauCeti.standardRepresentation K ι σ v).val).coeff i = v.val.coeff (σ⁻¹ i)
  rw [TauCeti.coe_standardRepresentation_apply, Representation.coeff_ofMulAction,
    Equiv.Perm.smul_def]

/-- Subgroup-image form of Type $A_{|\iota|-1}$ irreducibility on $H_0(K, \iota)$. -/
theorem isIrreducible_range_permZeroSumLinearEquiv [Fintype ι] (hcard2 : 2 ≤ Fintype.card ι)
    (hchar : (Fintype.card ι : K) ≠ 0) :
    (permZeroSumLinearEquiv (R := K) (ι := ι)).range.linearRepresentation.IsIrreducible := by
  have heq : permZeroSumRepresentation K ι =
      (permZeroSumLinearEquiv (R := K) (ι := ι)).range.linearRepresentation.comp
        (permZeroSumLinearEquiv (R := K) (ι := ι)).rangeRestrict := rfl
  exact (MonoidHom.isIrreducible_comp_surjective_iff _ (MonoidHom.rangeRestrict_surjective _) _).mp
    (heq ▸ isIrreducible_permZeroSumRepresentation hcard2 hchar)

/-- Negative witness: the ambient permutation group $G(1, 1, 2)$ is reducible on $\mathbb{C}^2$. -/
theorem not_isIrreducible_permutationGroup_fin2 :
    ¬ (TauCeti.permutationGroup ℂ (Fin 2)).linearRepresentation.IsIrreducible := fun hirr ↦
  not_isIrreducible_imprimitiveGroupG_two_two_two <| isIrreducible_linearRepresentation_mono
    (imprimitiveGroupG1_one_eq_permutationGroup (R := ℂ) (ι := Fin 2) ▸
      imprimitiveGroupG1_le_imprimitiveGroupG 1 2) hirr
end FieldFixedSpaceAndIrreducibility
end ComplexReflectionGroup
end
