module

public import PaperLib.InformationTheory.UnitaryDesign.HaarTwirl
public import PaperLib.InformationTheory.UnitaryDesign.WeylHeisenberg

/-!
# Single-Qudit and Multi-Qudit Pauli Operators, Pauli Groups, and Minimal Unitary 1-Designs

Single-qudit and `J`-qudit Pauli operators built from prime-dimension Weyl–Heisenberg operators in
trace-dual `ZMod p`-bases of a finite field `F`, symplectic field-trace commutation laws, the
`J`-qudit Pauli group and its scalar center, Hilbert–Schmidt operator bases, exact first-moment
depolarizing twirl sums, and the Roy–Scott minimum-cardinality unitary `1`-design theorem for the
phase-free `J`-qudit Pauli ensemble.

## Main declarations

- `Matrix.singleQuditPauli`, `Matrix.quditPauli`, `Matrix.quditSymplecticTrace`,
  `Matrix.quditHalfPhase`, `Matrix.quditPauliSet`, `Matrix.quditPauliGroup`.
- `Matrix.singleQuditPauli_repr_apply`, `Matrix.quditPauli_repr_apply`,
  `Matrix.quditPauli_mul`, `Matrix.quditPauli_mul_comm`, `Matrix.quditPauli_conjTranspose`,
  `Matrix.trace_conjTranspose_quditPauli_mul`, `Matrix.quditPauliBasis`.
- `Matrix.mem_quditPauliGroup_iff`, `Matrix.natCard_quditPauliGroup`,
  `Matrix.mem_center_quditPauliGroup_iff`.
- `Matrix.sum_quditPauliSet_conj`, `Matrix.inv_card_smul_sum_quditPauliSet_conj`,
  `Matrix.empiricalTwirl_quditPauliSet`, `Matrix.isUnitaryOneDesign_quditPauliSet`,
  `Matrix.isUnitaryDesign_one_quditPauliSet`, `Matrix.card_quditPauliSet_eq_card_sq`.

## References

* Keiya Ichikawa, Kenji Yasunaga, *Lower Bounds on Pauli Manipulation Detection Codes*,
  arXiv:2504.00357 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

/-! ### 1. Single-qudit and multi-qudit Pauli operators and the Pauli group -/

private lemma piKronecker_smul {ι R : Type*} [Fintype ι] [CommSemiring R] {α : ι → Type*}
    (c : ι → R) (M : ∀ i, Matrix (α i) (α i) R) :
    piKronecker (fun i ↦ c i • M i) = (∏ i, c i) • piKronecker M := by
  ext σ τ; simp [piKronecker_apply, Finset.prod_mul_distrib]

section SingleQuditPauliDefs
variable {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Algebra (ZMod p) F] [Fintype I]

/-- Single-qudit Pauli operator `E_{a, b}^{α, β}` on `I → ZMod p`, defined as the `I`-fold
Kronecker product of `weylHeisenberg (α.repr a i) (β.repr b i)`. -/
noncomputable def singleQuditPauli (α β : Module.Basis I (ZMod p) F) (a b : F) :
    Matrix (I → ZMod p) (I → ZMod p) ℂ :=
  piKronecker fun i : I ↦ weylHeisenberg (α.repr a i) (β.repr b i)

/-- Definitional expansion of `Matrix.singleQuditPauli`. -/
theorem singleQuditPauli_def (α β : Module.Basis I (ZMod p) F) (a b : F) :
    singleQuditPauli α β a b =
      piKronecker fun i : I ↦ weylHeisenberg (α.repr a i) (β.repr b i) := by rfl

@[simp, grind =]
theorem singleQuditPauli_apply (α β : Module.Basis I (ZMod p) F) (a b : F) (y x : I → ZMod p) :
    singleQuditPauli α β a b y x =
      ∏ i : I, weylHeisenberg (α.repr a i) (β.repr b i) (y i) (x i) := by
  rw [singleQuditPauli_def, piKronecker_apply]

@[simp]
theorem singleQuditPauli_zero_zero (α β : Module.Basis I (ZMod p) F) :
    singleQuditPauli α β 0 0 = 1 := by simp [singleQuditPauli_def]

@[simp]
theorem singleQuditPauli_conjTranspose_mul_self [DecidableEq I]
    (α β : Module.Basis I (ZMod p) F) (a b : F) :
    (singleQuditPauli α β a b)ᴴ * singleQuditPauli α β a b = 1 := by
  rw [singleQuditPauli_def, piKronecker_conjTranspose, piKronecker_mul]; simp

@[simp]
theorem singleQuditPauli_mul_conjTranspose_self [DecidableEq I]
    (α β : Module.Basis I (ZMod p) F) (a b : F) :
    singleQuditPauli α β a b * (singleQuditPauli α β a b)ᴴ = 1 := by
  rw [singleQuditPauli_def, piKronecker_conjTranspose, piKronecker_mul]; simp

/-- Every single-qudit Pauli operator is unitary. -/
theorem singleQuditPauli_mem_unitaryGroup [DecidableEq I]
    (α β : Module.Basis I (ZMod p) F) (a b : F) :
    singleQuditPauli α β a b ∈ Matrix.unitaryGroup (I → ZMod p) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr (singleQuditPauli_mul_conjTranspose_self α β a b)

end SingleQuditPauliDefs

section MultiQuditPauliDefs
variable {p : ℕ} [Fact p.Prime] {F I J : Type*} [Field F] [Algebra (ZMod p) F]
  [Fintype I] [Fintype J]

/-- Multi-qudit (`J`-qudit) Pauli operator `E_{a, b}^{α, β}` on `J → I → ZMod p`, defined as the
`J`-fold Kronecker product of `singleQuditPauli α β (a j) (b j)`. -/
noncomputable def quditPauli (α β : Module.Basis I (ZMod p) F) (a b : J → F) :
    Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ :=
  piKronecker fun j : J ↦ singleQuditPauli α β (a j) (b j)

/-- Definitional expansion of `Matrix.quditPauli`. -/
theorem quditPauli_def (α β : Module.Basis I (ZMod p) F) (a b : J → F) :
    quditPauli α β a b = piKronecker fun j : J ↦ singleQuditPauli α β (a j) (b j) := by rfl

@[simp, grind =]
theorem quditPauli_apply (α β : Module.Basis I (ZMod p) F) (a b : J → F)
    (y x : J → I → ZMod p) :
    quditPauli α β a b y x = ∏ j : J, singleQuditPauli α β (a j) (b j) (y j) (x j) := by
  rw [quditPauli_def, piKronecker_apply]

@[simp]
theorem quditPauli_zero_zero (α β : Module.Basis I (ZMod p) F) :
    quditPauli α β (0 : J → F) 0 = 1 := by simp [quditPauli_def]

@[simp]
theorem quditPauli_conjTranspose_mul_self [DecidableEq I] [DecidableEq J]
    (α β : Module.Basis I (ZMod p) F) (a b : J → F) :
    (quditPauli α β a b)ᴴ * quditPauli α β a b = 1 := by
  rw [quditPauli_def, piKronecker_conjTranspose, piKronecker_mul]; simp

@[simp]
theorem quditPauli_mul_conjTranspose_self [DecidableEq I] [DecidableEq J]
    (α β : Module.Basis I (ZMod p) F) (a b : J → F) :
    quditPauli α β a b * (quditPauli α β a b)ᴴ = 1 := by
  rw [quditPauli_def, piKronecker_conjTranspose, piKronecker_mul]; simp

/-- Every `J`-qudit Pauli operator is unitary. -/
theorem quditPauli_mem_unitaryGroup [DecidableEq I] [DecidableEq J]
    (α β : Module.Basis I (ZMod p) F) (a b : J → F) :
    quditPauli α β a b ∈ Matrix.unitaryGroup (J → I → ZMod p) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr (quditPauli_mul_conjTranspose_self α β a b)

end MultiQuditPauliDefs

section SymplecticTrace
variable (p : ℕ) [Fact p.Prime] {F J : Type*} [Field F] [Algebra (ZMod p) F] [Fintype J]

/-- Multi-qudit field-trace pairing `⟨a, b⟩ = ∑ j : J, trace (a j * b j)` in `ZMod p`. -/
noncomputable def quditSymplecticTrace (a b : J → F) : ZMod p :=
  ∑ j : J, Algebra.trace (ZMod p) F (a j * b j)

/-- Definitional expansion of `Matrix.quditSymplecticTrace`. -/
theorem quditSymplecticTrace_def (a b : J → F) :
    quditSymplecticTrace p a b = ∑ j : J, Algebra.trace (ZMod p) F (a j * b j) := by rfl

@[simp, grind =]
theorem quditSymplecticTrace_zero_left (b : J → F) : quditSymplecticTrace p 0 b = 0 := by
  simp [quditSymplecticTrace_def]

@[simp, grind =]
theorem quditSymplecticTrace_zero_right (a : J → F) : quditSymplecticTrace p a 0 = 0 := by
  simp [quditSymplecticTrace_def]

/-- Left additivity of `Matrix.quditSymplecticTrace`. -/
theorem quditSymplecticTrace_add_left (a₁ a₂ b : J → F) :
    quditSymplecticTrace p (a₁ + a₂) b =
      quditSymplecticTrace p a₁ b + quditSymplecticTrace p a₂ b := by
  simp [quditSymplecticTrace_def, add_mul, Finset.sum_add_distrib]

/-- Right additivity of `Matrix.quditSymplecticTrace`. -/
theorem quditSymplecticTrace_add_right (a b₁ b₂ : J → F) :
    quditSymplecticTrace p a (b₁ + b₂) =
      quditSymplecticTrace p a b₁ + quditSymplecticTrace p a b₂ := by
  simp [quditSymplecticTrace_def, mul_add, Finset.sum_add_distrib]

/-- Right subtraction linearity of `Matrix.quditSymplecticTrace`. -/
theorem quditSymplecticTrace_sub_right (a b₁ b₂ : J → F) :
    quditSymplecticTrace p a (b₁ - b₂) =
      quditSymplecticTrace p a b₁ - quditSymplecticTrace p a b₂ := by
  simp [quditSymplecticTrace_def, mul_sub, Finset.sum_sub_distrib]

/-- Symmetry of `Matrix.quditSymplecticTrace`. -/
theorem quditSymplecticTrace_comm (a b : J → F) :
    quditSymplecticTrace p a b = quditSymplecticTrace p b a := by
  simp_rw [quditSymplecticTrace_def, mul_comm]

end SymplecticTrace

section QuditHalfPhase

/-- Half-step phase `ω_p^{1/2} = exp (π * I / p)` of order `2 * p` for `p ≥ 1`. -/
noncomputable def quditHalfPhase (p : ℕ) : ℂ :=
  Complex.exp (Real.pi * Complex.I / (p : ℂ))

/-- Definitional expansion of `Matrix.quditHalfPhase`. -/
theorem quditHalfPhase_def (p : ℕ) :
    quditHalfPhase p = Complex.exp (Real.pi * Complex.I / (p : ℂ)) := by rfl

@[simp, grind =]
theorem quditHalfPhase_zero : quditHalfPhase 0 = 1 := by simp [quditHalfPhase_def]

/-- Squaring `quditHalfPhase p` gives `WeylHeisenberg.rootOfUnity (1 : ZMod p)`. -/
theorem quditHalfPhase_sq (p : ℕ) :
    quditHalfPhase p ^ 2 = WeylHeisenberg.rootOfUnity (1 : ZMod p) := by
  rcases p with _ | _ | n
  · simp [quditHalfPhase_def, WeylHeisenberg.rootOfUnity_def]
  · rw [quditHalfPhase_def, Nat.cast_one, div_one, sq, ← Complex.exp_add,
      show Real.pi * Complex.I + Real.pi * Complex.I = 2 * Real.pi * Complex.I by ring,
      Complex.exp_two_pi_mul_I]
    have h1 : (1 : ZMod 1) = 0 := Subsingleton.elim _ _
    rw [h1, WeylHeisenberg.rootOfUnity_zero]
  · have : Fact (1 < n + 2) := ⟨by omega⟩
    rw [quditHalfPhase_def, WeylHeisenberg.rootOfUnity_def, ZMod.val_one, Nat.cast_one, sq,
      ← Complex.exp_add]
    congr 1; ring

/-- `quditHalfPhase p` raised to `2 * p` equals `1`. -/
@[simp]
theorem quditHalfPhase_pow_two_mul (p : ℕ) : quditHalfPhase p ^ (2 * p) = 1 := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
    rw [quditHalfPhase_def, ← Complex.exp_natCast_mul]
    have harg : ((2 * p : ℕ) : ℂ) * (Real.pi * Complex.I / (p : ℂ)) =
        2 * Real.pi * Complex.I := by push_cast; field_simp [hpC]
    rw [harg, Complex.exp_two_pi_mul_I]

/-- `quditHalfPhase p` has unit modulus: `star (quditHalfPhase p) * quditHalfPhase p = 1`. -/
theorem star_quditHalfPhase_mul_self (p : ℕ) :
    star (quditHalfPhase p) * quditHalfPhase p = 1 := by
  rw [quditHalfPhase_def, RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  have h0 : (starRingEnd ℂ) (Real.pi * Complex.I / (p : ℂ)) +
      Real.pi * Complex.I / (p : ℂ) = 0 := by
    simp only [map_div₀, map_mul, map_natCast, Complex.conj_ofReal, Complex.conj_I]; ring
  rw [h0, Complex.exp_zero]

/-- Right unit-modulus identity `quditHalfPhase p * star (quditHalfPhase p) = 1`. -/
theorem quditHalfPhase_mul_star_self (p : ℕ) :
    quditHalfPhase p * star (quditHalfPhase p) = 1 := by
  rw [mul_comm, star_quditHalfPhase_mul_self]

@[simp]
theorem conj_quditHalfPhase_mul_self (p : ℕ) :
    (starRingEnd ℂ) (quditHalfPhase p) * quditHalfPhase p = 1 :=
  star_quditHalfPhase_mul_self p

@[simp]
theorem quditHalfPhase_mul_conj_self (p : ℕ) :
    quditHalfPhase p * (starRingEnd ℂ) (quditHalfPhase p) = 1 :=
  quditHalfPhase_mul_star_self p

/-- For prime `p`, `quditHalfPhase p ≠ 1`. -/
theorem quditHalfPhase_ne_one (p : ℕ) [Fact p.Prime] : quditHalfPhase p ≠ 1 := by
  intro h
  rw [quditHalfPhase_def, Complex.exp_eq_one_iff] at h
  obtain ⟨k, hk⟩ := h
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpi : (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero
  have h1 : (Real.pi : ℂ) * Complex.I * 1 =
      (Real.pi : ℂ) * Complex.I * (2 * (k : ℂ) * (p : ℂ)) := by
    calc (Real.pi : ℂ) * Complex.I * 1
        = (Real.pi * Complex.I / (p : ℂ)) * (p : ℂ) := by field_simp [hp]
      _ = ((k : ℂ) * (2 * Real.pi * Complex.I)) * (p : ℂ) := by rw [hk]
      _ = (Real.pi : ℂ) * Complex.I * (2 * (k : ℂ) * (p : ℂ)) := by ring
  have hZ : (1 : ℤ) = 2 * k * (p : ℤ) := by exact_mod_cast mul_left_cancel₀ hpi h1
  have hdvd : (2 : ℤ) ∣ 1 := ⟨k * (p : ℤ), by rw [hZ]; ring⟩
  omega

private lemma quditHalfPhase_pow_val {p : ℕ} [NeZero p] (r : ZMod (2 * p)) :
    quditHalfPhase p ^ r.val = WeylHeisenberg.rootOfUnity r := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  rw [quditHalfPhase_def, ← Complex.exp_natCast_mul, WeylHeisenberg.rootOfUnity_def]
  congr 1; push_cast; field_simp [hp]

private lemma quditHalfPhase_pow_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    (p k : ℕ) : (quditHalfPhase p ^ k) • (1 : Matrix n n ℂ) ∈ Matrix.unitaryGroup n ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_smul, star_one, smul_mul_smul_comm, mul_one,
    star_pow, ← mul_pow, quditHalfPhase_mul_star_self, one_pow, one_smul]

/-- Scalar matrix `quditHalfPhase p • 1` is unitary. -/
theorem quditHalfPhase_smul_one_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    (p : ℕ) : quditHalfPhase p • (1 : Matrix n n ℂ) ∈ Matrix.unitaryGroup n ℂ := by
  simpa using quditHalfPhase_pow_mem_unitaryGroup (n := n) p 1

end QuditHalfPhase

section QuditPauliSetGroup
variable {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Finite F] [Algebra (ZMod p) F]
  [Fintype I]

/-- Finite set of phase-free `J`-qudit Pauli operators `{quditPauli α β a b : a, b ∈ J → F}`. -/
noncomputable def quditPauliSet (α β : Module.Basis I (ZMod p) F) (J : Type*) [Fintype J] :
    Finset (Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) := by
  classical
  let _ := Fintype.ofFinite F
  exact Finset.univ.image fun ab : (J → F) × (J → F) ↦ quditPauli α β ab.1 ab.2

@[simp, grind =]
theorem mem_quditPauliSet_iff {J : Type*} [Fintype J] (α β : Module.Basis I (ZMod p) F)
    {M : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ} :
    M ∈ quditPauliSet α β J ↔ ∃ a b : J → F, quditPauli α β a b = M := by
  classical
  let _ := Fintype.ofFinite F
  simp [quditPauliSet, Prod.exists]

/-- Every `quditPauli α β a b` belongs to `quditPauliSet α β J`. -/
theorem quditPauli_mem_quditPauliSet {J : Type*} [Fintype J] (α β : Module.Basis I (ZMod p) F)
    (a b : J → F) :
    quditPauli α β a b ∈ quditPauliSet α β J :=
  (mem_quditPauliSet_iff α β).mpr ⟨a, b, rfl⟩

/-- The phase-free `J`-qudit Pauli set `quditPauliSet α β J` is nonempty, witnessed by
`quditPauli α β 0 0`. -/
theorem quditPauliSet_nonempty (α β : Module.Basis I (ZMod p) F) (J : Type*) [Fintype J] :
    (quditPauliSet α β J).Nonempty :=
  ⟨quditPauli α β 0 0, quditPauli_mem_quditPauliSet α β 0 0⟩

/-- Every matrix in `quditPauliSet α β J` belongs to `Matrix.unitaryGroup (J → I → ZMod p) ℂ`. -/
theorem mem_unitaryGroup_of_mem_quditPauliSet [DecidableEq I] {J : Type*} [Fintype J]
    [DecidableEq J] {α β : Module.Basis I (ZMod p) F}
    {E : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ}
    (hE : E ∈ quditPauliSet α β J) :
    E ∈ Matrix.unitaryGroup (J → I → ZMod p) ℂ := by
  obtain ⟨a, b, rfl⟩ := (mem_quditPauliSet_iff α β).mp hE
  exact quditPauli_mem_unitaryGroup α β a b

/-- The `J`-qudit Pauli group `𝒫_{F, J}^{α, β} ≤ unitaryGroup (J → I → ZMod p) ℂ`, generated by
`quditPauliSet α β J` together with the scalar half-phase matrix `quditHalfPhase p • 1`. -/
noncomputable def quditPauliGroup [DecidableEq I] (α β : Module.Basis I (ZMod p) F)
    (J : Type*) [Fintype J] [DecidableEq J] :
    Subgroup (Matrix.unitaryGroup (J → I → ZMod p) ℂ) :=
  Subgroup.closure
    ({U : Matrix.unitaryGroup (J → I → ZMod p) ℂ |
        (U : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) ∈ quditPauliSet α β J} ∪
      {⟨quditHalfPhase p • 1, quditHalfPhase_smul_one_mem_unitaryGroup p⟩})

/-- Definitional expansion of `Matrix.quditPauliGroup`. -/
theorem quditPauliGroup_def [DecidableEq I] (α β : Module.Basis I (ZMod p) F)
    (J : Type*) [Fintype J] [DecidableEq J] :
    quditPauliGroup α β J =
      Subgroup.closure
        ({U : Matrix.unitaryGroup (J → I → ZMod p) ℂ |
            (U : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) ∈ quditPauliSet α β J} ∪
          {⟨quditHalfPhase p • 1, quditHalfPhase_smul_one_mem_unitaryGroup p⟩}) := by rfl

/-- Every bundled `J`-qudit Pauli unitary belongs to `quditPauliGroup α β J`. -/
theorem quditPauli_unitary_mem_quditPauliGroup [DecidableEq I] {J : Type*} [Fintype J]
    [DecidableEq J] (α β : Module.Basis I (ZMod p) F) (a b : J → F) :
    ⟨quditPauli α β a b, quditPauli_mem_unitaryGroup α β a b⟩ ∈ quditPauliGroup α β J :=
  Subgroup.subset_closure (Set.mem_union_left _ (quditPauli_mem_quditPauliSet α β a b))

/-- The scalar half-phase generator `quditHalfPhase p • 1` belongs to `quditPauliGroup α β J`. -/
theorem quditHalfPhase_one_mem_quditPauliGroup [DecidableEq I] (α β : Module.Basis I (ZMod p) F)
    (J : Type*) [Fintype J] [DecidableEq J] :
    ⟨quditHalfPhase p • 1, quditHalfPhase_smul_one_mem_unitaryGroup p⟩ ∈
      quditPauliGroup α β J :=
  Subgroup.subset_closure (Set.mem_union_right _ rfl)

end QuditPauliSetGroup

/-! ### 2. Symplectic algebra, Pauli group structure, and minimal unitary 1-design theorem -/

section QuditPauliAlgebra
variable {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Finite F] [Algebra (ZMod p) F]
  [Fintype I] [DecidableEq I] {α β : Module.Basis I (ZMod p) F}

/-- Intrinsic coordinate action of `singleQuditPauli α β a b` along `α.repr`. -/
theorem singleQuditPauli_repr_apply [DecidableEq F] (hαβ : FiniteField.IsTraceDualBasis p α β)
    (a b y x : F) :
    singleQuditPauli α β a b (α.repr y) (α.repr x) =
      if y = x + a then WeylHeisenberg.rootOfUnity (Algebra.trace (ZMod p) F (b * x)) else 0 := by
  rw [singleQuditPauli_def, piKronecker_apply]
  by_cases hy : y = x + a
  · subst hy
    have hcoord : ∀ i : I, α.repr (x + a) i = α.repr x i + α.repr a i := fun i ↦ by simp
    simp only [weylHeisenberg_apply, hcoord, ↓reduceIte, WeylHeisenberg.rootOfUnity_prod]
    congr 1; exact hαβ.symm.sum_repr_mul_eq_trace b x
  · simp only [hy, ↓reduceIte]
    have hne : α.repr y ≠ α.repr (x + a) := fun hc ↦ hy (α.repr.injective hc)
    obtain ⟨i, hi⟩ := DFunLike.ne_iff.mp hne
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [weylHeisenberg_apply]
    split_ifs with hc
    · exact (hi (by simpa using hc)).elim
    · rfl

/-- Intrinsic coordinate action of `quditPauli α β a b` along `j ↦ α.repr (x j)`. -/
theorem quditPauli_repr_apply [DecidableEq F] {J : Type*} [Fintype J]
    (hαβ : FiniteField.IsTraceDualBasis p α β) (a b y x : J → F) :
    quditPauli α β a b (fun j ↦ α.repr (y j)) (fun j ↦ α.repr (x j)) =
      if y = x + a then WeylHeisenberg.rootOfUnity (quditSymplecticTrace p b x) else 0 := by
  rw [quditPauli_def, piKronecker_apply]
  simp_rw [singleQuditPauli_repr_apply hαβ]
  by_cases hy : y = x + a
  · subst hy
    simp only [Pi.add_apply, ↓reduceIte, WeylHeisenberg.rootOfUnity_prod, quditSymplecticTrace_def]
  · simp only [hy, ↓reduceIte]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    split_ifs with hc
    · exact (hj hc).elim
    · rfl

/-- Product law for single-qudit Pauli operators in a trace-dual basis pair. -/
theorem singleQuditPauli_mul (hαβ : FiniteField.IsTraceDualBasis p α β) (a b a' b' : F) :
    singleQuditPauli α β a b * singleQuditPauli α β a' b' =
      WeylHeisenberg.rootOfUnity (Algebra.trace (ZMod p) F (a' * b)) •
        singleQuditPauli α β (a + a') (b + b') := by
  rw [singleQuditPauli_def, singleQuditPauli_def, piKronecker_mul]
  simp_rw [weylHeisenberg_mul]
  rw [piKronecker_smul, WeylHeisenberg.rootOfUnity_prod, hαβ.sum_repr_mul_eq_trace,
    singleQuditPauli_def]
  congr 2; ext i; simp

/-- Symplectic commutation law for single-qudit Pauli operators. -/
theorem singleQuditPauli_mul_comm (hαβ : FiniteField.IsTraceDualBasis p α β) (a b a' b' : F) :
    singleQuditPauli α β a b * singleQuditPauli α β a' b' =
      WeylHeisenberg.rootOfUnity
          (Algebra.trace (ZMod p) F (a' * b) - Algebra.trace (ZMod p) F (a * b')) •
        (singleQuditPauli α β a' b' * singleQuditPauli α β a b) := by
  rw [singleQuditPauli_mul hαβ, singleQuditPauli_mul hαβ, smul_smul,
    ← WeylHeisenberg.rootOfUnity_add, sub_add_cancel, add_comm a' a, add_comm b' b]

/-- Conjugate transpose of a single-qudit Pauli operator. -/
theorem singleQuditPauli_conjTranspose (hαβ : FiniteField.IsTraceDualBasis p α β) (a b : F) :
    (singleQuditPauli α β a b)ᴴ =
      WeylHeisenberg.rootOfUnity (Algebra.trace (ZMod p) F (a * b)) •
        singleQuditPauli α β (-a) (-b) := by
  rw [singleQuditPauli_def, piKronecker_conjTranspose]
  simp_rw [weylHeisenberg_conjTranspose]
  rw [piKronecker_smul, WeylHeisenberg.rootOfUnity_prod, hαβ.sum_repr_mul_eq_trace,
    singleQuditPauli_def]
  congr 2; ext i; simp

/-- Product law for `J`-qudit Pauli operators in a trace-dual basis pair. -/
theorem quditPauli_mul {J : Type*} [Fintype J] [DecidableEq J]
    (hαβ : FiniteField.IsTraceDualBasis p α β) (a b a' b' : J → F) :
    quditPauli α β a b * quditPauli α β a' b' =
      WeylHeisenberg.rootOfUnity (quditSymplecticTrace p a' b) •
        quditPauli α β (a + a') (b + b') := by
  rw [quditPauli_def, quditPauli_def, piKronecker_mul]
  simp_rw [singleQuditPauli_mul hαβ]
  rw [piKronecker_smul, WeylHeisenberg.rootOfUnity_prod, ← quditSymplecticTrace_def,
    quditPauli_def]
  rfl

/-- Symplectic commutation law for `J`-qudit Pauli operators. -/
theorem quditPauli_mul_comm {J : Type*} [Fintype J] [DecidableEq J]
    (hαβ : FiniteField.IsTraceDualBasis p α β) (a b a' b' : J → F) :
    quditPauli α β a b * quditPauli α β a' b' =
      WeylHeisenberg.rootOfUnity
          (quditSymplecticTrace p a' b - quditSymplecticTrace p a b') •
        (quditPauli α β a' b' * quditPauli α β a b) := by
  rw [quditPauli_mul hαβ, quditPauli_mul hαβ, smul_smul,
    ← WeylHeisenberg.rootOfUnity_add, sub_add_cancel, add_comm a' a, add_comm b' b]

/-- Conjugate transpose of a `J`-qudit Pauli operator:
`(E_{a, b})ᴴ = ω_p^{⟨a, b⟩} • E_{-a, -b}`. -/
theorem quditPauli_conjTranspose {J : Type*} [Fintype J]
    (hαβ : FiniteField.IsTraceDualBasis p α β) (a b : J → F) :
    (quditPauli α β a b)ᴴ =
      WeylHeisenberg.rootOfUnity (quditSymplecticTrace p a b) •
        quditPauli α β (-a) (-b) := by
  rw [quditPauli_def, piKronecker_conjTranspose]
  simp_rw [singleQuditPauli_conjTranspose hαβ]
  rw [piKronecker_smul, WeylHeisenberg.rootOfUnity_prod, ← quditSymplecticTrace_def,
    quditPauli_def]
  rfl

end QuditPauliAlgebra

section QuditPauliCardTrace
variable {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F]
  [Fintype I]

private lemma card_pi_zmod_eq_card_field (α : Module.Basis I (ZMod p) F) :
    p ^ Fintype.card I = Fintype.card F := by
  classical
  rw [← ZMod.card p, ← Fintype.card_fun]
  exact Fintype.card_congr α.equivFun.symm.toEquiv

private lemma card_quditIndex_eq [DecidableEq I] (α : Module.Basis I (ZMod p) F)
    (J : Type*) [Fintype J] [DecidableEq J] :
    Fintype.card (J → I → ZMod p) = Fintype.card F ^ Fintype.card J := by
  rw [Fintype.card_fun, Fintype.card_fun, ZMod.card p, card_pi_zmod_eq_card_field α]

private lemma card_field_pow_ne_zero (J : Type*) [Fintype J] :
    ((Fintype.card F ^ Fintype.card J : ℕ) : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (pow_ne_zero _ Fintype.card_ne_zero)

/-- Matrix trace of `quditPauli α β a b`. -/
theorem trace_quditPauli [DecidableEq F] [DecidableEq I] {J : Type*} [Fintype J]
    [DecidableEq J] (α β : Module.Basis I (ZMod p) F) (a b : J → F) :
    (quditPauli α β a b).trace =
      if a = 0 ∧ b = 0 then ((Fintype.card F ^ Fintype.card J : ℕ) : ℂ) else 0 := by
  rw [quditPauli_def, trace_piKronecker]
  have htrI : ∀ j : J, (singleQuditPauli α β (a j) (b j)).trace =
      if a j = 0 ∧ b j = 0 then (Fintype.card F : ℂ) else 0 := fun j ↦ by
    rw [singleQuditPauli_def, trace_piKronecker]
    simp_rw [trace_weylHeisenberg]
    by_cases hj : a j = 0 ∧ b j = 0
    · rcases hj with ⟨ha, hb⟩
      simp [ha, hb, ← card_pi_zmod_eq_card_field α]
    · simp only [hj, ↓reduceIte]
      have hnot : ¬ ∀ i : I, α.repr (a j) i = 0 ∧ β.repr (b j) i = 0 := fun hall ↦ hj
        ⟨α.repr.map_eq_zero_iff.mp (DFunLike.ext _ _ fun i ↦ (hall i).1),
         β.repr.map_eq_zero_iff.mp (DFunLike.ext _ _ fun i ↦ (hall i).2)⟩
      obtain ⟨i, hi⟩ := not_forall.mp hnot
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  simp_rw [htrI]
  by_cases hab : a = 0 ∧ b = 0
  · rcases hab with ⟨rfl, rfl⟩; simp
  · simp only [hab, ↓reduceIte]
    have hnot : ¬ ∀ j : J, a j = 0 ∧ b j = 0 := fun hall ↦ hab
      ⟨funext fun j ↦ (hall j).1, funext fun j ↦ (hall j).2⟩
    obtain ⟨j, hj⟩ := not_forall.mp hnot
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

/-- Hilbert–Schmidt trace orthogonality of `J`-qudit Pauli operators. -/
theorem trace_conjTranspose_quditPauli_mul [DecidableEq F] [DecidableEq I] {J : Type*}
    [Fintype J] [DecidableEq J] {α β : Module.Basis I (ZMod p) F}
    (hαβ : FiniteField.IsTraceDualBasis p α β) (a b a' b' : J → F) :
    ((quditPauli α β a b)ᴴ * quditPauli α β a' b').trace =
      if a = a' ∧ b = b' then ((Fintype.card F ^ Fintype.card J : ℕ) : ℂ) else 0 := by
  rw [quditPauli_conjTranspose hαβ, smul_mul_assoc, quditPauli_mul hαβ, smul_smul,
    ← WeylHeisenberg.rootOfUnity_add, trace_smul, trace_quditPauli]
  have hiff : (-a + a' = 0 ∧ -b + b' = 0) ↔ (a = a' ∧ b = b') :=
    ⟨fun ⟨h1, h2⟩ ↦ ⟨funext fun j ↦ neg_add_eq_zero.mp (congrFun h1 j),
      funext fun j ↦ neg_add_eq_zero.mp (congrFun h2 j)⟩,
     fun ⟨rfl, rfl⟩ ↦ by simp⟩
  by_cases h : a = a' ∧ b = b'
  · rcases h with ⟨rfl, rfl⟩
    have hphase : quditSymplecticTrace p a b + quditSymplecticTrace p a (-b) = 0 := by
      rw [← quditSymplecticTrace_add_right, add_neg_cancel, quditSymplecticTrace_zero_right]
    rw [hphase, WeylHeisenberg.rootOfUnity_zero, one_smul]
    simp
  · simp [mt hiff.mp h, h]

end QuditPauliCardTrace

section QuditPauliBasisGroup
variable {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Finite F] [Algebra (ZMod p) F]
  [Fintype I] [DecidableEq I] {α β : Module.Basis I (ZMod p) F}

/-- Injectivity of the parameterization `(a, b) ↦ quditPauli α β a b`. -/
theorem quditPauli_injective {J : Type*} [Fintype J]
    (hαβ : FiniteField.IsTraceDualBasis p α β) :
    Function.Injective (fun ab : (J → F) × (J → F) ↦ quditPauli α β ab.1 ab.2) := by
  classical
  let _ := Fintype.ofFinite F
  rintro ⟨a, b⟩ ⟨a', b'⟩ heq
  dsimp only at heq
  have htr := trace_conjTranspose_quditPauli_mul hαβ a b a' b'
  rw [← heq, quditPauli_conjTranspose_mul_self, trace_one, card_quditIndex_eq α J] at htr
  by_cases h : a = a' ∧ b = b'
  · exact Prod.ext h.1 h.2
  · simp only [h, ↓reduceIte] at htr
    exact (card_field_pow_ne_zero (F := F) J htr).elim

/-- A `J`-qudit Pauli operator equals `1` if and only if both coordinate vectors vanish. -/
@[simp]
theorem quditPauli_eq_one_iff {J : Type*} [Fintype J]
    (hαβ : FiniteField.IsTraceDualBasis p α β) (a b : J → F) :
    quditPauli α β a b = 1 ↔ a = 0 ∧ b = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ by subst ha hb; exact quditPauli_zero_zero α β⟩
  exact Prod.ext_iff.mp (quditPauli_injective (J := J) hαβ (a₁ := (a, b)) (a₂ := (0, 0))
    (by simpa using h))

private lemma linearIndependent_quditPauli (hαβ : FiniteField.IsTraceDualBasis p α β)
    (J : Type*) [Fintype J] :
    LinearIndependent ℂ (fun ab : (J → F) × (J → F) ↦ quditPauli α β ab.1 ab.2) := by
  classical
  let _ := Fintype.ofFinite F
  rw [Fintype.linearIndependent_iff]
  intro c hc ab
  have htr : ((quditPauli α β ab.1 ab.2)ᴴ *
      ∑ xy : (J → F) × (J → F), c xy • quditPauli α β xy.1 xy.2).trace = 0 := by
    rw [hc, mul_zero, trace_zero]
  rw [Finset.mul_sum, trace_sum] at htr
  simp only [mul_smul_comm, trace_smul, trace_conjTranspose_quditPauli_mul hαβ,
    smul_eq_mul] at htr
  rw [Finset.sum_eq_single ab] at htr
  · simp only [and_self, ↓reduceIte] at htr
    exact (mul_eq_zero.mp htr).resolve_right (card_field_pow_ne_zero (F := F) J)
  · intro xy _ hne
    have hnot : ¬(ab.1 = xy.1 ∧ ab.2 = xy.2) := fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1.symm h2.symm)
    simp [hnot]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- The `J`-qudit Pauli family `{quditPauli α β a b}` as a `ℂ`-basis of
`Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ`. -/
noncomputable def quditPauliBasis (hαβ : FiniteField.IsTraceDualBasis p α β)
    (J : Type*) [Fintype J] :
    Module.Basis ((J → F) × (J → F)) ℂ (Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) := by
  classical
  let _ := Fintype.ofFinite F
  exact basisOfLinearIndependentOfCardEqFinrank (linearIndependent_quditPauli hαβ J) <| by
    rw [Module.finrank_matrix, Module.finrank_self, mul_one, card_quditIndex_eq α J,
      Fintype.card_prod, Fintype.card_fun]

@[simp, grind =]
theorem quditPauliBasis_apply {J : Type*} [Fintype J]
    (hαβ : FiniteField.IsTraceDualBasis p α β) (ab : (J → F) × (J → F)) :
    quditPauliBasis hαβ J ab = quditPauli α β ab.1 ab.2 := by
  classical
  let _ := Fintype.ofFinite F
  simp [quditPauliBasis]

/-! #### Pauli group characterization and center -/

private def liftPhaseIndex {p : ℕ} (c : ZMod p) : ZMod (2 * p) :=
  ((2 * c.val : ℕ) : ZMod (2 * p))

private lemma quditHalfPhase_pow_liftPhaseIndex {p : ℕ} [NeZero p] (c : ZMod p) :
    quditHalfPhase p ^ (liftPhaseIndex c).val = WeylHeisenberg.rootOfUnity c := by
  have hlt : 2 * c.val < 2 * p := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt c) (by omega)
  rw [liftPhaseIndex, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, pow_mul, quditHalfPhase_sq,
    WeylHeisenberg.rootOfUnity_pow, mul_one, ZMod.natCast_zmod_val]

/-- Explicit element characterization of `quditPauliGroup α β J`: its elements are precisely
`(quditHalfPhase p ^ r.val) • quditPauli α β a b` for `r : ZMod (2 * p)` and `a, b : J → F`. -/
theorem mem_quditPauliGroup_iff {J : Type*} [Fintype J] [DecidableEq J]
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    {U : Matrix.unitaryGroup (J → I → ZMod p) ℂ} :
    U ∈ quditPauliGroup α β J ↔
      ∃ (r : ZMod (2 * p)) (a b : J → F),
        (U : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) =
          (quditHalfPhase p ^ r.val) • quditPauli α β a b := by
  have : NeZero (2 * p) := ⟨mul_ne_zero (by omega) (NeZero.ne p)⟩
  let H : Subgroup (Matrix.unitaryGroup (J → I → ZMod p) ℂ) :=
    { carrier := {V | ∃ (r : ZMod (2 * p)) (a b : J → F),
        (V : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) =
          (quditHalfPhase p ^ r.val) • quditPauli α β a b}
      one_mem' := ⟨0, 0, 0, by simp⟩
      mul_mem' := by
        rintro V₁ V₂ ⟨r₁, a₁, b₁, h₁⟩ ⟨r₂, a₂, b₂, h₂⟩
        refine ⟨r₁ + r₂ + liftPhaseIndex (quditSymplecticTrace p a₂ b₁), a₁ + a₂, b₁ + b₂, ?_⟩
        change (V₁ : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) *
          (V₂ : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) = _
        rw [h₁, h₂, smul_mul_smul_comm, quditPauli_mul hαβ, smul_smul,
          ← quditHalfPhase_pow_liftPhaseIndex (quditSymplecticTrace p a₂ b₁)]
        simp only [quditHalfPhase_pow_val]
        rw [← WeylHeisenberg.rootOfUnity_add, ← WeylHeisenberg.rootOfUnity_add]
      inv_mem' := by
        rintro V ⟨r, a, b, h⟩
        refine ⟨-r + liftPhaseIndex (quditSymplecticTrace p a b), -a, -b, ?_⟩
        change (V : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ)ᴴ = _
        rw [h, conjTranspose_smul, quditPauli_conjTranspose hαβ, smul_smul,
          ← quditHalfPhase_pow_liftPhaseIndex (quditSymplecticTrace p a b)]
        simp only [quditHalfPhase_pow_val, WeylHeisenberg.rootOfUnity_star]
        rw [← WeylHeisenberg.rootOfUnity_add] }
  have hle : quditPauliGroup α β J ≤ H := by
    rw [quditPauliGroup_def, Subgroup.closure_le]
    rintro V (hV | hV)
    · obtain ⟨a, b, hab⟩ := (mem_quditPauliSet_iff α β).mp hV
      exact ⟨0, a, b, by simpa using hab.symm⟩
    · rw [Set.mem_singleton_iff] at hV; subst hV
      have : Fact (1 < 2 * p) := ⟨by have := (Fact.out : p.Prime).two_le; omega⟩
      exact ⟨1, 0, 0, by simp [ZMod.val_one]⟩
  refine ⟨fun hU ↦ hle hU, ?_⟩
  rintro ⟨r, a, b, hU⟩
  let gPhase : Matrix.unitaryGroup (J → I → ZMod p) ℂ :=
    ⟨quditHalfPhase p • 1, quditHalfPhase_smul_one_mem_unitaryGroup p⟩
  let gPauli : Matrix.unitaryGroup (J → I → ZMod p) ℂ :=
    ⟨quditPauli α β a b, quditPauli_mem_unitaryGroup α β a b⟩
  have hmem : gPhase ^ r.val * gPauli ∈ quditPauliGroup α β J :=
    mul_mem (pow_mem (quditHalfPhase_one_mem_quditPauliGroup α β J) r.val)
      (quditPauli_unitary_mem_quditPauliGroup α β a b)
  have heq : U = gPhase ^ r.val * gPauli := by
    apply Subtype.ext
    change (U : Matrix _ _ ℂ) = (quditHalfPhase p • (1 : Matrix _ _ ℂ)) ^ r.val *
      quditPauli α β a b
    rw [hU, smul_pow, one_pow, smul_mul_assoc, one_mul]
  exact heq ▸ hmem

/-- The group center of `quditPauliGroup α β J` consists precisely of the `2 * p` scalar multiples
`(quditHalfPhase p ^ r.val) • 1`. -/
theorem mem_center_quditPauliGroup_iff {J : Type*} [Fintype J] [DecidableEq J]
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    {U : quditPauliGroup α β J} :
    U ∈ Subgroup.center (quditPauliGroup α β J) ↔
      ∃ r : ZMod (2 * p),
        (U.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) = (quditHalfPhase p ^ r.val) • 1 := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro hcent
    obtain ⟨r, a, b, hU⟩ := (mem_quditPauliGroup_iff hαβ).mp U.property
    have hsymp : ∀ a' b' : J → F,
        quditSymplecticTrace p a' b = quditSymplecticTrace p a b' := fun a' b' ↦ by
      let V : quditPauliGroup α β J :=
        ⟨⟨quditPauli α β a' b', quditPauli_mem_unitaryGroup α β a' b'⟩,
          quditPauli_unitary_mem_quditPauliGroup α β a' b'⟩
      have hcomm : quditPauli α β a' b' * (U.val : Matrix _ _ ℂ) =
          (U.val : Matrix _ _ ℂ) * quditPauli α β a' b' :=
        congrArg (fun g : quditPauliGroup α β J ↦
          (g.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ)) (hcent V)
      rw [hU, mul_smul_comm, smul_mul_assoc] at hcomm
      have hr : quditHalfPhase p ^ r.val ≠ 0 := by
        rw [quditHalfPhase_def]; exact pow_ne_zero _ (Complex.exp_ne_zero _)
      have hmat : quditPauli α β a b * quditPauli α β a' b' =
          quditPauli α β a' b' * quditPauli α β a b :=
        (smul_right_inj hr).mp hcomm.symm
      rw [quditPauli_mul_comm hαβ] at hmat
      have hprod_ne : quditPauli α β a' b' * quditPauli α β a b ≠ 0 := by
        intro h0
        have h1 : (quditPauli α β a' b' * quditPauli α β a b) *
            ((quditPauli α β a b)ᴴ * (quditPauli α β a' b')ᴴ) = 1 := by
          rw [← mul_assoc, mul_assoc (quditPauli α β a' b'), quditPauli_mul_conjTranspose_self,
            mul_one, quditPauli_mul_conjTranspose_self]
        rw [h0, zero_mul] at h1
        have h10 : (1 : ℂ) = 0 := by
          simpa using congr_fun₂ h1.symm (0 : J → I → ZMod p) (0 : J → I → ZMod p)
        exact one_ne_zero h10
      have hroot : WeylHeisenberg.rootOfUnity
          (quditSymplecticTrace p a' b - quditSymplecticTrace p a b') = 1 :=
        smul_left_injective ℂ hprod_ne (by simpa using hmat)
      exact sub_eq_zero.mp ((WeylHeisenberg.rootOfUnity_eq_one_iff _).mp hroot)
    have hb : b = 0 := by
      ext j; refine (traceForm_nondegenerate (ZMod p) F).2 (b j) fun x ↦ ?_
      have h0 := hsymp (Pi.single j x) 0
      rw [quditSymplecticTrace_zero_right, quditSymplecticTrace_def,
        Finset.sum_eq_single j] at h0
      · simpa [Algebra.traceForm_apply] using h0
      · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have ha : a = 0 := by
      ext j; refine (traceForm_nondegenerate (ZMod p) F).1 (a j) fun x ↦ ?_
      have h0 := (hsymp 0 (Pi.single j x)).symm
      rw [quditSymplecticTrace_zero_left, quditSymplecticTrace_def,
        Finset.sum_eq_single j] at h0
      · simpa [Algebra.traceForm_apply] using h0
      · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
      · intro h; exact (h (Finset.mem_univ _)).elim
    subst ha hb; exact ⟨r, by simpa using hU⟩
  · rintro ⟨r, hr⟩ V
    apply Subtype.ext; apply Subtype.ext
    change (V.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) * (U.val : Matrix _ _ ℂ) =
      (U.val : Matrix _ _ ℂ) * (V.val : Matrix _ _ ℂ)
    rw [hr, mul_smul_comm, mul_one, smul_mul_assoc, one_mul]

end QuditPauliBasisGroup

section QuditPauliDesignTwirl
variable {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F]
  [Fintype I] [DecidableEq I] {α β : Module.Basis I (ZMod p) F}

private lemma quditPauliSet_eq_map (hαβ : FiniteField.IsTraceDualBasis p α β)
    (J : Type*) [Fintype J] [DecidableEq J] :
    quditPauliSet α β J =
      Finset.univ.map ⟨fun ab : (J → F) × (J → F) ↦ quditPauli α β ab.1 ab.2,
        quditPauli_injective hαβ⟩ := by
  refine Finset.ext_iff.mpr fun M ↦ ?_
  simp [Prod.exists]

/-- Exact cardinality `|quditPauliSet α β J| = |F|^{2 |J|}` of the phase-free Pauli set. -/
theorem card_quditPauliSet (hαβ : FiniteField.IsTraceDualBasis p α β)
    (J : Type*) [Fintype J] :
    (quditPauliSet α β J).card = Fintype.card F ^ (2 * Fintype.card J) := by
  classical
  rw [quditPauliSet_eq_map hαβ, Finset.card_map, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fun, ← pow_add, ← two_mul]

/-- Exact order `Nat.card (quditPauliGroup α β J) = 2 * p * |F|^{2 |J|}` of the Pauli group. -/
theorem natCard_quditPauliGroup (hαβ : FiniteField.IsTraceDualBasis p α β)
    (J : Type*) [Fintype J] [DecidableEq J] :
    Nat.card (quditPauliGroup α β J) = 2 * p * Fintype.card F ^ (2 * Fintype.card J) := by
  classical
  have : NeZero (2 * p) := ⟨mul_ne_zero (by omega) (NeZero.ne p)⟩
  let mkElem (x : ZMod (2 * p) × (J → F) × (J → F)) : quditPauliGroup α β J :=
    ⟨⟨(quditHalfPhase p ^ x.1.val) • quditPauli α β x.2.1 x.2.2, by
        have h1 := quditHalfPhase_pow_mem_unitaryGroup
          (n := J → I → ZMod p) p x.1.val
        have h2 := quditPauli_mem_unitaryGroup α β x.2.1 x.2.2
        simpa [smul_mul_assoc] using Submonoid.mul_mem _ h1 h2⟩,
      (mem_quditPauliGroup_iff hαβ).mpr ⟨x.1, x.2.1, x.2.2, rfl⟩⟩
  have hbij : Function.Bijective mkElem := by
    refine ⟨?_, ?_⟩
    · rintro ⟨r₁, a₁, b₁⟩ ⟨r₂, a₂, b₂⟩ heq
      have hmat : (quditHalfPhase p ^ r₁.val) • quditPauli α β a₁ b₁ =
          (quditHalfPhase p ^ r₂.val) • quditPauli α β a₂ b₂ :=
        congrArg (fun g : quditPauliGroup α β J ↦
          (g.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ)) heq
      have htr := congrArg (fun M ↦ ((quditPauli α β a₁ b₁)ᴴ * M).trace) hmat
      simp only [mul_smul_comm, trace_smul, quditPauli_conjTranspose_mul_self, trace_one,
        card_quditIndex_eq α J, trace_conjTranspose_quditPauli_mul hαβ, smul_eq_mul] at htr
      have hphase_ne : quditHalfPhase p ^ r₁.val ≠ 0 := by
        rw [quditHalfPhase_pow_val, WeylHeisenberg.rootOfUnity_def]
        exact Complex.exp_ne_zero _
      have hab : a₁ = a₂ ∧ b₁ = b₂ := by
        by_contra hne
        simp only [hne, ↓reduceIte, mul_zero] at htr
        exact mul_ne_zero hphase_ne (card_field_pow_ne_zero (F := F) J) htr
      rcases hab with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte] at htr
      have hr : quditHalfPhase p ^ r₁.val = quditHalfPhase p ^ r₂.val :=
        mul_right_cancel₀ (card_field_pow_ne_zero (F := F) J) htr
      rw [quditHalfPhase_pow_val, quditHalfPhase_pow_val] at hr
      exact Prod.ext (WeylHeisenberg.rootOfUnity_injective hr) rfl
    · rintro ⟨U, hU⟩
      obtain ⟨r, a, b, hmat⟩ := (mem_quditPauliGroup_iff hαβ).mp hU
      refine ⟨(r, a, b), ?_⟩
      apply Subtype.ext; apply Subtype.ext; exact hmat.symm
  rw [← Nat.card_congr (Equiv.ofBijective mkElem hbij), Nat.card_eq_fintype_card,
    Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_fun, ← pow_add, ← two_mul,
    mul_assoc]

private lemma sum_rootOfUnity_quditSymplecticTrace {J : Type*} [Fintype J] [DecidableEq J]
    [DecidableEq F] (d : J → F) :
    ∑ b : J → F, WeylHeisenberg.rootOfUnity (quditSymplecticTrace p b d) =
      if d = 0 then ((Fintype.card F ^ Fintype.card J : ℕ) : ℂ) else 0 := by
  by_cases hd : d = 0
  · subst hd; simp
  · simp only [hd, ↓reduceIte]
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hd
    have hnd : ¬ ∀ c : F, Algebra.trace (ZMod p) F (c * d j₀) = 0 := fun hall ↦
      hj₀ ((traceForm_nondegenerate (ZMod p) F).2 (d j₀) fun c ↦ by
        simpa [Algebra.traceForm_apply] using hall c)
    obtain ⟨c, hc⟩ := not_forall.mp hnd
    let b₀ : J → F := Pi.single j₀ c
    have hb₀ : quditSymplecticTrace p b₀ d ≠ 0 := by
      rw [quditSymplecticTrace_def, Finset.sum_eq_single j₀]
      · simpa [b₀] using hc
      · intro k _ hk; simp [b₀, Pi.single_eq_of_ne hk]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hshift : WeylHeisenberg.rootOfUnity (quditSymplecticTrace p b₀ d) *
        ∑ b : J → F, WeylHeisenberg.rootOfUnity (quditSymplecticTrace p b d) =
        ∑ b : J → F, WeylHeisenberg.rootOfUnity (quditSymplecticTrace p b d) := by
      calc WeylHeisenberg.rootOfUnity (quditSymplecticTrace p b₀ d) *
          ∑ b : J → F, WeylHeisenberg.rootOfUnity (quditSymplecticTrace p b d)
          = ∑ b : J → F, WeylHeisenberg.rootOfUnity (quditSymplecticTrace p (b + b₀) d) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [quditSymplecticTrace_add_left, WeylHeisenberg.rootOfUnity_add, mul_comm]
        _ = ∑ b : J → F, WeylHeisenberg.rootOfUnity (quditSymplecticTrace p b d) :=
            Fintype.sum_equiv (Equiv.addRight b₀) _ _ fun _ ↦ rfl
    have hsub : (WeylHeisenberg.rootOfUnity (quditSymplecticTrace p b₀ d) - 1) *
        ∑ b : J → F, WeylHeisenberg.rootOfUnity (quditSymplecticTrace p b d) = 0 := by
      linear_combination hshift
    have hne : WeylHeisenberg.rootOfUnity (quditSymplecticTrace p b₀ d) - 1 ≠ 0 :=
      sub_ne_zero.mpr (mt (WeylHeisenberg.rootOfUnity_eq_one_iff _).mp hb₀)
    exact (mul_eq_zero.mp hsub).resolve_left hne

/-- Unnormalized first-moment depolarizing twirl identity over `quditPauliSet α β J`. -/
theorem sum_quditPauliSet_conj {J : Type*} [Fintype J] [DecidableEq J]
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    (O : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) :
    ∑ E ∈ quditPauliSet α β J, E * O * Eᴴ =
      ((Fintype.card F ^ Fintype.card J : ℕ) : ℂ) • O.trace • 1 := by
  classical
  let eJ : (J → F) ≃ (J → I → ZMod p) := Equiv.piCongrRight fun _ ↦ α.equivFun.toEquiv
  have heJ : ∀ x : J → F, eJ x = fun j ↦ (α.repr (x j) : I → ZMod p) := fun _ ↦ rfl
  rw [quditPauliSet_eq_map hαβ, Finset.sum_map]
  ext σ τ
  obtain ⟨y, rfl⟩ := eJ.surjective σ
  obtain ⟨x, rfl⟩ := eJ.surjective τ
  simp only [Function.Embedding.coeFn_mk, Matrix.sum_apply, Fintype.sum_prod_type]
  have hentry : ∀ a b : J → F,
      (quditPauli α β a b * O * (quditPauli α β a b)ᴴ) (eJ y) (eJ x) =
        O (eJ (y - a)) (eJ (x - a)) *
          WeylHeisenberg.rootOfUnity (quditSymplecticTrace p b (y - x)) := fun a b ↦ by
    rw [Matrix.mul_apply, ← eJ.sum_comp]
    simp_rw [Matrix.mul_apply, ← eJ.sum_comp, conjTranspose_apply, heJ,
      quditPauli_repr_apply hαβ]
    rw [Finset.sum_eq_single (x - a)]
    · split_ifs with hxa
      · rw [WeylHeisenberg.rootOfUnity_star, Finset.sum_eq_single (y - a)]
        · split_ifs with hya
          · rw [mul_assoc, mul_comm (O _ _), ← mul_assoc,
              ← WeylHeisenberg.rootOfUnity_add, mul_comm _ (O _ _)]
            congr 2
            rw [← sub_eq_add_neg, ← quditSymplecticTrace_sub_right]
            congr 1; abel
          · exact (hya (by abel)).elim
        · intro u _ hu
          have hne : y ≠ u + a := fun hc ↦ hu (by subst hc; abel)
          simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · exact (hxa (by abel)).elim
    · intro v _ hv
      have hne : x ≠ v + a := fun hc ↦ hv (by subst hc; abel)
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hentry, ← Finset.mul_sum, sum_rootOfUnity_quditSymplecticTrace]
  by_cases hyx : y = x
  · subst hyx
    simp only [sub_self, ↓reduceIte, ← Finset.sum_mul, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_one]
    have htr : ∑ a : J → F, O (eJ (y - a)) (eJ (y - a)) = O.trace := by
      simpa [Matrix.trace] using
        Fintype.sum_equiv ((Equiv.subLeft y).trans eJ)
          (fun a ↦ O (eJ (y - a)) (eJ (y - a))) (fun σ ↦ O σ σ) (fun _ ↦ rfl)
    rw [htr, mul_comm]
  · simp [sub_eq_zero.not.mpr hyx, eJ.injective.ne hyx]

/-- Normalized empirical first-moment twirl over `quditPauliSet α β J`, reproducing the exact
depolarizing channel `O ↦ (O.trace / |F|^|J|) • 1`. -/
theorem inv_card_smul_sum_quditPauliSet_conj {J : Type*} [Fintype J] [DecidableEq J]
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    (O : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) :
    ((quditPauliSet α β J).card : ℂ)⁻¹ • ∑ E ∈ quditPauliSet α β J, E * O * Eᴴ =
      (O.trace / ((Fintype.card F ^ Fintype.card J : ℕ) : ℂ)) • 1 := by
  rw [sum_quditPauliSet_conj hαβ, card_quditPauliSet hαβ, two_mul, pow_add, smul_smul, smul_smul]
  congr 1
  have hq : ((Fintype.card F ^ Fintype.card J : ℕ) : ℂ) ≠ 0 := card_field_pow_ne_zero (F := F) J
  push_cast; field_simp [hq]

/-- First-order empirical twirl `Matrix.empiricalTwirl (quditPauliSet α β J)` of `O`, reproducing
the exact depolarizing channel `O ↦ (O.trace / |F|^|J|) • 1`. -/
theorem empiricalTwirl_quditPauliSet {J : Type*} [Fintype J] [DecidableEq J]
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    (O : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) :
    empiricalTwirl (quditPauliSet α β J) O =
      (O.trace / ((Fintype.card F ^ Fintype.card J : ℕ) : ℂ)) • 1 := by
  rw [empiricalTwirl_def, inv_card_smul_sum_quditPauliSet_conj hαβ]

end QuditPauliDesignTwirl

section QuditPauliUnitaryOneDesign
variable {p : ℕ} [Fact p.Prime] {F I : Type*} [Field F] [Finite F] [Algebra (ZMod p) F]
  [Fintype I] [DecidableEq I] {α β : Module.Basis I (ZMod p) F}

/-- For any trace-dual `ZMod p`-basis pair `(α, β)` of a finite field `F` and any finite site set
`J`, the phase-free `J`-qudit Pauli ensemble `quditPauliSet α β J` is a unitary `1`-design on
`J → I → ZMod p`. -/
theorem isUnitaryOneDesign_quditPauliSet (hαβ : FiniteField.IsTraceDualBasis p α β)
    (J : Type*) [Fintype J] [DecidableEq J] :
    IsUnitaryOneDesign (quditPauliSet α β J) := by
  have : Nonempty (J → I → ZMod p) := ⟨0⟩
  refine isUnitaryOneDesign_iff_depolarizing.mpr
    ⟨fun _ hE ↦ mem_unitaryGroup_of_mem_quditPauliSet hE, fun O ↦ ?_⟩
  let _ := Fintype.ofFinite F
  rw [empiricalTwirl_quditPauliSet hαβ O, card_quditIndex_eq α J]

/-- For any trace-dual `ZMod p`-basis pair `(α, β)` of a finite field `F` and any finite site set
`J`, `quditPauliSet α β J` is a `k = 1` tensor unitary design (`Matrix.IsUnitaryDesign 1`). -/
theorem isUnitaryDesign_one_quditPauliSet (hαβ : FiniteField.IsTraceDualBasis p α β)
    (J : Type*) [Fintype J] [DecidableEq J] :
    IsUnitaryDesign 1 (quditPauliSet α β J) :=
  isUnitaryDesign_one_iff.mpr (isUnitaryOneDesign_quditPauliSet hαβ J)

/-- The phase-free `J`-qudit Pauli set `quditPauliSet α β J` has cardinality
`Fintype.card (J → I → ZMod p) ^ 2`, attaining the Roy–Scott minimum size for a unitary
`1`-design. -/
theorem card_quditPauliSet_eq_card_sq (hαβ : FiniteField.IsTraceDualBasis p α β)
    (J : Type*) [Fintype J] [DecidableEq J] :
    (quditPauliSet α β J).card = Fintype.card (J → I → ZMod p) ^ 2 := by
  let _ := Fintype.ofFinite F
  rw [card_quditPauliSet hαβ J, card_quditIndex_eq α J, ← pow_mul, mul_comm]

end QuditPauliUnitaryOneDesign

end Matrix
