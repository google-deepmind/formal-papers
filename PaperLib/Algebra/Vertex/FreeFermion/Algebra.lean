module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation

/-!
# Charged Free-Fermion Clifford Algebra, Symmetries, and Normal Ordering

Constructs the charged free-fermion algebra `FreeFermion.FreeFermionAlgebra R` over any
commutative ring `R` as the Clifford algebra of the standard hyperbolic quadratic form on
`(ℤ →₀ R) × (ℤ →₀ R)`, together with its canonical anticommutation relations (CAR), universal
property, Hermitian anti-involution (`dagger`), mode-shift and charge-conjugation automorphisms,
and normal-ordering map from `FreeAlgebra R (ℤ ⊕ ℤ)`.

## Main declarations

- `FreeFermion.hyperbolicBilin`, `FreeFermion.hyperbolicForm`, `FreeFermion.FreeFermionAlgebra`,
  `FreeFermion.psi`, `FreeFermion.psiStar`.
- `FreeFermion.psi_mul_self`, `FreeFermion.psiStar_mul_self`, `FreeFermion.psi_mul_psi_add`,
  `FreeFermion.psiStar_mul_psiStar_add`, `FreeFermion.psi_mul_psiStar_add`,
  `FreeFermion.psiStar_mul_psi_add`, `FreeFermion.psi_mul_psi_eq_neg`,
  `FreeFermion.psiStar_mul_psiStar_eq_neg`, `FreeFermion.psi_mul_psiStar_of_ne`,
  `FreeFermion.psiStar_mul_psi_of_ne`.
- `FreeFermion.liftCAR`, `FreeFermion.liftCAR_psi`, `FreeFermion.liftCAR_psiStar`,
  `FreeFermion.hom_ext_CAR`, `FreeFermion.induction_CAR`.
- `FreeFermion.dagger`, `FreeFermion.dagger_one`, `FreeFermion.dagger_algebraMap`,
  `FreeFermion.dagger_mul`, `FreeFermion.dagger_dagger`, `FreeFermion.dagger_psi`,
  `FreeFermion.dagger_psiStar`, `FreeFermion.dagger_list_prod`.
- `FreeFermion.shiftEquiv`, `FreeFermion.shiftEquiv_psi`, `FreeFermion.shiftEquiv_psiStar`,
  `FreeFermion.shiftEquiv_symm`, `FreeFermion.shiftEquiv_zero`, `FreeFermion.shiftEquiv_trans`.
- `FreeFermion.conjEquiv`, `FreeFermion.conjEquiv_psi`, `FreeFermion.conjEquiv_psiStar`,
  `FreeFermion.conjEquiv_symm`, `FreeFermion.conjEquiv_conjEquiv`.
- `FreeFermion.isAnnihilation`, `FreeFermion.normalOrderInvCount`,
  `FreeFermion.normalOrderWord`, `FreeFermion.normalOrder`, `FreeFermion.normalOrder_ι_prod`,
  `FreeFermion.normalOrder_one`, `FreeFermion.normalOrder_ι`,
  `FreeFermion.normalOrder_psi_one_psiStar_one`, `FreeFermion.normalOrder_psiStar_one_psi_one`,
  `FreeFermion.normalMode`, `FreeFermion.normalMode_eq`, `FreeFermion.normalMode_eq_sub_delta`,
  `FreeFermion.dagger_normalMode`.

## References

* Shinsuke Iwao, *On flagged $K$-theoretic symmetric polynomials*, arXiv:2306.00304 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace FreeFermion

section BilinearAndQuadratic

/-- The canonical hyperbolic bilinear form on `(ℤ →₀ R) × (ℤ →₀ R)` pairing the first
coordinate against the second: `(p, q) ↦ ∑ n, p.1 n * q.2 n`. -/
def hyperbolicBilin (R : Type*) [CommRing R] :
    LinearMap.BilinForm R ((ℤ →₀ R) × (ℤ →₀ R)) :=
  LinearMap.mk₂ R (fun p q ↦ p.1.sum fun n a ↦ a * q.2 n)
    (fun p₁ p₂ q ↦
      Finsupp.sum_add_index' (fun n ↦ zero_mul (q.2 n)) fun n _ _ ↦ add_mul _ _ (q.2 n))
    (fun c p q ↦ by
      change ((c • p.1).sum fun n a ↦ a * q.2 n) = c * p.1.sum fun n a ↦ a * q.2 n
      rw [Finsupp.sum_smul_index' (fun n ↦ zero_mul (q.2 n)), Finsupp.mul_sum]
      exact Finsupp.sum_congr fun n _ ↦ mul_assoc c (p.1 n) (q.2 n))
    (fun p q₁ q₂ ↦ by
      simp only [Prod.snd_add, FunLike.coe_add, Pi.add_apply, mul_add, Finsupp.sum_add])
    (fun c p q ↦ by
      simp only [Prod.smul_snd, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        mul_left_comm, Finsupp.mul_sum])

/-- Definitional evaluation of `hyperbolicBilin`. -/
@[simp]
theorem hyperbolicBilin_apply {R : Type*} [CommRing R]
    (p q : (ℤ →₀ R) × (ℤ →₀ R)) :
    hyperbolicBilin R p q = p.1.sum fun n a ↦ a * q.2 n :=
  rfl

/-- Evaluation of `hyperbolicBilin` when the first argument lies in the second summand. -/
theorem hyperbolicBilin_zero_fst {R : Type*} [CommRing R]
    (p₂ : ℤ →₀ R) (q : (ℤ →₀ R) × (ℤ →₀ R)) :
    hyperbolicBilin R (0, p₂) q = 0 := by
  simp

/-- Evaluation of `hyperbolicBilin` when the second argument lies in the first summand. -/
theorem hyperbolicBilin_zero_snd {R : Type*} [CommRing R]
    (p : (ℤ →₀ R) × (ℤ →₀ R)) (q₁ : ℤ →₀ R) :
    hyperbolicBilin R p (q₁, 0) = 0 := by
  simp

/-- Evaluation of `hyperbolicBilin` on basis vectors `(single m 1, 0)` and `(0, single n 1)`. -/
theorem hyperbolicBilin_single_inl_inr {R : Type*} [CommRing R] (m n : ℤ) :
    hyperbolicBilin R (Finsupp.single m (1 : R), 0) (0, Finsupp.single n 1) =
      if m = n then 1 else 0 := by
  classical
  simp [Finsupp.single_apply, eq_comm]

/-- The standard split-signature hyperbolic quadratic form `(ℤ →₀ R) × (ℤ →₀ R) → R`
associated with `hyperbolicBilin R`. -/
def hyperbolicForm (R : Type*) [CommRing R] :
    QuadraticForm R ((ℤ →₀ R) × (ℤ →₀ R)) :=
  (hyperbolicBilin R).toQuadraticMap

/-- Definitional equality for `hyperbolicForm`. -/
theorem hyperbolicForm_def (R : Type*) [CommRing R] :
    hyperbolicForm R = (hyperbolicBilin R).toQuadraticMap :=
  rfl

/-- Pointwise evaluation of `hyperbolicForm`. -/
@[simp]
theorem hyperbolicForm_apply {R : Type*} [CommRing R] (p : (ℤ →₀ R) × (ℤ →₀ R)) :
    hyperbolicForm R p = p.1.sum fun n a ↦ a * p.2 n :=
  rfl

/-- `hyperbolicForm` vanishes on `(single m 1, 0)`. -/
theorem hyperbolicForm_single_inl {R : Type*} [CommRing R] (m : ℤ) :
    hyperbolicForm R (Finsupp.single m (1 : R), 0) = 0 := by
  simp

/-- `hyperbolicForm` vanishes on `(0, single n 1)`. -/
theorem hyperbolicForm_single_inr {R : Type*} [CommRing R] (n : ℤ) :
    hyperbolicForm R (0, Finsupp.single n (1 : R)) = 0 := by
  simp

private theorem polar_hyperbolicForm (R : Type*) [CommRing R]
    (p q : (ℤ →₀ R) × (ℤ →₀ R)) :
    QuadraticMap.polar (hyperbolicForm R) p q =
      hyperbolicBilin R p q + hyperbolicBilin R q p :=
  LinearMap.BilinMap.polar_toQuadraticMap p q

end BilinearAndQuadratic

section GeneratorsAndCAR

/-- The charged free-fermion algebra over `R`, defined as the Clifford algebra of
`hyperbolicForm R`. -/
abbrev FreeFermionAlgebra (R : Type*) [CommRing R] :=
  CliffordAlgebra (hyperbolicForm R)

/-- The charged free-fermion generator `ψ_m` corresponding to `(single m 1, 0)`. -/
def psi {R : Type*} [CommRing R] (m : ℤ) : FreeFermionAlgebra R :=
  CliffordAlgebra.ι (hyperbolicForm R) (Finsupp.single m 1, 0)

/-- Definitional equality for `FreeFermion.psi`. -/
theorem psi_def {R : Type*} [CommRing R] (m : ℤ) :
    psi (R := R) m = CliffordAlgebra.ι (hyperbolicForm R) (Finsupp.single m 1, 0) :=
  rfl

/-- The conjugate charged free-fermion generator `ψ*_n` corresponding to `(0, single n 1)`. -/
def psiStar {R : Type*} [CommRing R] (n : ℤ) : FreeFermionAlgebra R :=
  CliffordAlgebra.ι (hyperbolicForm R) (0, Finsupp.single n 1)

/-- Definitional equality for `FreeFermion.psiStar`. -/
theorem psiStar_def {R : Type*} [CommRing R] (n : ℤ) :
    psiStar (R := R) n = CliffordAlgebra.ι (hyperbolicForm R) (0, Finsupp.single n 1) :=
  rfl

section CAR

variable {R : Type*} [CommRing R]

/-- Every generator `ψ_m` squares to zero. -/
@[simp]
theorem psi_mul_self (m : ℤ) : psi (R := R) m * psi m = 0 := by
  rw [psi_def, CliffordAlgebra.ι_sq_scalar, hyperbolicForm_single_inl, map_zero]

/-- Every conjugate generator `ψ*_n` squares to zero. -/
@[simp]
theorem psiStar_mul_self (n : ℤ) : psiStar (R := R) n * psiStar n = 0 := by
  rw [psiStar_def, CliffordAlgebra.ι_sq_scalar, hyperbolicForm_single_inr, map_zero]

/-- Anticommutation relation between two `ψ` generators. -/
theorem psi_mul_psi_add (m n : ℤ) : psi (R := R) m * psi n + psi n * psi m = 0 := by
  rw [psi_def, psi_def, CliffordAlgebra.ι_mul_ι_add_swap, polar_hyperbolicForm]
  simp

/-- Anticommutation relation between two `ψ*` generators. -/
theorem psiStar_mul_psiStar_add (m n : ℤ) :
    psiStar (R := R) m * psiStar n + psiStar n * psiStar m = 0 := by
  rw [psiStar_def, psiStar_def, CliffordAlgebra.ι_mul_ι_add_swap, polar_hyperbolicForm]
  simp

/-- Canonical anticommutation relation `{ψ_m, ψ*_n} = δ_{m,n}`. -/
theorem psi_mul_psiStar_add (m n : ℤ) :
    psi (R := R) m * psiStar n + psiStar n * psi m = if m = n then 1 else 0 := by
  rw [psi_def, psiStar_def, CliffordAlgebra.ι_mul_ι_add_swap, polar_hyperbolicForm,
    hyperbolicBilin_zero_fst, add_zero, hyperbolicBilin_single_inl_inr]
  split_ifs <;> simp

/-- Canonical anticommutation relation `{ψ*_m, ψ_n} = δ_{m,n}`. -/
theorem psiStar_mul_psi_add (m n : ℤ) :
    psiStar (R := R) m * psi n + psi n * psiStar m = if m = n then 1 else 0 := by
  rw [add_comm, psi_mul_psiStar_add]
  simp [eq_comm]

/-- Antisymmetry of `ψ_m * ψ_n`. -/
theorem psi_mul_psi_eq_neg (m n : ℤ) :
    psi (R := R) m * psi n = -(psi n * psi m) :=
  eq_neg_of_add_eq_zero_left (psi_mul_psi_add m n)

/-- Antisymmetry of `ψ*_m * ψ*_n`. -/
theorem psiStar_mul_psiStar_eq_neg (m n : ℤ) :
    psiStar (R := R) m * psiStar n = -(psiStar n * psiStar m) :=
  eq_neg_of_add_eq_zero_left (psiStar_mul_psiStar_add m n)

/-- Antisymmetry of `ψ_m * ψ*_n` when `m ≠ n`. -/
theorem psi_mul_psiStar_of_ne {m n : ℤ} (h : m ≠ n) :
    psi (R := R) m * psiStar n = -(psiStar n * psi m) := by
  apply eq_neg_of_add_eq_zero_left
  simp [psi_mul_psiStar_add, h]

/-- Antisymmetry of `ψ*_m * ψ_n` when `m ≠ n`. -/
theorem psiStar_mul_psi_of_ne {m n : ℤ} (h : m ≠ n) :
    psiStar (R := R) m * psi n = -(psi n * psiStar m) := by
  apply eq_neg_of_add_eq_zero_left
  simp [psiStar_mul_psi_add, h]

end CAR

end GeneratorsAndCAR

section UniversalProperty

private theorem sum_square_zero_of_car {R A : Type*} [CommRing R] [Semiring A] [Algebra R A]
    (f : ℤ → A) (hf_sq : ∀ m, f m * f m = 0) (hf_anti : ∀ m n, f m * f n + f n * f m = 0)
    (u : ℤ →₀ R) :
    (u.sum fun m a ↦ a • f m) * (u.sum fun m a ↦ a • f m) = 0 := by
  classical
  have hgen : ∀ s : Finset ℤ,
      (∑ m ∈ s, u m • f m) * (∑ m ∈ s, u m • f m) = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, add_mul, mul_add, mul_add]
      have hdiag : (u a • f a) * (u a • f a) = 0 := by
        rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, hf_sq a, smul_zero]
      have hcross : (u a • f a) * (∑ m ∈ s, u m • f m) +
          (∑ m ∈ s, u m • f m) * (u a • f a) = 0 := by
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
          Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
          mul_comm (u m) (u a), ← smul_add, hf_anti a m, smul_zero]
      calc
        (u a • f a) * (u a • f a) + (u a • f a) * (∑ m ∈ s, u m • f m) +
            ((∑ m ∈ s, u m • f m) * (u a • f a) +
              (∑ m ∈ s, u m • f m) * (∑ m ∈ s, u m • f m))
          = (u a • f a) * (u a • f a) +
              ((u a • f a) * (∑ m ∈ s, u m • f m) +
                (∑ m ∈ s, u m • f m) * (u a • f a)) +
              (∑ m ∈ s, u m • f m) * (∑ m ∈ s, u m • f m) := by abel
        _ = 0 := by rw [hdiag, hcross, ih, add_zero, add_zero]
  simpa [Finsupp.sum] using hgen u.support

private theorem sum_cross_eq_hyperbolic {R A : Type*} [CommRing R] [Semiring A] [Algebra R A]
    (f g : ℤ → A) (hfg : ∀ m n, f m * g n + g n * f m = if m = n then 1 else 0)
    (u v : ℤ →₀ R) :
    (u.sum fun m a ↦ a • f m) * (v.sum fun n b ↦ b • g n) +
      (v.sum fun n b ↦ b • g n) * (u.sum fun m a ↦ a • f m) =
      algebraMap R A (u.sum fun n a ↦ a * v n) := by
  classical
  simp only [Finsupp.sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := v.support)]
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ m ∈ u.support,
      (∑ n ∈ v.support, (u m • f m) * (v n • g n)) +
        (∑ n ∈ v.support, (v n • g n) * (u m • f m)) =
        algebraMap R A (u m * v m) := by
    intro m _
    rw [← Finset.sum_add_distrib]
    have hinner : ∀ n ∈ v.support,
        (u m • f m) * (v n • g n) + (v n • g n) * (u m • f m) =
          if m = n then algebraMap R A (u m * v n) else 0 := by
      intro n _
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
        Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
        mul_comm (v n) (u m), ← smul_add, hfg m n]
      split_ifs with hmn
      · simp [Algebra.smul_def]
      · simp
    calc
      ∑ n ∈ v.support, ((u m • f m) * (v n • g n) + (v n • g n) * (u m • f m))
        = ∑ n ∈ v.support, if m = n then algebraMap R A (u m * v n) else 0 :=
            Finset.sum_congr rfl hinner
      _ = if m ∈ v.support then algebraMap R A (u m * v m) else 0 := by
            simp [Finset.sum_ite_eq]
      _ = algebraMap R A (u m * v m) := by
            split_ifs with hm
            · rfl
            · rw [Finsupp.notMem_support_iff.mp hm, mul_zero, map_zero]
  rw [Finset.sum_congr rfl hterm, map_sum]

/-- Universal property of `FreeFermionAlgebra R`: any pair of families `f, g : ℤ → A` into an
`R`-algebra `A` satisfying the canonical anticommutation relations lifts uniquely to an `R`-algebra
homomorphism `FreeFermionAlgebra R →ₐ[R] A`. -/
def liftCAR {R A : Type*} [CommRing R] [Semiring A] [Algebra R A]
    (f g : ℤ → A)
    (hf_sq : ∀ m, f m * f m = 0)
    (hg_sq : ∀ n, g n * g n = 0)
    (hff : ∀ m n, f m * f n + f n * f m = 0)
    (hgg : ∀ m n, g m * g n + g n * g m = 0)
    (hfg : ∀ m n, f m * g n + g n * f m = if m = n then 1 else 0) :
    FreeFermionAlgebra R →ₐ[R] A :=
  CliffordAlgebra.lift (hyperbolicForm R)
    ⟨(Finsupp.linearCombination R f).coprod (Finsupp.linearCombination R g), fun p ↦ by
      rcases p with ⟨u, v⟩
      change (u.sum (fun m a ↦ a • f m) + v.sum (fun n b ↦ b • g n)) *
          (u.sum (fun m a ↦ a • f m) + v.sum (fun n b ↦ b • g n)) =
        algebraMap R A (u.sum fun n a ↦ a * v n)
      have h1 := sum_square_zero_of_car f hf_sq hff u
      have h2 := sum_square_zero_of_car g hg_sq hgg v
      have h3 := sum_cross_eq_hyperbolic f g hfg u v
      calc
        (u.sum (fun m a ↦ a • f m) + v.sum (fun n b ↦ b • g n)) *
            (u.sum (fun m a ↦ a • f m) + v.sum (fun n b ↦ b • g n))
          = (u.sum (fun m a ↦ a • f m) * u.sum (fun m a ↦ a • f m) +
              v.sum (fun n b ↦ b • g n) * v.sum (fun n b ↦ b • g n)) +
            (u.sum (fun m a ↦ a • f m) * v.sum (fun n b ↦ b • g n) +
              v.sum (fun n b ↦ b • g n) * u.sum (fun m a ↦ a • f m)) := by
            rw [add_mul, mul_add, mul_add]; abel
        _ = algebraMap R A (u.sum fun n a ↦ a * v n) := by
            rw [h1, h2, h3, zero_add, zero_add]⟩

/-- Evaluating `liftCAR` on `ψ_m` yields `f m`. -/
@[simp]
theorem liftCAR_psi {R A : Type*} [CommRing R] [Semiring A] [Algebra R A]
    (f g : ℤ → A)
    (hf_sq : ∀ m, f m * f m = 0)
    (hg_sq : ∀ n, g n * g n = 0)
    (hff : ∀ m n, f m * f n + f n * f m = 0)
    (hgg : ∀ m n, g m * g n + g n * g m = 0)
    (hfg : ∀ m n, f m * g n + g n * f m = if m = n then 1 else 0)
    (m : ℤ) :
    liftCAR (R := R) f g hf_sq hg_sq hff hgg hfg (psi m) = f m := by
  rw [liftCAR, psi_def, CliffordAlgebra.lift_ι_apply, LinearMap.coprod_apply]
  simp

/-- Evaluating `liftCAR` on `ψ*_n` yields `g n`. -/
@[simp]
theorem liftCAR_psiStar {R A : Type*} [CommRing R] [Semiring A] [Algebra R A]
    (f g : ℤ → A)
    (hf_sq : ∀ m, f m * f m = 0)
    (hg_sq : ∀ n, g n * g n = 0)
    (hff : ∀ m n, f m * f n + f n * f m = 0)
    (hgg : ∀ m n, g m * g n + g n * g m = 0)
    (hfg : ∀ m n, f m * g n + g n * f m = if m = n then 1 else 0)
    (n : ℤ) :
    liftCAR (R := R) f g hf_sq hg_sq hff hgg hfg (psiStar n) = g n := by
  rw [liftCAR, psiStar_def, CliffordAlgebra.lift_ι_apply, LinearMap.coprod_apply]
  simp

/-- Two `R`-algebra homomorphisms out of `FreeFermionAlgebra R` agree if they agree on all
generators `ψ_m` and `ψ*_n`. -/
@[ext high]
theorem hom_ext_CAR {R A : Type*} [CommRing R] [Semiring A] [Algebra R A]
    {φ₁ φ₂ : FreeFermionAlgebra R →ₐ[R] A}
    (h_psi : ∀ m, φ₁ (psi m) = φ₂ (psi m))
    (h_psiStar : ∀ n, φ₁ (psiStar n) = φ₂ (psiStar n)) :
    φ₁ = φ₂ := by
  apply CliffordAlgebra.hom_ext
  apply LinearMap.ext
  rintro ⟨u, v⟩
  have h1 :
      (φ₁.toLinearMap.comp (CliffordAlgebra.ι (hyperbolicForm R))).comp
          (LinearMap.inl R (ℤ →₀ R) (ℤ →₀ R)) =
        (φ₂.toLinearMap.comp (CliffordAlgebra.ι (hyperbolicForm R))).comp
          (LinearMap.inl R (ℤ →₀ R) (ℤ →₀ R)) :=
    Finsupp.lhom_ext' fun m ↦ LinearMap.ext_ring (h_psi m)
  have h2 :
      (φ₁.toLinearMap.comp (CliffordAlgebra.ι (hyperbolicForm R))).comp
          (LinearMap.inr R (ℤ →₀ R) (ℤ →₀ R)) =
        (φ₂.toLinearMap.comp (CliffordAlgebra.ι (hyperbolicForm R))).comp
          (LinearMap.inr R (ℤ →₀ R) (ℤ →₀ R)) :=
    Finsupp.lhom_ext' fun n ↦ LinearMap.ext_ring (h_psiStar n)
  rw [show (u, v) = (u, (0 : ℤ →₀ R)) + ((0 : ℤ →₀ R), v) from
    Prod.ext (add_zero u).symm (zero_add v).symm]
  rw [LinearMap.map_add, LinearMap.map_add]
  congr 1
  · exact LinearMap.congr_fun h1 u
  · exact LinearMap.congr_fun h2 v

/-- Induction principle for `FreeFermionAlgebra R` in terms of scalars, generators `ψ_m` and
`ψ*_n`, multiplication, and addition. -/
@[elab_as_elim]
theorem induction_CAR {R : Type*} [CommRing R] {C : FreeFermionAlgebra R → Prop}
    (algebraMap : ∀ r, C (algebraMap R (FreeFermionAlgebra R) r))
    (psi : ∀ m, C (psi m))
    (psiStar : ∀ n, C (psiStar n))
    (mul : ∀ a b, C a → C b → C (a * b))
    (add : ∀ a b, C a → C b → C (a + b))
    (a : FreeFermionAlgebra R) : C a := by
  let s : Subalgebra R (FreeFermionAlgebra R) :=
    { carrier := {x | C x}
      mul_mem' := @mul
      add_mem' := @add
      algebraMap_mem' := algebraMap }
  let liftToS : FreeFermionAlgebra R →ₐ[R] s :=
    liftCAR (fun m ↦ ⟨FreeFermion.psi m, psi m⟩) (fun n ↦ ⟨FreeFermion.psiStar n, psiStar n⟩)
      (fun m ↦ Subtype.ext (psi_mul_self m))
      (fun n ↦ Subtype.ext (psiStar_mul_self n))
      (fun m n ↦ Subtype.ext (psi_mul_psi_add m n))
      (fun m n ↦ Subtype.ext (psiStar_mul_psiStar_add m n))
      (fun m n ↦ Subtype.ext <| by
        simp only [Subalgebra.coe_add, Subalgebra.coe_mul, psi_mul_psiStar_add]
        split_ifs <;> simp)
  have h_id : s.val.comp liftToS = AlgHom.id R (FreeFermionAlgebra R) := by
    apply hom_ext_CAR <;> intro k <;> simp [liftToS]
  rw [← AlgHom.id_apply (R := R) a, ← h_id]
  exact (liftToS a).prop

end UniversalProperty

section Symmetries

section Dagger

/-- The Hermitian conjugation algebra homomorphism into `(FreeFermionAlgebra R)ᵐᵒᵖ`, sending
`ψ_m ↦ op (ψ*_m)` and `ψ*_n ↦ op (ψ_n)`. -/
def daggerOp {R : Type*} [CommRing R] :
    FreeFermionAlgebra R →ₐ[R] (FreeFermionAlgebra R)ᵐᵒᵖ :=
  liftCAR
    (fun m ↦ MulOpposite.op (psiStar m))
    (fun n ↦ MulOpposite.op (psi n))
    (fun m ↦ MulOpposite.unop_injective (psiStar_mul_self m))
    (fun n ↦ MulOpposite.unop_injective (psi_mul_self n))
    (fun m n ↦ MulOpposite.unop_injective (psiStar_mul_psiStar_add n m))
    (fun m n ↦ MulOpposite.unop_injective (psi_mul_psi_add n m))
    (fun m n ↦ MulOpposite.unop_injective <| by
      rw [MulOpposite.unop_add, MulOpposite.unop_mul, MulOpposite.unop_mul,
        MulOpposite.unop_op, MulOpposite.unop_op, psi_mul_psiStar_add]
      by_cases h : m = n <;> simp [h, eq_comm])

@[simp]
theorem daggerOp_psi {R : Type*} [CommRing R] (m : ℤ) :
    daggerOp (R := R) (psi m) = MulOpposite.op (psiStar m) := by
  simp [daggerOp]

@[simp]
theorem daggerOp_psiStar {R : Type*} [CommRing R] (n : ℤ) :
    daggerOp (R := R) (psiStar n) = MulOpposite.op (psi n) := by
  simp [daggerOp]

/-- Composing `daggerOp` with `AlgHom.opComm daggerOp` gives the identity on
`FreeFermionAlgebra R`. -/
theorem daggerOp_comp_opComm {R : Type*} [CommRing R] :
    (AlgHom.opComm (daggerOp (R := R))).comp (daggerOp (R := R)) =
      AlgHom.id R (FreeFermionAlgebra R) := by
  apply hom_ext_CAR <;> intro k <;> simp

/-- The Hermitian conjugation `R`-linear anti-involution on `FreeFermionAlgebra R`, swapping
`ψ_m` and `ψ*_m` and reversing multiplication order. -/
def dagger {R : Type*} [CommRing R] :
    FreeFermionAlgebra R ≃ₗ[R] FreeFermionAlgebra R where
  toFun x := (daggerOp (R := R) x).unop
  invFun x := (daggerOp (R := R) x).unop
  map_add' x y := by simp
  map_smul' r x := by simp
  left_inv x := AlgHom.congr_fun (daggerOp_comp_opComm (R := R)) x
  right_inv x := AlgHom.congr_fun (daggerOp_comp_opComm (R := R)) x

/-- Definitional equality for `FreeFermion.dagger`. -/
theorem dagger_apply_eq_unop {R : Type*} [CommRing R] (a : FreeFermionAlgebra R) :
    dagger a = (daggerOp a).unop :=
  rfl

/-- `dagger` fixes `1`. -/
@[simp]
theorem dagger_one {R : Type*} [CommRing R] :
    dagger (1 : FreeFermionAlgebra R) = 1 := by
  rw [dagger_apply_eq_unop, map_one, MulOpposite.unop_one]

/-- `dagger` fixes scalar elements `algebraMap R _ r`. -/
@[simp]
theorem dagger_algebraMap {R : Type*} [CommRing R] (r : R) :
    dagger (algebraMap R (FreeFermionAlgebra R) r) = algebraMap R _ r := by
  rw [dagger_apply_eq_unop, AlgHom.commutes, MulOpposite.algebraMap_apply, MulOpposite.unop_op]

/-- `dagger` reverses multiplication order. -/
@[simp]
theorem dagger_mul {R : Type*} [CommRing R] (a b : FreeFermionAlgebra R) :
    dagger (a * b) = dagger b * dagger a := by
  rw [dagger_apply_eq_unop, map_mul, MulOpposite.unop_mul,
    dagger_apply_eq_unop, dagger_apply_eq_unop]

/-- `dagger` is an involution. -/
@[simp]
theorem dagger_dagger {R : Type*} [CommRing R] (a : FreeFermionAlgebra R) :
    dagger (dagger a) = a := by
  rw [dagger_apply_eq_unop, dagger_apply_eq_unop]
  exact AlgHom.congr_fun (daggerOp_comp_opComm (R := R)) a

/-- `dagger` maps `ψ_m` to `ψ*_m`. -/
@[simp]
theorem dagger_psi {R : Type*} [CommRing R] (m : ℤ) :
    dagger (psi (R := R) m) = psiStar m := by
  simp [dagger_apply_eq_unop]

/-- `dagger` maps `ψ*_n` to `ψ_n`. -/
@[simp]
theorem dagger_psiStar {R : Type*} [CommRing R] (n : ℤ) :
    dagger (psiStar (R := R) n) = psi n := by
  simp [dagger_apply_eq_unop]

/-- `dagger` reverses the order of a list product. -/
@[simp]
theorem dagger_list_prod {R : Type*} [CommRing R] (l : List (FreeFermionAlgebra R)) :
    dagger l.prod = (l.map dagger).reverse.prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

end Dagger

section ShiftEquiv

/-- The index-shift `R`-algebra endomorphism of `FreeFermionAlgebra R` sending
`ψ_k ↦ ψ_{k + r}` and `ψ*_k ↦ ψ*_{k + r}`. -/
def shiftHom {R : Type*} [CommRing R] (r : ℤ) :
    FreeFermionAlgebra R →ₐ[R] FreeFermionAlgebra R :=
  liftCAR
    (fun k ↦ psi (k + r))
    (fun k ↦ psiStar (k + r))
    (fun m ↦ psi_mul_self (m + r))
    (fun n ↦ psiStar_mul_self (n + r))
    (fun m n ↦ psi_mul_psi_add (m + r) (n + r))
    (fun m n ↦ psiStar_mul_psiStar_add (m + r) (n + r))
    (fun m n ↦ by
      rw [psi_mul_psiStar_add]
      simp)

@[simp]
theorem shiftHom_psi {R : Type*} [CommRing R] (r k : ℤ) :
    shiftHom (R := R) r (psi k) = psi (k + r) := by
  simp [shiftHom]

@[simp]
theorem shiftHom_psiStar {R : Type*} [CommRing R] (r k : ℤ) :
    shiftHom (R := R) r (psiStar k) = psiStar (k + r) := by
  simp [shiftHom]

/-- The index-shift `R`-algebra automorphism of `FreeFermionAlgebra R` sending
`ψ_k ↦ ψ_{k + r}` and `ψ*_k ↦ ψ*_{k + r}`. -/
def shiftEquiv {R : Type*} [CommRing R] (r : ℤ) :
    FreeFermionAlgebra R ≃ₐ[R] FreeFermionAlgebra R :=
  AlgEquiv.ofAlgHom (shiftHom r) (shiftHom (-r))
    (hom_ext_CAR
      (fun m ↦ by simp [add_assoc])
      (fun n ↦ by simp [add_assoc]))
    (hom_ext_CAR
      (fun m ↦ by simp [add_assoc])
      (fun n ↦ by simp [add_assoc]))

/-- `shiftEquiv r` sends `ψ_k` to `ψ_{k + r}`. -/
@[simp]
theorem shiftEquiv_psi {R : Type*} [CommRing R] (r k : ℤ) :
    shiftEquiv (R := R) r (psi k) = psi (k + r) := by
  simp [shiftEquiv]

/-- `shiftEquiv r` sends `ψ*_k` to `ψ*_{k + r}`. -/
@[simp]
theorem shiftEquiv_psiStar {R : Type*} [CommRing R] (r k : ℤ) :
    shiftEquiv (R := R) r (psiStar k) = psiStar (k + r) := by
  simp [shiftEquiv]

/-- The inverse of `shiftEquiv r` is `shiftEquiv (-r)`. -/
@[simp]
theorem shiftEquiv_symm {R : Type*} [CommRing R] (r : ℤ) :
    (shiftEquiv (R := R) r).symm = shiftEquiv (-r) := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply hom_ext_CAR <;> intro k
  · apply (shiftEquiv (R := R) r).injective
    simp [add_assoc]
  · apply (shiftEquiv (R := R) r).injective
    simp [add_assoc]

/-- Shifting by `0` is the identity automorphism. -/
@[simp]
theorem shiftEquiv_zero {R : Type*} [CommRing R] :
    shiftEquiv (R := R) 0 = AlgEquiv.refl := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply hom_ext_CAR <;> simp

/-- Composing `shiftEquiv r` with `shiftEquiv s` gives `shiftEquiv (r + s)`. -/
@[simp]
theorem shiftEquiv_trans {R : Type*} [CommRing R] (r s : ℤ) :
    (shiftEquiv (R := R) r).trans (shiftEquiv s) = shiftEquiv (r + s) := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply hom_ext_CAR <;> intro k <;> simp [add_assoc]

end ShiftEquiv

section ConjEquiv

/-- The charge-conjugation `R`-algebra endomorphism of `FreeFermionAlgebra R` sending
`ψ_k ↦ ψ*_{-1 - k}` and `ψ*_k ↦ ψ_{-1 - k}`. -/
def conjHom {R : Type*} [CommRing R] :
    FreeFermionAlgebra R →ₐ[R] FreeFermionAlgebra R :=
  liftCAR
    (fun k ↦ psiStar (-1 - k))
    (fun k ↦ psi (-1 - k))
    (fun m ↦ psiStar_mul_self (-1 - m))
    (fun n ↦ psi_mul_self (-1 - n))
    (fun m n ↦ psiStar_mul_psiStar_add (-1 - m) (-1 - n))
    (fun m n ↦ psi_mul_psi_add (-1 - m) (-1 - n))
    (fun m n ↦ by
      rw [psiStar_mul_psi_add]
      have heq : (-1 - m = -1 - n) ↔ (m = n) := by omega
      simp [heq])

@[simp]
theorem conjHom_psi {R : Type*} [CommRing R] (k : ℤ) :
    conjHom (R := R) (psi k) = psiStar (-1 - k) := by
  simp [conjHom]

@[simp]
theorem conjHom_psiStar {R : Type*} [CommRing R] (k : ℤ) :
    conjHom (R := R) (psiStar k) = psi (-1 - k) := by
  simp [conjHom]

/-- The charge-conjugation `R`-algebra automorphism of `FreeFermionAlgebra R` sending
`ψ_k ↦ ψ*_{-1 - k}` and `ψ*_k ↦ ψ_{-1 - k}`. -/
def conjEquiv {R : Type*} [CommRing R] :
    FreeFermionAlgebra R ≃ₐ[R] FreeFermionAlgebra R :=
  AlgEquiv.ofAlgHom conjHom conjHom
    (hom_ext_CAR (fun _ ↦ by simp) (fun _ ↦ by simp))
    (hom_ext_CAR (fun _ ↦ by simp) (fun _ ↦ by simp))

/-- `conjEquiv` sends `ψ_k` to `ψ*_{-1 - k}`. -/
@[simp]
theorem conjEquiv_psi {R : Type*} [CommRing R] (k : ℤ) :
    conjEquiv (R := R) (psi k) = psiStar (-1 - k) := by
  simp [conjEquiv]

/-- `conjEquiv` sends `ψ*_k` to `ψ_{-1 - k}`. -/
@[simp]
theorem conjEquiv_psiStar {R : Type*} [CommRing R] (k : ℤ) :
    conjEquiv (R := R) (psiStar k) = psi (-1 - k) := by
  simp [conjEquiv]

/-- `conjEquiv` is self-inverse. -/
@[simp]
theorem conjEquiv_symm {R : Type*} [CommRing R] :
    (conjEquiv (R := R)).symm = conjEquiv := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply hom_ext_CAR <;> intro k <;> apply (conjEquiv (R := R)).injective <;> simp

/-- Applying `conjEquiv` twice is the identity. -/
@[simp]
theorem conjEquiv_conjEquiv {R : Type*} [CommRing R] (a : FreeFermionAlgebra R) :
    conjEquiv (conjEquiv a) = a := by
  have h := (conjEquiv (R := R)).symm_apply_apply a
  rwa [conjEquiv_symm] at h

end ConjEquiv

end Symmetries

section NormalOrdering

/-- Classifies a generator `g : ℤ ⊕ ℤ` as an annihilation mode (`true`) or creation mode
(`false`): `ψ_m` is annihilation for `m < 0`, while `ψ*_n` is annihilation for `0 ≤ n`. -/
def isAnnihilation (g : ℤ ⊕ ℤ) : Bool :=
  match g with
  | Sum.inl m => decide (m < 0)
  | Sum.inr n => decide (0 ≤ n)

/-- `isAnnihilation` on `Sum.inl m`. -/
@[simp]
theorem isAnnihilation_inl (m : ℤ) : isAnnihilation (Sum.inl m) = decide (m < 0) :=
  rfl

/-- `isAnnihilation` on `Sum.inr n`. -/
@[simp]
theorem isAnnihilation_inr (n : ℤ) : isAnnihilation (Sum.inr n) = decide (0 ≤ n) :=
  rfl

/-- Counts the number of inversion pairs `(i, j)` with `i < j` in a word `w : List (ℤ ⊕ ℤ)`
such that `w[i]` is an annihilation mode and `w[j]` is a creation mode. -/
def normalOrderInvCount : List (ℤ ⊕ ℤ) → ℕ
  | [] => 0
  | g :: ws =>
    (if isAnnihilation g then ws.countP (fun h ↦ !isAnnihilation h) else 0) +
      normalOrderInvCount ws

/-- `normalOrderInvCount` of the empty list is `0`. -/
@[simp]
theorem normalOrderInvCount_nil : normalOrderInvCount [] = 0 :=
  rfl

/-- Recursive step for `normalOrderInvCount`. -/
@[simp]
theorem normalOrderInvCount_cons (g : ℤ ⊕ ℤ) (ws : List (ℤ ⊕ ℤ)) :
    normalOrderInvCount (g :: ws) =
      (if isAnnihilation g then ws.countP (fun h ↦ !isAnnihilation h) else 0) +
        normalOrderInvCount ws :=
  rfl

private theorem card_fin_filter_eq_countP {α : Type*} (p : α → Bool) (l : List α) :
    (Finset.univ.filter fun i : Fin l.length ↦ p l[i] = true).card = l.countP p := by
  induction l with
  | nil => simp
  | cons a ws ih =>
    rw [List.countP_cons]
    let S₁ : Finset (Fin (ws.length + 1)) :=
      Finset.univ.filter fun i : Fin (ws.length + 1) ↦ p (a :: ws)[i] = true
    let S₀ : Finset (Fin (ws.length + 1)) := if p a = true then {0} else ∅
    let S₂ : Finset (Fin (ws.length + 1)) :=
      (Finset.univ.filter fun i : Fin ws.length ↦ p ws[i] = true).map (Fin.succEmb ws.length)
    have huniv : S₁ = S₀ ∪ S₂ := by
      ext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · cases hpa : p a <;> simp [S₁, S₀, S₂, hpa, Fin.succ_ne_zero]
      · cases hpa : p a <;> simp [S₁, S₀, S₂, hpa, Fin.succ_ne_zero, Fin.succ_inj]
    have hdisj : Disjoint S₀ S₂ := by
      cases hpa : p a
      · simp [S₀, hpa]
      · simp [S₀, S₂, hpa, Fin.succ_ne_zero]
    have hcard : S₁.card = (if p a = true then 1 else 0) +
        (Finset.univ.filter fun i : Fin ws.length ↦ p ws[i] = true).card := by
      rw [huniv, Finset.card_union_of_disjoint hdisj, Finset.card_map]
      cases hpa : p a <;> simp [S₀, hpa]
    change S₁.card = _
    rw [hcard, ih]
    cases p a <;> simp [Nat.add_comm]

/-- `normalOrderInvCount w` equals the cardinality of the set of pairs `(i, j)` with
`i < j`, `isAnnihilation w[i] = true`, and `isAnnihilation w[j] = false`. -/
theorem normalOrderInvCount_eq_card (w : List (ℤ ⊕ ℤ)) :
    normalOrderInvCount w =
      (Finset.univ.filter fun p : Fin w.length × Fin w.length ↦
        p.1 < p.2 ∧ isAnnihilation w[p.1] = true ∧ isAnnihilation w[p.2] = false).card := by
  induction w with
  | nil => simp
  | cons g ws ih =>
    let S := Finset.univ.filter fun p : Fin (g :: ws).length × Fin (g :: ws).length ↦
      p.1 < p.2 ∧ isAnnihilation (g :: ws)[p.1] = true ∧
        isAnnihilation (g :: ws)[p.2] = false
    let eA : Fin ws.length ↪ Fin (ws.length + 1) × Fin (ws.length + 1) :=
      ⟨fun j ↦ (0, j.succ), fun _ _ h ↦ Fin.succ_inj.mp (congrArg Prod.snd h)⟩
    let eB : Fin ws.length × Fin ws.length ↪ Fin (ws.length + 1) × Fin (ws.length + 1) :=
      ⟨fun p ↦ (p.1.succ, p.2.succ), fun _ _ h ↦
        Prod.ext (Fin.succ_inj.mp (congrArg Prod.fst h))
          (Fin.succ_inj.mp (congrArg Prod.snd h))⟩
    let A : Finset (Fin (ws.length + 1) × Fin (ws.length + 1)) :=
      if isAnnihilation g = true then
        (Finset.univ.filter fun j : Fin ws.length ↦ (!isAnnihilation ws[j]) = true).map eA
      else ∅
    let B : Finset (Fin (ws.length + 1) × Fin (ws.length + 1)) :=
      (Finset.univ.filter fun p : Fin ws.length × Fin ws.length ↦
        p.1 < p.2 ∧ isAnnihilation ws[p.1] = true ∧ isAnnihilation ws[p.2] = false).map eB
    have hS : S = A ∪ B := by
      ext ⟨i, j⟩
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S]
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp only [Fin.lt_irrefl, false_and, false_iff, not_or]
        constructor
        · cases hg : isAnnihilation g
          · simp [A, hg]
          · simp only [A, hg, ↓reduceIte, Finset.mem_map, not_exists, not_and]
            intro x _ hEq
            exact Fin.succ_ne_zero x (congrArg Prod.snd hEq)
        · simp only [B, Finset.mem_map, not_exists, not_and]
          intro x _ hEq
          exact Fin.succ_ne_zero x.1 (congrArg Prod.fst hEq)
      · have hB0 : (0, j'.succ) ∉ B := by
          simp only [B, Finset.mem_map, not_exists, not_and]
          intro x _ hEq
          exact Fin.succ_ne_zero x.1 (congrArg Prod.fst hEq)
        cases hg : isAnnihilation g
        · simp [A, hg, hB0]
        · simp only [hg, A, ↓reduceIte, Finset.mem_map, Finset.mem_filter,
            Finset.mem_univ, true_and, hB0, or_false]
          constructor
          · rintro ⟨_, _, hj'⟩
            refine ⟨j', ?_, rfl⟩
            simpa using hj'
          · rintro ⟨x, hx, hEq⟩
            have hxj : x = j' := Fin.succ_inj.mp (congrArg Prod.snd hEq)
            subst hxj
            refine ⟨Fin.succ_pos x, ?_, ?_⟩
            · simpa using hg
            · simpa using hx
      · have hA0 : (i'.succ, 0) ∉ A := by
          cases hg : isAnnihilation g
          · simp [A, hg]
          · simp only [A, hg, ↓reduceIte, Finset.mem_map, not_exists, not_and]
            intro x _ hEq
            exact Fin.succ_ne_zero x (congrArg Prod.snd hEq)
        have hB0 : (i'.succ, 0) ∉ B := by
          simp only [B, Finset.mem_map, not_exists, not_and]
          intro x _ hEq
          exact Fin.succ_ne_zero x.2 (congrArg Prod.snd hEq)
        simp [hA0, hB0]
      · have hA0 : (i'.succ, j'.succ) ∉ A := by
          cases hg : isAnnihilation g
          · simp [A, hg]
          · simp only [A, hg, ↓reduceIte, Finset.mem_map, not_exists, not_and]
            intro x _ hEq
            exact (Fin.succ_ne_zero i') (congrArg Prod.fst hEq).symm
        simp only [hA0, false_or, B, Finset.mem_map,
          Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hlt, hi', hj'⟩
          exact ⟨(i', j'), ⟨Fin.succ_lt_succ_iff.mp hlt, by simpa using hi', by simpa using hj'⟩,
            rfl⟩
        · rintro ⟨⟨a, b⟩, ⟨hlt, ha, hb⟩, hEq⟩
          have ha' : a = i' := Fin.succ_inj.mp (congrArg Prod.fst hEq)
          have hb' : b = j' := Fin.succ_inj.mp (congrArg Prod.snd hEq)
          subst ha'; subst hb'
          exact ⟨Fin.succ_lt_succ_iff.mpr hlt, by simpa using ha, by simpa using hb⟩
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro ⟨i, j⟩ hA hB
      simp only [B, Finset.mem_map] at hB
      rcases hB with ⟨p, _, hEq⟩
      have hi : i ≠ 0 := by
        have hfst : p.1.succ = i := congrArg Prod.fst hEq
        rw [← hfst]
        exact Fin.succ_ne_zero _
      cases hg : isAnnihilation g
      · simp [A, hg] at hA
      · simp only [A, hg, ↓reduceIte, Finset.mem_map] at hA
        rcases hA with ⟨q, _, hEq0⟩
        have hfst0 : (0 : Fin (ws.length + 1)) = i := congrArg Prod.fst hEq0
        exact hi hfst0.symm
    have hAcard :
        A.card = if isAnnihilation g then ws.countP (fun h ↦ !isAnnihilation h) else 0 := by
      cases hg : isAnnihilation g
      · simp [A, hg]
      · simp only [A, hg, ↓reduceIte, Finset.card_map]
        exact card_fin_filter_eq_countP (fun h ↦ !isAnnihilation h) ws
    have hBcard : B.card = normalOrderInvCount ws := by
      rw [ih]
      simp [B, Finset.card_map]
    change normalOrderInvCount (g :: ws) = S.card
    rw [hS, Finset.card_union_of_disjoint hdisj, hAcard, hBcard, normalOrderInvCount_cons]

/-- Normal-ordered evaluation of a generator word `w : List (ℤ ⊕ ℤ)` in `FreeFermionAlgebra R`:
creation operators are placed to the left of annihilation operators, weighted by the sign
`(-1) ^ normalOrderInvCount w`. -/
def normalOrderWord (R : Type*) [CommRing R] (w : List (ℤ ⊕ ℤ)) : FreeFermionAlgebra R :=
  ((-1 : R) ^ normalOrderInvCount w) •
    ((w.filter (fun g ↦ !isAnnihilation g) ++ w.filter isAnnihilation).map
      (Sum.elim psi psiStar)).prod

/-- Definitional equality for `FreeFermion.normalOrderWord`. -/
theorem normalOrderWord_def (R : Type*) [CommRing R] (w : List (ℤ ⊕ ℤ)) :
    normalOrderWord R w = ((-1 : R) ^ normalOrderInvCount w) •
      ((w.filter (fun g ↦ !isAnnihilation g) ++ w.filter isAnnihilation).map
        (Sum.elim psi psiStar)).prod :=
  rfl

/-- The `R`-linear normal-ordering map `FreeAlgebra R (ℤ ⊕ ℤ) →ₗ[R] FreeFermionAlgebra R`,
extending `normalOrderWord R` linearly from words in the free monoid. -/
def normalOrder {R : Type*} [CommRing R] :
    FreeAlgebra R (ℤ ⊕ ℤ) →ₗ[R] FreeFermionAlgebra R :=
  (Finsupp.linearCombination R fun x : FreeMonoid (ℤ ⊕ ℤ) ↦ normalOrderWord R x.toList) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv R).toLinearMap ∘ₗ
      (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := R) (X := ℤ ⊕ ℤ)).toLinearEquiv.toLinearMap

private theorem prod_map_freeMonoid_of (w : List (ℤ ⊕ ℤ)) :
    (w.map FreeMonoid.of).prod = FreeMonoid.ofList w := by
  induction w with
  | nil => rfl
  | cons a ws ih => rw [List.map_cons, List.prod_cons, ih, FreeMonoid.ofList_cons]

/-- Normal ordering applied to a product of generators `FreeAlgebra.ι R g` evaluates to
`normalOrderWord R w`. -/
@[simp]
theorem normalOrder_ι_prod {R : Type*} [CommRing R] (w : List (ℤ ⊕ ℤ)) :
    normalOrder (R := R) (w.map (FreeAlgebra.ι R)).prod = normalOrderWord R w := by
  let e := FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := R) (X := ℤ ⊕ ℤ)
  have h1 : e (w.map (FreeAlgebra.ι R)).prod =
      MonoidAlgebra.single (FreeMonoid.ofList w) (1 : R) := by
    rw [map_list_prod e]
    have hcomp : (e ∘ FreeAlgebra.ι R) =
        fun g ↦ MonoidAlgebra.of R (FreeMonoid (ℤ ⊕ ℤ)) (FreeMonoid.of g) := by
      ext g
      simp [e, FreeAlgebra.equivMonoidAlgebraFreeMonoid]
    have hmap : w.map (fun g ↦ MonoidAlgebra.of R (FreeMonoid (ℤ ⊕ ℤ)) (FreeMonoid.of g)) =
        (w.map FreeMonoid.of).map (MonoidAlgebra.of R (FreeMonoid (ℤ ⊕ ℤ))) := by
      simp
    rw [List.map_map, hcomp, hmap,
      ← map_list_prod (MonoidAlgebra.of R (FreeMonoid (ℤ ⊕ ℤ))), prod_map_freeMonoid_of]
    rfl
  change (Finsupp.linearCombination R fun x : FreeMonoid (ℤ ⊕ ℤ) ↦ normalOrderWord R x.toList)
      ((MonoidAlgebra.coeffLinearEquiv R) (e (w.map (FreeAlgebra.ι R)).prod)) =
    normalOrderWord R w
  rw [h1, MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single,
    Finsupp.linearCombination_single, one_smul, FreeMonoid.toList_ofList]

/-- Normal ordering preserves `1`. -/
@[simp]
theorem normalOrder_one {R : Type*} [CommRing R] :
    normalOrder (R := R) (1 : FreeAlgebra R (ℤ ⊕ ℤ)) = 1 := by
  simpa [normalOrderWord] using normalOrder_ι_prod (R := R) []

/-- Normal ordering preserves `algebraMap R _ r`. -/
@[simp]
theorem normalOrder_algebraMap {R : Type*} [CommRing R] (r : R) :
    normalOrder (R := R) (algebraMap R (FreeAlgebra R (ℤ ⊕ ℤ)) r) = algebraMap R _ r := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, normalOrder_one, ← Algebra.algebraMap_eq_smul_one]

/-- Normal ordering on a single generator `FreeAlgebra.ι R g`. -/
@[simp]
theorem normalOrder_ι {R : Type*} [CommRing R] (g : ℤ ⊕ ℤ) :
    normalOrder (R := R) (FreeAlgebra.ι R g) = Sum.elim psi psiStar g := by
  have h := normalOrder_ι_prod (R := R) [g]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h
  rw [h, normalOrderWord_def]
  cases hAnn : isAnnihilation g <;> simp [hAnn]

/-- Benchmark normal-ordering example: `:ψ_1 ψ*_1: = ψ_1 ψ*_1`. -/
theorem normalOrder_psi_one_psiStar_one {R : Type*} [CommRing R] :
    normalOrder (R := R) (FreeAlgebra.ι R (Sum.inl 1) * FreeAlgebra.ι R (Sum.inr 1)) =
      psi 1 * psiStar 1 := by
  have h := normalOrder_ι_prod (R := R) [Sum.inl 1, Sum.inr 1]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h
  rw [h, normalOrderWord_def]
  simp

/-- Benchmark normal-ordering example: `:ψ*_1 ψ_1: = - (ψ_1 ψ*_1)`. -/
theorem normalOrder_psiStar_one_psi_one {R : Type*} [CommRing R] :
    normalOrder (R := R) (FreeAlgebra.ι R (Sum.inr 1) * FreeAlgebra.ι R (Sum.inl 1)) =
      -(psi 1 * psiStar 1) := by
  have h := normalOrder_ι_prod (R := R) [Sum.inr 1, Sum.inl 1]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h
  rw [h, normalOrderWord_def]
  simp

/-- The normal-ordered quadratic mode `:ψ_k ψ*_{k + m}:` in `FreeFermionAlgebra R`. -/
def normalMode {R : Type*} [CommRing R] (k m : ℤ) : FreeFermionAlgebra R :=
  normalOrder (FreeAlgebra.ι R (Sum.inl k) * FreeAlgebra.ι R (Sum.inr (k + m)))

/-- Definitional equality for `FreeFermion.normalMode`. -/
theorem normalMode_def {R : Type*} [CommRing R] (k m : ℤ) :
    normalMode (R := R) k m =
      normalOrder (FreeAlgebra.ι R (Sum.inl k) * FreeAlgebra.ι R (Sum.inr (k + m))) :=
  rfl

/-- Explicit piecewise formula for `normalMode k m`: `ψ_k ψ*_{k + m}` when `k ≥ 0` and
`-ψ*_{k + m} ψ_k` when `k < 0`. -/
theorem normalMode_eq {R : Type*} [CommRing R] (k m : ℤ) :
    normalMode (R := R) k m =
      if k < 0 then -(psiStar (k + m) * psi k) else psi k * psiStar (k + m) := by
  rw [normalMode_def]
  have h := normalOrder_ι_prod (R := R) [Sum.inl k, Sum.inr (k + m)]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h
  rw [h, normalOrderWord_def]
  by_cases hk : k < 0
  · simp only [hk, ↓reduceIte]
    by_cases hkm : 0 ≤ k + m
    · have hne : k ≠ k + m := by omega
      simp [hk, hkm, psi_mul_psiStar_of_ne hne]
    · simp [hk, hkm]
  · simp only [hk, ↓reduceIte]
    by_cases hkm : 0 ≤ k + m <;> simp [hk, hkm]

/-- Subtracting the vacuum expectation counterterm expresses `normalMode k m` as
`ψ_k ψ*_{k + m} - δ_{m, 0} · 1_{k < 0}`. -/
theorem normalMode_eq_sub_delta {R : Type*} [CommRing R] (k m : ℤ) :
    normalMode (R := R) k m =
      psi k * psiStar (k + m) - if k < 0 ∧ m = 0 then 1 else 0 := by
  rw [normalMode_eq]
  by_cases hk : k < 0
  · by_cases hm : m = 0
    · subst hm
      have hsum : psi (R := R) k * psiStar k + psiStar k * psi k = 1 := by
        simpa using psi_mul_psiStar_add (R := R) k k
      simp only [hk, ↓reduceIte, add_zero, and_self]
      rw [← hsum]
      abel
    · have hne : k ≠ k + m := by omega
      simp [hk, hm, psi_mul_psiStar_of_ne hne]
  · simp [hk]

/-- `dagger` maps `normalMode k m` to `normalMode (k + m) (-m)`. -/
theorem dagger_normalMode {R : Type*} [CommRing R] (k m : ℤ) :
    dagger (normalMode (R := R) k m) = normalMode (k + m) (-m) := by
  rw [normalMode_eq_sub_delta, normalMode_eq_sub_delta, map_sub, dagger_mul,
    dagger_psi, dagger_psiStar]
  have hring : k + m + -m = k := by ring
  rw [hring]
  congr 1
  by_cases hm : m = 0
  · subst hm
    by_cases hk : k < 0 <;> simp [hk]
  · have hneg : -m ≠ 0 := neg_ne_zero.mpr hm
    simp [hm, hneg]

end NormalOrdering

end FreeFermion
