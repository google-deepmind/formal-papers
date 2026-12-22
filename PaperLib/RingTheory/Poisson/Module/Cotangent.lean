module

public import PaperLib.Algebra.QuantizationMomentumMap.PoissonAlgebra
public import Mathlib.Algebra.LieRinehartAlgebra.Defs
public import Mathlib.RingTheory.Kaehler.Basic

/-!
# Cartan Calculus on Kähler Differentials and the Cotangent Lie–Rinehart Algebra

Building on `PaperLib.Algebra.QuantizationMomentumMap.PoissonAlgebra`,
`Mathlib.RingTheory.Kaehler.Basic`, and `Mathlib.Algebra.LieRinehartAlgebra.Defs`, this module
develops differential calculus on commutative Poisson `R`-algebras `(P, B)` over an arbitrary
commutative ring `R`:

1. **Lie derivative and Cartan's magic formula on `Ω[P⁄R]`**: the biderivation extension
   `Derivation.tensorBiderivation` (`D ⊗ id + id ⊗ D`) on `P ⊗[R] P`, its invariance on
   `KaehlerDifferential.ideal R P` and its square, the induced Lie `R`-algebra homomorphism
   `KaehlerDifferential.lieDerivative : Derivation R P P →ₗ⁅R⁆ Module.End R Ω[P⁄R]`, generator
   uniqueness, and Cartan's magic formula `lieDerivative_smul_derivation`.
2. **Huebschmann's cotangent Lie–Rinehart algebra**: the unique `P`-linear anchor
   `IsPoissonBracket.cotangentAnchor : Ω[P⁄R] →ₗ[P] Derivation R P P`, the alternating `P`-bilinear
   bivector `IsPoissonBracket.cotangentBivector`, the Koszul–Dorfman–Huebschmann bracket
   `IsPoissonBracket.koszulBracket`, the carrier `IsPoissonBracket.CotangentLieRinehart` with
   Mathlib `LieRinehartRing` and `LieRinehartAlgebra` instances whose `LieRinehartAlgebra.anchor`
   agrees with `cotangentAnchor`, and `[Nontrivial R]` nonvanishing witnesses for `koszulBracket`.

## Main declarations

- `Derivation.tensorBiderivation`, `KaehlerDifferential.lieDerivative`,
  `KaehlerDifferential.eq_lieDerivative_of_D_of_smul`,
  `KaehlerDifferential.lieDerivative_smul_derivation`.
- `LinearMap.IsPoissonBracket.cotangentAnchor`, `LinearMap.IsPoissonBracket.cotangentBivector`,
  `LinearMap.IsPoissonBracket.koszulBracket`, `LinearMap.IsPoissonBracket.CotangentLieRinehart`,
  `LinearMap.IsPoissonBracket.toCotangentLieRinehart`.
-/

public section

open scoped TensorProduct LieRinehartAlgebra

@[elab_as_elim]
private lemma kaehler_span_induction {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]
    {p : Ω[P⁄R] → Prop} (ω : Ω[P⁄R]) (hD : ∀ f : P, p (KaehlerDifferential.D R P f)) (h0 : p 0)
    (hadd : ∀ x y : Ω[P⁄R], p x → p y → p (x + y))
    (hsmul : ∀ (a : P) (x : Ω[P⁄R]), p x → p (a • x)) : p ω := by
  have hmem : ω ∈ Submodule.span P (Set.range (KaehlerDifferential.D R P)) := by
    rw [KaehlerDifferential.span_range_derivation]; exact Submodule.mem_top
  refine Submodule.span_induction (fun _ h ↦ ?_) h0 (fun x y _ _ ↦ hadd x y)
    (fun a x _ ↦ hsmul a x) hmem
  rcases h with ⟨f, rfl⟩; exact hD f

/-! ### Lie derivative and Cartan's magic formula on Kähler differentials -/

namespace Derivation
section TensorBiderivation
variable {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]

/-- Canonical `R`-derivation `D ⊗ id + id ⊗ D` on `P ⊗[R] P` extending `D : Derivation R P P`,
sending `a ⊗ₜ b` to `D a ⊗ₜ b + a ⊗ₜ D b`. -/
def tensorBiderivation (D : Derivation R P P) : Derivation R (P ⊗[R] P) (P ⊗[R] P) :=
  Derivation.mk'
    (TensorProduct.map D.toLinearMap LinearMap.id + TensorProduct.map LinearMap.id D.toLinearMap)
    fun x y ↦ by
      let F : Module.End R (P ⊗[R] P) :=
        TensorProduct.map D.toLinearMap LinearMap.id + TensorProduct.map LinearMap.id D.toLinearMap
      change F (x * y) = x * F y + y * F x
      induction x using TensorProduct.inductionOn with
      | add _ _ ih₁ ih₂ => simp only [add_mul, map_add, ih₁, ih₂]; ring
      | tmul a₁ b₁ =>
        induction y using TensorProduct.inductionOn with
        | add _ _ ih₁ ih₂ => simp only [mul_add, map_add, ih₁, ih₂]; ring
        | tmul a₂ b₂ =>
          simp only [F, Algebra.TensorProduct.tmul_mul_tmul, LinearMap.add_apply,
            TensorProduct.map_tmul, Derivation.coeFn_coe, LinearMap.id_apply, D.leibniz,
            smul_eq_mul, TensorProduct.add_tmul, TensorProduct.tmul_add]
          simp only [mul_add, Algebra.TensorProduct.tmul_mul_tmul]
          rw [mul_comm a₂ (D a₁), mul_comm b₂ (D b₁), mul_comm b₂ b₁, mul_comm a₂ a₁]; abel

/-- Underlying `R`-linear map formula for `Derivation.tensorBiderivation`. -/
theorem tensorBiderivation_def (D : Derivation R P P) :
    D.tensorBiderivation.toLinearMap =
      TensorProduct.map D.toLinearMap LinearMap.id +
        TensorProduct.map LinearMap.id D.toLinearMap := by rfl

/-- Evaluation of `D.tensorBiderivation` on pure tensors `a ⊗ₜ b`. -/
@[simp, grind =]
theorem tensorBiderivation_tmul (D : Derivation R P P) (a b : P) :
    D.tensorBiderivation (a ⊗ₜ[R] b) = D a ⊗ₜ[R] b + a ⊗ₜ[R] D b := by rfl

/-- `TensorProduct.lmul' R` intertwines `D.tensorBiderivation` with `D`. -/
theorem lmul'_tensorBiderivation (D : Derivation R P P) (u : P ⊗[R] P) :
    Algebra.TensorProduct.lmul' R (D.tensorBiderivation u) =
      D (Algebra.TensorProduct.lmul' R u) := by
  induction u using TensorProduct.inductionOn with
  | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | tmul a b =>
    simp only [tensorBiderivation_tmul, map_add, Algebra.TensorProduct.lmul'_apply_tmul,
      D.leibniz, smul_eq_mul]; ring

/-- `D.tensorBiderivation` preserves `KaehlerDifferential.ideal R P`. -/
theorem tensorBiderivation_mem_kaehlerIdeal (D : Derivation R P P) {u : P ⊗[R] P}
    (hu : u ∈ KaehlerDifferential.ideal R P) :
    D.tensorBiderivation u ∈ KaehlerDifferential.ideal R P := by
  simp only [RingHom.mem_ker, AlgHom.coe_toRingHom] at hu ⊢
  exact (D.lmul'_tensorBiderivation u).trans (by rw [hu, map_zero])

/-- `D.tensorBiderivation` preserves `KaehlerDifferential.ideal R P ^ 2`. -/
theorem tensorBiderivation_mem_kaehlerIdeal_sq (D : Derivation R P P) {u : P ⊗[R] P}
    (hu : u ∈ KaehlerDifferential.ideal R P ^ 2) :
    D.tensorBiderivation u ∈ KaehlerDifferential.ideal R P ^ 2 := by
  rw [pow_two] at hu ⊢
  refine Submodule.mul_induction_on hu (fun a ha b hb ↦ ?_)
    (fun _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
  rw [D.tensorBiderivation.leibniz, smul_eq_mul, smul_eq_mul]
  exact add_mem (Ideal.mul_mem_mul ha (D.tensorBiderivation_mem_kaehlerIdeal hb))
    (Ideal.mul_mem_mul hb (D.tensorBiderivation_mem_kaehlerIdeal ha))

/-- Additivity of `Derivation.tensorBiderivation` in the derivation argument. -/
@[simp]
theorem tensorBiderivation_add (D₁ D₂ : Derivation R P P) :
    (D₁ + D₂).tensorBiderivation = D₁.tensorBiderivation + D₂.tensorBiderivation := by
  ext u; induction u using TensorProduct.inductionOn with
  | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | tmul _ _ =>
    simp only [tensorBiderivation_tmul, _root_.add_apply, TensorProduct.add_tmul,
      TensorProduct.tmul_add]; abel

/-- `R`-scalar equivariance of `Derivation.tensorBiderivation`. -/
@[simp]
theorem tensorBiderivation_smul (r : R) (D : Derivation R P P) :
    (r • D).tensorBiderivation = r • D.tensorBiderivation := by
  ext u; induction u using TensorProduct.inductionOn with
  | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | tmul _ _ =>
    simp only [tensorBiderivation_tmul, _root_.smul_apply, TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, smul_add]

/-- `D ↦ D.tensorBiderivation` commutes with the Lie bracket of derivations. -/
theorem tensorBiderivation_commutator (D₁ D₂ : Derivation R P P) :
    ⁅D₁, D₂⁆.tensorBiderivation = ⁅D₁.tensorBiderivation, D₂.tensorBiderivation⁆ := by
  ext u; induction u using TensorProduct.inductionOn with
  | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | tmul _ _ =>
    simp only [commutator_apply, tensorBiderivation_tmul, map_add, TensorProduct.sub_tmul,
      TensorProduct.tmul_sub]; abel
end TensorBiderivation
end Derivation

namespace KaehlerDifferential
section LieDerivative
attribute [local instance 100] LieRing.ofAssociativeRing
variable {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]

private noncomputable def lieDerivativeEndo (D : Derivation R P P) : Module.End R Ω[P⁄R] :=
  let I := KaehlerDifferential.ideal R P
  let fI : I →ₗ[R] Ω[P⁄R] :=
    ((KaehlerDifferential.fromIdeal R P).restrictScalars R).comp
      (D.tensorBiderivation.toLinearMap.restrict (p := I.restrictScalars R)
        (q := I.restrictScalars R) fun _ hx ↦ D.tensorBiderivation_mem_kaehlerIdeal hx)
  (((I • (⊤ : Submodule (P ⊗[R] P) I)).restrictScalars R).liftQ fI fun x hx ↦ by
    rw [LinearMap.mem_ker]
    change I.toCotangent ⟨D.tensorBiderivation x.val, D.tensorBiderivation_mem_kaehlerIdeal
        x.property⟩ = 0
    rw [Ideal.toCotangent_eq_zero]; apply D.tensorBiderivation_mem_kaehlerIdeal_sq; rw [pow_two]
    exact Submodule.smul_induction_on ((Submodule.restrictScalars_mem _ _ _).mp hx)
      (fun a ha b _ ↦ Ideal.mul_mem_mul ha b.property) (fun _ _ h₁ h₂ ↦ add_mem h₁ h₂)) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv R
      (I • (⊤ : Submodule (P ⊗[R] P) I))).symm.toLinearMap

private lemma lieDerivativeEndo_fromIdeal (D : Derivation R P P)
    (x : KaehlerDifferential.ideal R P) :
    lieDerivativeEndo D (KaehlerDifferential.fromIdeal R P x) =
      KaehlerDifferential.fromIdeal R P
        ⟨D.tensorBiderivation x.val, D.tensorBiderivation_mem_kaehlerIdeal x.property⟩ := rfl

variable (R P) in
/-- The Lie derivative `D ↦ L_D` on `Ω[P⁄R]` along `R`-derivations `D : Derivation R P P`,
packaged as a Lie `R`-algebra homomorphism `Derivation R P P →ₗ⁅R⁆ Module.End R Ω[P⁄R]`. -/
noncomputable def lieDerivative : Derivation R P P →ₗ⁅R⁆ Module.End R Ω[P⁄R] where
  toFun := lieDerivativeEndo
  map_add' _ _ := DFunLike.ext _ _ fun ω ↦ by
    obtain ⟨x, rfl⟩ := KaehlerDifferential.fromIdeal_surjective R P ω
    simp only [lieDerivativeEndo_fromIdeal, LinearMap.add_apply, ← map_add]; congr 1; ext; simp
  map_smul' _ _ := DFunLike.ext _ _ fun ω ↦ by
    obtain ⟨x, rfl⟩ := KaehlerDifferential.fromIdeal_surjective R P ω
    simp only [lieDerivativeEndo_fromIdeal, LinearMap.smul_apply, RingHom.id_apply]
    rw [← LinearMap.map_smul_of_tower (KaehlerDifferential.fromIdeal R P)]; congr 1; ext; simp
  map_lie' {D₁ D₂} := DFunLike.ext _ _ fun ω ↦ by
    obtain ⟨x, rfl⟩ := KaehlerDifferential.fromIdeal_surjective R P ω
    change lieDerivativeEndo ⁅D₁, D₂⁆ (KaehlerDifferential.fromIdeal R P x) =
      lieDerivativeEndo D₁ (lieDerivativeEndo D₂ (KaehlerDifferential.fromIdeal R P x)) -
        lieDerivativeEndo D₂ (lieDerivativeEndo D₁ (KaehlerDifferential.fromIdeal R P x))
    simp only [lieDerivativeEndo_fromIdeal, ← map_sub]; congr 1; ext
    simpa only [Submodule.coe_sub, Derivation.commutator_apply] using
      Derivation.congr_fun (D₁.tensorBiderivation_commutator D₂) x.val

/-- Evaluation of `lieDerivative` on a representative from `KaehlerDifferential.ideal R P`. -/
theorem lieDerivative_fromIdeal (D : Derivation R P P) (x : KaehlerDifferential.ideal R P) :
    lieDerivative R P D (KaehlerDifferential.fromIdeal R P x) =
      KaehlerDifferential.fromIdeal R P
        ⟨D.tensorBiderivation x.val, D.tensorBiderivation_mem_kaehlerIdeal x.property⟩ := by rfl

/-- The Lie derivative commutes with the universal Kähler differential: `L_D (d f) = d (D f)`. -/
@[simp, grind =]
theorem lieDerivative_D (D : Derivation R P P) (f : P) :
    lieDerivative R P D (KaehlerDifferential.D R P f) = KaehlerDifferential.D R P (D f) := by
  rw [KaehlerDifferential.D_apply, KaehlerDifferential.D_apply]
  change lieDerivative R P D (KaehlerDifferential.fromIdeal R P _) =
    KaehlerDifferential.fromIdeal R P _
  rw [lieDerivative_fromIdeal]; congr 1; ext; simp

/-- Module Leibniz rule `L_D (a • ω) = D a • ω + a • L_D ω` for the Lie derivative on `Ω[P⁄R]`. -/
@[simp, grind =]
theorem lieDerivative_smul (D : Derivation R P P) (a : P) (ω : Ω[P⁄R]) :
    lieDerivative R P D (a • ω) = D a • ω + a • lieDerivative R P D ω := by
  obtain ⟨x, rfl⟩ := KaehlerDifferential.fromIdeal_surjective R P ω
  have hsmul : ∀ (c : P) (y : KaehlerDifferential.ideal R P),
      c • KaehlerDifferential.fromIdeal R P y =
        KaehlerDifferential.fromIdeal R P
          ⟨(c ⊗ₜ[R] (1 : P)) * y.val, Ideal.mul_mem_left _ _ y.property⟩ := fun c y ↦ by
    rw [← algebraMap_smul (P ⊗[R] P) c (KaehlerDifferential.fromIdeal R P y), ← map_smul]; congr 1
  rw [hsmul a x, lieDerivative_fromIdeal, hsmul (D a) x, lieDerivative_fromIdeal, hsmul a,
    ← map_add]; congr 1; ext
  change D.tensorBiderivation ((a ⊗ₜ[R] 1) * x.val) =
    (D a ⊗ₜ[R] 1) * x.val + (a ⊗ₜ[R] 1) * D.tensorBiderivation x.val
  rw [D.tensorBiderivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm x.val,
    Derivation.tensorBiderivation_tmul, D.map_one_eq_zero, TensorProduct.tmul_zero, add_zero,
    add_comm]

/-- Commutator identity `L_{⁅D₁, D₂⁆} = ⁅L_{D₁}, L_{D₂}⁆` in `Module.End R Ω[P⁄R]`. -/
theorem lieDerivative_lie (D₁ D₂ : Derivation R P P) :
    lieDerivative R P ⁅D₁, D₂⁆ = ⁅lieDerivative R P D₁, lieDerivative R P D₂⁆ :=
  (lieDerivative R P).map_lie D₁ D₂

/-- Uniqueness of the Lie derivative on `Ω[P⁄R]` from its values on `d f` and `a • ω`. -/
theorem eq_lieDerivative_of_D_of_smul (D : Derivation R P P) (L : Module.End R Ω[P⁄R])
    (hD : ∀ f : P, L (KaehlerDifferential.D R P f) = KaehlerDifferential.D R P (D f))
    (hsmul : ∀ (a : P) (ω : Ω[P⁄R]), L (a • ω) = D a • ω + a • L ω) :
    L = lieDerivative R P D :=
  DFunLike.ext _ _ fun ω ↦ by
    induction ω using kaehler_span_induction with
    | hD f => rw [hD f, lieDerivative_D]
    | h0 => simp
    | hadd _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
    | hsmul a _ ih => rw [hsmul, lieDerivative_smul, ih]

/-- Existence and uniqueness characterization of `KaehlerDifferential.lieDerivative R P D`. -/
theorem existsUnique_lieDerivative (D : Derivation R P P) :
    ∃! L : Module.End R Ω[P⁄R],
      (∀ f : P, L (KaehlerDifferential.D R P f) = KaehlerDifferential.D R P (D f)) ∧
        (∀ (a : P) (ω : Ω[P⁄R]), L (a • ω) = D a • ω + a • L ω) :=
  ⟨lieDerivative R P D, ⟨lieDerivative_D D, lieDerivative_smul D⟩,
    fun L ⟨hD, hsmul⟩ ↦ eq_lieDerivative_of_D_of_smul D L hD hsmul⟩

/-- Cartan's magic formula `L_{f • D} ω = f • L_D ω + ⟨D, ω⟩ • d f` on `Ω[P⁄R]`. -/
theorem lieDerivative_smul_derivation (f : P) (D : Derivation R P P) (ω : Ω[P⁄R]) :
    lieDerivative R P (f • D) ω =
      f • lieDerivative R P D ω + (D.liftKaehlerDifferential ω) • KaehlerDifferential.D R P f := by
  induction ω using kaehler_span_induction with
  | hD g =>
    rw [lieDerivative_D, _root_.smul_apply, smul_eq_mul, (KaehlerDifferential.D R P).leibniz,
      lieDerivative_D, Derivation.liftKaehlerDifferential_comp_D]
  | h0 => simp
  | hadd _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂, smul_add, add_smul]; abel
  | hsmul a _ ih =>
    rw [lieDerivative_smul, _root_.smul_apply, smul_eq_mul, ih, lieDerivative_smul,
      LinearMap.map_smul, smul_eq_mul, smul_add, smul_add, mul_smul, mul_smul, smul_comm a f]; abel
end LieDerivative
end KaehlerDifferential

/-! ### Huebschmann's cotangent Lie–Rinehart algebra and Koszul bracket -/

namespace LinearMap
section CotangentAnchorAndKoszul
variable {R P : Type*} [CommRing R] [CommRing P] [Algebra R P] {B : P →ₗ[R] P →ₗ[R] P}

/-- `hB.hamiltonianDerivation` bundled as an `R`-derivation `P → Derivation R P P`. -/
def IsPoissonBracket.hamiltonianDerivationAsDerivation (hB : B.IsPoissonBracket) :
    Derivation R P (Derivation R P P) :=
  Derivation.mk' hB.hamiltonianDerivation fun f g ↦ Derivation.ext fun k ↦ by
    simp only [IsPoissonBracket.hamiltonianDerivation_apply, _root_.add_apply,
      _root_.smul_apply, smul_eq_mul, hB.leibniz_left, mul_comm (B f k) g]

/-- Evaluating `hB.hamiltonianDerivationAsDerivation` at `f : P` recovers the Hamiltonian
derivation `hB.hamiltonianDerivation f`. -/
@[simp, grind =]
lemma IsPoissonBracket.hamiltonianDerivationAsDerivation_apply (hB : B.IsPoissonBracket) (f : P) :
    hB.hamiltonianDerivationAsDerivation f = hB.hamiltonianDerivation f := by
  rfl

/-- Canonical `P`-linear cotangent anchor `π♯ : Ω[P⁄R] →ₗ[P] Derivation R P P` with
`π♯ (d f) = hB.hamiltonianDerivation f`. -/
noncomputable def IsPoissonBracket.cotangentAnchor (hB : B.IsPoissonBracket) :
    Ω[P⁄R] →ₗ[P] Derivation R P P :=
  hB.hamiltonianDerivationAsDerivation.liftKaehlerDifferential

/-- Definitional unfolding of `IsPoissonBracket.cotangentAnchor`. -/
theorem IsPoissonBracket.cotangentAnchor_def (hB : B.IsPoissonBracket) :
    hB.cotangentAnchor = hB.hamiltonianDerivationAsDerivation.liftKaehlerDifferential := by rfl

/-- Evaluation of `hB.cotangentAnchor` on exact Kähler differentials `d f` returns
`hB.hamiltonianDerivation f`. -/
@[simp, grind =]
theorem IsPoissonBracket.cotangentAnchor_D (hB : B.IsPoissonBracket) (f : P) :
    hB.cotangentAnchor (KaehlerDifferential.D R P f) = hB.hamiltonianDerivation f :=
  Derivation.liftKaehlerDifferential_comp_D hB.hamiltonianDerivationAsDerivation f

/-- Uniqueness of the `P`-linear cotangent anchor `hB.cotangentAnchor` on generators `d f`. -/
theorem IsPoissonBracket.eq_cotangentAnchor_of_D (hB : B.IsPoissonBracket)
    (φ : Ω[P⁄R] →ₗ[P] Derivation R P P)
    (hφ : ∀ f : P, φ (KaehlerDifferential.D R P f) = hB.hamiltonianDerivation f) :
    φ = hB.cotangentAnchor :=
  Derivation.liftKaehlerDifferential_unique _ _ <| Derivation.ext fun f ↦
    (hφ f).trans (hB.cotangentAnchor_D f).symm

/-- Existence and uniqueness of the `P`-linear cotangent anchor sending `d f` to `X_f`. -/
theorem IsPoissonBracket.existsUnique_cotangentAnchor (hB : B.IsPoissonBracket) :
    ∃! φ : Ω[P⁄R] →ₗ[P] Derivation R P P,
      ∀ f : P, φ (KaehlerDifferential.D R P f) = hB.hamiltonianDerivation f :=
  ⟨hB.cotangentAnchor, hB.cotangentAnchor_D, hB.eq_cotangentAnchor_of_D⟩

/-- Alternating `P`-bilinear Poisson bivector `π : Ω[P⁄R] →ₗ[P] Ω[P⁄R] →ₗ[P] P` given by
`π(α, β) = ⟨π♯(α), β⟩`. -/
noncomputable def IsPoissonBracket.cotangentBivector (hB : B.IsPoissonBracket) :
    Ω[P⁄R] →ₗ[P] Ω[P⁄R] →ₗ[P] P :=
  (KaehlerDifferential.linearMapEquivDerivation R P).symm.toLinearMap ∘ₗ hB.cotangentAnchor

/-- Pointwise evaluation formula for `IsPoissonBracket.cotangentBivector`. -/
theorem IsPoissonBracket.cotangentBivector_def (hB : B.IsPoissonBracket) (α β : Ω[P⁄R]) :
    hB.cotangentBivector α β = (hB.cotangentAnchor α).liftKaehlerDifferential β := by rfl

/-- Left exact-differential evaluation `π(d f, β) = ⟨X_f, β⟩`. -/
theorem IsPoissonBracket.cotangentBivector_D_left (hB : B.IsPoissonBracket) (f : P) (β : Ω[P⁄R]) :
    hB.cotangentBivector (KaehlerDifferential.D R P f) β =
      (hB.hamiltonianDerivation f).liftKaehlerDifferential β := by
  rw [cotangentBivector_def, cotangentAnchor_D]

/-- Right exact-differential evaluation `π(α, d g) = π♯(α) g`. -/
theorem IsPoissonBracket.cotangentBivector_D_right (hB : B.IsPoissonBracket) (α : Ω[P⁄R]) (g : P) :
    hB.cotangentBivector α (KaehlerDifferential.D R P g) = hB.cotangentAnchor α g := by
  rw [cotangentBivector_def, Derivation.liftKaehlerDifferential_comp_D]

/-- Evaluation of `hB.cotangentBivector` on exact differentials `d f, d g` equals `B f g`. -/
@[simp, grind =]
theorem IsPoissonBracket.cotangentBivector_D_D (hB : B.IsPoissonBracket) (f g : P) :
    hB.cotangentBivector (KaehlerDifferential.D R P f) (KaehlerDifferential.D R P g) = B f g := by
  rw [cotangentBivector_D_right, cotangentAnchor_D, hamiltonianDerivation_apply]

/-- Skew-symmetry `π(α, β) = -π(β, α)` of the cotangent bivector over any commutative ring `R`. -/
theorem IsPoissonBracket.cotangentBivector_skew (hB : B.IsPoissonBracket) (α β : Ω[P⁄R]) :
    hB.cotangentBivector α β = -hB.cotangentBivector β α := by
  have h1 : hB.cotangentBivector = -hB.cotangentBivector.flip :=
    Derivation.liftKaehlerDifferential_unique _ _ <| Derivation.ext fun f ↦
      Derivation.liftKaehlerDifferential_unique _ _ <| Derivation.ext fun g ↦ by
        change hB.cotangentBivector (KaehlerDifferential.D R P f) (KaehlerDifferential.D R P g) =
          -hB.cotangentBivector (KaehlerDifferential.D R P g) (KaehlerDifferential.D R P f)
        rw [cotangentBivector_D_D, cotangentBivector_D_D, hB.skew]
  exact LinearMap.congr_fun (LinearMap.congr_fun h1 α) β

/-- Alternating property `π(α, α) = 0` of the cotangent bivector in arbitrary characteristic. -/
@[simp]
theorem IsPoissonBracket.cotangentBivector_self (hB : B.IsPoissonBracket) (α : Ω[P⁄R]) :
    hB.cotangentBivector α α = 0 := by
  induction α using kaehler_span_induction with
  | hD f => rw [cotangentBivector_D_D, hB.apply_self]
  | h0 => simp
  | hadd x y ihx ihy =>
    simp only [map_add, LinearMap.add_apply, ihx, ihy, zero_add, add_zero,
      hB.cotangentBivector_skew x y, add_neg_cancel]
  | hsmul _ _ ih => simp only [map_smul, LinearMap.smul_apply, ih, smul_zero]

/-- Koszul–Dorfman–Huebschmann `R`-bilinear bracket on `Ω[P⁄R]`:
`[α, β]_Ω = L_{π♯(α)} β - L_{π♯(β)} α - d(π(α, β))`. -/
noncomputable def IsPoissonBracket.koszulBracket (hB : B.IsPoissonBracket) :
    Ω[P⁄R] →ₗ[R] Ω[P⁄R] →ₗ[R] Ω[P⁄R] where
  toFun α :=
    { toFun := fun β ↦
        KaehlerDifferential.lieDerivative R P (hB.cotangentAnchor α) β -
          KaehlerDifferential.lieDerivative R P (hB.cotangentAnchor β) α -
          KaehlerDifferential.D R P (hB.cotangentBivector α β)
      map_add' := fun _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel
      map_smul' := fun _ _ ↦ by
        simp only [LinearMap.map_smul_of_tower, map_smul, LinearMap.smul_apply,
          Derivation.map_smul, RingHom.id_apply, smul_sub] }
  map_add' α₁ α₂ := DFunLike.ext _ _ fun β ↦ by
    change KaehlerDifferential.lieDerivative R P (hB.cotangentAnchor (α₁ + α₂)) β -
        KaehlerDifferential.lieDerivative R P (hB.cotangentAnchor β) (α₁ + α₂) -
        KaehlerDifferential.D R P (hB.cotangentBivector (α₁ + α₂) β) =
      (KaehlerDifferential.lieDerivative R P (hB.cotangentAnchor α₁) β -
        KaehlerDifferential.lieDerivative R P (hB.cotangentAnchor β) α₁ -
        KaehlerDifferential.D R P (hB.cotangentBivector α₁ β)) +
      (KaehlerDifferential.lieDerivative R P (hB.cotangentAnchor α₂) β -
        KaehlerDifferential.lieDerivative R P (hB.cotangentAnchor β) α₂ -
        KaehlerDifferential.D R P (hB.cotangentBivector α₂ β))
    simp only [map_add, LinearMap.add_apply]; abel
  map_smul' r α := DFunLike.ext _ _ fun β ↦ by
    change KaehlerDifferential.lieDerivative R P (hB.cotangentAnchor (r • α)) β -
        KaehlerDifferential.lieDerivative R P (hB.cotangentAnchor β) (r • α) -
        KaehlerDifferential.D R P (hB.cotangentBivector (r • α) β) =
      r • (KaehlerDifferential.lieDerivative R P (hB.cotangentAnchor α) β -
        KaehlerDifferential.lieDerivative R P (hB.cotangentAnchor β) α -
        KaehlerDifferential.D R P (hB.cotangentBivector α β))
    simp only [LinearMap.map_smul_of_tower, map_smul, LinearMap.smul_apply,
      Derivation.map_smul, smul_sub]

/-- Pointwise evaluation formula for `IsPoissonBracket.koszulBracket`. -/
theorem IsPoissonBracket.koszulBracket_def (hB : B.IsPoissonBracket) (α β : Ω[P⁄R]) :
    hB.koszulBracket α β =
      KaehlerDifferential.lieDerivative R P (hB.cotangentAnchor α) β -
        KaehlerDifferential.lieDerivative R P (hB.cotangentAnchor β) α -
        KaehlerDifferential.D R P (hB.cotangentBivector α β) := by rfl

/-- Alternating property `[α, α]_Ω = 0` of the Koszul bracket in arbitrary characteristic. -/
@[simp]
theorem IsPoissonBracket.koszulBracket_self (hB : B.IsPoissonBracket) (α : Ω[P⁄R]) :
    hB.koszulBracket α α = 0 := by
  rw [koszulBracket_def, sub_self, hB.cotangentBivector_self, map_zero, sub_zero]

/-- Skew-symmetry `[α, β]_Ω = -[β, α]_Ω` of the Koszul bracket. -/
theorem IsPoissonBracket.koszulBracket_skew (hB : B.IsPoissonBracket) (α β : Ω[P⁄R]) :
    hB.koszulBracket α β = -hB.koszulBracket β α := by
  rw [koszulBracket_def, koszulBracket_def, hB.cotangentBivector_skew α β, map_neg]; abel

/-- Right Lie–Rinehart anchor Leibniz rule `[α, c • β]_Ω = c • [α, β]_Ω + (π♯(α) c) • β`. -/
theorem IsPoissonBracket.koszulBracket_leibniz_smul_right (hB : B.IsPoissonBracket)
    (α β : Ω[P⁄R]) (c : P) :
    hB.koszulBracket α (c • β) = c • hB.koszulBracket α β + (hB.cotangentAnchor α c) • β := by
  rw [koszulBracket_def, koszulBracket_def, KaehlerDifferential.lieDerivative_smul,
    LinearMap.map_smul, KaehlerDifferential.lieDerivative_smul_derivation,
    LinearMap.map_smul, smul_eq_mul, (KaehlerDifferential.D R P).leibniz,
    ← cotangentBivector_def, hB.cotangentBivector_skew β α, neg_smul, smul_sub, smul_sub]; abel

/-- Left Lie–Rinehart anchor Leibniz rule `[c • α, β]_Ω = c • [α, β]_Ω - (π♯(β) c) • α`. -/
theorem IsPoissonBracket.koszulBracket_leibniz_smul_left (hB : B.IsPoissonBracket)
    (c : P) (α β : Ω[P⁄R]) :
    hB.koszulBracket (c • α) β = c • hB.koszulBracket α β - (hB.cotangentAnchor β c) • α := by
  rw [hB.koszulBracket_skew (c • α) β, hB.koszulBracket_leibniz_smul_right,
    hB.koszulBracket_skew β α, smul_neg]; abel

/-- On exact differentials, `[d f, d g]_Ω = d (B f g)`. -/
@[simp, grind =]
theorem IsPoissonBracket.koszulBracket_D_D (hB : B.IsPoissonBracket) (f g : P) :
    hB.koszulBracket (KaehlerDifferential.D R P f) (KaehlerDifferential.D R P g) =
      KaehlerDifferential.D R P (B f g) := by
  rw [koszulBracket_def, cotangentAnchor_D, cotangentAnchor_D,
    KaehlerDifferential.lieDerivative_D, KaehlerDifferential.lieDerivative_D,
    hamiltonianDerivation_apply, hamiltonianDerivation_apply, cotangentBivector_D_D,
    hB.skew g f, map_neg]; abel

/-- Closed generator formula for the Koszul–Dorfman–Huebschmann bracket:
`[a • d f, b • d g]_Ω = (a * b) • d (B f g) + (a * B f b) • d g - (b * B g a) • d f`. -/
theorem IsPoissonBracket.koszulBracket_smul_D_smul_D (hB : B.IsPoissonBracket) (a b f g : P) :
    hB.koszulBracket (a • KaehlerDifferential.D R P f) (b • KaehlerDifferential.D R P g) =
      (a * b) • KaehlerDifferential.D R P (B f g) + (a * B f b) • KaehlerDifferential.D R P g -
        (b * B g a) • KaehlerDifferential.D R P f := by
  rw [hB.koszulBracket_leibniz_smul_left, hB.koszulBracket_leibniz_smul_right,
    koszulBracket_D_D, LinearMap.map_smul, _root_.smul_apply, cotangentAnchor_D,
    cotangentAnchor_D, hamiltonianDerivation_apply, hamiltonianDerivation_apply, smul_eq_mul,
    smul_add, mul_smul, mul_smul, mul_smul]

private lemma map_koszulBracket_of_D {L : Type*} [LieRing L] [Module P L]
    (hB : B.IsPoissonBracket) (F : Ω[P⁄R] →ₗ[P] L)
    (hleib : ∀ (u v : Ω[P⁄R]) (c : P),
      ⁅F u, c • F v⁆ = c • ⁅F u, F v⁆ + (hB.cotangentAnchor u c) • F v)
    (hgen : ∀ f g : P, F (KaehlerDifferential.D R P (B f g)) =
      ⁅F (KaehlerDifferential.D R P f), F (KaehlerDifferential.D R P g)⁆)
    (α β : Ω[P⁄R]) : F (hB.koszulBracket α β) = ⁅F α, F β⁆ := by
  have hleft : ∀ (f : P) (ω : Ω[P⁄R]),
      F (hB.koszulBracket (KaehlerDifferential.D R P f) ω) =
        ⁅F (KaehlerDifferential.D R P f), F ω⁆ := fun f ω ↦ by
    induction ω using kaehler_span_induction with
    | hD g => rw [hB.koszulBracket_D_D, hgen f g]
    | h0 => simp
    | hadd _ _ ih₁ ih₂ => simp only [map_add, lie_add, ih₁, ih₂]
    | hsmul _ _ ih =>
      rw [hB.koszulBracket_leibniz_smul_right, map_add, LinearMap.map_smul, LinearMap.map_smul,
        LinearMap.map_smul, hleib, ih]
  induction α using kaehler_span_induction with
  | hD f => exact hleft f β
  | h0 => simp
  | hadd _ _ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, add_lie, ih₁, ih₂]
  | hsmul c x ih =>
    rw [hB.koszulBracket_skew (c • x) β, hB.koszulBracket_leibniz_smul_right, map_neg, map_add,
      LinearMap.map_smul, LinearMap.map_smul, hB.koszulBracket_skew β x, map_neg, ih,
      ← lie_skew (F (c • x)) (F β), LinearMap.map_smul, hleib, ← lie_skew (F x) (F β)]; abel_nf

/-- The cotangent anchor `π♯` intertwines the Koszul bracket with the commutator of derivations. -/
theorem IsPoissonBracket.cotangentAnchor_koszulBracket (hB : B.IsPoissonBracket) (α β : Ω[P⁄R]) :
    hB.cotangentAnchor (hB.koszulBracket α β) = ⁅hB.cotangentAnchor α, hB.cotangentAnchor β⁆ :=
  map_koszulBracket_of_D hB hB.cotangentAnchor
    (fun _ _ _ ↦ by rw [LieRinehartRing.leibniz_smul_right, Derivation.bracket_eq_fun])
    (fun f g ↦ by
      rw [cotangentAnchor_D, cotangentAnchor_D, cotangentAnchor_D,
        hB.commutator_hamiltonianDerivation]) α β

private noncomputable def koszulJacobiator (hB : B.IsPoissonBracket) (α β γ : Ω[P⁄R]) : Ω[P⁄R] :=
  hB.koszulBracket α (hB.koszulBracket β γ) + hB.koszulBracket β (hB.koszulBracket γ α) +
    hB.koszulBracket γ (hB.koszulBracket α β)

private lemma koszulJacobiator_cyclic (hB : B.IsPoissonBracket) (α β γ : Ω[P⁄R]) :
    koszulJacobiator hB α β γ = koszulJacobiator hB β γ α := by simp only [koszulJacobiator]; abel

private lemma koszulJacobiator_smul_right (hB : B.IsPoissonBracket) (α β γ : Ω[P⁄R]) (c : P) :
    koszulJacobiator hB α β (c • γ) = c • koszulJacobiator hB α β γ := by
  simp only [koszulJacobiator, hB.koszulBracket_leibniz_smul_right,
    hB.koszulBracket_leibniz_smul_left, map_add, map_sub, smul_add]
  rw [hB.koszulBracket_skew γ α, smul_neg, map_neg, smul_neg,
    hB.cotangentAnchor_koszulBracket α β, Derivation.commutator_apply, sub_smul]; abel

/-- Jacobi identity `[α, [β, γ]_Ω]_Ω + [β, [γ, α]_Ω]_Ω + [γ, [α, β]_Ω]_Ω = 0` for the
Koszul–Dorfman–Huebschmann bracket over any commutative ring `R`. -/
theorem IsPoissonBracket.koszulBracket_jacobi (hB : B.IsPoissonBracket) (α β γ : Ω[P⁄R]) :
    hB.koszulBracket α (hB.koszulBracket β γ) + hB.koszulBracket β (hB.koszulBracket γ α) +
      hB.koszulBracket γ (hB.koszulBracket α β) = 0 := by
  change koszulJacobiator hB α β γ = 0
  have hadd_r : ∀ u v w₁ w₂ : Ω[P⁄R],
      koszulJacobiator hB u v (w₁ + w₂) = koszulJacobiator hB u v w₁ + koszulJacobiator hB u v w₂ :=
    fun _ _ _ _ ↦ by simp only [koszulJacobiator, map_add, LinearMap.add_apply]; abel
  induction α using kaehler_span_induction generalizing β γ with
  | hD f =>
    induction β using kaehler_span_induction generalizing γ with
    | hD g =>
      induction γ using kaehler_span_induction with
      | hD k => simp only [koszulJacobiator, koszulBracket_D_D, ← map_add, hB.jacobi, map_zero]
      | h0 => simp [koszulJacobiator]
      | hadd _ _ ih₁ ih₂ => rw [hadd_r, ih₁, ih₂, add_zero]
      | hsmul _ _ ih => rw [koszulJacobiator_smul_right, ih, smul_zero]
    | h0 => simp [koszulJacobiator]
    | hadd v₁ v₂ ih₁ ih₂ =>
      rw [koszulJacobiator_cyclic, koszulJacobiator_cyclic, hadd_r,
        koszulJacobiator_cyclic hB _ _ v₁, koszulJacobiator_cyclic hB _ _ v₂, ih₁, ih₂, add_zero]
    | hsmul _ v ih =>
      rw [koszulJacobiator_cyclic, koszulJacobiator_cyclic, koszulJacobiator_smul_right,
        koszulJacobiator_cyclic hB _ _ v, ih, smul_zero]
  | h0 => simp [koszulJacobiator]
  | hadd u₁ u₂ ih₁ ih₂ =>
    rw [koszulJacobiator_cyclic, hadd_r, koszulJacobiator_cyclic hB β γ u₁,
      koszulJacobiator_cyclic hB γ u₁, koszulJacobiator_cyclic hB β γ u₂,
      koszulJacobiator_cyclic hB γ u₂, ih₁, ih₂, add_zero]
  | hsmul _ u ih =>
    rw [koszulJacobiator_cyclic, koszulJacobiator_smul_right, koszulJacobiator_cyclic hB β γ u,
      koszulJacobiator_cyclic hB γ u, ih, smul_zero]

/-- Adjoint derivation form `[α, [β, γ]_Ω]_Ω = [[α, β]_Ω, γ]_Ω + [β, [α, γ]_Ω]_Ω` of Jacobi. -/
theorem IsPoissonBracket.koszulBracket_leibniz_lie (hB : B.IsPoissonBracket) (α β γ : Ω[P⁄R]) :
    hB.koszulBracket α (hB.koszulBracket β γ) =
      hB.koszulBracket (hB.koszulBracket α β) γ + hB.koszulBracket β (hB.koszulBracket α γ) := by
  have hj := hB.koszulBracket_jacobi α β γ
  rw [hB.koszulBracket_skew γ α, map_neg, hB.koszulBracket_skew γ (hB.koszulBracket α β)] at hj
  rw [← sub_eq_zero, ← hj]; abel

/-! ### Packaged `CotangentLieRinehart` carrier and Mathlib `LieRinehartAlgebra` instances -/

/-- Carrier of Huebschmann's cotangent Lie–Rinehart `R`-algebra `(Ω[P⁄R], [·, ·]_Ω, π♯)`. -/
@[ext]
structure IsPoissonBracket.CotangentLieRinehart (hB : B.IsPoissonBracket) where
  /-- Underlying Kähler `1`-form in `Ω[P⁄R]`. -/
  ofCotangent : Ω[P⁄R]

namespace IsPoissonBracket.CotangentLieRinehart
variable {hB : B.IsPoissonBracket}

/-- Additive group structure on `hB.CotangentLieRinehart` inherited from `Ω[P⁄R]`. -/
noncomputable instance instAddCommGroup : AddCommGroup hB.CotangentLieRinehart where
  zero := ⟨0⟩
  add x y := ⟨x.ofCotangent + y.ofCotangent⟩
  neg x := ⟨-x.ofCotangent⟩
  sub x y := ⟨x.ofCotangent - y.ofCotangent⟩
  nsmul n x := ⟨n • x.ofCotangent⟩
  zsmul z x := ⟨z • x.ofCotangent⟩
  add_assoc x y z := CotangentLieRinehart.ext (add_assoc x.ofCotangent y.ofCotangent z.ofCotangent)
  zero_add x := CotangentLieRinehart.ext (zero_add x.ofCotangent)
  add_zero x := CotangentLieRinehart.ext (add_zero x.ofCotangent)
  neg_add_cancel x := CotangentLieRinehart.ext (neg_add_cancel x.ofCotangent)
  add_comm x y := CotangentLieRinehart.ext (add_comm x.ofCotangent y.ofCotangent)
  sub_eq_add_neg x y := CotangentLieRinehart.ext (sub_eq_add_neg x.ofCotangent y.ofCotangent)
  nsmul_zero x := CotangentLieRinehart.ext (zero_smul ℕ x.ofCotangent)
  nsmul_succ n x := CotangentLieRinehart.ext (succ_nsmul x.ofCotangent n)
  zsmul_zero' x := CotangentLieRinehart.ext (zero_smul ℤ x.ofCotangent)
  zsmul_succ' n x := CotangentLieRinehart.ext (SubNegMonoid.zsmul_succ' n x.ofCotangent)
  zsmul_neg' n x := CotangentLieRinehart.ext (SubNegMonoid.zsmul_neg' n x.ofCotangent)

/-- Module structure on `hB.CotangentLieRinehart` over any commutative ring `S` acting on `P`
compatibly with `R` (covering both `S = R` and `S = P` without diamonds when `R = P`). -/
noncomputable instance instModule {S : Type*} [CommRing S] [Algebra S P] [SMulCommClass R S P] :
    Module S hB.CotangentLieRinehart where
  smul s x := ⟨s • x.ofCotangent⟩
  one_smul x := CotangentLieRinehart.ext (one_smul S x.ofCotangent)
  mul_smul s₁ s₂ x := CotangentLieRinehart.ext (mul_smul s₁ s₂ x.ofCotangent)
  smul_zero s := CotangentLieRinehart.ext (smul_zero s)
  smul_add s x y := CotangentLieRinehart.ext (smul_add s x.ofCotangent y.ofCotangent)
  add_smul s₁ s₂ x := CotangentLieRinehart.ext (add_smul s₁ s₂ x.ofCotangent)
  zero_smul x := CotangentLieRinehart.ext (zero_smul S x.ofCotangent)

/-- Scalar tower `IsScalarTower R P hB.CotangentLieRinehart` inherited from `Ω[P⁄R]`. -/
instance instIsScalarTower : IsScalarTower R P hB.CotangentLieRinehart :=
  ⟨fun r p x ↦ CotangentLieRinehart.ext (smul_assoc r p x.ofCotangent)⟩

/-- Lie ring structure on `hB.CotangentLieRinehart` given by `hB.koszulBracket`. -/
noncomputable instance instLieRing : LieRing hB.CotangentLieRinehart where
  bracket x y := ⟨hB.koszulBracket x.ofCotangent y.ofCotangent⟩
  add_lie x y z := CotangentLieRinehart.ext <| by
    change hB.koszulBracket (x.ofCotangent + y.ofCotangent) z.ofCotangent =
      hB.koszulBracket x.ofCotangent z.ofCotangent + hB.koszulBracket y.ofCotangent z.ofCotangent
    simp
  lie_add x y z := CotangentLieRinehart.ext <| by
    change hB.koszulBracket x.ofCotangent (y.ofCotangent + z.ofCotangent) =
      hB.koszulBracket x.ofCotangent y.ofCotangent + hB.koszulBracket x.ofCotangent z.ofCotangent
    simp
  lie_self x := CotangentLieRinehart.ext (hB.koszulBracket_self x.ofCotangent)
  leibniz_lie x y z :=
    CotangentLieRinehart.ext
      (hB.koszulBracket_leibniz_lie x.ofCotangent y.ofCotangent z.ofCotangent)

/-- Lie `R`-algebra structure on `hB.CotangentLieRinehart`. -/
noncomputable instance instLieAlgebra : LieAlgebra R hB.CotangentLieRinehart where
  lie_smul r x y :=
    CotangentLieRinehart.ext (map_smul (hB.koszulBracket x.ofCotangent) r y.ofCotangent)

/-- Lie ring module action of `hB.CotangentLieRinehart` on `P` via `hB.cotangentAnchor`. -/
noncomputable instance instLieRingModule : LieRingModule hB.CotangentLieRinehart P where
  bracket x a := hB.cotangentAnchor x.ofCotangent a
  add_lie x y a := by change hB.cotangentAnchor (x.ofCotangent + y.ofCotangent) a = _; simp
  lie_add x a b := map_add (hB.cotangentAnchor x.ofCotangent) a b
  leibniz_lie x y a := by
    change hB.cotangentAnchor x.ofCotangent (hB.cotangentAnchor y.ofCotangent a) =
      hB.cotangentAnchor (hB.koszulBracket x.ofCotangent y.ofCotangent) a +
        hB.cotangentAnchor y.ofCotangent (hB.cotangentAnchor x.ofCotangent a)
    rw [hB.cotangentAnchor_koszulBracket, Derivation.commutator_apply, sub_add_cancel]

/-- `R`-linear Lie module compatibility of `hB.CotangentLieRinehart` acting on `P`. -/
instance instLieModule : LieModule R hB.CotangentLieRinehart P where
  smul_lie r x a := by
    change hB.cotangentAnchor (r • x.ofCotangent) a = r • hB.cotangentAnchor x.ofCotangent a
    rw [LinearMap.map_smul_of_tower, _root_.smul_apply]
  lie_smul r x a := (hB.cotangentAnchor x.ofCotangent).map_smul r a

/-- `hB.CotangentLieRinehart` is a `LieRinehartRing` over `P`. -/
instance instLieRinehartRing : LieRinehartRing P hB.CotangentLieRinehart where
  lie_smul_eq_mul' a b x := by
    change hB.cotangentAnchor (a • x.ofCotangent) b = a * hB.cotangentAnchor x.ofCotangent b
    rw [LinearMap.map_smul, _root_.smul_apply, smul_eq_mul]
  leibniz_mul_right' x a b := by
    change hB.cotangentAnchor x.ofCotangent (a * b) =
      a • hB.cotangentAnchor x.ofCotangent b + hB.cotangentAnchor x.ofCotangent a * b
    rw [(hB.cotangentAnchor x.ofCotangent).leibniz, smul_eq_mul, smul_eq_mul, mul_comm b]
  leibniz_smul_right' x y a :=
    CotangentLieRinehart.ext (hB.koszulBracket_leibniz_smul_right x.ofCotangent y.ofCotangent a)

/-- `hB.CotangentLieRinehart` is a Mathlib `LieRinehartAlgebra R P` over `P`. -/
instance instLieRinehartAlgebra : LieRinehartAlgebra R P hB.CotangentLieRinehart where
end IsPoissonBracket.CotangentLieRinehart

/-- Canonical `P`-linear equivalence identifying `Ω[P⁄R]` with `hB.CotangentLieRinehart`. -/
@[expose]
noncomputable def IsPoissonBracket.toCotangentLieRinehart (hB : B.IsPoissonBracket) :
    Ω[P⁄R] ≃ₗ[P] hB.CotangentLieRinehart where
  toFun ω := ⟨ω⟩
  invFun x := x.ofCotangent
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Underlying Kähler `1`-form of `hB.toCotangentLieRinehart ω` is `ω`. -/
@[simp, grind =]
theorem IsPoissonBracket.toCotangentLieRinehart_apply (hB : B.IsPoissonBracket) (ω : Ω[P⁄R]) :
    (hB.toCotangentLieRinehart ω).ofCotangent = ω := by rfl

/-- Backward evaluation formula for `IsPoissonBracket.toCotangentLieRinehart`. -/
@[simp, grind =]
theorem IsPoissonBracket.toCotangentLieRinehart_symm_apply (hB : B.IsPoissonBracket)
    (x : hB.CotangentLieRinehart) : hB.toCotangentLieRinehart.symm x = x.ofCotangent := by rfl

/-- `toCotangentLieRinehart` intertwines `koszulBracket` with the Lie bracket on
`hB.CotangentLieRinehart`. -/
@[simp, grind =]
theorem IsPoissonBracket.lie_toCotangentLieRinehart (hB : B.IsPoissonBracket) (α β : Ω[P⁄R]) :
    ⁅hB.toCotangentLieRinehart α, hB.toCotangentLieRinehart β⁆ =
      hB.toCotangentLieRinehart (hB.koszulBracket α β) := by rfl

/-- The exterior differential `d : P → hB.CotangentLieRinehart` intertwines `B` with the Lie
bracket of `hB.CotangentLieRinehart`. -/
theorem IsPoissonBracket.lie_toCotangentLieRinehart_D (hB : B.IsPoissonBracket) (f g : P) :
    ⁅hB.toCotangentLieRinehart (KaehlerDifferential.D R P f),
      hB.toCotangentLieRinehart (KaehlerDifferential.D R P g)⁆ =
      hB.toCotangentLieRinehart (KaehlerDifferential.D R P (B f g)) := by
  rw [lie_toCotangentLieRinehart, koszulBracket_D_D]

/-- Action of `hB.CotangentLieRinehart` on `P` evaluates `hB.cotangentAnchor`. -/
@[simp, grind =]
theorem IsPoissonBracket.lie_cotangentLieRinehart_apply (hB : B.IsPoissonBracket)
    (x : hB.CotangentLieRinehart) (a : P) :
    ⁅x, a⁆ = hB.cotangentAnchor x.ofCotangent a := by rfl

/-- Mathlib's `LieRinehartAlgebra.anchor R P hB.CotangentLieRinehart` agrees with
`hB.cotangentAnchor`. -/
@[simp, grind =]
theorem IsPoissonBracket.anchor_cotangentLieRinehart_apply (hB : B.IsPoissonBracket)
    (x : hB.CotangentLieRinehart) :
    LieRinehartAlgebra.anchor R P hB.CotangentLieRinehart x =
      hB.cotangentAnchor (hB.toCotangentLieRinehart.symm x) := by ext a; rfl
end CotangentAnchorAndKoszul

/-! ### `[Nontrivial R]` non-vacuity and separation witnesses -/

section Witnesses

variable (R : Type*) [CommRing R] [Nontrivial R]

/-- Over `[Nontrivial R]`, `[d (ι X), d (ι Y)]_Ω ≠ 0` in
`Ω[SymmetricAlgebra R (TauCeti.heisenberg R)⁄R]`. -/
theorem koszulBracket_heisenberg_D_ne_zero :
    (SymmetricAlgebra.isPoissonBracket_liePoissonBracket
      (R := R) (L := TauCeti.heisenberg R)).koszulBracket
      (KaehlerDifferential.D R (SymmetricAlgebra R (TauCeti.heisenberg R))
        (SymmetricAlgebra.ι R (TauCeti.heisenberg R) (TauCeti.heisenbergX R)))
      (KaehlerDifferential.D R (SymmetricAlgebra R (TauCeti.heisenberg R))
        (SymmetricAlgebra.ι R (TauCeti.heisenberg R) (TauCeti.heisenbergY R))) ≠ 0 := by
  rw [IsPoissonBracket.koszulBracket_D_D, SymmetricAlgebra.liePoissonBracket_ι_ι,
    TauCeti.lie_heisenbergX_heisenbergY]
  intro h0
  let φ : TauCeti.heisenberg R →ₗ[R] SymmetricAlgebra R (TauCeti.heisenberg R) :=
    (LinearMap.toSpanSingleton R (SymmetricAlgebra R (TauCeti.heisenberg R)) 1).comp
      (LinearMap.proj (R := R) (φ := fun _ : Fin 3 ↦ R) 2 ∘ₗ
        (TauCeti.heisenbergEquivFun R).toLinearMap)
  let δ := SymmetricAlgebra.mkDerivation φ
  have h1 : δ.liftKaehlerDifferential
      (KaehlerDifferential.D R (SymmetricAlgebra R (TauCeti.heisenberg R))
        (SymmetricAlgebra.ι R (TauCeti.heisenberg R) (TauCeti.heisenbergZ R))) = 1 := by simp [δ, φ]
  rw [h0, map_zero] at h1
  have hr := congrArg (SymmetricAlgebra.lift (0 : TauCeti.heisenberg R →ₗ[R] R)) h1
  simp only [map_zero, map_one] at hr; exact zero_ne_one hr

/-- Over `[Nontrivial R]`, the Koszul–Dorfman–Huebschmann bracket on
`Ω[SymmetricAlgebra R (TauCeti.heisenberg R)⁄R]` is nonzero. -/
theorem koszulBracket_heisenberg_ne_zero :
    (SymmetricAlgebra.isPoissonBracket_liePoissonBracket
      (R := R) (L := TauCeti.heisenberg R)).koszulBracket ≠ 0 :=
  fun h ↦ koszulBracket_heisenberg_D_ne_zero R (by rw [h]; rfl)

end Witnesses

end LinearMap
